import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s38083 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1071957877524906022) (lf 155653)) (node (lf 12013854883) (lf 6641602571436743295004) (lf 12013854883) (lf 12013854883)) (node (lf 5033730115) (lf 8043744286519220420662) (lf 5033730115) (lf 5033730115)) (node (lf 13503584176538181550126) (lf 134703731245130) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 94567060471852) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 8412679153700431380508) (lf 11745468587) (lf 11745468587)) (node (lf 1663117) (lf 9150620994035402981440) (lf 1663117) (lf 1663117)) (node (lf 17249018041) (lf 747672311913824264) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295408787) (lf 954868679756480523) (lf 14295408787) (lf 14295408787)) (node (lf 1581233) (lf 1053936877918814252) (lf 1581233) (lf 1581233)) (node (lf 1558297154224275482) (lf 9371999948313946046548) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7010501415318493364236) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 1035945571099918422) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685041819) (lf 1116991671688036404) (lf 12685041819) (lf 12685041819)) (node (lf 7047258211) (lf 1103486371437723656) (lf 7047258211) (lf 7047258211)) (node (lf 3490121) (lf 1071938082557460500) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 819740897712504843) (lf 882798992432857130) (lf 1204359)) (node (lf 125905692565667) (lf 7822230220953321111580) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734143692867) (lf 8486529194683838267446) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 630578721601978376) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 1144008872681259052) (lf 253969) (lf 253969)) (node (lf 3288702989) (lf 8634103132980131954716) (lf 3288702989) (lf 3288702989)) (node (lf 6107619411) (lf 1053959967663112264) (lf 6107619411) (lf 6107619411)) (node (lf 141304358887615) (lf 101164197412872) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256632915856606773254) (lf 1116998268757737483) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347856932) (lf 9150548925446248644652) (lf 169328347856932) (lf 169328347856932)) (node (lf 1810651) (lf 8634112172065223917654) (lf 1810651) (lf 1810651)) (node (lf 3244321) (lf 7305703363693911605260) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 1117012563415990362) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 981883681256456244) (lf 12953559197) (lf 12953559197)) (node (lf 61029942616103) (lf 134699570495500) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 7231844337501482516506) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630618117) (lf 85771235885084) (lf 999907981276201030) (lf 4630618117)) (node (lf 56628540203047) (lf 8633895967397272535068) (lf 56628540203047) (lf 56628540203047)) (node (lf 56629748359235) (lf 1053947873035092032) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040053) (lf 7231799291609604079624) (lf 2040053) (lf 2040053))) (node (node (lf 95668115947654) (lf 1026919677798285323) (lf 95668115947654) (lf 95668115947654)) (node (lf 3288719403) (lf 8412526040109193527340) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647124) (lf 1117018059967332424) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 126453166161992) (lf 1319063) (lf 1319063)) (node (lf 11437512784544503480342) (lf 8634112148975479734316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612375) (lf 9371981937213971415130) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178801) (lf 7305604288900155785236) (lf 3178801) (lf 3178801))) (node (node (lf 12819095703) (lf 136348770959456) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 9150620987438333214772) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273498697) (lf 134700912672800) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359079) (lf 7305676353091263610912) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 810742499986800684) (lf 8781650087062056714310) (lf 319495)) (node (lf 11208532105) (lf 85768350007324) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 9150548936441364922432) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 7453205256490795139080) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 954863182198259723) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 864785691287486508) (lf 12819226791) (lf 12819226791)) (node (lf 16577716439) (lf 8634058127770183745620) (lf 16577716439) (lf 16577716439)) (node (lf 3293449) (lf 7305586270103599759372) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 1026937269984591883) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 7822284277342989189172) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 9150639028225121796196) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 792714905257377812) (lf 3375425) (lf 3375425))) (node (node (lf 10805829789) (lf 1053968765702455398) (lf 10805829789) (lf 10805829789)) (node (lf 1441187619047604256) (lf 963870381587365942) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130857656139946) (lf 134701986414640) (lf 130857656139946) (lf 130857656139946)) (node (lf 3391859) (lf 8781650066171335786528) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 8191246172719034187814) (lf 286731)) (node (lf 8338730055520019054755) (lf 7822194192156302082076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6644392003) (lf 8634040096878999814198) (lf 6644392003) (lf 6644392003)) (node (lf 17114718439) (lf 5534653800828964536328) (lf 17114718439) (lf 17114718439))) (node (node (lf 1400971) (lf 1026915282369413164) (lf 1400971) (lf 1400971)) (node (lf 15772000427) (lf 981870487116922908) (lf 15772000427) (lf 15772000427)) (node (lf 1810573) (lf 9372062987713613070400) (lf 1810573) (lf 1810573)) (node (lf 2105533) (lf 7305676339897124077576) (lf 2105533) (lf 2105533))) (node (node (lf 10537312389) (lf 981890277923356683) (lf 10537312389) (lf 10537312389)) (node (lf 3557187603) (lf 8043735273822407524396) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350171) (lf 8486484176279750525014) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162395) (lf 828753600296828940) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 1117010363385823243) (lf 103914386186389) (lf 103914386186389)) (node (lf 12013887643) (lf 954862083492184116) (lf 12013887643) (lf 12013887643)) (node (lf 7047258149) (lf 1103503963624030216) (lf 7047258149) (lf 7047258149)) (node (lf 3260747) (lf 828753600967917590) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335435) (lf 85770967253020) (lf 909828291610361904) (lf 1335435)) (node (lf 15369347237) (lf 8412526031313100505116) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021381) (lf 8634112154473037873206) (lf 55531042021381) (lf 55531042021381)) (node (lf 1666396739890462770) (lf 6124985639985762959368) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385035) (lf 98965106786356) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 9150620974244193681436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 1026940568519524424) (lf 14430150867) (lf 14430150867)) (node (lf 140203773386943) (lf 855758702970912776) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671546515) (lf 116557292929096) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 8634058105779951190060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810589) (lf 9371999949413457674326) (lf 1810589) (lf 1810589)) (node (lf 3211559) (lf 855760901994168332) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 1144034160575987723) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 9150566944242804670516) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 1103489670777962516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490139) (lf 7453223280784909303834) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 1026906486276390940) (lf 122058139566174) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 7822284264148849655836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 8043735284817523802176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 5903651732698609958920) (lf 2023543) (lf 2023543))) (node (node (lf 2214731785) (lf 1053941277911760948) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 9371756731943835041836) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 1117021358502264904) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 6124985642184786214924) (lf 3252619) (lf 3252619))) (node (node (lf 1319061) (lf 136348502523976) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651925158) (lf 9371999926323713490988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790294) (lf 1035953265466703968) (lf 139652943790294) (lf 139652943790294)) (node (lf 3375413) (lf 7231844334202947633172) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1035953265466703883) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 9372062981116543303732) (lf 12819292335) (lf 12819292335)) (node (lf 1621353597059760200) (lf 134701181108260) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309929) (lf 891813892027105312) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1368199) (lf 819749699509993516) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 1116978477548503068) (lf 12416589989) (lf 12416589989)) (node (lf 1477237857281671176) (lf 8486484164185122619456) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 17114783959) (lf 6272631650169745866760) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 100064618610742) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 864785692898099244) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 1035944469373648980) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 120407194820755) (lf 1053958870097805396) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 8412580087702768582708) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181459491) (lf 9371999958209550696550) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 101165002719252) (lf 3522881) (lf 3522881))) (node (node (lf 105563922088092) (lf 1117019159478976523) (lf 105563922088092) (lf 105563922088092)) (node (lf 141300197744825) (lf 1035927976699035702) (lf 141300197744825) (lf 141300197744825)) (node (lf 876645) (lf 134703731900490) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 765702103586127908) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 774704900767711239) (lf 999890383721447462) (lf 548899)) (node (lf 29140078338053) (lf 8412490002516081475612) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235326147) (lf 8634058111277509328950) (lf 15235326147) (lf 15235326147)) (node (lf 1144045712696983726) (lf 6124949611188743929864) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887580933094851559428) (lf 1053936877918584839) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8633859947400709554314) (lf 9150566931048665137180) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1035944469373550664) (lf 7449731147) (lf 7449731147)) (node (lf 140753864720572) (lf 7305703361494888349704) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14295408773) (lf 1026926274868150283) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 8634031084182186917932) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1026938369496318038) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 6494019602851450667020) (lf 3326235) (lf 3326235))) (node (node (lf 121506572181645) (lf 119855827910746) (lf 121506572181645) (lf 121506572181645)) (node (lf 103366039781530) (lf 9371900851529957670964) (lf 103366039781530) (lf 103366039781530)) (node (lf 125909316706469) (lf 1103464381473275916) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 909828289865531414) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 954848888546885643) (lf 909823888732012592) (lf 1597603)) (node (lf 99517413499013) (lf 7084369465202851627036) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543875) (lf 9371999931821271629878) (lf 15369543875) (lf 15369543875)) (node (lf 2007219) (lf 7453151213295266594824) (lf 2007219) (lf 2007219))) (node (node (lf 647199) (lf 981883683873701940) (lf 647199) (lf 647199)) (node (lf 103915728511117) (lf 9372062967922403770396) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 1144034160575987784) (lf 14698602707) (lf 14698602707)) (node (lf 1153061708313116862) (lf 8781532959386884407304) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14429708439) (lf 9060483144) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424645268) (lf 1035922479141093420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701915) (lf 1053962166686449754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 891789699013197836) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 125353654517856) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956079) (lf 1053941275965521972) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941383) (lf 134700107366420) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 891813891624452122) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 1053928083772227612) (lf 8781650082664010203198) (lf 13221601413)) (node (lf 12282355879) (lf 8412580074508629049372) (lf 12282355879) (lf 12282355879)) (node (lf 127008023044291) (lf 8634031095177303195712) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147447) (lf 7453178234893030866952) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 1116991672963498036) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 7896026213243641315372) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 963886874932985940) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 7010429357724455305228) (lf 3449251) (lf 3449251))) (node (node (lf 1515681) (lf 963886874261880843) (lf 1515681) (lf 1515681)) (node (lf 9076653868811560468630) (lf 7896026217641687826484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114846) (lf 1117019159478976608) (lf 23623114846) (lf 23623114846)) (node (lf 3506485) (lf 828753600833699860) (lf 3506485) (lf 3506485))) (node (node (lf 35736342732817) (lf 1053967664244621323) (lf 35736342732817) (lf 35736342732817)) (node (lf 17114325151) (lf 8043645207327418089526) (lf 17114325151) (lf 17114325151)) (node (lf 7181459531) (lf 134701315325990) (lf 7181459531) (lf 7181459531)) (node (lf 3162479) (lf 7305766425083811184672) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 864785695783780396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 954848889352650780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 1035933474257371200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577650871) (lf 7305649318299359805448) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 1035927978913873974) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 9150449846254446313516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761493) (lf 8486529211176512684116) (lf 1761493) (lf 1761493)) (node (lf 3244303) (lf 6272613637970259607564) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1117009265149542484) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 9371810779537410097204) (lf 1581241) (lf 1581241)) (node (lf 15369789603) (lf 1103463281693196296) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 882786897804951572) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 1117021359509012586) (lf 2886000675) (lf 2886000675)) (node (lf 7121298999747529801888) (lf 7896161326730020814902) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69826438324327) (lf 134702925938750) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 828755801064947750) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 810733703893778460) (lf 891813892698193962) (lf 1204357)) (node (lf 11611185315) (lf 9371720694350722990108) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 1035927976699232310) (lf 14161633475) (lf 14161633475)) (node (lf 2105521) (lf 7231754255613330292744) (lf 2105521) (lf 2105521))) (node (node (lf 11610988677) (lf 1116987273641295883) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1053928081825988636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 981902372551442504) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 882806691161735176) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136348821) (lf 1035933476740448320) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 963864884700430380) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 8486529212276024311894) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939724) (lf 1026940568519524363) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548461) (lf 8486466143189543338036) (lf 1548461) (lf 1548461)) (node (lf 134155788124324) (lf 1103486371706159116) (lf 134155788124324) (lf 134155788124324)) (node (lf 3539285) (lf 882787997316579350) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 981870486713761799) (lf 104465953521726) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8043600157037493141532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 981890277923422272) (lf 15369543813) (lf 15369543813)) (node (lf 1859795) (lf 5682272789415183171592) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 98962489376779) (lf 1433739) (lf 1433739)) (node (lf 846773498580123788) (lf 7822230229749414133804) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 136347495694408) (lf 14698569875) (lf 14698569875)) (node (lf 17249067201) (lf 8781541966586139164680) (lf 17249067201) (lf 17249067201))) (node (node (lf 7896026205551422750854) (lf 125351037042699) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579116744491030) (lf 8486529189186280128556) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701855) (lf 8634103167064992415834) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260715) (lf 7305586274501646270484) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 128649974775819) (lf 14966595743) (lf 14966595743)) (node (lf 12953575599) (lf 8634103146174271488052) (lf 12953575599) (lf 12953575599)) (node (lf 1071983720075411622) (lf 134700241584150) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539297) (lf 738678306798600224) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7231862348606289805445) (lf 1116978477548142603) (lf 999906876395864132) (lf 7231862348606289805445)) (node (lf 127005875298467) (lf 9371810766343270563868) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 963875879816708160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798679) (lf 828750301493461000) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422740499) (lf 864791188308672523) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 8486322023603420708908) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 9150548947436481200212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 10404098780955983101962) (lf 116554675683339) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 8633895980591412068404) (lf 12953526455) (lf 12953526455)) (node (lf 23623114784) (lf 1144050653250650208) (lf 23623114784) (lf 23623114784)) (node (lf 3424567) (lf 8191120062033862934548) (lf 3424567) (lf 3424567))) (node (node (lf 10625612834976808796176) (lf 1117018061242564708) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 8633941017687197483062) (lf 1581121) (lf 1581121)) (node (lf 13355938164155175485482) (lf 134702523875376) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3309935) (lf 882793494874718240) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122437) (lf 954857684640038923) (lf 1122437) (lf 1122437)) (node (lf 101166882275464) (lf 9150539909450900865052) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 8634103152771341254720) (lf 129207314768067) (lf 129207314768067)) (node (lf 206716307161192) (lf 828753600028393480) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182836931262867980292) (lf 1116992771199516683) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450159) (lf 981879282807144492) (lf 1450159) (lf 1450159)) (node (lf 1794139) (lf 8634112170965712289876) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 7305631306099873546252) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 117656804655190) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341491) (lf 98962489540660) (lf 12819341491) (lf 12819341491)) (node (lf 15772442819) (lf 1103473177297993736) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 8781541973183208931348) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 1144042956669141003) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933327044768) (lf 8486457137089800208438) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291535) (lf 1103512763743715396) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 8191210143922015158310) (lf 286725)) (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 6644342851) (lf 963870382258569270) (lf 6644342851) (lf 6644342851)) (node (lf 16040943847) (lf 134705073422430) (lf 16040943847) (lf 16040943847))) (node (node (lf 614411) (lf 94564442800139) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 8486466129995403804700) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 9371981922920320254016) (lf 13624713357) (lf 13624713357)) (node (lf 1153058410315284664) (lf 8781397851398063046664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 954868683447631936) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1116987273641525292) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 9372062998708729348180) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 7453223273088327909388) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 1035945568885194763) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684976283) (lf 1144013269854912564) (lf 12684976283) (lf 12684976283)) (node (lf 57731139264581) (lf 1103489669972656136) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162443) (lf 828750302432985110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 819740903416971292) (lf 891806191687614506) (lf 1335431)) (node (lf 125906229436579) (lf 7896017197248293535772) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 8634103147273783115830) (lf 55530236715075) (lf 55530236715075)) (node (lf 811091) (lf 5534689829625983565832) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 864790093561856052) (lf 385041) (lf 385041)) (node (lf 3020201997) (lf 9150611967044938924060) (lf 3020201997) (lf 3020201997)) (node (lf 5839151171) (lf 1117010363385823304) (lf 5839151171) (lf 5839151171)) (node (lf 141304358756543) (lf 1071957875511640072) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10256777031044682629126) (lf 1116998270033264704) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347856916) (lf 9371909854331165917228) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853149) (lf 9150621006130030886998) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 792710507210866700) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 1117012562409111563) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 8412697181293080428596) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 1103473178103300116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 7305631313796454940698) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483200005) (lf 1026906483658555399) (lf 108864000032838) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 9150404801462079504412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 1116998268757803072) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007269) (lf 7305586267904576503816) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 1026919680415924276) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8486313016404165951532) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 1144039658134208584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 5682263784414951669772) (lf 3187075) (lf 3187075))) (node (node (lf 1237129) (lf 128649974579207) (lf 1237129) (lf 1237129)) (node (lf 135802505339063) (lf 9150620983040286703660) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245099679) (lf 9150639022727563657306) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211569) (lf 7453178241490100633620) (lf 3211569) (lf 3211569))) (node (node (lf 14966579351) (lf 139647037456480) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117047) (lf 9371981916323250487348) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500755017) (lf 134702523777060) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424615) (lf 765699904562872352) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 810742494416699403) (lf 1071965570348154950) (lf 581639)) (node (lf 12416589991) (lf 1026906483658915868) (lf 12416589991) (lf 12416589991)) (node (lf 1477237857281687620) (lf 9371909865326282195008) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16712130775) (lf 8191075019440519381000) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 7822284272944942678060) (lf 16040452263) (lf 16040452263)) (node (lf 14967038103) (lf 9150566961834990714964) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 675616916899020812) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 1035944471588290644) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622839) (lf 7896071253637961613364) (lf 16711622839) (lf 16711622839)) (node (lf 6778806307) (lf 9371999957110039068772) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 855785094202769428) (lf 3408193) (lf 3408193))) (node (node (lf 106113677910173) (lf 1053968763756265483) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 981884780365283382) (lf 175926222913568) (lf 175926222913568)) (node (lf 130857655943338) (lf 134702926594110) (lf 130857655943338) (lf 130857655943338)) (node (lf 3424627) (lf 828753601907441700) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 9060483083) (lf 891803992664358950) (lf 548875)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 9371909859828724056118) (lf 13356277955) (lf 13356277955)) (node (lf 16040911023) (lf 5682227753418909384712) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 1035922481355735084) (lf 1663115) (lf 1663115)) (node (lf 11745452195) (lf 8412697168098940895260) (lf 11745452195) (lf 11745452195)) (node (lf 120959836651660) (lf 963886874261880904) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007261) (lf 7453250292487068925960) (lf 2007261) (lf 2007261))) (node (node (lf 12147990677) (lf 105559559241739) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 954857685445673004) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 8634058128869695373398) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 7305658327697637818380) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 1117010364661170262) (lf 121506572230805) (lf 121506572230805)) (node (lf 104466222563498) (lf 8412670159695316156468) (lf 104466222563498) (lf 104466222563498)) (node (lf 57731139018789) (lf 134699302060040) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293515) (lf 7305658333195195957270) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597579) (lf 85766739034123) (lf 101166881767472) (lf 1597579)) (node (lf 12148056197) (lf 8633886960198017777692) (lf 12148056197) (lf 12148056197)) (node (lf 11953868501719538221060) (lf 9150620988537844842550) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023669) (lf 828743704423596040) (lf 2023669) (lf 2023669))) (node (node (lf 647179) (lf 98960878764043) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 9371981903129110954012) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1035947767908483144) (lf 14698586323) (lf 14698586323)) (node (lf 1153061708850118878) (lf 7305793433487435923464) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12282159251) (lf 117656804573256) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759956) (lf 9150566939844758159404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 9372062999808240975958) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7305793435686459179020) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 125351037239303) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 9371927873127721943092) (lf 35738356211759) (lf 35738356211759)) (node (lf 108203214782563847118798886) (lf 1103490770289606676) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 828753601236353050) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221568645) (lf 1035913685262712860) (lf 130854232637544) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 7896071240443822080028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 954868680561950784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523817079) (lf 6125012661583527231496) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 1053941278180196404) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7084369473998944649260) (lf 7449468971) (lf 7449468971)) (node (lf 14295802005) (lf 1144042956669141064) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 6272559594774731063308) (lf 3260675) (lf 3260675))) (node (node (lf 1220745) (lf 136348770959432) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925142) (lf 9372062976718496792620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177982622) (lf 1053967664244621408) (lf 122610177982622) (lf 122610177982622)) (node (lf 3391797) (lf 7305631310497920057364) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749213) (lf 1035953267949748324) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819292319) (lf 864791188845625398) (lf 12819292319) (lf 12819292319)) (node (lf 1925227) (lf 134702523793446) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 909828290536620064) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 864785690750451719) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 1144000075715379228) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 8634058116775067467840) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 6493992579054663139336) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 100062001020939) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 8412580083304722071596) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609976533143) (lf 1053958868151566420) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 14698143899) (lf 1053958868151468043) (lf 14698143899) (lf 14698143899)) (node (lf 1515701) (lf 8486367063997741006900) (lf 1515701) (lf 1515701)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7305766418486741418004) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1053942375476953142) (lf 106115691323553) (lf 106115691323553)) (node (lf 876589) (lf 134705074077790) (lf 876589) (lf 876589)) (node (lf 3375481) (lf 7010555471708161441828) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704906874748956) (lf 8781650069469870669862) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 8486276978811053899804) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 9150566945342316298294) (lf 13624729795) (lf 13624729795)) (node (lf 2105583) (lf 6272523563778688778248) (lf 2105583) (lf 2105583))) (node (node (lf 9887652990688889487364) (lf 1053936877918584843) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 9371927859933582409756) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1053958868151468104) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 7453277314084833198088) (lf 2089087) (lf 2089087))) (node (node (lf 14295670933) (lf 1026926277485690944) (lf 14295670933) (lf 14295670933)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 120410684874907) (lf 1035945568885276758) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 828755799320117260) (lf 3375389) (lf 3375389))) (node (node (lf 6936696433977169445004) (lf 119853210615819) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104465551409306) (lf 8043744285419708792884) (lf 104465551409306) (lf 104465551409306)) (node (lf 134155788370116) (lf 1103473177566429196) (lf 134155788370116) (lf 134155788370116)) (node (lf 3424597) (lf 999900282413105174) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 891817192172601406) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 819740898920677404) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 9372062982216054931510) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023651) (lf 8191020976244990836744) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 981883680853491723) (lf 647215) (lf 647215)) (node (lf 103915460010125) (lf 6715425585324827770924) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 125351037239368) (lf 14430134467) (lf 14430134467)) (node (lf 1148553160883421374) (lf 7453376393276635529224) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14429905047) (lf 6443040779) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 1053936877919010860) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 1117012562409160794) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162411) (lf 8781541968785162420236) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 126452897726560) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956063) (lf 1116991671688233012) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407143297191) (lf 134702523662358) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 909828290133966874) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1053928081825431563) (lf 7453376426261984362564) (lf 11074183301)) (node (lf 15503581351) (lf 8486367050803601473564) (lf 15503581351) (lf 15503581351)) (node (lf 117661100425350) (lf 9150539929242110165056) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523800679) (lf 6125039683181291503624) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 1144013269854748683) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8043600165833586163756) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8412679184486756958292) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795))) (node (node (lf 1515657) (lf 981901276059746388) (lf 1515657) (lf 1515657)) (node (lf 106115288719541) (lf 8043600170231632674868) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818464) (lf 1144040757645852768) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869))) (node (node (lf 53328528777233) (lf 1053967666459263076) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200551833775) (lf 864791190456238134) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181262891) (lf 1103512761730449446) (lf 7181262891) (lf 7181262891)) (node (lf 3211631) (lf 8191210140623480274976) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205138888510980100) (lf 94562832187399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8412670146501176623132) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 1053947873035288640) (lf 14698504387) (lf 14698504387)) (node (lf 9372063017957162926262) (lf 738665112659066888) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46732801122323) (lf 1035927976698888203) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369129474381430800) (lf 9371810775139363586092) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 2040023) (lf 8634103163766457532500) (lf 2040023) (lf 2040023)) (node (lf 3260687) (lf 6493974566855176880140) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1144030862041055243) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 954862082686779444) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 1103464381204840456) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 7453376399873705295892) (lf 3162439) (lf 3162439))) (node (node (lf 3422871587) (lf 1117021358502264843) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 8043735279319965663286) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076833839) (lf 1103490773510832196) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473785) (lf 828759099599880230) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 810733698323546123) (lf 909828291207708714) (lf 1335429)) (node (lf 12148056227) (lf 6715425576528734748700) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1053942375477149750) (lf 15235375299) (lf 15235375299)) (node (lf 17181819056) (lf 7305541231908302716936) (lf 17181819056) (lf 17181819056))) (node (node (lf 11611119757) (lf 1116987274916986924) (lf 11611119757) (lf 11611119757)) (node (lf 3020251149) (lf 1116978477548699676) (lf 3020251149) (lf 3020251149)) (node (lf 5839167571) (lf 117654187327560) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 891813890416492552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117110136283269) (lf 1053947874981527616) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466515) (lf 8412679162496524402732) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 8634103164865969160278) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3522845) (lf 8191120057635816423436) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 1026940571136852058) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 8634040095779488186420) (lf 1548445) (lf 1548445)) (node (lf 1892455) (lf 1103490769752735756) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 891795196571336726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 981870489734168604) (lf 891820490707484740) (lf 2483101701)) (node (lf 1368103) (lf 819740900531290140) (lf 1368103) (lf 1368103)) (node (lf 1026937276495052932) (lf 105559559307328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1859763) (lf 5903633718300100444168) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 98965375418420) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 7896017206044386557996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 139646433230920) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 909801898499457032) (lf 2105593) (lf 2105593))) (node (node (lf 10805764245) (lf 125353654517832) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503578662) (lf 8634103141776224976940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909938767) (lf 9150612001129799385178) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309867) (lf 675621314945531924) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 128652189450336) (lf 10671579287) (lf 10671579287)) (node (lf 12953575583) (lf 9150611980239078457396) (lf 12953575583) (lf 12953575583)) (node (lf 1108012517094375590) (lf 134702523695130) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391845) (lf 828753601639006240) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1071964470836527172) (lf 1105927)) (node (lf 8486322024707295297670) (lf 954848888547246108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 8412679173491640680512) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798647) (lf 7010483398720960593928) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570224147) (lf 864791193341919286) (lf 5570224147) (lf 5570224147)) (node (lf 11745452199) (lf 8633895976193365557292) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248573974) (lf 9371909876321398472788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211529) (lf 666609717644263436) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 116557561462868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 9150404814656219037748) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 8634112179761805312100) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 765693307493105684) (lf 3522871) (lf 3522871))) (node (node (lf 10625756950164884652048) (lf 1144039658738401380) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 9150449851752004452406) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962027) (lf 1103489672657010736) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 891800694129475616) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1138699) (lf 954857688331354156) (lf 1138699) (lf 1138699)) (node (lf 101166882259080) (lf 9371900838335818137628) (lf 101166882259080) (lf 101166882259080)) (node (lf 1053962173196812426) (lf 9150611986836148224064) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 25233924214) (lf 7231871349203642138632) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182981046450943836164) (lf 1116992772475125814) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 94564443029548) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 9150621005030519259220) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 8191075021639542636556) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 117654187327499) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819341483) (lf 1026919677798449204) (lf 12819341483) (lf 12819341483)) (node (lf 15772442787) (lf 1103475376321282056) (lf 15772442787) (lf 15772442787)) (node (lf 3293511) (lf 8191264177221939052564) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 1144050653854679160) (lf 12013838499) (lf 12013838499)) (node (lf 9445602263833815416992) (lf 8634031089679745056822) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438291503) (lf 1103503967784779846) (lf 69826438291503) (lf 69826438291503)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 7305793449980110340134) (lf 548869)) (node (lf 12013887651) (lf 7084324429206577840156) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 8412679167994082541622) (lf 5033746499) (lf 5033746499)) (node (lf 17114718443) (lf 134706147213416) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155211) (lf 94567328907308) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 8634040082585348653084) (lf 11611234467) (lf 11611234467)) (node (lf 1810629) (lf 9150639008433912496192) (lf 1810629) (lf 1810629)) (node (lf 2105589) (lf 6494019600652427411464) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 963875879145439243) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1144008871808401452) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 981902372954128470) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 738667311682322444) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 1053959969609433174) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819259563) (lf 7896161325630509187124) (lf 12819259563) (lf 12819259563)) (node (lf 6778806309) (lf 1103490769484300296) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 7305631311597431685142) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 864776894657298443) (lf 909820590197129258) (lf 1597575)) (node (lf 12148121765) (lf 8043591149838238384156) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 9150611981338590085174) (lf 55531042054213) (lf 55531042054213)) (node (lf 811059) (lf 5682263782215928414216) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 864790088797028363) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 9371972895929856196636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151123) (lf 1144031961552699464) (lf 5839151123) (lf 5839151123)) (node (lf 140204310388927) (lf 7231979435594699227144) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10256777044239291965446) (lf 1144019867529101376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1387137825643986964) (lf 981879283209945132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1810645) (lf 9371981935014948159574) (lf 1810645) (lf 1810645)) (node (lf 3178789) (lf 891813890684928012) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 1117012563684425818) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 8486484157588052852788) (lf 12685058205) (lf 12685058205)) (node (lf 61029808365607) (lf 134702523645972) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440987) (lf 8191075029336124031002) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630683653) (lf 1026906486007955484) (lf 1071965575314260038) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 9371765730346996776988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 1144019866924679232) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007253) (lf 7453160220494521352200) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 1035926879402246196) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8633886968994110799916) (lf 4228259887) (lf 4228259887)) (node (lf 186922681532436) (lf 1053968763756265544) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 1515671) (lf 128651921014856) (lf 1515671) (lf 1515671)) (node (lf 101717107859607) (lf 9371981911925203976236) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699612319) (lf 9371999951612480929882) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 693635713455046676) (lf 3244337) (lf 3244337))) (node (node (lf 14966841503) (lf 139646433230859) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117039) (lf 9150639001836842729524) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500738633) (lf 1103490771363348516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 7305703374689027883040) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 810742500255236140) (lf 1071978764487688286) (lf 1122439)) (node (lf 11879637129) (lf 1035913683047874588) (lf 11879637129) (lf 11879637129)) (node (lf 1477220814650114056) (lf 981890278326222912) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130743) (lf 720650714149552136) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 963870381587218443) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 7896071249239915102252) (lf 16040583343) (lf 16040583343)) (node (lf 16577650887) (lf 9371927890719907987540) (lf 16577650887) (lf 16577650887)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 14698127515) (lf 1035944469373550603) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 8043645206227906461748) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 9372063007504822370404) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 891813891221798932) (lf 3440961) (lf 3440961))) (node (node (lf 12953329823) (lf 1053968765970890854) (lf 12953329823) (lf 12953329823)) (node (lf 106115691421873) (lf 100062001168438) (lf 106115691421873) (lf 106115691421873)) (node (lf 129207784521898) (lf 134703329247300) (lf 129207784521898) (lf 129207784521898)) (node (lf 3473779) (lf 7010528450110397169700) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 126452897726475) (lf 909818391173873702) (lf 286739)) (node (lf 29140078338083) (lf 8043555121041219354652) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624713411) (lf 981884780768084022) (lf 13624713411) (lf 13624713411)) (node (lf 17114718383) (lf 5903588682303826657288) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1035922479140667403) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 8486484144393913319452) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 116554675683400) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 828759097586614280) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 1026926274868150279) (lf 14295474325) (lf 14295474325)) (node (lf 1482931) (lf 8412670155297269645356) (lf 1482931) (lf 1482931)) (node (lf 122610245066955) (lf 9150566962934502342742) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7453232280287582666764) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 1144031962157006934) (lf 103914386186381) (lf 103914386186381)) (node (lf 104466222563482) (lf 8634031088580233429044) (lf 104466222563482) (lf 104466222563482)) (node (lf 6778560549) (lf 1103512759717183496) (lf 6778560549) (lf 6778560549)) (node (lf 3342667) (lf 747680008495218710) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 85771235688476) (lf 882802290967740464) (lf 1335443)) (node (lf 15369412773) (lf 9150395794262824747036) (lf 15369412773) (lf 15369412773)) (node (lf 11953940559313576148996) (lf 9371981917422762115126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007267) (lf 7231790284410349322248) (lf 2007267) (lf 2007267))) (node (node (lf 385031) (lf 954862082686615563) (lf 385031) (lf 385031)) (node (lf 103915460059277) (lf 9150638988642703196188) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 1053962166686400584) (lf 14295916739) (lf 14295916739)) (node (lf 1153061708850118846) (lf 7453367386077380771848) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14429642899) (lf 117657073008712) (lf 14429642899) (lf 14429642899)) (node (lf 9002839869819446395028) (lf 9371927868729675431980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690034775) (lf 1026940568519573594) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 882782499758440460) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 125353386082400) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 1026919677798645812) (lf 35738356211743) (lf 35738356211743)) (node (lf 108203214755541699262988326) (lf 1103492969312894996) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 7453250302382673575962) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1035913683047514123) (lf 8191246185913173721150) (lf 10000375941)) (node (lf 12282290339) (lf 8043645193033766928412) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 8412670166292385923136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 828747002958528520) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 1116991672695062580) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 819749695013699628) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1144050653250650184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 6493920523659648335884) (lf 3293443) (lf 3293443))) (node (node (lf 1515669) (lf 139647037456456) (lf 1515669) (lf 1515669)) (node (lf 9076626847213796245654) (lf 7084369478396991160372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790238) (lf 1117018059967332448) (lf 139652943790238) (lf 139652943790238)) (node (lf 3424565) (lf 8191075026037589147668) (lf 3424565) (lf 3424565))) (node (node (lf 53328528793629) (lf 1053967664244621319) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325175) (lf 7822284278442500816950) (lf 17114325175) (lf 17114325175)) (node (lf 7449960547) (lf 1103489671985922086) (lf 7449960547) (lf 7449960547)) (node (lf 3441003) (lf 999900283084193824) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 864785695515344940) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 7896161312436369653788) (lf 12416491657) (lf 12416491657)) (node (lf 58829979639883) (lf 9150566950839874437184) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781975) (lf 828752500516749320) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1026920777309929483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8486367059599694495788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798001593970114710) (lf 1117009263874277460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 1053958870366240852) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 8633941016587685855284) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 9372063010803357253738) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 7305793440084505690132) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 1144040758250029158) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 1116992771199664182) (lf 106115557171377) (lf 106115557171377)) (node (lf 827437) (lf 16443179112) (lf 827437) (lf 827437)) (node (lf 3408249) (lf 792723701350400036) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 774704900767711243) (lf 7010555475006696325162) (lf 1106053)) (node (lf 55528894275589) (lf 8633850931400998748188) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161600707) (lf 9371927874227233570870) (lf 14161600707) (lf 14161600707)) (node (lf 17248936113) (lf 6493884492663606050824) (lf 17248936113) (lf 17248936113))) (node (node (lf 95118293049477) (lf 1053936880133685292) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1026906483659112476) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1117009263874179144) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 792708308187611144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516339626117) (lf 1035933476472012864) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388643) (lf 9371900847131911159852) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 1053959967663194198) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 7010528436916257636364) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 1026940568519524359) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581245) (lf 963869282746941492) (lf 1581245) (lf 1581245)) (node (lf 134155788370084) (lf 1103478675124649996) (lf 134155788370084) (lf 134155788370084)) (node (lf 3473749) (lf 101165136936982) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 963856091224653852) (lf 909831590682116158) (lf 1089541)) (node (lf 125905692565637) (lf 7822239228152575868956) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369674949) (lf 954868679756546112) (lf 15369674949) (lf 15369674949)) (node (lf 2023635) (lf 666607518621007880) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 981883684142137396) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 846773498580123812) (lf 7084360466799689891884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134419) (lf 126450683084872) (lf 14430134419) (lf 14430134419)) (node (lf 17249067257) (lf 8191246156226359771144) (lf 17249067257) (lf 17249067257))) (node (node (lf 118208171532435) (lf 125351037042695) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 1116987273641721900) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701911) (lf 1144034160576036954) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 909804097522712588) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 126450683084811) (lf 10805829783) (lf 10805829783)) (node (lf 11732696719070564040734) (lf 1144013269855109172) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1108016365720846534) (lf 1103489670912180246) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490145) (lf 7305793443383040573466) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 1053928084040663068) (lf 8781541999571487998020) (lf 13221666949)) (node (lf 15503646887) (lf 8633941003393546321948) (lf 15503646887) (lf 15503646887)) (node (lf 126457193447558) (lf 9371900858127027437632) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800663) (lf 6272613635771236352008) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 1144013270727770164) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 819749696624312364) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672326) (lf 8486466160781729382484) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 7305577262904345001996) (lf 3547567) (lf 3547567))) (node (node (lf 828750302433935496) (lf 981901273039798283) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12416639157) (lf 819754094670823476) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818464) (lf 1117021358502264928) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359031) (lf 747678908983590932) (lf 3359031) (lf 3359031))) (node (node (lf 53330676293661) (lf 1117018060974129252) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551833759) (lf 8412580088802280210486) (lf 140200551833759) (lf 140200551833759)) (node (lf 61030076604459) (lf 134702523826218) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 855771897110446112) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1188989884648439812) (lf 94567060275244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96768164659336) (lf 8486457122796149047324) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772246211) (lf 1116998268757999680) (lf 15772246211) (lf 15772246211)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1053942375476805643) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 954857684640268332) (lf 11879702701) (lf 11879702701)) (node (lf 2040021) (lf 9150611997831264501844) (lf 2040021) (lf 2040021)) (node (lf 3293455) (lf 828750301761896460) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1144030862913814612) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 963869282075738164) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 1103469878763061256) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8191246162823429537812) (lf 3211591) (lf 3211591))) (node (node (lf 6644097059) (lf 1117021359777448042) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933595545760) (lf 954863183003811894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438324303) (lf 1103503967650562116) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 855785095410728998) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 819740897712504839) (lf 999900283755282474) (lf 1597573)) (node (lf 15369281699) (lf 7084360458003596869660) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 1116992771199860790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947))) (node (node (lf 774704907278172292) (lf 1144008872412823596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1144000075715575836) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1026938369496236104) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884026638398) (lf 909828288926007304) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7822230220957683957892) (lf 1053947873035026443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 9150611998930776129622) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 765688909446594572) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615890572) (lf 1035947767908483083) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559221) (lf 9150548929844295155764) (lf 12953559221) (lf 12953559221)) (node (lf 57731273482311) (lf 1103492968776024076) (lf 57731273482311) (lf 57731273482311)) (node (lf 3424599) (lf 1071939182069088278) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 981870486713761803) (lf 107764488405060) (lf 4630585349)) (node (lf 30239724199971) (lf 8412535038512355262492) (lf 30239724199971) (lf 30239724199971)) (node (lf 1630279) (lf 1026926274868215872) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 6124994647185017716744) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1026919677798285319) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 8043591158634331406380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 46734814781461) (lf 1035953265466703944) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018049) (lf 999873891047030792) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237141) (lf 126452897726536) (lf 1237141) (lf 1237141)) (node (lf 11437512784544503578646) (lf 9150611975841031946284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 9371972930014716657754) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 828747003763834900) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 136348502524000) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 9371972909123995729972) (lf 17114341567) (lf 17114341567)) (node (lf 1108016365720617126) (lf 134702523744288) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 7305658338692754096160) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 1144000075715018763) (lf 909835983359918150) (lf 73735)) (node (lf 11879637157) (lf 963856087936204828) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 8486466149786613104704) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 7231844327605877866504) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 100064618414134) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 9150404810258172526636) (lf 12819226795) (lf 12819226795)) (node (lf 14430134471) (lf 981901273442500692) (lf 14430134471) (lf 14430134471)) (node (lf 3227913) (lf 8781316788803793485836) (lf 3227913) (lf 3227913))) (node (node (lf 10404368998033136959498) (lf 1026937269984591879) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136902151184567) (lf 9371765743541136310324) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3326271) (lf 828759098391920660) (lf 3326271) (lf 3326271))) (node (node (lf 10625756967207516225564) (lf 1144039658134208523) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 175926223028272) (lf 9371810780636921724982) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411765419) (lf 1103490772168654896) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 909815092638990368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 981879285827190828) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 8043744272225569259548) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663173) (lf 9371972915721065496640) (lf 1663173) (lf 1663173)) (node (lf 25233924200) (lf 7305658325498614562824) (lf 25233924200) (lf 25233924200))) (node (node (lf 10537312403) (lf 1144014369366392843) (lf 10537312403) (lf 10537312403)) (node (lf 1450157) (lf 1026915279751938092) (lf 1450157) (lf 1450157)) (node (lf 50033349713947) (lf 9371981933915436531796) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 720652913172807692) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 1026938369496236043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819341467) (lf 1035926877187407924) (lf 12819341467) (lf 12819341467)) (node (lf 8634112179769926238370) (lf 1103478674856214536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342663) (lf 909808495569223700) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 1144050653250650123) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 134703462809670) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 999900283486847014) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 882796793409601574) (lf 155659)) (node (lf 15235113123) (lf 774704902646890524) (lf 15235113123) (lf 15235113123)) (node (lf 5570617411) (lf 8486466144289054965814) (lf 5570617411) (lf 5570617411)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 1026915282100977708) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 9371909845535072895004) (lf 129204227498147) (lf 129204227498147)) (node (lf 1613965) (lf 9371999937318829768768) (lf 1613965) (lf 1613965)) (node (lf 2105565) (lf 828755799051681800) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 963875882702389312) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 7896161321232462676012) (lf 3557187619) (lf 3557187619)) (node (lf 12765570287405265141786) (lf 8412697199984778100822) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 8781388846397831544844) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819194011) (lf 8043735278220454035508) (lf 12819194011) (lf 12819194011)) (node (lf 7047258181) (lf 1103492968507588616) (lf 7047258181) (lf 7047258181)) (node (lf 3244363) (lf 720658410730946582) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 864776899690758172) (lf 891813893100847152) (lf 1204363)) (node (lf 11611185285) (lf 810733701276532764) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715013) (lf 9371972910223507357750) (lf 55530236715013) (lf 55530236715013)) (node (lf 679987) (lf 5903624711100845686792) (lf 679987) (lf 679987))) (node (node (lf 253963) (lf 864790093830291508) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8634112140179386712092) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 119853210615880) (lf 6107586627) (lf 6107586627)) (node (lf 140204310257855) (lf 7305766411889671651336) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517546408279781031942) (lf 1144019866924613643) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347742228) (lf 8412697176895033917484) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832803997) (lf 9150639020528540401750) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 101164465848332) (lf 3162407) (lf 3162407))) (node (node (lf 6375612447) (lf 1144034160575987719) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 8634058110177997701172) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 1103486372243030036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 720660609754202138) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 1026906483658555403) (lf 111063023288394) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 864776895194464284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 7896161332227578953792) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007221) (lf 675614717875765256) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 1035926877187244043) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 14295916741) (lf 1144040757645852744) (lf 14295916741) (lf 14295916741)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 128652189450312) (lf 12416458901) (lf 12416458901)) (node (lf 7010591510958326464662) (lf 9150638997438796218412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699579551) (lf 9372063002007264231514) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309873) (lf 828750302298767380) (lf 3309873) (lf 3309873))) (node (node (lf 8191210140627843104918) (lf 1035953267681312868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 9371999930721760002100) (lf 140200686117023) (lf 140200686117023)) (node (lf 1621361843598311524) (lf 1103503965503078436) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3178857) (lf 792721502327144480) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 819749693805658123) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 1053928081825792028) (lf 12416508041) (lf 12416508041)) (node (lf 12101532526851584983048) (lf 8412697187890150195264) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17114783975) (lf 8781370829800298774536) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 981884780365135883) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 14430036119) (lf 1026937269984690260) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 1035944471856726100) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 864790090944610356) (lf 12953526453) (lf 12953526453)) (node (lf 7181459523) (lf 9150639029324633423974) (lf 7181459523) (lf 7181459523)) (node (lf 3506497) (lf 909828289731313684) (lf 3506497) (lf 3506497))) (node (node (lf 12953329821) (lf 1117019160485757030) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389105) (lf 1026920777310076982) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071985919098699946) (lf 134703463465030) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3506547) (lf 7453250307880231714852) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 136348502523915) (lf 8781559997477323096102) (lf 548883)) (node (lf 55528894275619) (lf 774704904257503260) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161584323) (lf 8412697182392592056374) (lf 14161584323) (lf 14161584323)) (node (lf 140203773485287) (lf 6051162634893771505672) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 80999653353768227677749252) (lf 1035922481624170540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15771984035) (lf 8634058096983858167836) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 1026937269984591944) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 7231916385199915925512) (lf 1810621) (lf 1810621))) (node (node (lf 12147925125) (lf 1026926277217255488) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 8486457131592242069548) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 9371927891819419615318) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 747674510937079820) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 1144031961552699403) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222497946) (lf 9150539922645040398388) (lf 104466222497946) (lf 104466222497946)) (node (lf 13134550210374361710628) (lf 1103463281961631756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375445) (lf 891813891356016662) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 954848891969896476) (lf 891809490222497840) (lf 1597587)) (node (lf 15369281669) (lf 9371756723147742019612) (lf 15369281669) (lf 15369281669)) (node (lf 14295802051) (lf 9150639002936354357302) (lf 14295802051) (lf 14295802051)) (node (lf 2007251) (lf 7305577260705321746440) (lf 2007251) (lf 2007251))) (node (node (lf 385055) (lf 963869282075574283) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 9371999917527620468764) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 1117012562409111624) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708849987774) (lf 882780300735184904) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12282224791) (lf 119855827861576) (lf 12282224791) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 1026915279752134700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034767) (lf 1035947767908532314) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 7453376395475658784780) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 125351037239307) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956087) (lf 1035926877187604532) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 1103503964429336596) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 8191120065332397817882) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 1053928081825431559) (lf 909831585313407038) (lf 11074117765)) (node (lf 15503515811) (lf 864776896805077020) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 8486457142587358347328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 7305604282303086018568) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 1116991671687872523) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 7822239236948668891180) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 8043744303011894837332) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 828743704692031500) (lf 3318163) (lf 3318163))) (node (node (lf 1319049) (lf 139646433034251) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651826838) (lf 819754093060210740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139652943757470) (lf 1144039658134208608) (lf 139652943757470) (lf 139652943757470)) (node (lf 3473717) (lf 720657311219318804) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293663) (lf 1053967666190827620) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325167) (lf 7896071254737473241142) (lf 17114325167) (lf 17114325167)) (node (lf 7449960523) (lf 1103490771497566246) (lf 7449960523) (lf 7449960523)) (node (lf 3457387) (lf 101165808025632) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1188959098322862084) (lf 864785690750451723) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 8043735265026314502172) (lf 12416589961) (lf 12416589961)) (node (lf 12175256455500754599946) (lf 1026926274868412480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781943) (lf 7231862342004387381256) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 1220629) (lf 1220629)) (node (lf 1369121227842879504) (lf 8633941012189639344172) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711868629) (lf 1144030862041153620) (lf 16711868629) (lf 16711868629)) (node (lf 3211535) (lf 693631315408535564) (lf 3211535) (lf 3211535))) (node (node (lf 8043492070650799079562) (lf 1117009263874179083) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 9150449850652492824628) (lf 16711622837) (lf 16711622837)) (node (lf 15369789635) (lf 1103458883646619656) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 8191237155624174780436) (lf 3195205) (lf 3195205))) (node (node (lf 2885984291) (lf 1144040757645852683) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 1144014369366540342) (lf 141300197695665) (lf 141300197695665)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 101166076461092) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 792726999885283370) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9150359765465805717532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1026920777310273590) (lf 15235342531) (lf 15235342531)) (node (lf 1958065) (lf 828739306377019400) (lf 1958065) (lf 1958065))) (node (node (lf 10537246853) (lf 1116987274648551468) (lf 10537246853) (lf 10537246853)) (node (lf 26941055131661) (lf 1035913683048071196) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1144030862041055304) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 855785093397463048) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108525670533) (lf 1035933474257109003) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 8043744281021662281772) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 1117010363385905238) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440925) (lf 7305676342096147333132) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939732) (lf 1026940570868416602) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548469) (lf 8412679166894570913844) (lf 1548469) (lf 1548469)) (node (lf 1099004218327990436) (lf 134702523580428) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 7305793441184017317910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 963856087935844363) (lf 999903583229689918) (lf 872488965)) (node (lf 125906229436549) (lf 7896026204447548293148) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295801989) (lf 963875879145504832) (lf 14295801989) (lf 14295801989)) (node (lf 2023603) (lf 8781316786604770230280) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 98962489376775) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 810742495758942252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 128649974775880) (lf 14698569923) (lf 14698569923)) (node (lf 2105599) (lf 891787499989942280) (lf 2105599) (lf 2105599))) (node (node (lf 118209782210711) (lf 125353386082376) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 1144008871808598060) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701903) (lf 8486529214475047567450) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244331) (lf 999876090070286348) (lf 3244331) (lf 3244331))) (node (node (lf 12819112095) (lf 128651921014880) (lf 12819112095) (lf 12819112095)) (node (lf 12953575607) (lf 8486529193584326639668) (lf 12953575607) (lf 12953575607)) (node (lf 1108016365720846502) (lf 1103490770423824406) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 7305649331493499338784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1116978478555529244) (lf 909834883848290372) (lf 13221798021)) (node (lf 100617059360931) (lf 9150449837458353291292) (lf 100617059360931) (lf 100617059360931)) (node (lf 126458200121478) (lf 8043744292016778559552) (lf 126458200121478) (lf 126458200121478)) (node (lf 8523800631) (lf 6493974564656153624584) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 864791193073483830) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 8412535047308448284716) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 8634040113371674230868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 116557293027412) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 8412535051706494795828) (lf 12416639157) (lf 12416639157)) (node (lf 193520556818464) (lf 1144042956669141088) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 7453250299084138692628) (lf 3408183) (lf 3408183))) (node (node (lf 53330676293649) (lf 1117018059967332363) (lf 53330676293649) (lf 53330676293649)) (node (lf 9371810785588483047582) (lf 8486367065097252634678) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 58830516477995) (lf 134701583761450) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 7305793446681575456800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989885118226438) (lf 94567328710700) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101166211170440) (lf 8634031075386093895708) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772377291) (lf 8486529200181396406336) (lf 15772377291) (lf 15772377291)) (node (lf 206716307161192) (lf 6494001586253917896712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122309) (lf 1053942377691824182) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 963864884029227052) (lf 11879702701) (lf 11879702701)) (node (lf 16644751572) (lf 9371972926716181774420) (lf 16644751572) (lf 16644751572)) (node (lf 3326223) (lf 7231844329804901122060) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 981902372551442443) (lf 15944730714125) (lf 15944730714125)) (node (lf 2039993) (lf 981883680853655604) (lf 2039993) (lf 2039993)) (node (lf 15504007331) (lf 1103472077786349576) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 891794097059708948) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 1144042957273284714) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595480224) (lf 8412670160794827784246) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438324271) (lf 134703328591940) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138823) (lf 819740903148535836) (lf 101166479114282) (lf 1138823)) (node (lf 99517413499043) (lf 810733699665920028) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1144014369366736950) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 8190984947447971807240) (lf 974931) (lf 974931))) (node (node (lf 139275) (lf 1144008871808172043) (lf 139275) (lf 139275)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 5704933443) (lf 1035945568885194824) (lf 5704933443) (lf 5704933443)) (node (lf 141304358887647) (lf 999900281473581064) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1237015) (lf 1116998269764829248) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 8634040091381441675308) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832853205) (lf 9371972927815693402198) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7010555458514021908492) (lf 3211553) (lf 3211553))) (node (node (lf 1302559) (lf 1053962166686400523) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 9371909858729212428340) (lf 12953559213) (lf 12953559213)) (node (lf 61029942616135) (lf 1103503963892465676) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490135) (lf 828750302701420570) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 85768349646859) (lf 909835988728627270) (lf 1409392645)) (node (lf 56628540137507) (lf 8486322014807327686684) (lf 56628540137507) (lf 56628540137507)) (node (lf 47833655337027) (lf 1035933474257174592) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108019663920054450) (lf 828744803935240200) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 1026919680147488820) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 810742497369554988) (lf 1433647) (lf 1433647)) (node (lf 186922681647172) (lf 1053967664244621384) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105537) (lf 1071931485487693832) (lf 2105537) (lf 2105537))) (node (node (lf 12416458903) (lf 126450682888203) (lf 12416458903) (lf 12416458903)) (node (lf 11437512780695877238806) (lf 9371972904725949218860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451359) (lf 9150621008329054142554) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457325) (lf 7231817312605183361044) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 136347495694347) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 8634112153373526245428) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500755045) (lf 1103489671583268896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506533) (lf 747685506053357600) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 1144000076588236828) (lf 999907975907491910) (lf 188423)) (node (lf 12416508069) (lf 981870486714122268) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 8634040102376557953088) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114800375) (lf 7305631303900850290696) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 954863185621057590) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 9371765739143089799212) (lf 16040452267) (lf 16040452267)) (node (lf 14967038151) (lf 8412697198885266473044) (lf 14967038151) (lf 14967038151)) (node (lf 3260681) (lf 6272568601973985820684) (lf 3260681) (lf 3260681))) (node (node (lf 10671595675) (lf 1026937272333533268) (lf 10671595675) (lf 10671595675)) (node (lf 1515703) (lf 864790089333997620) (lf 1515703) (lf 1515703)) (node (lf 7181475939) (lf 9371981942711529554020) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7305703368091958116372) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516209168) (lf 1144039659006836836) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028256) (lf 954863182198407222) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857656139978) (lf 1103503966308384816) (lf 130857656139978) (lf 130857656139978)) (node (lf 3359091) (lf 999887085186564128) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 981879282806915083) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 963856088607408156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810635) (lf 8634112159970596012096) (lf 1810635) (lf 1810635)) (node (lf 16712130745) (lf 7453232278088559411208) (lf 16712130745) (lf 16712130745))) (node (node (lf 12147925139) (lf 105562176553024) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 1035922479140896812) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275530) (lf 9150639019429028773972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 6272631652368769122316) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 1026938372113596502) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685041835) (lf 1053941275965325364) (lf 12685041835) (lf 12685041835)) (node (lf 1876069) (lf 134702523547656) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 999880488116797460) (lf 3457353) (lf 3457353))) (node (node (lf 11476983971) (lf 1144050654123114616) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 9371900852629469298742) (lf 4765294659) (lf 4765294659)) (node (lf 13503584176538449985582) (lf 1103512763877933126) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3359103) (lf 101166210678822) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p38083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c22cac6430b290cb6323832c865f191c197507f80d241fa12dc06904b50a46044829088ab01ac22a413980ce04e204ec0850139166632185988b2f190c2cb44cd8c8a1332195c64706550cc632383308653191c19446838c821a0a839c08720e505be043816e88af01ac22b509b8c8e426a8ddc413212d41b6034906ca3730b94060514b80fe034c0b981588e9f15e4019473f8e9e1f7439f41958196452a0c9c1950d1e064a178c2c5019a0bc28b9c1ab00c20cdc8b942f187b60bc222cc06b08b146de1cc838ea36b15342a791b38962146a8d8c605235f1adc35843f98d0e1a3c1f943f187f21a241f84f919ff60cdc7c851ad8a6a2c5a3c6c75f0f191c263fc87088e5f090c366c0130d9a1cba8d5c0d1024146a604381bf0181469e0da80c0a34b04ac07651a385be1842122c06104891bce50285eb14a902d637980b48d871b0c04951a18ee61b628cfc2f9018146761af8348a337351469885351a1544de89b80b4a3331dd43c2c7fb0f09465e04482d3018144e605a91390245465603482d50181464e19b912aa32300dc04946018b4e180237ac0b50dea1eb43ec8600a31f17ac89f518d8dba1cda039c0cb091a01ca37bc6f701690ed634a83b4a3170174091407388be017403946ed8dda02d28c4c29305dd448689082448fc31ff43f08628a30b01748c2407780ba01da8c3c14d032d461601d806ea3070324161912aa303017488f517f80ba00f42308070a27b0f6c179512b80ba44f43d6872f04860034001912aa27b01743708705227944de89b8248a2fb1c04386512d802602d489686c48e771eb439d47718fd21dc28bdc1f905711df63af877c8d871b0c05a46ef8dde02d28bcd16f07c545de02e80c3011e01c48bac6dd0dd145ce06b8120a2e312842968500a28714b46a7427d810209f2157c085055e450a8b7c7ef0ec91b363d686cca2db127488e46d38da61e5a8b5d0b30aa545a63258678a2cf200c3d1c7fd0f451fbe3f887eea2cb1bd405a51638f3e1edc40347918ffa1e428b0c2df0c35457e8868320a2bb195429a869aa2b71d4c3b591598fee41c28abc64b22a1455618083f2a2a70c848a8c7530ed61fdc33d514f8bda31e23ffc8010ffe4442399c7f90e651cae3f4872a8dbb1fa436e41d982e607628a5c06122951f5602f80b52272049a364c72b0d921f542fe514d86421d0e88686788e6b1cd43a182eea29700e4037510fa21e19e28a4c0cd227d1b9e3fd86e6a287013c04e5137a26e1caa3bbc06122851c9e0d081750d9f02d404886c38dda1fe43724047810a011c04e40058e4e1cbc36186cf0db21dec00246f18de202d2039c0b50dda1bc436186c90db21ddc002c00500e5451e3f48776a28b1cbc3d6877aa28707c41225141880a134c227513f816a1bb4361874105dd44f6037800102411d0e3fd8742a277022c0605135a26a02d2380c7e90e0144e638091378fd21bc289ac6f3213a04823a3c6cf0e8d0016002844a8dfb1fe437e513380be00ec064911f80de02d488f86d88e1f1f5c3875127a24e1c9a898c1a9024144be3fc87268e171fec38547738ff21dca896c7fb0ddd1c7638e81da8e071c0c3eb872ca257048403791298dfa449e3fc86d88df31fec37c512586020fea23dc08b08f5448e367872e8f971ff43e551218e5e02d436786f4a23f1fe4376507da0f219da3adc64b20f91b5635b86090d59080e36a875a84030804101863ea23b130488dc7970cf61b4e36987f4a233192c88886d78dae1ffa88bc6270a014456099834ca22719342e18676a223192c34d510f864644363f6874b8ffa1d2a885c7ed0cf5440e32391028da31fbc368876507b91e6e3cd86d78dae1fac33d510985ce0f72883c49b0981441632c844709a9440e185832aa20303bc19150ff8c821aec34150fd8c4e0c8a87dc64b0cf543e60ea8552a1ef154c24d87b321eb1e4c26050f3a1be1d9c878c6d30f6a154a877c5530f6a1b4c876c76707bd43ae24e8500a1d3195c34d50e78ec21d564008754a1cb1904186836f0655438e2a890e18f221ff43d850df83aa0f7a86ec4a10a0143661cb90d88e9b1d341ef86d10ec9436e3ff88010e9143661b590d4a1af0c1419150d58c8a0c34089832aa1a7148434847e38fc618a2868c7170f271fc43c947a18f42200438950cf8cbe1ab2866c78f219720043d050c98f4220043f550c789aa43163c790c390021e6a860c38d071e0c6414850bf8fe21d3285ec02d005e15f285dc20705be0a4285cc3a10d2142de16d8290a16b1544859c7ef0fe21eca2c9c6430b2542c635a8682a15f195c1d7833aa15b126c25f50ab83f607e41c850a9871a0e4404481f905ba0a42853c3bd07194296045841308f5428e17787270ff21d02850c3990721114e03584550cda114a84fc779213b1f5c381509b872e0c34194509983f607f431f509780d6114a84ac65f0cc61522849c1b90a9542462988554a11f02ec0f4508d8c8e08b42cc508b80d6102c22a508980ca1152843c237044600ca842c62f210714a41d38690a10314a434847bb8ffa1eea83fc5b320d903ae07180eb032d41f633c907b8d3241e63f5907790021ffa83ac64f0cf541ce075816ea0e3194433d506f895a12bc01950518cf641363108320a007414482685a7200541b60ff82db04b541ae2969069894213fa833c44708c5) (ReplayFast.packedGroup 6 0xe6434892a3109a23cc35f8916a547148404d816503354a5e290864b0ada11dc28a92970bbd4a862f78696a49f142c4f7807f0106493c939899d0a3e10d4266529f826619c4276529d8ce20d2a94dc6bf0602186a94cc5350aa54a5e2f7852b0d2d4a5618283af06794a4e21a8596a4d349a44da52918ce204cc1a5528f85124282946c52b0a2d4a1e2f49286a51715b42ef528788ee278a93ec3a9071949a693e896501de4984077927d12ca4a1c937899d0aa214ac93287ed0e2a49a2944c52108ee1452934c07f00fa49a2943d26f133a142c4f78499096213044c192858f224a0e29a927ea4fb142c4f7927d0956493c4ce92818f4614c493fc7b10aa149f6077807f00fa49f4426817f0e2e1fbc932527d8a1627bc32585270cf61fd43da85510a5614c4926899ca4f742cc33d52798ae200ca93bc5311f22140a93ac99d24e714c4281524f80fe020c24c84ab249d49c6325911aa4df01fc041926da44649ae24e90f5a1ea1e92934c17f109a499e291924ca4cb142c87d89eea24b1afc89252638d7e1a42930c7b10f661e443f784c10c3e19ea285c6b70a15497e08b84cca4bb15c42b78032a4b713040779259833a07242ac52578956145292ac6430d21142e28589b4a4a70bdc060525187321a42927c505133949360b28516a49718340605249a476145a923c64f0cf649168b783dea487046419752418fde41c291ec0f502fd48ee1be86908a1748ec28585291099142e91e891711e61c643b3871321960754285923f87520f7a285d23b0a1601fc04186af0a5648fa91ed23b0a1601fc04183bd0d5e14ac91e8713219648fe2818521133948f6347807f00fa05fc0be81c907ea0d9c46380f50a4a259291dc50b247627243218691073222342f589e30ada18142f0837b0d5948ee2f485ed13c62234302839905121a4431685e0a473181491bc2890bc148d62b68594a4670a241c5523183f20a42917c2fb07e548b6353838c91e701fc03e922a8a1719a44c1865f13d219ac479862b00fe020c03e850b122e41c43f687150f4641ac4ce922f0d22148c916522f80fe01f41cd922d909a48ae0ea817c8a1719a44c1865f13d219ac324862b0c6e01fc1de850b133a48a68b88f91a44a1e92285c8f31306020c1ca90a707161a44285816502d605b4836851f109a04e44b2849b1f2219ec3f68791098203d41b388c6a44f07241fa52258fde19ea911c49d0a091dee030877b228e448c910c6f10012091290fc08309221bb290ec0850181486e290851aa433102c84b47df8b561f143ef52178372030290ac03d0196118403852138ae6177a908c0410d85483e01e845d241b112c905d1a100e148262588514a40f143c83952058c7e4264019856f0471480e0d6833702411d3e2bd874ea40316bc2d8863ea3ff149c34851fd882e105431f51fb874a0ca28b9c33722e61c0c1214f919f2240d28fcc49d09fd47de29681daa3eb0c2c19451f380ce070406043ed87da1a428f8d1750121185630a8690a3df15b42c951ed8c0a178a364c6c90eed47761eb839b23b9469e03391a6a3d7186434851e9818600dc03751e789f205728f2c6b90d59478e06b8158a3c3149434851df87ae47761898390a3b70eec06051d985ae071406051d7838a46e28eac5730bc9474e1ff8448a3a3070403391b8a39f076c04886e70e3d473616185a10bf9472e2758456a39315b42f251c78df61ba28e2cf2f0b463cd28e1c3210e961d8c1ee51c18246427400951bf8db20652851c2c30b42428c122471d8dda1c728dec103043600ca8d5c2e50c3546462f2856d0af608e28c6d0990471462e3658748a30719a435551778d520b941eb40e7805a039c19582388f3f1e7c314514581ae068489bd1370dc9450636e806ea27b102c21d51378e120562899d18d00dd4486894806e90031044207863e8ffb01bc89491308d430b9435083d68e6b1d543a4427f85820a540f7873504fd0d3e3da8550868f0d1c31b834e8ff7451422546c380fa1b0a3fcc06122411fc603091368e4f03143934073810601ca002c06300091fa60d191328fcf0b1489e47e5891e45023f1c07d22ed1f760d191aa8fb701ac06047d98346462a3ebc1a323051f4603e919080df0174037407580ba01d2038c05d00e1056603f815884870184121409380fa024a13fc08104fd056e03f815a82bb01fc0ae444b80c6112a047c07d011d11c604184708893018c224444f80c6113a226c0630899091e030824684970184125424980c20922093c05f024d048e02f8122824b017c092412180be0482237c08308dd024603e80908f871fc43f147b78fe21f0a3cec7f10f391d663f887588e7b1ff439e47158ffa1c52363c7e90d8d1bee3f486fa8ddb1fe437646c18ff21b023c1c7f90fa11dae3fc87828ed31dac3b447538ed61d4a38dc76b0e351ed63db87b48f531edc3d4479f8f6e1e7a3cbc7b70f2d1e063db87808e331edc38c47cf8fba1f3a3e2c7dd0f891dfe3ee877e8f7b1f743de46cb90021b2a3e0c8010f811d7e3af87da8f5b1eb43ec47c98f5a1f22391c7d70e451b163fd86c48edf1fec3b746298fce18a23efc7e50c511b2e3ef862880271b2c00946c78d8e004a362c6c500251b063608012a263035c02f9130a29706848a550e5872e439286ac39721a942ee04490baa16f022485b50b18c82)) (q (ReplayFast.packedGroup 6 0x49a4c0c981202240242cf90129303260482f85a120c126062d185a720c923161bb88c491bf45b43d748c589e613d49c69227118a237c47848c591c6489c9c680bb09e6153c05e9393118a0f5c81b9391272a196c2238980a72b25341d788fea72324541d789eca44f198487f48c58176238c279854f272613d435e93390c6e1924330939113024e5422389b312c615441ca87b107ea1e440f38149220e212c91380f511894e5635e84f5125224c42a883950f620fd43c881e70292441c414922701ea22a24c0c0bb0a9e01a44c68979130215443d790770d2e169c2cf9010a7230ea49ca9397088e26349c88978a72f27b49c889b2a72b25349c88930a72701ac82053918c924e3e34d834f869e201a9c6c06900ce1994189834ca7170ebc874938987ba4e1e3b48808a5530e9c95453858a4605940cb538380d601a430485bca7030e5c348537f874a420246bc3db066e235a9bcc3bd072a0fda871c5230d21431687184be91d3135c86284be91c70ddc85848df91ba23a4471937911bd4df6035806926f715ac2dd50b18cbe42c23cfc6590f3e44129bcc49b220a15449bbd0c30f5d4dd6161877aa6e70b0c3fc4005800a09129b8c29126df0c4c9b6c39907194dae0f69369859e09123b8c7710f0d179e2b985e6a6cf034c0bb815aa6cb19ac356478b88e217f43d6878aa6c702749b0c39b21010ed60d882d10769459602f81af22c906160c2809ca6bf12cc9aec41b0c7d4d6e16a82a903fe0a429acd2450cf91d963c98764a55b0e5495645838e921d4c36587f70b0619da0bec7a102f94d5e1ca8690a6ab18249a9c6670d554d463268676a69f12a49a6c6710c7d4d2e099867126954c8630f862126414ad61ab92b4a69712c428a8d9d09d94d260db92cca68f0dcc99c53458ad6164a9a1c53109fd4d061d3809b057143460c090d109854cfe1d783dea3ab022c04491d4a67b39e47fb845d1ff14cee33093398d7a1a0a99bc085011208cc15d45558a56155299ac5eb11351b5633386d4a66717b44ec5331a61e205a314c6290f2e12fa997c5ed13614cae29383a126554c3e0458089261d4cb6334854a9e7b3d1c79e81751d9d4cae3229262a6534544191532784520ada8add15b06451bd624886f49e3f0a6414a8f1e9fd73c0414b8feaa64b127426053198116021c28f9318a6471d443cb9106a643130498fc323263b1d4c3cc531b810a022415c53198956146a98bc08501120aea98ac11f06794c261cf9308a6270bf415c53118ad618fa987c5eb10aa47242f68848a6130214044930890cb21942f588caa61b27942f5888ea617022c04491eca6130bec15c53078ca24c1a982d30506794c1e19e867b260b080c3fb53038a621402980c08b010e46ca97fc1e707e94bf63e18804922f0e7c48b42a38e960a8c19352fb840a081c31f52f98c7e081c1c852f7a0d614b497ac7a30f62154a979c08105824592978c06103da1b02977c491080a169c22752ed81ae44e2975c47b0a420da2974c083091e1bb2973c2cd03621bc2972c0c7019a3832971c10f06614b863298698a5bf06dc06052dd87be41463b187650e961fbc82852db8bda2d0a3ffc7ff0fd54936258924ca5b34b34060808707214b5e92290708683459c2804339867218841a052d589f611ba969c5b304b54b4638786eb0121478e0d491e2a59f4504374408fa2ea023a966c08925970b7406052c981a2035c76152c78d8a1b6a962c76307bd44e602f9138a58706a40ac917d02454b0614b81f104f94afe02b8032a57b15d4337863ea57712542cf844aa57306ec0728138a56f137c22b52b586160e9419552b38aa21ec43d987910fde1314260845b0c3e19da958d0bf0ec94ab61db831307154aa6294809b0339489e1b7832aa2db41dc34b49ef8752489a4c1c49b130527a629a915d136b154c4cec7b5100d260e8ae84c112cb1e4c402491785f60fea463c10b0655213611283288f731af4348450b8c9645b21b4c4b10a2d0d9e1b487b506ce27a428589ef255a26d21b4d2a912ca201c4da899d109a0d9c4f4850b13de01fc03e87b911e605fc0be891701ea072435e88c706d20e7427983f513064abe1d4915c8f730d9c4f4850b13de1c6c3dc92ad89e6260c955c5350aa14aa61b384f513d14a9e38a87b09b5b164c20f84be933b36b44ce89b50a1627bc03f8083250f14c493992758f4649fa934c2dd07ad36b61cd852306ce27a449fc641127d367620984549393026c15e493f8d761a42446c799060a1d4c19043678a1627bc1b387ed21f50d9e3d1850b13de01fc04183670a4249d44da436786ce27242f6888d07321e8c934808300fa4aa44ce9287127e259495386910c8e36b46ce88c7013603d442652a787321c5435f89b5122e23cc953493f86ce27243d185ed111a0e64954899d250e1c54041807d0c8a1a4435f89b5122e24fc47985c5109a026c79a52a98a1627bc03f808324e626d2952c30d0721499629e8506a4b31e4425f436786ce26d2927c4ab0999278e04d925886cf4a9420f8367111a17ac8f789e286cf020c93287ed0f4601fc934924f12ca488c4ce871507320d9c953d2a310990d9e03f807d11e605fc48b80f5118e08cc1b38330a54b020c93287ed0f4601fc934924f12ca488c4ce87eb20ee1e4438a86430a1627bc25f84990a424a5c4f185eb111a) (q (ReplayFast.packedGroup 6 0x254c9778f810c2e3dfc7b049538186020c0348f55017a016c0118775228e1e1437386f108e21f4416485cb05260a447ad47e580ca124c05d806900ce016c0108e231c52121423e84871c62101471a85a30fca1dd43c2846f09f213ec712878102de05440ce48b180d6019c31c863309d91e0605d8021073605ba2dec06b0306255c367852b00ce121423e814d1e723dcc0d7848f0b7a131c28a84f10f0225e44c8853d09f6270c9ce8f408f031b3c295818300d6019c0a68f39035e11f47b9848f0b7a255c24284c70a2a13d42788435083e22c44cb89a10b8a19f43c08462916301ac27d85310a5a3d049ce898c8b7b01ac0a684871daa11f47b98025002a10ec1bb806500d638bc061803700fa019c79c80691ea6016c27b84cf274a3dfc7af86171eee3de42d085bd1365060e4ab841f0d9e01ac0348065004a005424292b3087611f40c18f6511624ed49db48b180ca01ac81f852b00d23ec428c84fb12a609dc105822d098a22c4815c7990ea60c9a0c1d2b3090a0194367902b1c56019423e8e9d090e255c750840500ca019c71f81af00d239e424980bb00b600842d187e50eea1e1423784f909f639349da816f23d6060c74692e526e940ae3678493090e11f4034806700b6117c8238f951ffe3c9c04181af09a6030c9be8f7f20554df60348fff00ce3e5423e904700b6185c82582cf278e4bba959c06500d6132c9dd8e2aa33318dc2764f8f8da612fa7bfc0cb05861bb489c86d9000201ba4dec37713793dd60f887f89c6f0b243bb4e3386660f5a3ffc7ff22d1389e328874321ad255e01280150c8a190c21d46f582ca0c4c1c646cf8d9e23144de8e331c4e26cc22385c30c9a25e433b87ed0f221bd422e84f112ad1bd63678e27136623144de85c30dea01940a68ea092af13144ab4e278dea1b3c7198e37118a0194713814d1d7f3a8422d8e989c4f26f4032814d09963a8471384f69c6f23140358025002a05349dc84cb09ee4e9421d4e339c6e1bd4719806b029a4ee271bc6f500d6019475f4e278b86389a719c8c50dea01ac0328e33029a13dc0a48f8f1d3538ce26586f4923f1fb4405c74b21ad1bd636786f500d63dd405d8f77118a26f42e185c5136626b49c193a50a9d1bd6367806900ce1bd422e845f1ee23da47aa8f3b1efe202c23e84871efa3b6c246891f006e030c4d985a723323e0237ac8c50dea01940348e290d9e26f471a85a31c4f17144d993a5135907d60fa81f30d95258e33b86cb0fd51bd60328e2b0dea054471346f580ca38cc36780bb118a202c4bc854f0a9613dc22384ab0a3e26cc266869300ce019471181a300d238a402d860908fa121c71b8e311c0e0b3c06286f48d9f02ec03286cf118a4acc719896309ee152c29284ab099a11f421a93c51c61258e03280691c5238cc0358e2f118a009400a84f109c238d422d85a31c5a10ec9be8962a78f1de48a3909d0de2001c09153c580ca01a4714806b1c5e38d448f93c38b46271c4f352b38d9e01ac03292b31d7f053474d4eb19d7e116c75852b38d9e01940a68ea100ca1b3c0348e79118a009400a845b0b463a6426584f708764e944b1c9e72566258a9e0c56b0b294efe0a68276938f170c2e289c6a6ff191c9bf47818f021fd2393c07f0e4d4e5e90f86d8a3270b348c9434f869e1a5a367c6cf029a4e5a367d39700d21b3c22e845f1eaa3dc423e84871efa3b6c041848d080a00dc06193bf1f020b3c2d39398a77f019c79d80691eaa466630b8f61058646640a88f4ea333016c0d1911e9ed71d2c193491f880a123405d859b2706153c2a684cf09f2466422746cfa72e231405d806b004a00547ba8f7708c23db423e84871ee63b5401b80c30b7a3de430b8f5f123e1b3c9c1854f274a13c421d491f817601ac2e1815106e20d7c7a5891f22ee0f6c7b546cf80d201944f382750b8a271c11482a1111516f6041806b1eee019c79c80691ea6016c2f782cf0b4212442dc929b02a224547a581d503461b3a2dcc5bd0c6616e29dec037223d4e5e035939727773d9422f8f68a72f05249cb88c500d613dc26593b9a772118422e9042a77340ec22f903ca72f13c47c7845f08ba01a40328025002a40f421d847d274a09dc7ff82790b2208a430b85df2096169c9cb539f890e3c9a7c7c4cf00d6019c7c790411f9203249cf8fb101ae1f6484e86df00de00dc01e8f25090e40ea9cfc06b1bce02ec9da939f00d601a46f380650a424ede8f58278a76b008400a8189072e047280cd019052e409a9d9d1410f0d4ec601b92cf01214ebe35b9250a2db05e48b64fa3a75e3e8c0bb8ef8a75f05e40b98eeca75b21142f48850a7571adc34853a98d6e49529d3c03901a244843ec53a58cda4df29d1c64b0d2d4e8623b85dea73f15349cec6b7270942e635f90b8a6e707b49b953838cce4e0a9cdd16b0cf946668cc846ea733173c3c5539793c217ac44553958956147c9c9c14d09994e46202846ea5db06a49765385817600849b0816e919b127425f878f2196452c2804897912e233410989d4a6731d2c190520f835244fa906c3372269471e7058e271c0e05d47124e0b9c1638340bb8e489c1705e40b98e0aa3871afc9ab516d8122471c07d5065a58e01c2830c0110006483282fc39b2709404e24d910486bb19941ae9338a0230c148e1500987fe483a093c24b0e06) (ReplayFast.packedGroup 6 0x152c2a7851b0d6e1a441be8f2893cf03e422f845d0306032401c80d100d2279c4f6847d1e1e4034466c6f922da123420286e90dca1c04384876b132223342374db7892a123480749fb80fa020c78649ed80d2401a4f3c069090e401a4f0c4f908dd1a8e0d180c901a2065416186d90dba1bf489787d9088e110c9104441897613da057c07d03da02bc8c2843f258d02be0f6807d0186461436c86fd225e4bc40918441015e0912063c67d093a3e3a049c0f900ca024c4f08ebe8127060c032806713c238fc06880691cf235fc07c84871c2e00fc23e84851d3a123420280930dfe480c3518e97035239341be93b6812701f403480651cf202f402d80230f0a1b9c36289a108e207b474385cb1cda0a4414982a70126031c74646a393c2019402d818300d239e40338e3f1afe121c70b80f908fa3a742468405047a396406880bb2406048c74b84cf09a63a7c46290930a9e13dc255921b0d460df4869423d807e01f406881a30df2031437486e50e021b1c376823d0241278607c806b08be2784061939f277127860c1803900de03e422f8183007202f4035806900ce016c01186d90db61dac37393b91ffe3e54068847d090e411c793848d080a11c404989a10b960a4c148901e932306bc1f7c4d3024503e603580f913224ee407c818300d626446f383ef007212142438f25018601bc36d86e7012205c48e1908e938706bc090499182a20fba41dc2690b291cce2308df287df03e40c1806b07de3f243998fc5107601ac4c88fda907701ac01c8ef9018620ec4e186e90121270e0358ef90186270a41dc06b1df2030c0338f8500d23ef401c8fa310763f444dec1ad232520ee03583871f8220ec14c82691f6d20ee034806b1f7a07c416480c3226609f2399c18300d6019c1f78f8501a201a47de80f9032a0b0c36c87330dfa480c7e8883b137a3be47d1838725823f024dec18301f20fbc035883b02e201a47de81950dc21d1c16180cb002a462404e499188c2121c7eb483b80d601a47de81950db61b9c065803910763f5c2308fda907701ac24380911df11e6e327879b09a91dde0b991e28d03019c032815487df0fbc0d180f90306019c03580c900723e6c2308f9700de121c36d8ee10dce1be21f7c0f90306032401c80bb00d600841f786810eee20ec4c885290a4212140b78fa3137a11844f086e90df23cc24f0c0c9138700e48a049bd80d6019c7958f971f6a451437c4991819200e4035805b0d2247ac309899108c201bc36c86db0dce1be47908f331e560b0c23e921f1e5d264601c8f31205e1be48ba8194907703bc03580670c861a2c4ab8db71be6366c0ce80d102f245b421288448eef01ac243848109121ddc6f984611bf91dde064803900d6016c34891eb0c262644167877708c2414c9cb806e8eef0b3c064806b00b64174817921f237d1a0607c806b030601a47fc86811e16121c802846120151a06033806b00d23e2c0688dcf019200e40bc86f922da1ba437584bb0e021c8c3ec81db099e13dc46286810a5a1a44869852910750fbe15980f90306032401c806b07de11842048f3087df0acc07c8183019200e4035806907de3c2c204d2cf0df10fbe15980f90306032401c806b00de1b6436d87090dce1be42048f2b08fa0fba204c06b0706452c77643ef819200e4035806700b601bc36c86db0dfa44bc37386f91dc23cbc78b80d10fb21f7416489a10eee0cd497484a308121e7a159c68d0d1200541f782b326c50fbe3468689002a0fbc17e936293234154230906287df01a4032827481f3019403580671c86060c74d83ef02a2397c0d180d102461c143a3909d0dfe01940358e5f01f2264401f80451c36121c75549918dce019403580671c8603440348e7d00b61be470d84871d5612044c88eb31d1210044d04991802a0274149806900d6019473e82a91d220b0c06682ee8df305e44c840f98df21b9c032806b00ce390c72f80d100d239f407780bd00b6005401181712552265c70d848709023aac7598045080203e44d0808300260c7474481ed052239c48f78238934302040f886c4932f00fc4c8c0c50121263601f817701f5254e37d870c924b05e48e7480f807e1f96062916c87df1f94032806b03063a6c0a88e5f099e01a473e80ef1d6e0ddc27b852506be0dc4492880f1d7216844f383ef138d235e31c84cc901f01940358e9b00ce390c0a88e5f0fca3adc1bb835f06e224940348e7d0176185c748880f1d6a45dc46b8ea6901f033416181a300b614d429989530c0a203c406918f13c1203e161805b0b86203c8c789f092a727b42e189fa924b133c05e80bb00d601a403285b92706185c2a783d71d223ad4753853507b624923f2c18300ca01ac74d80ef0fca26b475b85c513791f96267837709ee16f629283ef886a133431c8592830701ac032818307de254c2de814d1c5d16f603285bd00ca116c3f249798a4a12a4266495387de060c03580651d7e3a6a3f2c14d1c6916f60a68e2c87df16f423083ef030601ac9dc806b029a3dda3ebc3370fad1b3e36c806e8b7b01ac0c183ef207605347b643ef830601ac9dc818308ba117c0a68f708307060c0a680650b7a1b3c03383ef09a6388c22f8f3a87df1b3c2de81830fca117c4a943ed87de0fb24a9c7e5092601a4033805b1eaa3cec23e8487035e3df476d8083080a)))) (q (q (ReplayFast.packedGroup 6 0xe5c1c649a1852a0bc2002d0610009265e0e286a90a99255e2a08368924b014c08e491589361362466cb7b191e03d4531489781ea260a047cf2d1d5e00dc047488b8e060492425c4ab0a2d20d62bb8032905f192c83e8696901b0f5c1ca83908fe307fc85b408f8186023c03747818a2215321b7c6bb06de1a0a394c57908ea177a36bc1c107ad07de0fb825a88130a2415a4183a2fa057207cc2a900a20272057c5a726d1024e0338065015e024c07c81830812054471d440988be019c0a88f868307102405780f9030603bc0e4872908ba117c36b87810fca1fc4033806b00d21a443098ee31f1a3e742dc81790b4e212a3f8c067090a3e623c0c45d08be019c2438f988e53060c057806700ca1e047048179007e35cc0e4840901f203bc37c86e50e121f943f886870a424e1439447f180ca019c0348e3d1ae601ac34886131c8e16e42d1884a8fcb14a40ce4781815e1e0407c47d3834a1ffa3c0c06500ce121c3c08e40881302bc07c806700ca102422e878188b6391a204c09302a2019c03280af01f2060c2048e3b1c82121c23e8e091c8a00fc0bc848d080a1be437287090ed611bc27c87810e5338e406981a102b1102622f806702a21ca47c38067090e117c01c80c908123b8a394c0671f311b5e03389571b691b3629284cc8c0318bc31584ec8887127425f43ed8f221ec42ac42b38dae1a5a11ec03f124906563948242815f03e40c18093015e065415981510fe2009400a843b09ea13c411e860101a202ec032805b090e38747068083091a10141f681a31c2a033416181f50d9a110a300c06900ca121c708423d802a009421d84bb01a201a4032803f047a1f94729423d807e023406880bb00ca016c11e8e61091a101441a888b1cae4b9440681af035206b47318e491cb6153c41786930d521f4c3008e66911701ac03480650c2e39942dc93c2906b0b0c1678e570c2e399a3f8c7f112ae107c0a8806500b6121421a88350c2e47ac445823d1cc23994733848d080a168c1679398911701a403585b9007e01947298e7f1d0236dc74181790df210142cf884b0dca0e9c3b5888b0bd611c241ac03f01a201a403288351ca639fc06288cc906b00fc04680d100ca016c11e8e571cc24b94161848d080a20340d781a9035a392472d88c509ee133c4178775089e168c732482f80ca016c4d083871ca9203602d823d007e023403e80d100ca44d422183370dce268472d80911caa0e1c705423d807e01f406881a3018a08f437c47f182a2034405d806900ca016c2438e1d1c1a3844041848d080a068c1f68e15019a0b0c0fa8443099e1b3626987851c3e11bc27c854a87db12140328069090e38440a88e0d12ae01ac1f68e210c2e47ac2d185b9136624540ea839b10950ace23e8194847b1ba437387010886048c059843f04790ac6288816e832b02bc04981510306034407c806900ca016c15886cd032a0acc0d184810fe239ec7478e19058603340bc89970dce110a3f8c48103460344032805b07fe011422d87f10166029422186e70df238823f8c48100ca3884034806500b608f474047778c561cee27684f68567019472e845b0fe1065607c80af0d9a0ac4049815103060344034806500b60654159848d0e7639ec72e8e8f1d4a0b0c0d180cd24191cee032845b1cca116c0328e9508b601a40328e81019a068c068806500b60b0c89a83371d510ace032873a832b03e405786cd0562024c0a8818301a201a4032805b032a398473f8ead1d26068c1ff8045019a0b0c221870b13423a2c1c387771ca106560ca82b307d31a3c24541f58346033489c419581f210142468093015e1b341588151030601940ca848b07d21a1c34585290a421494022845b270a382c41784bd084a21143f881f509e62314269883483eb068c057818301a201a4032805b09ee215c26793a50cfa048c42587eb0dfe193437386c50df207d470843e980d2019402d8e7b1cba08f470c419581a212340328489032a1fc40d1880d07d2033474a480d80d2019474a82c31d011fc60328e6487d3101424680bb00ca016c89c8443099e134c3c2846f09f2152c75e4195817a02ec034806508b6065473d8e5d1d1e1a442d181a3019a0b0c1f486b71c661fc2366c6cd01060194240873b9d5a116c75d46cd80fa019470c845b1c41110e37f84430ddd1a8e13e873b25e5110e2218122856302bc04980f90306019430b8eb100d201ac2dc837700ca0344034805b05fa09a41b5859905623a047578e730b4e0ffc02281ed101a1b349b542b180ca116c4e388971cdd06566c5845b1b0502be049815101f2117422f82b1015e121c7ec40af856203e422f809302a201a47df82b101f2060c01c809301a2065422f815100b63bf406180af04d23ee20cac2b10126054407c8183032a030c0658ef2832b05440ca845f1f8d065622f819505861b843a382ef1dfa03440ca86d90dfa480c36d86e708be00e4048829702ee3e9c7ea83871f850ac607c845f08ba060c15884850912385a158c0f908be11740c180bd00b6008c4f386a313da121c2408e230c2e18646fb905720b61a4424684050b4e0b3c3c582b10b96175414890209c47121c81649ed88be11744f68e1781923cb40bc93b093db032401c912108fa255c02d845f01a202ec4c887d924062314267843f088613dc11e84c71e6e) (ReplayFast.packedGroup 6 0x19b45d18bbd23462edc29885f11fc1142e6738d2d1a9e2a542858d4c9e5b047c0a28f2c9e7703d42f48bd5123e31ea285c0f50a153cc62f48f309e6f07542988fcc9e5b36445518aa51e5a28f2798cbbd17762d5c796c3af260d39c617e8e709d5f0f8c8b786789ce300541c3815700b60e6424082bd1ce23abc1148f2c93ef126c4fb4f2d88d63cac79685e908fe3bb47988ce719ea337c67b8f338c9649da798cf311a5a2a54911849d01ea43d2798cda715162a8c55292230c963e42796cf2b08f61034235847f1dda3cbc79685e918993cbe2f48c6e9e5b3cb45268a5714b2291c52885310b8a109482c4f2d81ea17a49368c669e5711fc49f4eaf9ce20e6415e847b005e05bc0dd838702ae016c114820b08f600bc00e811d081a1064852846b08fe3bb449f8f0b1d5e338453b8ceb1a023ca60ea8f218a624bd49394ef9a1961eba757cf0b0e7619247578a991a6203d49118327217e1e92757cda71d5e2ab455085c51df13c2e52a8c7318f2321c6288c6b188203d429884251edd39c623d802f02de06cc0dd83870712055c206841b0832016c1cc90a508d63c2c23f8eed127e164c73887770c7e3c845128a27145a28a45178a1f0a62171482c842514413c8678f85e90ce22e8c5de8bad16ae14c40ea83af1fa53c7e2f48ba3175a2e5c787c1d525ed3c2e2358b8d174e28ac5b68bb124461e8c3d881d508fe3bb48488bc69df32a3c55692231de7432433c4eed8d6e1abc31586909dc717a45d6405b87320a0404586bf05fe11ec012802f00b611fc3dcc0c110ae0eec318936c80b70e1c0b781b307ed005602d8014828f446c262413b8c821ee202dc09b074e148414081651cae066428b813b0c5e18d431e908510ae4db435b9349036e01a41eb81470699005602d80149dc315942f885d88b9b41dc36585cd0d2d3afe07a91069d7b10948564ebb85f60af21f6c0f503aa0fb488349f781ea261a42bc39f24c500562908517097218f431c86350c5e12641b4839926da1a4442b8014930f193c88e4857850a0a0442b4765990a2ab469381d501ea0f7c3b2910690af1afc35b86bb011611cc1cc83a910ae00cc96c8eb70796261c2f489f719a633d467b8ce71d762fda4fbceb513ee2a5460b89291a9927de75e89f715023aec51e49f781ea260c26089f718093af655188971a393ad663e8d651a9e309c7588aa4930f261c6758d0119fe335c75d8bfa930f26144c38a991aaa24a460d491f923e41c24c3c9871d6a2a1475d8a409d6b03d44c184c1181227de3cc875321ad261e55688971a4d26166b68c31155e24a618280f522b5215e1d48093130a25344948093126201ac03488570c9616ec33d87ed0fd61e4483b84c10d32457407a85f11505215e4c3889710ad26164db89f712d2214444b89849d63075496b40158a42145c31783990d2218f49b68285050212e431c836908e6022c35f86b70d763ac40458473075217a475a801501820f2c75b8bad177a2eec5cb8b571d77457492088049d6f10e411a85969d6b022c45480329d630ea44648bb114562e345b68bc7173600cc9a481d5130614d404c8fa502ee3bea756c1b30181016e02d808b1d1a3aa604989309237170c6a4405b8902016c48d86890c323aa2454c0931151257e11485989237022c48d895f1d19246e48d8eac9d5f299c6d38c409237055c04586bf1d1a4eb46d3891a9d5b022c45f8e8c9d5708a42ca4ea984520af2753c0f51d3d3a9604988289d3f40ac2624e9d812624a24afc95f12d13a560ea817a9237243c2f4891a9b5f31346d5c5e918a1369e07a8d929b4717a46504d998bd228a26c9c1d50ab24a9c0bd4d9181ea07547a3481f8cbe1aba361c1b303d1016e24085130a42022c149839902da0e241c386910c561abc74686430c560054033806900d604741a884ed08fa22fc74a895f00d601a4032805b103e1b0c07a80931d391b0e6d78da71b52368c6d58d7103620104166849301861b0a40fc06900ce36646c78d911b2603d419b881e92bf17a44af4e9d80d2019c03287e3103e36046bc83371ae53a564b4885113ee261407a85351b5d3a4e67385e919d53a3e5d685e917613a36140816b01813a2e5c585e917193a1e87e84c09d031fbc38b4e7b812625142f489369ce7192c3288b5c9ce32db4737c5e916d122fe45f85e911911e2e248878a9cdb08ac8de40e781ba039a11ec0c50479399e78f8fea9ccb01849734e63859a45ca6dbc63b1b6d24563278914931b034c4c64e5f8c8a4d3a72ec2d725bd396e06b92c29cb312849324e5787364a8a3f3c0cd0fcd1f8e01b87e29c5b148c716484b8a3e212a3c0c1bf0f010ac60df82b0918f0e9446346f9807e1be2729c6bf122d394617192d29c9b0ebc8744e49838a45da723c523249939160dc81e88fbb017c3ee47d181861f42720c395214d0f0e35c83c29c2f0c3470b4e3f87464cda71dc10b256938e635b93549c6b06fc90345db8bb642ea719c6b5219d38c602782389c5f169c0024e2d82ca1462714c1650a2e18f41c84e2585be0302711c4df24313886939899e9c3f18dc1c546d38da641d2425c1651095387634185b70b6a137c90c825f0b2d0d2618983489c3319849a343c387864d9270bc3970715382633491e49b6f0e341c98399217527b631d85ba93cf0c8431384be938f18f41a649b3861a)) (q (ReplayFast.packedGroup 6 0x3bcc6a74f299e522a045458aa51546193c93b4f299e523d7c0ea8fdf0c9619ec3f687f50f461ed4939900f8aa6403629a8d069fbf347c97b8d3c9ebf3d7c9438c669e5334ec6b28f2918f53e460ea92f49e670a14292808b086a133406f8d158066106c2c94d0b8a4a24fc776815708d613c468a8d0b1e4334e45508c791e1e346a68acd551a2a34c46ab8ef38c9e3e4472c4d0ba01a3bcc0ea8f211a164bdc7998d289a1732b46a28d0b0b8a14d47ef4f219a863c846b64ef3951e299c5578ef3155940366428c6b1882321c779d2730b8a3bca805c01d08f5401e414805a9e173c2c5bf50058a4a10dc92f50038c96489273dc39f027520a625585251052145a498c6b5103d20a6292864501160e640b283870d223a347eb84ab0d7601a403385250c8a215c73d8435099a05341a388ff1fd6024c4a6882912623f8446e4feb8126252247fc09311fd3f860ea8fd9875e4b5a4a2c09312893f5e2928645275d3f4e0778e949f8312747dfc09b074e3e06745867c93c74d445e14969860a0c923dcc6270a09142e2598032802b005428589e305020e9c2948fb91f023f044b487b91fa63f5c7df85e91fb2339a7edd1790cf53f66325809b074e14a423585310cf61fb43fa87a30f6a49cc2a98157039206627dfc64b01360e9c2358529093a3efa7ebcfd70bd233da7ebc09b074e429424e85e91a9e3a2c33d90710c9219343278c271abe347c2da8639253d3f4e1d38529127e36bc7e985e919e93f4e2f483a70a5224fc2358d4d093a3f6a6d7c5e91ac91ee614087b91f7236bc7e18fd30bd2337a7e9c64b01360e9c2f48c671a5a3f5c33d820b0fda1fdc74582bd0e961da431382e706463f641f147b98f720096012847a9f8717a469e4daf874e14a449f8d698bd234ea4b4c0150a160a047e08529074e026c7c08fb9127e278c852846b1fa635a46808cff12d21ee467985291b5e33ac2988fc324e64d0c0ab86270336066407781c9064643c43a84fc38f4a1ea43f7880722d239342df8bfb1f8633e26b4cfc1214a12741d38529013611ac7f08d690c963efa6b4c09b074e355c7459071186219ec3268fc31ad13f8624e83a70a5224fc2358d551ada3f6e29893430f4a1e8c3c987b10aa613047ecc1c901de4aa27e9c529074e026c7c0893f13c633846a28d430c963f4c6988fd78cf61fb4745874b1fab189c1904fd384163f4617e82bc9f8f195c1d786989f8b07840604fc384aa16e27e0c09b074e14a4045847b004a184c060869102be18c40cc81b726d93e067768f6d1f01278e7dc89e29f7f19ec3f687910f46130491180ef02ae066a7dec61d0ced3ee67dc843108f53ee62c98f79883611ea745c5290fda1fd43c887b524b5278e04d83a708d63a2c7bc89e30bd23ee45de8bad093a14a47a987a50f461e4c3d8925a93c73de47dc846b178e0e9c2948bb11ea63df43d180ef0f62278a3dcc52901161ee40af80c09f7322fc1d385291dda3db49664f799ef22e9a4b1c5650c9a258a7dbc41b081a164a7dac64b1f223d4a7d8c3052316435a7d2c3a9075e4dc46174f9d875e435c86d86989f3715ac2da4f9986963e5e0dd80e502dd3e3e1d78b589f1b19ec743c7ed0e961e447434f8ba63a13027c3c20b083e165a3b2caad14aa2a3c1d483cd14820c143289071260e1d943f684cf0f46396c9114f85a2be19f27b7c74d21ad1d963b2867b0fda1fdc3d1876921be3dba7c0c47b004a4b327bfc1d503013df69358f529ef317a45d14f778bd22ef27b8cf71190d3dce1e5834a9ee32abc68083ed1a510a9e13c82a704ed3dbe547906b15093d862988535199d3d7e2f48c7c9eab3dac3f64f53893a4d0a779c64b1de5261607a89849e9b00cc18d8f3b896a18fa798d02b09853cb624e9343219a12fa795c53122213c2e2f48b7a9df714f46894eb587521ffa738c5310ffd142e17e850a9b333cc46aa498583aa435c95883e28eef14c49c5450b802a11ec206841b0b260e6400a847b1e5639c420c8025214a022c7af850b09ee0a040609349036a46649b6450b855611ec00e820b07323cac017811d081a106c012805b0502429404580c108fe3db43bb89851b3217a428585e908f600bc00e811d1d6a29cc66f8cf703aa14c477d8fa502ee3d3275ac46b0bd2022c140847b004a030420690a51e160ea41e58eb51e5a2a2c5518f5514793cb60ea80f51e9e4b747a58f4908b63302785c28505024db49b881c706063cb26cccf2f1b5e36641d483cb1e76293452b8a5914a23d845234d99850a0a049b88f3b0bd229424c2c3991eda3c2c4c28ceb1532352c65b80f5084a3a7a4c2c3991eda36641d483cb130a340467f8ce119e63d846494985930a3d4c5478aad1542299c7b0c5310b8a1ffa7a9c1d501ea4b747a68f318a62350a6ccc3991eda0a14140936d26e2071c31886370d22184c2da825b1b3234045fd8ce11e6233e26ccc9851b322a3c5208aa71e6314c41d790029b3305146c8477788fe0e64795805b1ec2016c045828108f6009406083991eda39bc771808b050211ec01280c108361064852846b1e620e148f987770c7e3d4c6cc4f31850a0a049b69371038e0c0c08f8f309edb0f447764f61971a2e9c5158b6d17622ee424e81d50ab22dfc3d8842524b13d7e1cc848105793d6e83b8e4c9eab127483890c926853d4e78f81d50bd2) (q (ReplayFast.packedGroup 6 0x165c16e84830522066401193489f1f18ec854483b90761a0a7c5cbc50bd62b1a6d3c3130b9b19bc1a643ed802a1484899864323860fb42e692d315d1173600a85212266190c8e192c31f1e0fb496385cd1b4e148432191c309e603d49268f8b0bd63dc462f4f8b8bd62f626d3c5eb1909173607a80150a42190c8e18aef15e213cc572924d0936195429a910715961e3c18285cc87db3e3c07a80150a424b0c89983ed1b4e3e2c95186bb1f3a1aec2f591cf18353e7632b83af21ae3e743a585ef0ec6442430d52a38bd635527c5cb3509e603d49268b1915aa3dc624d8f8b21ad369e07a80150a4207547b78da71ee203d40ea8f6f0bd6429c279924d18113dc62f592c1185d369e2908f7103aa03d429090a725460da40ab8da6a54749345684f71a5822b721f6c64323864a8c1f685eb1ada13cc0b88f7087db2d2c1f684f316453e3e00a85212266190c8e192b1002a4b0c95992e5259e07542f58bc5249a3e3c4f484f317354b965638abf03aa493455983af13d213cc55d52d38bd631ca963cc870bd62bca961d0fd002a1484899864323864ac495992c3258e4b3e2f58bb0a58f005429092c30cea07547ec85eb25822d62961c6750a422afc0ea8fd915664b061899276a5672b242f58bc6a5632ad42f58b6ca547355c2f58b368a270c4c3218512a1ef15ac33790f68a2715ac9e0866f2152144c31f52778c8613dc258934b0ce24c428b6d16d24bf17a493b516da4b62a82899d13322da148400a925f254649dc1cd893f254f17b45a352a39ac22a841cd893ea4bf44cc8b68521002a17a492d839b127e490219ecfc7067a0c8c1ee915d24b317dc2fa80d103e944ce8b6801524b2497c899526f942a17b455051338a4249bc8999276a50f084c817d02f20e149de2f68a14a4df358c5508d4b0c960e6c0b28e470cf6145c68d87eb0c7a14d483b838d075244428a9c30522a549b62f58aeaa4bf49648b6801524bd49ae8ad92658bd2496a92fc5e90a42496c899c1651c52145c31e839b071a0b741488023269244cc0cb525b8bd6284292cc01523ca45ce00a91bea2b70e6c0b2915aa2db005490191730a4243f492c916d01ea496c2f68b4915b63dbc0ea8b32a4b7358c6118f6f03aa352a8b6d25b0bda2d1c8b68aeea4b735848b68c78a4b349642f6924d168d49666b0924d8d76473a906c7f1241948860468180a2e7005490192210bd2493407a85210bd62cfc56b91731ede0754597524d8bd249342f591cf1679493635d92418bd62cf2910c015243f43f4901520d86b20d22903c5eb165d480e8df91e5958a17b45dc51e383920f8a8efc63d0725473e332836186c21a0a8dfc5e9237b17ac56051998cbe1aaa8c7cab90bd62e328c5d0d715ad4626109917d860a0c82714c523073638a28bcc41926b945de10593c0a2e72bac59e916d872a04ea8afc68304c6186a8adc517228b18bc3485141872a0c4c1db838ca26703bc7c651219a9644762f68b32a1e30c14878457d8ea61da41cc81d507c20f8c18182e70afa0c82886c5bf26a143f607a8f8ca1ef09542dd4f8da6423e32842c2fd21093dbe1d78f6e87c31c6c3b481d5073242841c58157075248ac1f0808d05ce0ae22bec20b0569106e20d857ca1eb03d49908f0aa1e3082c19050cf83aa3f6a866c4b902da145a864c3052651390631b8e40a1770f3433586aea16f43f426150b383aa429e29a90f6a11f0c4c95e4f8f9f1e2f1a842c229056941f60b791de9c3f387c357506197e60ebc6724015802a0e642409312a0b70c4c1e5838aa0b3192c3298d5ca0af17a46a65055871606f40b7503f873240fa829d253205a088415a503f890247ac15c502f860a457a816d253006640ae04c82b8a043494c15a82b901320864019500b81ea49ba803c41908f53f7e79b80149f4b19a431f4ebb873e3aea79bc82900b61494012900b07320a1404d8d0b011641bc799c10d09993c2e7aa867a9de704140194d0b81161034265803302c2066a02dc8291a16016a68ad10d0cf9342e142808b004a402c8378525086a13340808d1480b70a140458829004a402c83785251052342c02d864507321a4435b900b127e3bcc27880251e1600bc23d4f1f82024692785c46b0bd23c2c14282810a4a191404580330836103426680ef029204f40a680c1038e0f2c1c2863f0c923c7c33d87ed0e961e8c1918305181e305c8358c049e3f36bc6a68aa31a763cdc63d4f0b94523c7c5b44ef39052402c2928399127e191434886b700b6342c1428281004a022c2358f0b1f4a3bcc0a48141099a1034019831b01d93bce292805b0c8a0e6434886b709e200942358f331de611ec14085250c8a022c235841b081a1334077813d0182071c1e583a9070a18fc324867b0fda1fdc3a587a30ed20c8c1828c1b20d6437c5424ef39882321c6398c790b8a192c33b87ed0f4613c47794f33850a0a046568c6b1a8a34e42e2864b0cf21fdc3b48f3307520ebc9b88c109f4b2ab46428d431ada35540ea8fa50a62154c3d887af0f4641dc9a18f5f8c3e1a6a799cc6b1a62437c5474f0b96da2f1c5e28bb114562e9c5dc864b0a62075478585c51e53154c85986769a170a1441480250116402c8378d0a9de731ac8358c5e9a17401c414900b070e0e640128f330d86149449f8eed1a1611ac2f4815709e23ca46968d4d1a22) (ReplayFast.packedGroup 6 0x1a4459c85ef24d615943268dad163526b60ea864b121f19ec422c7f510331ed42ac457d8afa11cc00a851f0956145c0b58157219a212c79b88190bd231ea40cd057273e022c2f481d507322754929902d05720c64046838b24560ea438c90ec8afb11cc00a851f0956145c0b590cd10963cdc40c857d073217a442248bf86260f241c548458116243c810457d8a3e11cc255851702d64334425808b117e15f42f483990116211481048bf8bd20e6404589ad204115f628f864524a21adc1cc84ab0a2e05ac866857d0fee17a487d89db204120662398399011620644519020903311cc1cc808b117e206481048bf9dc6147c32292510d6e022c0ea8f77117e17a47ec8b56917f0e64189838b079222fc06052a783aa4cfa940c51f0956015c19ec0530999005619e8fb9002949f6912926f8a621e94402927310a344440ab927c802b0054428525b89422c1a368c6d10cf145ce2f58b12a29f42d48b44f6d86260e4a776c3af2021207e17391e2802b0cf47dc926f0d6e0cf4012808b002a4d7440f4765a29e2bba00ac33d24de45cc00a91e51dda4a9c19e926f24b645cc35b801523ca0094235847b274a00c43068291275a13dc33486af1f1a03d43b28a989ddb00940458d6121fa2a841cd85291dda3db41e780c0a4b70cf400a9280a31743f45285173a6d249bc35b90bb1c7200548b9864126c213cc8df85e924b617ac07a8b1b0936462a8b9d173067a49bc00a802508f600c49d2860d05224eb42f492b324b54eb635b839b26c214a470f86311eda4b629d2c025011646bc9aec3cf25e54a0635b8395077a1ac470f860d26ba11ea937d26f067a00547dc846b266e4e9489092811ea54e9659485ed1a714c7e21284bea4df4c7c937833d002a3ee435d864126c249929cfc5e915454e7602b843aa63f0cf47dc931ea73317ac50653978bd62cd29c2c5eb15794dd62f886530d2d4da619e8fb8a2170c143f0910aa63f005419e846b263e4dd49b4537d8bd62bc29bad34f1f6a17a490353718bd62caa9b4c5e926c717ac59352e785fa4d02937c33d1f720054937833d25cd4d760188290a5cf479407a846b25ce4cda7b7c1d51edd4d565a385ed1ac14b9e97385ed16523df459953379ac617b45a452e79a723df46a5526f867a3ee400a926f067a4cdc07a85e908d64b9a9a7c5e924814cde00a931f8bd24c4e2f58b3ea6230c4c1c8905b02dd4b9e2f58b271efa2cba83ec16f20f949be19e80151f7246fa83ed07d071d456e2698ed89f634c7c262437d8a6a1a5a19ec521067a1adc924860d06fa204c0458e9d018136b622385c324dd214600a86f2902705ac1e885170c6a1aba1bec33d0a42492430685ef0d6e456c85d8e39002a022c7d886430d2249ac4098dad06fa2a144288aa71482299c22392e726222ab2973c3050b864b9c7c2855b041616521bec6b70c861a4493590bb06fa03d487e8c2f1ee2349a6d6c6b7217638e45bf8b9b11922d645df849b088e4c445e2911325ce1fb42ad87911b59218620f85929027218429086b70c861a44935915b217638e4866847301164c4c2f58812a4df49bc33d47c18f821faa409c8131426280c50585650cb60c1424d86cb0e9245f41059278a627148435b86430d2249ac85d837d0bd64c4a1bec0f50d6e190c348881f06fa145c31c85950b26082c20f8e9ea62703d498990d70ea21d4c3cb87f7220e41c4590531381ea3e3456e48618a421adc321869124d6492430685ef011617ac35b90bb1c7221845618ab3156e2aec2b2844725ce4c4456352e78cb641c42e1926f8fe61f142d4526b8cd2255c1be86ae9f63148419e86b722b600547d8926f0a421adc935523f839248fa7d8c33d002a480c97385210d6e42ec0459313266e207c49f837d0a2e126407a8e390bda2d0456d855d0cb63ec299bc0f50bda3e345a353138a42492430686b721fa273c6b09311903e4bce1e880c0a5cf148435b92e7103e24fc1be851709324bca936c5e924d94bce35b90bb1c7203d42f485eb2317462c59c8ad70e921594977c3050cb61b2a973c5e92565492635b91af0d5618d43159248a56743f49204f9d8bda2b1219ec33d0a423e7400a90cd0c8611cc0458e9d256649e2972c5eb1a014b4e62892cf8bd62b8a961c5eb19fd4ace23e85930c7218ec319822f240949e62cc8595087249e2884c3a9221144ce62685ed15c53e7600a833d0de71bcc7ce85ed19e53e762f586f3961a0fb62f48b10867b00548998f9d0a420fb432191c30de600548998f9d07da0cf495980151f3a13cc92692c3141e4b1e2f58a98a5874b0c2f58a8525822902961ca0b14064b0629a8e4d2563201c93bc7b52555144e50385eb14cd0cf6958801522663e741f692b30a420cf455683698bd6285a19ec64b0cf61fb43fa87f70e961ed43b48513067a17ac54c92ab150a0da41c0927725850cf6325867b0fee1da43fa87b50fd61d5483b87ed0e96285440a8a0f2556282c1b4838124ee0cf2289c64b0cf61fdc3b487f50f6a1fb43a592c10bd62a649558a850a264b0e52083af22fa0a7c1ee52c18c9619ec3fb87690fea1ed43f5875520ee1fb43a58a15102a283c9558a0b0a260cf65018305075e0cf47ec45138a264d2a959ca190bd62aba958d13307da00547ce92a3940217ac5154f9d873614840b28e290a2e18e431e90a9071a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f761178598a76315c42b793b0a7b7150472348b191624f661cd93d78a524ea29eac4310b2d2fe6328864d17f14f16294801d012e10e49be4f8f860a194419d48b1a78a3e3c45885290736121c90253d18c7615c46855205833605240cc48b1a78a3e3c21c8431010e05940af81610a9a22c410e93d1276122c693c88b10b2945ce8b98cfe9f1f0e6c7c78e5f02ca057c2a68161010e14a432180150916025c2c985990c7218ec31988b124094f4e2a79211816e48429e8c945012617ac43a401f810e007c9dc53cfa75a0e2a9e6c02304120a2c06053cb810e00a468553c98c9619443268c2ca78b13dc72fc4351cbd4f0e8b8852d24e9397e1cd85272752397a9aac5511df2140a72fc39b1cbe12ac98c884b02ca48449aa854ea777401c5d5852d173d401e29a85311725397e27885491cbd278e8b489e29cbf149c72f805b0232401c26653b9871a0e3c04493aca76f021c044838ea76b12a47d253b187364eb401981611a154eb618c831b00654e96043808503354e7e33d93978ca2193c5e75363871e0e34044863726c53906720935ca7130ef41fa537d88f6122a9b4c2d305214d8e35c83bd21820e3c16f86aca6bf0c4c1e6866b1e6e0d422edc38b0bb618fa9aec6b9077a1aba9aac4e1269e342c31d8592a69f190c18c85710c7d4c4612f8682a5ef14b493a906aa56713c4686527d8cde09542b585b6a20312643139100a4df14d462b4e5f8a4e0e6c24585930b3218e431d8e5f215149ae9c486989f1f164c7c78598a49314f49d1523ba12e16ea908c0bf038a4302906c64326c1440688084cca333082c8a6512182ae1412889c3b7255a19c490650ed81de42160e48196a0af0c4c1e6838ca07f0c4c1e6838a9eb71d8c1f14f218e963abe14f917c9d1b13543ce87a49a2b1ad48cc47658c96194461843799a2a0c9a02dce8d004a005402d88a30a4a191423587650d6e49449b0869106f23c8489043798d6e0de23b2c0151d5e3a34012801500b613d47ad933726aa228c890864b0eca19ec3fa87b5207e17b45948fb9142940fe69c8aa11f7314c487c4f219e4217b45778b29142a3c3c58f4f5ba66e13d49aa839b114611ac890864b1eb617b45778b290a6219ec3f587ef20ee49bc726831315b53d6e3258d3918f23ee429883130cf6308c7ad87ea9f73192c93e8d389d1b3ee402dc05b09ea005212bc5ef0c35080621a859280b7009400a84ab0a3e145c4a2816b0116030402d860d2491016e00a851f0956145c01288a31096251412b847d099a03bc0ab8201268a3a3499b805b16da364c515405b80b6364c3b2502d8bda2bba02dcaa1142a016c5564e8da05a355a12bc51f0c8a022c746903e84030054255851f08fa13340128517128a022c0b580c108e6433432284f10222052c0a6813d00660c64145903f04ae19cc902820105f209c212bc25707920d1a816cd551762352c02d8b32a01b14c48064025802a13d401241cd875e4572012c0151d5e00940e6902ca0a7304c63683af1a8d40b67dc934ea04314c47264fdf8cde15dc31f4d178a7a14c468b4f378fe20e2a799c5eb15913abe79b85250c8a40fa740c3132622037c1c84e5f830e1332685c391071a0b741484025802a0094451c6450a4a470a02dc64b04263c2a012c5e9002a0734292805b0c8a009435b936124a2342a012c1cd00b6005472f80251e6e4b9a012c1cd00b6397c1cd80150a4a00942358e811f723ccc21b848311460c6475792069eef13c464e4f338736149423592071e6618f4757d0fb0fde49bc9b14e819f724c4a72fc0150a4a19146858f37207d342e7dc9264935b0c4c72f48a38736342a02dc5e9039a016a299c1d51d5d016e0b880150c8a1494299805b207d21b629e8d1090d718ec1c5457d87324212299c0150a4a191423585330d6e3ee434885eb24da2c9c59781d525ee2c6c1bcc66908f61abc1bc935e8a673ee4989864b0bd649b45938b2f03aa14c41b4d16b0cf5073600a86450a3e470c00a84ab0a3e145c23981cd0afa433404583691fd614ca1b4c84b26fa0da428f843509561334077851702ae364c9cb48298ae208742ca453382d60e647469052839b15f400a8435268a12ac28f84cd01de212c28b816b02ae022c2f589ad114620a45028ae110d621b45768ae92226170c3f687f30fea1c543a5877f0f6a05fc0bd90d7018a0734565934b15ca1544060853320ce0afc9084829802a12ac28f851708e605ac866808b073220a447f9052914711cc00a84ab0a3e145c0b590cd0116228c55a8fdf0732414a4d6c5eb002a12ac28f884b0a2e15f421a9345099a03bc0ab86451eee26b4810902d1d02284c5038a190aca19342f88dad09e2282a816c6b724761aba810c6330c924a4c7aac67b04163d52740c5eb1d02192c33d87ed0e2a1d2c74a90d706462cc457d8ad50c4a17c49a58dad16313a065828b37168a3a547409112935b0054255851f1096145c239816b219a1914045839924a220a435b90531d523a9404989ad12993dde2f58015086a4d144258f7714022adc2f58ac32226275455f4f77802a12ac28f851708e605ac866808b073220a4454905293ab0754422457d8bd215f44ea924093b719b431f49d58afa00544ea801510964992127c24f0aee08224ead26d0a3e19142f485eb15fa275459f89ad165d275635b8e392492) (ReplayFast.packedGroup 6 0x1e441f68321282e163422141598356056296ec8c7061a4b72a08c5c516bd503e27885daa81b149c26684830335212e336863f106b15d441a46a790961a9c2a0940c8b0719442c14fdf9fbe00caa06c645073612ac0b286a725f219c47d248c7918e4472a05c165071950267908fa4a7d314f458c53cd8a7a21429b1c42f0999231e4638ac50bd24f349b153e383ce1db29e6d3cd0a62192c1cd867b10a2127427883eca79b14c4325839b0bda2c7c9e5c4a126bf214433d535d893a21463f687eb0f4641dc4288500a5bb17a47ce48c7918e27c4a0b52298a4e470a908c35922ab1afc8aa5003a2ba400c40248c7918e4844a0b8f2187360594723838d1a16150c1e4802325b1231e9b188c7282e2b14325839b02ca148c1c683a90bda17a458f8aef0a6a3c842c487fe9e434b748768f0a918f231c9af8f21118e4d7434988c707360594291838d075217b455d8ab913d243b49144f21a422231c1cd8f210d4e50345d55211a6c61a4c9088fa5282d484690886a7282d48469b18693118e0054a0b4fa5873605947d28e46802b0e6c0b2852324d2484400a8518a6c73c84322887d280a4cda9afc6a726bb17b455e49f187364f2c0b290a91a160e443f889f08d4f05943534fa58a8649a2353c39b071a1914255884b27621a9c97c4f85843608ac01944038c960e6c0b2838d21520ea419780ef0cf61fb43f5879120ee130420191109e430d4c43e9336958b4fb443e941d16811f0e18286570f8527c61cd81650722081c1c683bb27991db61b891248bb7148c0b28353073618f418993b124ce146c980854327d2160605e92748a5f19c43b644e98d7e4d82201c52b0932499a1a9c87d0b02481c7c2858110fa0e6c2019363077a05940af852f06a6176c27486d516762c9c56b8ac11672273e24e85652215176ea09840289d30e6c9b1815f010e0ef435c85eb280a273c315924b0d590d4e1de86b90c8e0c3470b89f10fe207e4103909b065e0d4c0778ac50f2e1fd433d86490c9e1934328935d0d5a176c61084e918092b162609107093212747d28d068a5f21f42c0941888073e142c0887d073650642018b3b0a5e2b04a048b27093a2b1456b935f28152b16838910b0fda15942e887a316724f8c27f452f90fa0e6ca07830d07362b5c83887ed0f2214bc593849d098203bc1b5832a8a5f0c341cd816527b642a45628b1a88073e1443e858128320e6ca0394231e4217ac5dc89cd13a234e40e78c2326be50420e7c49d1f1a03cc07b865120e20c1488587ed0fee1d2c3c887a30ed214a48be8443053e083420183e307ba478c36381d7039e0eac0ab86f10a5e43aa790c39b02ca148c9ed90570bd62ee468d8c230c9e41c418287ed1e42478aa11c5eb18f1506658685eb19e550563f88274a81f0f3433594189f0b16049f6887d16832cf42f58d60958b0cbc07791068b03503c9ed839b07da501ca0e85ed0b022b14a0a849d0bd21b545a0935f0aba442c56d4581879a2b14a0a849d0bd22b6c182910b0b0a16047c24ac58bd22b12a10c6b70c1238e48ec861aa83f1dac372541b8bda506aa0ec5ed27da506e2f48b468d470b04351541986aa0d222c1c3050d9618a42c187eb0642162c33b510b8ca2442aa0bc5ed282b17a45945413877a0e6c335835b069150461cd905702ca502aa07c3ed280e4fb42f685e928122b145a38b1f2816193c24d8adb0cf60c143f6874b0fc216148be540d879a19ac1af8348a8171adc1cd90572176057c2a554098d6e4d84318940887db17b41f6540982ca0e6c9e590a907220e3468587f107a2081c9e654078c8e501635b9360a807430c3f55401a63a130a903d2071a9544762f4911c9e6f0ea41a0434986263cdc1a443418caa128429e83410d354ffe04b87e4a4eb148c0b2839b08e649d49d653378bd24cda989d3131ac54ff6182865d0f854fee0ab8196a7eb14ac4dac9b50d354f5e18d8d0a86c31aec3308360a7a7438422148df91be154a8d6c53123594f4672690db22f949be298926ea5f34be468553b182ca0e6c9e99266a4eb042404b819aa4532b244c18abaa10f1094221507ba2021f821b6c36d216122c6296855290fb0e6c43e8523116221f40b2839b061a342c0119086916324fc4584e5fa0f619ea43ec39b27ae21f270ec64f245127c61de8e1713e20a42704c56b1c3927c616f86b089d313a42dd46b18d7238242a586b0918f0dac46349b7896618fa44ec157260522062f58cea90fb21f49f688b1110226dc843488190fa4fb445890870bd6220243ec87d27da22c472f8e9d210d21f69f688b110fa22749d88cac913b22749d88cca913b4fe44f8908690fb4fb4458889d0bd621f4843489da4ea17ac44e9086a763024c843c39b061a4f440b093f527964ec42c985950862421a9fcc5310c9648943d28805260644440ab83a9136549d6298839b061a4f440ab927526054fde55b85eb16fd4fd608a8237065d4a1694290aca7e70dcc89253f186ee1a0a934c39124d20e329f7c653193d4fb61cd93eb8a5224fa9b1c3bd26c54fa61eb90c0a3c719ec99487f701de1da48f18196a10b055c842535f82664d7a3b6c35f22291b06360876d08594f9e29586aea7cb19a49ae53e18ca24f829f1c52b1c713e1e2ad8f86a7c3446c221415982b21c3c00953dfa16a19ea9e8d3d121521652981c49d2605)) (q (ReplayFast.packedGroup 6 0xc2c1ab832aa7131ae49c443538d6e0d4a4f8c09b13e13c861d28f20910f148c4434409873210220b1c52302c549ee1cb927aa26b017c89a53c780be4f1a704c6611c111fee2d387fb015d4bb60d1935e9eb701fc97642a185420a8c7ad5457853e3f6aa2ac575212d21361d1884ca8a7508436a545187461a42922d2450cf1513e1f982d9242d0f161e383c501814e261ca9388a89b14c4874492f925e512e1d3809b04523f42a24c0850116122aa23c0870116146a9eec34b04be0d42903d1bd240d49c6095834ca3bb10e49ee492f8a5200542b68593086a24bc23b8165236613da497c0150c8613a42b68593087210c400f8435083e20a48ee8feb01262534938892ea3bb10c421c839b0a5250cc9d6803301fa05841c89349032d007e1cd8087011202dc05c91dd003d50c69d6803301fa058425a9430a88b19bc12a923a886715bc2198592a88717ac4a254418c7618cc1a5543f82a2053c13b543d8e161b6aa1dc143068d130e24e84c2a87305340a58278a86f19bc2dd5305a75a4c12a1ac527021a4e92982c52720de4c1401951159a2e44546995433806605849dc44b389661072a18c12d01d950be1898f84936f19c44db542d9712110c5d0542b86164af2a14cfef1e4e0a6480f542788862b9aa12c4550a9a13b2a0ec433095a1332a0cc6030bc13cee3368f3aa02b021c04483909fcb1a240ce4e679cce405478a829d1fc91036045840ca82f15343c09413838a0e32a07c6890c3550368de934c925f3a740498443125d27462dc88932375058e0b189d0a69b12c49a65409a36a14629f1c0ef06f14f2e16982d90bc14ec602b8592a4f70c34195440d881a00ca3aec64b24f517fe2ff875f0eb94d7e06881228e9b1d3419045db8c7a18ec2ed4cd18d3643a46684137826e0d3299bc2e50c214a5632b9294a653134c9764735a2fa1cd494a5305820a0e6c96ec16101da05040cb525b8c964c1487d524182be0f2c0f0812f038d48a633791bd0c7d481e3388f3a8207040c01951e388862c92187c30f062200ca8dec3152379476e59b8b2d0a5a2c8a8dec3170065397e3258e5e8567192c159511d8c3e12fa88ac5351a1931d67b08c74a2272f642f88bd6a1db19c425a83170c7d4306250853d22093ed6295882e9f0b19c488a4f2182160cc26b1d29f09ed33463298c2a98eb334429e8cdc965331b42988c7495df1d644024ac581c2038c31f49f18a52122a4e8c4b90a2d273614483a7013608a415d46a58d4a18fa4c3c3b923b5231e18f84c2912719b42db4891812621d2443c1650a3521f65a1821317811a9e126834c8bb710749d645d187361db22c0d3c90ced158e1e686d486533e141944561875e0f72214c49d0936315a201c39b07a2057c1c64353879e183435641cf893a496a0acc5ed165500560ac887d240e21f49f681590ac2358400a86450a4e073c69c83530626308c328867b280a470c3f58d630ac631e21a9c87d02b2158400a835309e2346a1a9c87d02b2158400a81cf1a724fb46b0839b0c9e14b4250835326be358a1a9c8910029073e293887d27da05642b08d61073612ac0b2851b281a04645dc842913e21a9a00ac87d27da05642b08d6107360d4c6798d630c9600540e78c230626100c69c849d1651100e1898f20839f21f49f681590ac235841a98d6319e62cec4e689d10736073c00a887d27da05642b08d6106a6358c3258cf31676274c1cd81650a46391c2958403177240bc182829f0cf6478c2c089f118f1100e1868402802b21f49f681590ac235841a98d630c9633cc1cd8d1b093614d400a83130ba24d7c69c45d1802a0c4c2b0815910fa33cc68d849b06a6358c9f68d6107360594291838d075227a48768986802b21f49f681590ac235841a98d6319e62cec4e689d10736308c00a81cf9a724fe45dc81cf27c631e200ac56102b221f41a98d6319e64fb46b08523276218bc31e8403238600522c0c63d0a46059428d839b0fd641dc34d83a90b0243022b0c5610ba218c427445d18ba2191491485608ba3158446391130ac227c41a985db02b221f42e8887d02b2176c1a9856113e22bba2b0c5db02b221f44498ac5061a0c4c2b0888709e217462f591bf161a2b5c59f8b27093a1742443c313061a18f47da85270bd6221c4449005021a4d8c9d64fb5a37a17ac5868ad7167e2c6c593849b0ba33ed42e8910a958b2b142788ac51126176c0ac887d073650242f58b0d167e2c9c24e864b165314c49af4aef8bd62c3459f93f9164d2b1644985db02b221f41cd88c70d4e17ac59f8b1b164e46b432593ca918f224c2ed815910fa0e6c46385eb161a2cfc58d8b270936192c8d6935e918f21f40ac889307360594291838d075217ac5868b3f1636260c87689e891270d4c448c6452809176e43e815927da49022b0c63d281e4ec20acd11d118e17a40ac92dd283a10a429383130c6221f42b091c30eca19ec99b85ed0fd62ca45778adb0ac741dc8104561918e18c4a0244298a4e0c4c181863d0736059428d940d01de4ca432786510eca4f6c6044159918e0c4c56285e906a61d940b892dd0bb617b45948b49112622445888adb093a14c4885867b0ac2158c3f687eb0f221e8c83b844309824c0c888842901e605622edc8c70bb618c429191c28bb74b744638313158a17a41a987650606176c33d87ed0e96) (q (ReplayFast.packedGroup 6 0x27d48db93348ba73a0ca9292a50ba64c4448c89e5126238cc8e480b7010a02240438e6907260e3c8db80151b6e229c31e868f104e39142ca8593288e382c105841f0a963a7c27789028ba73a0ca928eb912624a942e989bb236e4cc24ddd1c9236e00522e9d1c902e239144dd85eb0ba607548db88848ba7022c0448e610ba639524ddc085010e382c4dd8e69236e075446588950542383275cce83239202e498886110d76186a4f2c0b91d064724308802904b6279475c53118d7616ea4f2c5a313c916ee2b586610b764c449e0552b84ea4f0412d5525aa565492733c0850112399aa95c089010e0e4c1c786370c761a24341826d0b2954a613093c0aa4b47244fa9335264f021404493269d075494741551387320ae2741ce832a2527b631b89ec9d071aec05c80b70112021c47183770d0618dc74155279d8e162c7695525a49a544e4ec80892a263d3c4f585c11295547e0448087079a3db24f2c0b9016e022404389e50c22548431d8e83901a0e4a4f2c0b90052096c0458e7f0112547c741859f0bc62792a91c78508dd548604580890bc9547e73a85d51d05076e0ba81daaa3b0bf415b4e97875e3a5aa8dc39f245d46de0448087236d4a9604480871d0b0e541c74e698112021c1cb92a49c27384c734829d1d09536e333857329b5546604380890725545e1bb90feaa2b4c2ca89c9f50bd2276275cceb90b4239f2a88c2251e41543e292843511ad54361cc950b050a4f3aa85c03302da4ee28e4c08901164722902c57104424a4a7bcc9f1240a3de41149292a40b026c1cc8165240954261d182250569541e18480f1064545d617285e08fa345d43e855058c86191ca828b7b0b7e2df2a82c6430c8e17142e18bb6aa0703440d78122a6731eec99c86250b1d5406288909283e707b40f98320848f07b412347438ca21d0c8be54ff8b1e189419051a1a3425232a7ec301189553ee14492aca9f307b41618244a9ef1b9c37c54f58aba4bbaa79c3af29dd53c602d8514a9df19449224a9b953603d467653018d16190c31686450112005c015808501164c042f2843b26f953b6025913ca9d7190c322913ca9d3183430d54e78c160302a72c60b0c35538e3378350a89f181481cc6b52832186a7cacfff1f2a0cdc81c4e41837206cc7205389877a24c471983950d72513c9c454e18ae6183c2f054df88d6484a8ffc645074e47faa6ec4df2375143620c850d08f5536e30785b49c131ad47048d14a40f481c0194e2d88ee38b2a6cc6690a8e1abaa09c1bf2825535e2908514a99f017402f80631c853c7e255831302da3c7aa0ccd1523b238ca863c53127451dc620084710ee210b2158d0ad0936431a074c289071e0e2c31d80e9056217927a7c57328313bd6a678f4f1de953563a282eea9a7149c26651f586aa47d2a68c603242538960448e24a99f05e477a54cda066168c7fa54cb859a09229c3c5dd052138be24a8e2e9f43030c0384ef7a70e4cfa775ceeb02ee05cc77b4eeb9dd605e47d04f419e823b527cfcf3f02ea3d227a0cf4b02ea3d0277acef502e63ba27a7c1771f3d3d167a78edb02ea3d127d3c17902ee3e9aa64c9d91136084c468444580c6111437654c781ae048aa62c0d702b53b9e040807f1dcd530e2c894aaa98329ac530853114bd52fe2098458a97b1dec22594bb801600443fc54b9892e154219fc05f00c20cfa17dc39f05f60ad2a5bc5bf0b5952d638086c709464d7aa59c37122a952c623b921aa95f0b8c0fb46d38da642b2a56c6090b6917460f385d0a957015c11c54a98c761652846c36b2119528e187803301fe0caaa15c397065d42361168829211a1654196841100aa03fc01952fda5fa1a6a963c647285521062b985b6878307941e083f086b3293c4208a4f258e1fac83b87ed0e961a4c54d864b29460d6454a54a78bde4a6aa52c20b2939528e52783010d7e2a6c32592c70fd641dc30d85ef0d320ea4a4f94a18bda283aa4fc3010d7e0e7c1b883f286b31afc180949d0c36082c11685ef144e1a6419083a906b1527618086bf2782186c2ca856d0c220b8ca4dc37104e54b1e9638a9710822a6ca4e916886b30e5418283f306b228ea420c301072a2102963d49b141e1afc180861b0c064b1a756c395071e3ab41fb549b873e0beca4d8a9510822a6c8868a970d7e186c30185e9153121064208ea906e61af41f983fb036e46e430d549b85f60e7c11482b529362a6c8b485950ad62a5ca4ec5c314c1526e70c837306ba41b41395499873e0bfc35f83f6a92f015c20647358cae1cd2a4ac4fb1f55524e2d385a12085524614682810029523e0d98087018150f601c80d302e603240ad943d00e1523624684050891522e06981a102b552262b685e0a90f181430d54858c0a1782a40c64523fd454e328948122a54f9e1d493e6a2d745ac83a54838d6e1aba405c80b100548b631b863502ca499c1cd922ca903082c13a547f921e3aa22abc7f50f6a075c2ab547d81a2129426b547b82ca51e61cd838c8ff712540f687faa8ef11ac2ef547587524462a39c0f521ad51c624d84d4a8df14849ab546586e25192a36c0f5098951ae298935ca8d3082c1bc54678c7618cc1a6546580d201941808278a8c71adc9b254618c0a4a2aa2fc6bf05fe186a919c399246551761448e1691af235c2cb545ba46e0a2443554598746) (ReplayFast.packedGroup 6 0x43dc76a51b9807647da3eac2671d9d092e230812788aa102c7694009859216848dc8edc800f06b402f8337000e1bc43ea872b001a092a003c0070012049a851c2c12145449e8938070a41f0f9c72451f79d9e097c76341a5834a0b14376413f827e3b3a8adc801257d44de2d18edaa1ef475c8ad50f584de3b3a862c14f1c0d428e14a82ee9eeb02047ba509582a63b3a80cc47d1da53ebe03585a1259a3b2c0f88e37214644bc14a86d91d8e11f476992151c0e09b61368ece9f4701ac76d82c90c16485a7bdcf411d813db612f8ece9e8305147674f3d8cd61adc1e683970d5a18141a44f2585fa542277bcef51e793ae627284dd0c7d3ace0fb827a9d3f41c46134e978aba52da730c3991cc1295e6298a5701ea2dba748c6b729b125b642a896d01ea232a744c3ff25753a0e0a28d7e9cff015408e4dff8bae0aea387c1a9213a1c3c391812323ee056a6e9c1bd01d9373e6e785a10b4637fa6e7cdd30b3e373a73ec12901d939de02894ea9ceb1984420c603108139ae89c93c71ccf003c2244e61a14206f41c54e5585120ae2727c2fd1c97082c2044e438bda1094a134e3d8a9a229c0604e159c2a545a719c5ed15c1385640b8e149c374f2c303861a9c2b198c31a90950a9e06fca584e138caa4fba68ad0e1264925964b2844293ff17b4566496781ae44da498c4f30a91246600d88c5806210ea40bd30b0c0a513c68a852b11890b2640b893113fe472416489470b864c3443dc56b0c1238e433389190b69205e49889ff23920b2433a892f1282251c2e1930d2782082c116886512ce205c87a887a92cf4c3c2f590f512cd251e43b85eb128d384625489da9c1b02242f485ed112a3d3c44749d382323832498c2c913a6171404489311e9e17a44a349d393a60bae17e82ea93a7022444489311e9e17ac4e94e0f84aa09e2706c3a50a4e4e92498c2c9126224ec2e189ca9b6f18e431a94ac93ff0bf49934967811225b47a7896693cb022c0448087071e0e4c347863d0a3526ee11693c09283149421a94488baf005c01485d692630b242e285bf128120ee77b8e4c8baf0bf411c42c98bae0b2401584f1212d175e2eb883b059200ac71c8454907720ec164802b08a920ee164883b1233388c9a2483b907654542ebc2c90bae00aca90857308a9236e31c95208baf20ec2eb8521114f02dc04580872811175e4fa89c113fe02dc4d2854d12e2127429888a711b6246442d89710116009c00b8089010e39a41f2838f0722234408e88fb07520c0c07a865725fa175c7bd491990b6021401380170112021c7d78f1b02ee3d64734811c91b714a443848a7893a1a3c438d449083e431241dc02b059213cc84b480d810a022434482ba8bcf0e5480a45d385fa186a164ce6905910fae04580890bcd0b2616488270ba6226c1f585d32666226a1f5c5d3114d0b262e9880d05fa0b2405c80b7011602241f5808b0112021c1c9863b0bca21c2406c5d30592248c47d808b011220341cc889b11b60ebc4ff91ed1075236e2e9880d05920e6405c80b7011602241f5889b0116005c0448e67232221c2406d31b0ba6022404582c9017202dc043838f07d70f5c8f6887085930b242e9806d0172022401492a506e220341f5827904b64c247a78870901b0e5489245d391c620341bb80b9016e022404385d307ae0e4c1c786370d121a0a406c0b9016e0224043835d268e4a9431b865f1019174e33286830d120f96189901485933a0c2e991c907ca0b2404480871eda0c4ca8f9337281e0e422e9ce830592493417e85d2914f472441dc5eb13e9209e0448087062642821f2c2c921ee3a0a164ce8305920f94413826b2781209e1808827278209746db4827a7821b54134931111f6248c74b89fe87cb3a0c1648089010e0f9441383930d7618dc31d883a87cb02e41f280b707ae238c74188a70ba7472443843e59d060b242e98089010e4a941f283bd13760e42453c2fd0591174e04480870ba63aac31d90a08e731d2c8be45d384d609bc18085950c76472405c80b70112021c1c983d7216221c2164ce83239202e405b8089010e174c49882eb05921ce41de880d0c6e4d1c438d33513e91ce61758e69075202e405b83d711c602e4014825b010a022447d88d1113627ac32d83050d46082c136917d0e921d5419d85a320323c92351c15304e511b67d18f4085d70214044951285933a0c2e9893110e239a405c802904b60ea48e4932704ea082c35188fb11a2226c4f5865b060a45f4236874905d61d5498a82c88d47238c4f242c9810a11b41648e1b0b463842236ce910b4639da164d4cf011601ec04480870592168c73a8e7f1c9638f414b82c1091a483a164d4cf011602240438eb31d12393c73e8e43059207c414b81a901ae225413e86a30e7211b4387815c90e302e4014893104b6174c1d48e83010a022473489e5077a236c4538919060a196c993827510e2082c19087490eaa0cec2d18e891c360a5c74849e59262174c05c80b70112021c1eb880d1377279431b934713d524c62e98e830c8602e405b89bb1b6e4c9ca94893107ae4d14705c6bf090a4d5a498c3bd124621c4858825f126136de05c80b70112021c9bd89ed0cce20324ddce830ad6174c05c80b707b20f5c33394ac926302140448e131262383c14a8e1492630a5c14c8e6a8ba7174c413ce832392)))) (q (q (ReplayFast.packedGroup 6 0x40088ec90586425470380031db6168c22f80731dae02cc7658e37225e1b6401d40b3927a3892057c50902dd01de0d68f7a8023004416d8ecb05c63b7400081b9212a381c76d8f6d1d8e09fc85185d50e8a3b5c36e803b88fa4854769401180d23b6c00182c9018100067668edb05da000416480030b42168c76e8ed505b21f6a000d0951c0e0004033806900d63b0409f8ec91daa117c03b80af11e20cdc7688ecf04d23b1c0f6803b00e21b643b9912f0022091476e80b3241e113476c40af80024254703806b1daa117c0348ec9027e0ccc0578ec704d23b3a03bd0951c0e00040358ed508be01a47648067027e27b403b83330cde0d341348ec7015f091c01d912680ef3b3c000807700d601a42dc80bd0006483c1f38e3907ad01de84a8e0700d23b24033813f1d8226f47684001815e3b7416490951c0e000c12582671d9216e48cb80c11d96000416b80811c6e3b44395912f0db201dc84a8e0708c23b4c71187c91cca3b62133c2c900064652125c2ed015e3b7416490951c0e000c167919701823b2c0008e37225e1b641258ed5092a0012125d0951c0e092c84a8e0700e200f4093400588be0012057c2c9068900468978773015e004495d41c18ada165a09fc0c91d8a054476740019c0e06e476682d905aa0b4c76e8ec91d96168471b87310efa000476a81c1080a0ffc22440019c0e0324762813f1d8206e476682d51d920b5c768833705b23b742d082d31d9638dc89786d90e5a427405080350242133c000807508c21bb20e0c45f2575060e0d392e8814b3b1470380a5016202cc0e0806903063b247668ecf04ce3b4490783332255099e05280b100d2464c76441c188a6000c0e0826688a70b2476d4183800601a40358ec91daa1f5c2468ed11dae1aa43c092c903063b0a133cec51c0e3b34229826683071aa4058854f132e133c27c81830fb1114e17182e51d921f5c7684449a0323b5a1f7c5a70ef652ec227434580060702179c4cf212d0bc684e86df00e900260048eda85db3d6c76442cb866e090a136d36d0521099e00180c084934db43f8839283ff1aac31985de83830b640604123a78e112201ac3371116532a001c0351d9a000c87a8e06806b048c0018e0704da0b9c351400380063b6a006c03d223d000e0918ec9001a032476281b5036606dc7608ec31da20cdc3ea8e630e0a427400191230dbe1ff42cd94ca801b00340918ec9033e00d476a85a308be52f41668ed107de44a403b403583fe3b5c04181231d92070476c800d033e02ec05b8d8f0d9e3b74124917f00de3b4c01a92190816422c33684dd0b5e4eb431f424982463b24030819f0db24ba416186171d9907fe20981231d9207046ce91bb08a6166c23e8ed3007a118403886d9225e38dc76581ff214a05ac97541ff8ae617742db400d814a070476c848f1dae00342309018801b1f2476e80a503823b642498ed5001a1b642478ed700e200f480c41c182463b240cf81c3038a3b048c98ed0801b44bc38486fd0166048c76481c10b3638dc12282491d9600340ff8ec1066e3b440db81c51d8a3b643ec848f099e46ec76b41ff833e06ec0e18ec31db2123c76b84130bba479c23d41c18dfa02940918ec9033e070476881ff1db2070c8c98ec0838306dc0e081bd038a3b1476092c91db21f6424784cf297e3b5a0ffc48f1b3a3b5a091c5c9024606e606680cb218a3b12091d1b9033e02fc767826704be381c763805d230a06e43708ed90e8e048c76882c525d23b5c1658ec1036a3b141ed89a105e20bcc76582931dba07fc9c342cb9d9e099c0918ed1058a381c8c286e10e8e06e476c86dd00ba0d1412f8ec723721c2437e82cb1f5e3b7476281b30a764b241768991052a3b5483f8eca824746e437e8345033e07040de83ef1d824b2476a82cb02463b7487b8e508a77067c0da81b3036e1f547608ec325923b441d5812300fe057429d86f087df067c0e081bd038a3b0496483ef1db146e636c9185257d0bce16382f2a30b3b6c2e48345017e032c90a8077230a3b4c22f8ec71daa07dc2d992191dba139c1658ec0868b3db41a247fd80ea118422f8ed321163b521a2cec7068a17223eac1b5036646e21a2c7d51c0e00ec19980cb00de1b6437e91cd1d9e0d1476087fd23ed47360e081bd237346e476041b9838a06e48e647c9892a125c2488ed51db2537476b444d89a61132165c7c9036e0b2c76252bf8faa381a3e4c7d50f9201fc8fbcec3036647367d78ec48f93381c76882d11f5e3b140d981b91d863b6424b91cd00763b1c12e87c901963b328e6c1b91db2125c168805f033e447c06585c99eb63b32165c7d5038a3b6424b81bd1d8601fc0cf8e07019217241658edaa37344c47614faf9c0e03247688f5b1d9a1f9c3a28f6d0dba46147634f5b84c63b3a3e4c07f033e46e48c045c9a6523d6c76a42cb817e02ec70380a305960b441638ecb1da23b340ff9349038206f40e28ec51d823b0c9648ed904ba3b1c01d806f0ffa1b6437083330dfa1f2412d87d91322166c2678ed524323b4ca9384610b913d6e03f8f5b2302133c01e86eda4323b4a367c05d059e16840f8c7f90dda000c367400980d60b2406092cd057e0b8416b8ecb1d923b340f88009048a032c398875f239a17547d78ed6a1ef00a401191f70b6643da8fbc4cf006200a4011845921ef) (q (ReplayFast.packedGroup 6 0x1ef43fa8fbd0b1d0d1609a8bb91fbe2db45d881d514560d1435b91ff1f390d162788b9b0312406209acfdf16da2ec40ea8a2b031224bc5d88fdf16da0d145c681d5145604345bf8135173623244659453177e42543f590c31ef610d4a694f7b9762126425591050a5a2e9a1a2c1350312110209acf7b0f223f7c5b68bb103aa28ac0c488c9119613c45c690a3177e42543fa87b5218a1adc3348345174e110c20f93c50aa214ac09a86aaa18b2ec47ef8b6d03aa28ac0c4892ea1472ec47ef8b6d03aa28ac0c488c91196514c4974f7b83122f1446488cb0fda42545df94531ef542560c48bc50c9a19ea80bc12b02a93dd624d8e8a83131aec0c44b598a6a4e3a4abc51f1ee923c629890ee831319049b08b58826b14a49d485930c7218ec0c488f124ba0634076813524950626294818f0312255c4784ef3886a10cc2c986390ae2534c8028ef296b328ac5d88fdf16da13cc5cd90170cbe19945e38b59133b14d40e6899d21f1405e4718b9b202e2f1a815c38920564eb27efd0a3178a3f7c84a8bc7218a2d6432b929b0bde2ec4958837ca18b0d745e290a3a1462e9c5d8929b0bde42545e390c7100e1ed485ac5310aa1428e8518bb90c861afca375095a536232c4649453177e42d45cd8b7f08ae111c84a8bc50b860dc482150b59196232473250a5877a527a851c3711192232c7ce8edd9dba517a7efcfdf1735425632f9346878718241e1507f8a624e3a816d453177d3f962958fe4a0332ec45e290750fea49dc5e3501797621aec34191cf06ea2d649608b6c9fdb075441d4fe986be3fa27f2cbb11fca2f1a7f4c3a91d9d0d3e2f7834e9fcb42d487d4fdf8cc64d1a7e8c25904113ebe18187e09f470a141c84f998cd6415c18983cd1f313e1624e93250a0203bc9fd4f7ba1f62f1a7bac05b24ad3dce21a93449edb15742e085a89eb70e7c35f922e918b015c46282389e8303d40bd4f3980fa017406193bc9e4717a48164f2186ae528c08791029e0b15942f885aa8fa7069c3e94a5998aa03d452c4ef98c1e484a76ec39f22aa01cc8924edb84760b9c1394ed9851e0822170c2e104b53b5e0de83d6960317a45804ed582e64c92769d0e706753b461db8ecf86264a42766c5411d9714849a54ec989624a22463c791118e1f82763c1b10c7252c2762c8090d353b0e3a785e48ba71aec2e94ec18a6e453a732c3c51d22492a731c02d006249e421d4e2fa23a19ea711c48f25a9381e0cc804d032d363e029804f03352c5e905948c937b02dc0f4450b849a3e12071c0e30a1526868d19337071523c62c991ef0ade4df246fc30b258e3f7a3fed25d0466165a3eec0df02dd1f5e30287d58cd21adc35647c98a62237a3c0c5531df213fa3bdc53125ea140215dc5e509060aea39fd1151ab1056e2cf84d480830104062817525a2056a398c36b1e411cb62a481c50da91cae144951c8ddb149449f46e1a46a015c8f74231822a08c2367c2271fa11b2630286ac8d4712a425694448b931adc17c94e88b6b45f486d8fc68b5f04bc1898f728b4f181c060453b87460c3c1974509886e1b32196c30b06ae043c19644eb86160d5c94844dd9a0e17b458b44518aea11442da449586160d5c7c24453874608948fa429587320af2118c231000500360068f231e0a0a5478e444d80be018c79c44499a1214d469743ef837e152a1a5c6350c7a0d2a1a2d3db125d0bb629082d885b70a9439f832085b3191ca2842d789424f32169c3a5248509fe1448f4e84cf082c949424b821a534a123c5ed166d09160e2854e83e30a242f241b9806615ec14781b188ee179209fc03320de10bca6941278d0e027424540b38a4e025c21b848a814b0e6ca40407784524f02039c2e525bd00ee19b87dd0e06532a008c3a107ed0036006901705323fb2006c29d052e3fa2003c6871fc90016000935b000a41b400392128013150c933400789020002002d35b04c6510424085de80070c34a1540018076001476a806b0002004476482c3212a381c0dc805d0006001c76d82c901820b7c765808100121bc47ba86dd0b3648540934009800e001476a806b00063b6c16480c105ca01dc7684007800a3b5484a8e07000206e4039859b21163b4c01e93b3000a3b54039859b08aa0ff40038ed71dba000c035800d00124b3476585d5007611c2039c0071dae3b740028ed5000601ac0068009259a3b2c2ea80111d9200ec00082c30d9100360038ed7010601cc00080111d920b0c0dc80071dae020c84a8e0700ba00ec0028ed50b36422c0068ed280e700ec00080111d920b0c84a8e07037201740f840099da2000c0d681b11d823b648e584eb0daa153a003c0051daa36742cd8011000a3b540008edd00123b4401d8ec9058606e48dd84cf000e139c7604009800a3b5401d90951c0e000c004403b800a3b5403580030f923b7401d8ed9091e3b5c89d860b1b3900ee3e48edd1e823b040028ed5212a137c0528fa308ad001600280b11e8200ea002c0111d9244dc84a8e0700020b0c0dc80051db500ee00080111d920b0c84a8e0703723b04767803b0b3601cc76e8edb000a124c76c8151014901ce01d859b212a381c00080111d923b0416181b9000638bc24a83ef01263dd426784d31d963b642a792cd0da900ee00080111d920b0c84a8e070372017401d8edd0b4e12541b381f08077) (ReplayFast.packedGroup 6 0x26c7455311a0e22f9a987d24d17cd4b2e9658c8ea61b17b455b52fd8bd6332297accc125ab17b458152cb8bda2bd2930d24f24c21a42964c46b29a1498601186690d6e18143eb86ab038a11fc96691eca49f008c98586050d6e18ac31686c90d5652140e292caa2430e9c04d89f1033611ac89052478d6e0b6423f81fea2a74b24580c5ed1601447e09a8a6721fa3322871c8cd1f1904ee1d085290275419626f85b89fd7205c88f4f839f06483a7c2c5e9199107fe01186050d6e483c98581ff0bbe476431986c89f07008c335936523b21aaa754c0230ada11dc2f2828f129a1b8425c4e4987324b525f7c63b062639242f0494d804652c40b5928908ee148471e85a7051a178a4a4c02329624a2423b838723ae178a435c28910d607c2445cbef250e2c12096c31b025a222a4a2c36b213524f61cd90e2926f1b541bd8f4e8373008ca58816d0371237631f874f80461d3a454c0ff0653008c19445558aaa46c243ac3ef0bbd1bd6307935285a700f406490648207008c08a810283bf008c04d89c905ee14a40eed2a9291e066a05ec3ff0855008ea32802281430464169863d29a5024e2988f8480d7077c05081dc80d3126c31440678a3e493a032c39b0de9008e033835f00ce024c01183771291008e03388a90126237405e8065004601ac034822905fa54aa034c09311ba01a4032887522a52246105902e90eb019c448809311ba01ac1349235288501ae049893700d617b443a82fd11fe17a44a248ff9c961d0a035c09311fe01ac03480650b7e24f49c185b9129a17bc2da820b042609d417e887491530dac45449c9874e2722752c0a100e10da61b48e9da7ce4b5a340c3a9236102ee085927a80cf02ec47f92470d02019c089868101de3fac74e8ea924c2042c752892b83aa1562033d2470d0203bc05d8feb1152019c7c68e9c80cf23fc92380bb1fd63aa4340809300d6019c08684f11d4a24ac0ea916b1f06134c7e4524780ce01a497a83470752072447f80bb1fd6024c97e924712554bd60e480bb1fd6024c46e865128fd02ee9c680bd017642c41eb88ff216201ac034809311ba25341d786bb25ea1a0c33094cd12794bf6034942ea5eb01a40338f94a5d74e8431c9288a5bf0a3c1c852d585124a3c1c786310c760c4c0e286910d4248da968c4ab20e53ca629a8f28a59332fc2f58afca56b0c5c7d34e6587aa3a421e2ce65078a1f52736c3cd0d9100860178021256a39b48fa4a9d951229fc29e8a9ca4cf4eec9338ba0a58f3c9c0bc8fcea57f1afc30d52bb9a7614c46a64e6ba8da03d486241239cd6002c09149839a9a347467a89831ac94ac61cc838a9f7b193c7de5207a0de13326abc9b7240d34a66948d571ada38746a2529d8942312220cc08b08323c82946c63f097312e425b803288331064963527585ce392a143c57b050e178272ac3991ca9222e0b684b901d90b2e0d6833711160b2a5f2cbe51832111c6015267976a14f45ca486d90da353a92bc5310a5a32928f0c64523c1490e1ca838aa0f341c483c8fc6a45f412ca498ffe91b7236ca2352158ae63ae2037c039019201ba909c08105821bc278bc08100fa3c5a907c6b7290d482e1449488a3ef18dc31d85b6a3cf026c9be4b41a8362d028f2c43512bd1e7e250852d0f3d469618b91a4a39b15ec10451cb81ea4c928dcc6530a621a6a769ced307bd465698e93249f4f04cc1af929c9dfb1abc3da8efc9f231abc77ec52b21f13bbe7c890ea8e4b3e9c77e81731ddd085e3928216a327156c2cb512d83a644b28c2c077189945be11482fd0b32121c14a4f5f9ebe14028aac3df22de45a28a7c02f003a047289bcc390b8a319a895c5e90269202e34d80f5101544a610c8227006500d60d68034a24f2abc87e8d00a23f17a4649511d989e17c462850f7975a28a40ea8b68a1eb075453d50ef8bde174a797cf2f18e5439e20f895ea1b703d47b750c5a63a0c92851ccf7212b43f4552502d82ae4a3280cc4a10a7a13527f2c5e918093f7e32784a10a5a19dca0184d49ad335a46a14fbd8ca2192c6054fa58bd234b27d0d1151a8d3e7608081110065076e0d081da9e0b194c7824f7b834250f2165c2cd05953b9e0d1812486fb19541be4e118c8a3842074c39901d13a5e3268e9696ff2dfc36a4eb3891a4e42364c6b70d91114633684509d1314949b14cd186d654420fec1fd2985326601b8fa0978f05cca4543c186b60f0200fc02b003d2f1628f9256977f01f47734bb9873650ca5d8d11119a12e9e04592749737193c6d64b8da7b63e925bfd3832841039e00c80e6803f005c00f48138a8a204a012c5cb00491056205841509992db664c8cb10a6a329a515c3952771271e759827887df14441f741db818a076a0d4c1a9298d243e3be86e300dd232e0f283f0815f06fc06f818b015d2326288847a8f7b116c744475d8c6a271a0c4c5bf198904d60c48bc517621d7409a88c911961ef429585530f661fbc33d864d20591ef65d8875d03122f1409a8e39177e1934487475d8f7a2ec45e3875d0a6214845d347bd976206245e28fe5178e1d7429a8b9b0a622e9c25894f08ebb2f1c09a8bb10aa606243ae8bc4868b18d4a6b413596fe2ec41a28b8d026a2ee47ef8b6d03aa28ac0c48bc50f7a04d48f247bd884a17140e483a72552026c07782fd098a0af43ca87970416))) (q (ReplayFast.packedGroup 6 0xd3618b834d0cde095442080e7026a17a45cb434d869a0c5c8fb866f04aa2104073912aa3ef2ef4073c35501cd467662d908f8bd2317a1a6c25521f61fac86190770c96400c1be8535075217bc8fb834d0b7141466a785c51975110664b85c519ed0d3621e94e3023e136a18bc66f04aa21041a683170b8a4c5218bc35f04aa19bc18b844110820b24626864506ae503417e8273211e44a2707cf23281927b6255941a869b04bc1d4835f0cea19bc12a82c91c1e13dc0a5814300f20d344f691bd0a4a10521dfc3bf0181110633a8440825f0d7c12a866f059246741a391f7025e4c42707c2551c1e09dc173820b20a1508e0e280c0a47f48fc82f4587a0ea1fb43c88587215949c629e864f20ee430c9d1859f2031041e0838032862f0c5c93854218752400aa0dc64525024632a0cc1050045414682883dca81b508c575540386260194a3c92911a6e055c70e8d1881cf426c1158453072e191c18982c90cde09541a680e7065220d48fe9436a18b126c07a90c509810cb6115832ca7f746f46ab53ef8a6a0aca9edccf1279f2edc87e8a9ea79b0e64a2d49db81c6276a9e5c475024d4f1607794d2a77b261c98241dd8a5207729ddd0d7026908c61868231251e058499853b98bde082c2da53b3999217ac58153ad8c064a6a7f5c531060a51343ff8feb10053b569818ed521214e7e2f68b04a7234c746615389a3622f9a9c3cb6d0a6214f464d4199874e026c2948198a63b17a466551b18bd22faa890c0f5221d0d46294912083870c4c0e181bf04920d4276ecf9706a1078e47181e290eb18143eb86c9236218dc31988750719078e0f18395272124de2f68afe8aab0dc476e41e383c633049c885ed07322c0a0f1c6b703c64e2435b81e3014a4e441cc931d0bda2c045038afb0aaa24dc57f455583aa44343fa87f70f6a1da486f83a90aa94c769c883990d6e078c0528a6315fa17ac65f8cb303aa13c498e852b270d4e4635b91e103c54e3671c872d8e5a152a9c4cc3d0bda47841cc8ae0a70f32cc8b58c9c82fb05f428253838cd2150435752878bda2bda916c3712a35481e25094f48d6703b428480328d47199c30786b2843f082c351413f8736149c04d819b02c24e941188003043e04fa871d17d21ae082c07786a29fd71d2c2c4832096e705041a5481fa37a0d32351d2a9103e27221abc6390d45078e1ab83bd254a078c358c37326c9078e1ab83bd254a0f1427b401186020ef495286b900221ac40f1922d24961ab2358c3bd254a1ae400881e324961ac21b4d0e316f50d5e1ab8c8f1fd60d5c61a8c8f192a481c3fa87b5191a0da44958a5a86d30d5c6478c9527062dcc35b936106d218c4201933517be4a1c8178af504160bf44e4538386ae323c2f685e915ea491c6495207a0e244345ef856319210d5e9038357187a205c98ac5e91881481e1ab8c43240e2d7c98a90fd148d4c561ab8c3d188630ec35b839b26c20da43188c370806126c99a85ed15c24c549cf520786ae30f44268e3286af238c1ab40238046481a712c0231c494dfe011948ea51b008c94644b9804612e26abc0231aad10660118418a253008c8944f9d80463e72515c02314554d96011938880e7008c0394f2180463c82779c0231de540ae011902a9dbb008c76e519f8046467a761c0231d8514ee011853a8ffb008c3fe4e638046398a071c02301c520d601188349097008c42548df8046237a2d3c0230b4d0f1601183c4a277008c89d515b8046456a9b1c023292d04fe011813ea6b7008ca865229804648a29a9c0232a154976011925c9c7b008c71e4f4d80463d329a4c023283140e60119038a623008ca73530580464f3a846c02321194bce01194a2a497008c9254ead80463ab25dcc02317714b6601194309f8b008c7e245db8046176a96ac02326091036011840ca59b008ca0649878046261a187c023061d46f601191bc974f008c5d3527980464eb2930c0232771494e0119278a43b008c9a451978046465a90bc023259947b601192d89cbb008c72e51d98046494a8ebc023243946a60119216a23f008c8eb506f8046476280ac0232351030601180c08067008c0194cad804641ba1abc35709ee1adc6568cc106d217b42f48b03223e0e649304cad80460d5c27b866906a61adc65683690bd2447c98592f30d913bbe50390fd156d0da6011866906a61adc1cd93610c6240541b44cad804624ec5bd90fd14c64d843188369880603021abc6b70c8e0e5c348852126c213dc3348eef06ae4b549238f8486af13dc33483970c8e1adc9b086910a423bbc1ab85ed1602281c57d86c903aa0ea41e692d715990d5e33483970c8e1adc9b086910a423bbc7348293248e47b498887910bd24d6c65681d5264a03bc93d835717d619441b45311804619a41a987ed20e244349b18547018147b62f493529ddf33046598a63195207548f6852b21f23bbc3d981570fde415c98853638d6e38e485d8be8a3db1adc71c90bb197a2f9c3268368a143181435b9237051218ec31991ed21420fbc355535b95f6491c65b53538d6e4dfc503924714cd438687088b0a66b1adc1e690bb00ca152a426c30d06d62132999c313079a3e9a998c74f246d4ca645887b3244b193c9125327a49a2f82314c49b0cb21574314531d8c0a1adc8d886ab075219ac96b8be683bb008c04d81dca62b) (q (ReplayFast.packedGroup 6 0xf0461382fd21fa222c552474585921552097c783106a1ef487d87f70ed21fac3aa90770fda1d2c14984cf025e393483c84971fb215840d380cd058e0bbc3a2870104ae230445e913e84af435c9af9294825f20d417e878304ae1ef4626812f21f61fb43a5947314a2222e817820b13911ef61cc806516ae2fdc87e90fb147a1fb43a58f8d01de077c04d820b182e3f5474542578732095a3c1c83507320a4c2cd80650b8a095c87d87eb0fee41dc3b491b10f7a41e472684971fb2158406682c705de1d043c185e90bf91ef62e2806521f61fb43a5864b286204bc6209473060a157c52387e10932127489b83f7910e2e9c5c642578592517c3de82ff0d7e182c12b83f703cb0794060483591160b241b58647061a426c93d821b045603fc41a89da9117232c18b931300ca171444548cb9196166ca0193f927e9500e1d494a71cbd4fe62e28b00a7eb480c03293f52621232e2cd806527f2232c5808b7b27ea2f9a9fcc59b00ca1714465931124064fd687d87eb0eaa41dc3f6874b099e0c148178323281a3f1c7269295215e06bc9af870326d54c4656b85eb1845232e1b882c929660c04a0788cb26214f9e0a4814d07e94f7616480c0a79f2bd42e18b0ea6f719d427b529f9f8a067291dc56b26f6102c91d43d387a61834a3152098a8248227aacf550b3149c625c8514a4a708b48fa523f845e0874019516b8ade15c40835135998a17ac57f50ed8c8615b487650bda4ba164a7e9cd5b1b4f127424d8b930c4e127424d8e6b14f9356e88d84be992f299464890fd16f90f9e64b90fd14d5095e35f83a907ce095c72f49e98592246e019925d086710c42c942518b3210c492940658cea0194128843309ed1ef672982c90f37517c0398f5a896b14d487c44338592096621984350b7a164c2b88f9c84a313c403282590cea0b243de8431087246f4414852f06be00cc1289291096a422c3cd47bd826619c412c80650cea0b242cc85930c7218ec2b7852f27ba094422a879ba846358a12cc67500ca4d149e08da700ae15ac33782c909ee10cc91d82590f79161e63b85c31879039e2e2891a80cb161c03289e90d6e039c0f185c50b86356c3cd91ff0bd62ce23cdc0650cea1e6c27b458780ca161c0738fd31f0635227e9c58700ca039c7e98f83153d3f4e03285871fa6078c33586b701ce170c3cd90b31a3127a635b82c913d142ce83a87f50fee1ed43b484a49fa748442c3806501ce31dc7c1c5c303c53c862f58d5a93d318147c1479b8b920b2473280c08b0f01942abc5c503c513ae85e90ec89b743f454144a5a1f24f9c86f40658b0e27a42c3806509d6170c661415b85fa1022032c15b1fa613c479084eb0b86161c64e85350c9a0ccc83a900327de1fac2ab83a907620ecc2fc859f218649c4032879b09b6266425291349fa7056c2788f2109d6161c19985c3193a14d4326907520064fbc3f587f50aae0ec41d985f90b3e430c3da879b09b643e4252884722693c8627585c30b0e48920adc58702b627a627585c31965056e2c384eb0b86330c2c38f2109d64f3c0ad8cd313d241d480187eb075249c485949e98a6a45ac53944d7936649ec0ab8fd282b713ac2e1858702b638ec5bd864d1f1a19ec07787f70ed2135c80693de89af48fc032415b86be13ac326858724220ccc94f93f50a6a056c51490f721f227a43d887b30f5e0ecc3c8879d20ee135a9fac4eb0b86161c64e529fa1fa4a7c54053cf8b8648969088c3c82b7126c29a864d24f603bc9129107100a1e3c1be90c302b54a7e29a849b28b64fba790c4eb0b86161c7908cb2a167019466f4f21862613ac2e1858701ce0b241af942f2522330c12683a91e422deca82927b08a60cb407f8afd1aae17ac3a78cbe9e43323c18e8369223214ac2988e47195113ae2c380e71abe352490884eb1a3214d463b835f20ea400c3fa83a90f6a500c87c8a9e89d713c42c380e70626357c3258d49242231dc1648cf1279e2edc1aa909b24f60e5c115821b01de4fe469b84b91c7613ac54f90b31a3113ae33886471c763c842758a9f23fa0ea40ea93f5253d4f3e18e93cf06be500c1d490032232346429585311c8e34da9a5c4b90a3945ae0ea916a8fb70bf414493408b5f17b458e458781ce16fc2e28cc706260d7c07385bf0b8a32d49088c3f21f61fd43da85870d0e1a242d78c9f0a6a400c87c83a914ca502c16b8caa8b5f4a441d491190a5614c49a58caa8b0f43ec3fa87b501ce16fc2e28cb5242230fc2d78c9f0a6a43e453280a50b0e32422d7c31306be039c2df85c5196a19d41648671285e4a442d7825107524464295853109e232ac25887db1ac5516e2cf879aa8ab0a241d492b0a4230e541db9210961b2b0487e8b0ca8a7330ca28c5c31abd513e4368d2c801312c400447bd8c8a32b491444d786fa441c24d90ad28fa135426b8121213e1ef2a21c285056951061e483cb018150f663790c718cd041e08d8106a86f153c0df851aa867431c66f40e79b4e039aa18cc350b8a3132a15c64b0a624f7aa08c6870c354c76173861a9b4f0954099835f1b4d04bea088b6881cf509c09780e68783171498e43bf8bd229da097c301059204bc1e083bea84f0954337941b8c1247de2db94550b713a3e5bc85c517590d365ba85c5172d0c5e5c185c51779039e18b834d0cde095442080e71d1d) (ReplayFast.packedGroup 6 0xa473140a193a60282435c39910d5330e0f18cc2886715bc2194e89895a3a22756c0db2969259e9528eac87030e0481548df8c8e237a387c0d70e1d06ae0d589669cc7006c73141a5819a06924f2c9e526a53c864a08ef28ffb38fc3fe4efba36e4d6a76bd3b726093a4661185ed15b53a3e8bb902e8d9f02643674e1794822a1455781cd153133e61e883cf23d90c3e94e8c46846f0dac187823686a3107c1a84cbda64a42448a59302846f4bcc016832884471a2415a40a182320284a6982370445325e2f89078915319ec7ed87ed05ce1c5491082bc8d830dac1cb88a924f515a624d85828acf194433d87ed0f22211c4218a731502325c24d90ad01ee03cc88585690ace1b0264bca73220e2a0263fcbf716ae30a687e8a3c974f0e6493446a1837a1a8259cd00d289d26ce4d98e1715b3057c56bd4910181151e2a39182958719443268c2093d305ac9a5493982d624d428c863d282524d60b5851a8fab0e640178019260a4984140873182ce03022dcc29106360f440b383928b0f1adca6c924b0fa9144e1e88e90889333cc87e8aa087f345b490f86f286d311242988efa866305b49eb432b860209ec13c81f705c64afa18bd02f16cd045632190b882070454115821b020504561d291fb066204541874103874a040c187832a86230c4456b85e915b50c462f585ed1845062618683972136062476b90a883130c341cb909b24620e2a0b4c395277901cea0883f900e60fea089cacf0bda2fda008c011031205a408980110622454a0b4c113002205a4188c065044b3c9411282fd20da0dac139416982d200440c4c2c923ba20a44f483112119039e1d392dc8023039c008811303122df42df8b7b23ca039c9fb818980220c5c8f280e70022044c1b48113031232fa1b4c1e3158616fca298cb30be24fbc7bb43178a260c5c32683688a27039c8a9431781ce044c89a40e78022044c0738316869b0e6c4ed43178b8a170c5db91e50b860d32073c0110226039c18b85c30b8a019433a8527074e276c61086510cf61fb43a585c30b8a019461082fd21e22722073c011062e044c8f285c30b8a01946108a9f01ce04bc289431782d2044c18b865106d3004421a85bd01de3d5218bc5c30e6105a62e185c5022616e2008c169062e0da433a888b0526044c03281e305fa004456c85bf197e24e449a8be728a61e0c2c34ad9998a2b0e2f48cbc86d30c5c0b4811306d232442df916f191d0da618b81690226325c2df916f06d11d1607a8fb082d30c5c2e185c5022605a4561874528962eda561c5c30b8a512c67847458cea1d14445c643125e1adc8414745874e170c2e2811300ca3084328867b0fda1d2c7c6917d01de082c0ef4011a8be00448d193408a271d142c34169862e044c8b78168862f0c5c9fb8015062e2e9c18b851300ca222a18bc5c302260d342e1811300ca2b0c00a83170ca2432407a8a130bd62a9a18bc015062d2b0e9e785eb19f1276e9d4892e8e63019439849d597d617ac5664513923e144c07a8ba6911743f451947bd98fe17ac5764731985217ac56c45b99e422ce21a6c1350bd62b0a18bd0fd147d05a62e185c527b5044e828831700ee0194089938902d244dc328867b0fd641dc1a681e3198632cc61e81cd19390d362f485891115088e1118cac862f4364089915284a708b4398412f93aa41c2089c9db00ee276c129822504a604bc089800284a705a42e289db0f7a04bc03291371f7a19ec3f687eb0e9641dc8c7820b062e3c2c07782530bde16e49d1834d0a56255a2dcd17d184d0d3672f93a3287a0ebc98e425384320b241138cad1d12094a18bc06516ae2da418b8e8f039a0d32129c2190592089c656909722523e7493c85b91cfa094c060518f93b60e640979313231d4c768068c16a627184c8f0518f85fa0e6415a8285057a50448c784ad262609ec2439392a627121c988c14b0999463e1648f9d0132121c011513789e204ba4edc9db21b315ac100812e9cfb059c73e50cf8bde4c724edc01513b6414686c812e93b705a43de85c500ca4c444ed8aeb14222cbc7f08b3e93b701942e2931113b62e345b490f71fb20c5a5c6c29f205d276e03285c5262219444ed8c7d20a2433c55249db8ca219ec3fb87690ac250320b4c8a3025f04bc03b816893771d243aa90ae82d304bc9e0822d025e4f044ed81690cea0b245bf820b125e01944dd8fbd171a3f4e5c8902f17fd2e3633d87f50f6a2e34817918e971b2f345fa8a35096a2fc24ddc2c9025e4f049a280570ad6190c3368829236105a609789bb0cea0b240978b7f125e4f049a281690d1220a45c680651f7a082c02b841f05923f4c21889e924f205b48544b8d90524c4a0b4c675059204bc5bf892f10524f04105934500ae107c1648b7f00ca4c4c5c685ef0c1605a47de867b0fda1e448569137181505a6159852b00b601947de81691fa54c4e16493c1268a015c2b586430cda46c62198f4ca26f356c817849b173d3f562f58134971b186c12e8b8c974f324c2f58af4971b48642dc49db825e4d143218e0a91972b3c2f58bfa82d320a416489e927ba12e40b4921a911740bc09a483581ea4c8a3c1c3af20f21e0c88c412fa6f604bc3dec2c916fd1e0e2fb8440825f20d4426812e888341c43fb876920f2125c7ec85610783069c8a4412f906a04bc220831700ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2832012c5210049129611684a48bef0754a7944a589e219d429d8651002219e43fb8769099e12943c185eb16164a9c58a44a5802219e43fb87690fea1ed433486b70bd628242528b0a804b48242a080248beb45bc16c45878ca219e43f6874b0e86435ca39820b01de4f042fa885f0b0d17d63a183050ca219e43fb87690fd61d5483b83af0ac245547e390af192e1f4c06685f70bea07b41b387f88b0f082c9e086510cf21fb43a59473060a2aac4b1849d0b0e2a4a536c399262e291a3c1c6510cf21fdc3b487eb0eaa41dc3f6874b1062288453d90d7075e15848aa8fc724b24a522c3c12d04a114ee1cd911285b3002405082d90ca2004433c87f50f6a00542f485eb24ca2cbc0ea8fd9167e19a435b842983aa3a7487c42d9909a0044050800905b20a4c32886790fee1da43f587550fda1d2c278853b0bd2161c2148651060a51cc19f88470f062a922c3c399128a291a29dc399128a194400886790fee1da42f48e9314e6075486f933f0752161c67b4429a1ee4cfc5de42d98ca219e43fb87690fda1d2c87185e9000f13c404d852907320fdc214864705b2042c734800723d626cc90e934088532e2c5d68fc117450026214822d001110a62148e0e865f08cc197853b14b718ec9ea453b846638fc197853b0c763ada214c84d00110fde25883f680130284008800909e2296c32886770fda1d2c2144a5b802a00268b78008844b14ac01285148013296c00880a10012089252dc4f10141002627880090bd231bc6338fc11899291e3348a2786a6144c060400987322514328800923b2272410586790fda1d2c2f4917d16d1251604480851bfe0ae219ac49d25dd02860508335144e291c116c22d1289291e4268651002219e43fa87b50bd217ac932892b165d289e19a8cd100290cd619a937a8acf29b453a844714b50d163218675280a24ba19ac345066a02840088f21086a4d1429286430ace17ac5138b991576325c9d78b9e944f10d49a285250c86194433c87f50f6a289c5238abf175e325c9d78bb4948f43e4933852d0d6e494455e4a27886a25040338101022242f2511d0f9205a3a522b3c6430ca219e43f59077144e288c0e68a2f0d6e17ac9288a00868b00443a1820b066a194433c87ed0e96436486b43358ca2004433c87f50f6a2e9c19a85e9175a43dc2ac4335974e291c32880a1002219e43fa87b50fd6430c83b87f30f8a17a41a290fd152a21245408567039a0cd45528b7f27b50d166738cd314e6073487c8cf70a5614b435b90b3004a0d1466f4ba78bd2291c0088ba7175a2e5c5c5849b1f7e46fa5d3c6510142004433c87f70ed21fb43a590e30029291e52380a1174e17a42f59265025e2cba5d3ca47014217a45d38a81025e34425d3c5e90ca2004433c87f50f6a2e9c5148bad21ee43e4994852b12ae2e8a5d3c5e905fa194433c87eb0eaa41dc3f6874b0e2a0c143a190d7067e082c0778e890a4a0a4c3228399275e4c6c15a82bd050a023404c8033195a49e41188ba702ae30ec4d787831a9d30ee0e6922b1549291e0508011002a406414987bd04161d0c2f488c1117a1e0c5de47bd821a077a214c5eb156a2814a398ae2861f10a418742258ca219e43f6874b0bd22da452894731899085e846822d295102860508651002219dc3f987eb0f8a430c10b8e7d044a40ac2f58ae315c21b4c19a841f268a1ef2112c217014208cc9e08224862f10d403342178142213493640a18142004418b8c3b0ca219dc3f590c30fe61f143f68791042e2d8c5af8b61215a0cd420f934516d5085e2bf86510cee1fac86187f30f8a1fb43a590d722fa082c02185eb2782291ca3980f1186a311c4808c4f0aca111c10b92ee948f291c5258a49066a294a61dc317094617ac21a895f1569128e00886510cee1fb43a590d721e245f210bc5ad09464bc40f98216862f0c5c00886510a4a17a47978c5b187a30ec4898b7f18fa14d49ef4c3b8ca219dc3f9877f18ee3c941d2c447083e118a18bce6f0bd2462c626425380620bf48948399288502860508011074a094c625801518b2194433b8c3b0fd6430c3f987c5066a01dc6384253874a190c00880a10cea094c2f58529062e2b949d7892e862f14a42f586510cee1fac86187f30f8a1fb43c88675093642b420f94491f7e2b844978b7f066a2bb2129c0110ca219dc3f68791062e1d2c89b825316c144de8be820b03be4b3a1d2cf2f0022194405086770fda44dc8bb83a50bd2313462d849b24da026c7c051778022194433b87ed0e9617a45b4917d24da082c0ef51378f220c5e077810b123e2d848838b62814344dc0869177086a543c050820b062d45de00886510cee1fd43da810d086a543c0508067041640bc5b28b6322d714b42a851379e5e004432886770fea1ed408685e9226e31f400a92a91cae07248488c66a26f406493651138a52276a878c20b21b303bca87507b8e960c1483d50c9a2262f7273ec22d1cf942e622e8ea0922b107c2cc43358936194419a42d585aa096a19ac56512c6111c2d6833512293c965b48c770aca3c92828c5ed15a140ae2f58ae4a0331adc8ff4f55886a1662792c7ed0e961fac88092ee9cfb4a4c4a0916b2a1d1b0618686c08fab009c3ea4231863639f20e1c3cb038504fe73482308233046409f41df874e077a010c3a50041398e32a901893a7) (ReplayFast.packedGroup 6 0x19aca4140078012001c60d80f114822f640ea8011108a19f2078c009000e306c33a80f117d614ec003800909e22fec0088c23020210940859407186245a43f687bb0f2217b498f8adb0c46077c105858e8203002400384f117f623dc00881351d223e345238fbf01de1d94313919903bd03c600380091812193c0088c1b0cee1fb43c887f517d603c45fd8ebd24ee308c9ec8c3081e3001c0048c09183604340788adb0bda3c8461140f18c9e004480c92a918620724794402585c61ab2003c0090022009400380f10bd621a410b40f19cfa0e8c197823301de042c07f810f0ffa107c33e87ed0f2213145e68bf5146a075445493c117f1001e004831101e2009400480110cfa1fd42f487b517aa305c5fb812d07460c74003809b1eea3f92012c15d02020024012821f0bd62b5210fcb5517ea0e6433a90fd222628ea012c101004a00242f58acf156643f41284025873204040ae8009002219f43fa87b504ce0d4416c8011001204040ae821f07320d4433e87eb20ee1fb43c8874b04ae43f47c6881d104203dc0798a33044a12fc20f8421268a28fc4b183070d8e1c3439b87871046004433e87f50f6a1fcc3e287ed0f961e8c3c88293004a28e465e8a471489009627c8025148a3b042f88f0508de1d6c166827d1dc1089624c8627093a0c8451c820b0a424f049d48a3f148a08949ba42578732099c1a8867d0fea1ed412b43518cea444a133c675169a2f3487e91131461087e080815d0012004433a8267043e2fd45aa8c0313ee222c51d42678bd600240808acf15662b444fb8251802a280a10fc67d0fea1ed410f825104ce0b664958a1a84cf09441338bf121fa28da133c251043e19f43fa87b50fda1e4412b90e72159095e4958a3484a319d4445421f969a2f345e790fd09363efc518415d82020024008867d0fda1fdc3a587690bd20c445ea8c1716ae31fc5fb8fbf1f1a189c077821f0641040600480f1128210d429280110bd605745aa8ad5240a0b64077810102220de492e826682bb0044004867d0fea1ed407885eb02ba2b2c790892b1405057600880090cfa1fd43da87ed0e2a250421a84f10a4a48140ae825105b203bc080811104ae49745a8946925250b662c388d684af193c4a0852501de040408884c924ba4a4c1058f0b14360754511932916a509463228009272e2f3c5e5934517ae15946d693af2191057621a85251ef103c600480110bd20c445ea8c1701e204be2788c0481e319f43fa87b501e204b64958a3c81e3026c08683a720321f9461381c925310026004822d025d002600480f1025e04d432880110cf20c1488780ef0fda1d2c8be820b002a05743c88257053e543c4b6812d28e614cc675412daa1e29dc2528a8f085209440968a8484af285487e950f1621057652a90fd2a1e3142097c12f0ca2057400886790fee1da43f6871501e2002412b82d91542352c0ea83df07520dac26b42d98ca2004433c87f50f6a17b48b6892b1665095e0788014825f0024078815d026a00443288743002a04bc5508b3b1a960a7c299412f8bda2ccc0978a1482bb383c078c84d0ca20024008815d0cf21fdc3b487ed0e2a04d43a1820b060a443c07884a304ae03d467590df0a660ea41738399057a023404c82d92455095e00483f7026a03c42518a7715320c14008865102ba443c07988530cf21fdc3b487f50f6a1fac3aa90770fda1e444b680ef0e86082c21484a5150a2a3c1a88aaf1f8e158494a8fd9058e52e40fa415d801204d41fb80f109460c1432880110bee2952078c00907ee17d43c18135060a194400885f50cf21fac3aa833f0fee1da43f687150e86443c021820b04ae03c407a896b19e633ac10781d521be14cc99f83a9075a0b9c6808399057a023404c922b02ae49841fe86c70e1a05749948a6d19ad095e32880110bea19e43f6874b026a2a8453b8305221e03cc3a1820f10a625b43f58755067e010c10583990b0a160c2b4849f05fa2a1436282b514da1bfc1408aaf0182067c12b478389e21e0c32880110cf21fd43da81350ff2346c6a581d521f222c429589571a711fe60088743041614943229251101a0c14328910f01de3a2433c87ed052619d410785850fc241ec21b92790ff20ea41d7936d1df6055c9d78d288ff30c1432880110cf21fac3aa833f0fee1da43a1910f0086437c1ef83dd1f1e4c1c4dc81d103960b0c75694d48f0714942788651002219e43f5864520ee4ebc70b45f5826a0c14328801114aa31e42fa85f7a24231422fac4f118be31cc32880110a4a191433c87ed0e9645f4182910f01de3a242c2907b221610dc25093af18d6321ca108efa87ef0024328801107ee19e43f687f70e961da42fa90e3255204d40e494ef07520e9c29493a5136510a624d8429215917d6077810b2775161e11a802287ef00242c384f118a20e9c328801118e619dc04d8e8b093a0fdc63545878012317c1d380090ca2004463986770136161c7ba8c508b0f043408c81df112204d2252c49d27c210a6885841f23250d4633484b10a4204b4904934f08e600cc04c843900f2016216cc15726da296c93040a1a64a110c077835080130b6400480a10bea08b425286750a76004421485eb0b0e2afc50085f7159110a632886790fea1ed43f6874b0cd221ec35b85eb004a1e0ca398429157d1e0e5098a01139e)) (q (ReplayFast.packedGroup 6 0x1afc8b487ed0f222afc55b942b157a291c24c84ab263e2ae252dc6bf22d21fac5078a13140628042ae92ef285612645068a478a422904316935694834e8494485ef1f6928c60ea9154944714d453e48d78632235a4fbc7eb0fee41dc3b48699219e0f724f7c3131f4d27a618989cfa466442420449b381ea0c9c2c690b692db14ac1d486a292d7156ca3b482385f6208c75d496389d60042151c2a3030123de33a81890b8a514246fd1c91d51235e2bd8ed884a700a412941dd874e0772360c5770d8122a632293b4894715e425146b39d121aca169c05d05a521ee02f8eac90d34e9494f485f80064632426c38517dd0e0632a8b588343021c1c0404183420102422c395296503a614480e91c3d208e1de8281293239048eb481d86b60edc7ad4801a89a431c3fec3a90bde4f323fcc9ef21211f96043808b0a311036206927081db19ac73640eb87360c4c0b080fd025603ac07647dd8bde51da3e8c24d1db11e0e1cc83cd13ca3e6239dc443215a2e4c3408a7c868f1fc47cb83468d830c547e840e7a4f2149c65680330996039a34fd1e316151a0607a93211d0e19da336c0f5280251ca2a0c605291113ae1ca83bd10e90d261a493c1293a0c042e4882904b6526a15dc39905120aea26bc7d123d1114e0df80c0883319b47a6436d940e2b34a398ab686d70a3c1c180ed00650da60a2873a86ab3b749b6432da46a00420aec15d16650ca692e928c821f183ca4440ff81fe043c01943179cc205ba185c2f705ba122415c422b88ee1484a5885190c721a7c9d040f1862e03c210dcd4d1546075463d4107a1f20754295868107bd03768f780108043283c505906b1419000e0108e69072e0c34001845306aa09542e6910323ea037410d822b11be38ec20c878329a20daa081c5411c7102be29491e680430084926802106da02ba010c30b0c8e39a41cb830d0006114c92991f5043608ac0818d57020e00843a78b40820f39a41cb800323ea08ac10d8647061a040c6ab8355220619c49298453020e13ac1b5841b22b614840938690820f000c196810380060d542298e690c8e041c9b08103002a184c394410780060d542298f3d072e47d4115821b22060c34734810706d642a42c185210972037c194847306d1041e1cb800323ea0d54229821b2206041c27b4003909a0e5c32380af0d6e1a442909405061a39a426b800306d600c43604003861a0e5c73480030436160c3e0c5c901811e6e98580c08f0739a425c476599b233ec2238c948beb34748838cf48467111c11942e19dd63e7c000402584b60b8401245d5837e1aba185c30b06ca114c0039247015d0d2691a8006861717d42ea830b0eca39a41cb909b0436160c3c1867106920f261e480c08f071d942ea830b072e17d484d821b0b0649ec85480df1cd208ac0198f3d002a0dac290847309720da23b2c5f521aa1754196937a8e7f169c2f0432d865a39a401786c08e6f097430d4495805610eca24432d865a0c2c32384951cd209343a78d568bef00cc23c8ec28bab0d942ea45f586ca0d542eac00709af02bc1cb887507a239a41e780c0823709a49074107872e39a408d84d7020d161e441913e86d7342c2c187dc815f0dac0574583817e0a44264453b9b5e35b2270c52b0bde4baa1ebc38b07ae13261c581bd072110a68308c48882f0ebc6b240bb9502111c54f40af872e02ec057439d84b609ca11bc5e91acd051e2f48d42815f0d9442682371cd21b040a380ae8313331c66685bf1985051e186864723fa105c75c839d017e062439485b108ad02be11b8e690d820d940578147073b00bc18684c90a4212dc1b4c54f0a29051e93d814b015e39a436090d5109a0d9405f81890e52051c27b86610c2e271a116c3690851051e86a90ff09ed02be11b8e690d820d942c1884d015e18cc259841f0cc61924323927b0062038c017830d109613840a394d70991051e1b28e690d8200c411b927b01de426c105822d21aa21342c180bf13d2062439485ef0a760e740a385d5259514ee2c384c50f1e41dc2fa853b1ac917d634c869720a62ca42988fc71839161e676858719c614c4681439d8cee1fb43f587bb0f2241dc262839d19ce50cc67b439d8bda163c2ae8b0e846f39a4360802f109a0c342c18365046e11cc0c480bf099102be734927b0062038c186864722f220041ce8127282649a405786908bab170c2e28cf08b0f33b453c8c531a063fb45fe458384564b8a16ac27b05aa09da2b4c0071681147628b847f0a3914ee2f68b4a89af10bc9e591e0899305bc93440738d7e0c040398690894b450c69e44a388ea179224fc5eb1acd0da61b48d410a5a3492214c3691aa50fee88a873f1f4214b469543f783ce0fea1cec13d09d90d961808365073a1afc1fd814924f50eb630d82e523a2374c06043a388da471c22e8eeb00020e8c0ba8f3e87473d2422e8f4a86f315cc7084351805e10ea19bc6bf00e509f613e8e52865f14942454237811611d411b42d985b216842d1904485b33fe42cf9000859b17842f1808b0e9d09f6984879a84cf40dc7c983371ff9095e9c38b6d24ae32ea128c039006e0002119d06320ba175481142259a3a34ec29e8d64843f17a46ae421781de43920aec5e9165d04b682290010b46412a080c7c10cf103c6a878941086a1494a0e937d009e008c902809c8013) (q (ReplayFast.packedGroup 6 0x42608493fe8a7f11dc44344fd95ae1782270c52908ee38b40b2893923690fde1d0837107ed129e2ab8bb887af174401041cf8eb613843ff4021800600820c4c41f0b1d008601085c50afe078c0c48007039e180ca68827f0312001c2b993a1004217144e8823b1c6627fc328930d07ae4e7c18283af215e3b4c3ab81d50e96462457d43d794d6297c5238a60839f062401081cf0b7e1714164800716fa331c5f483af07ae32ac7f58cb487af296c49b41cf8b7e171461f41a19d1212ac28481b881d306841c740218312001c01081cf0d6e0e6407483d10b0d073e0108189000e15fc1eb81cf0c8a1494253839904fe25149e486790fd61fdc83b87690aaa0ea429f84fd21be1b44173840904161d0c51c8a45237228fa27ec02107ae073c2bf8189094e0e644a2853f000e191429285550752185427e8bdc8c2b1ffc278926e8a7f062400386450a4a15541d4827f279219e414484a3073214fc36882e708123954105804f0e8649e460f8c0d05ae13c460145558512128c1cc93cd24660e3c30a81a08a7f001c5e984fd9c9e1d0a253c0071ce619e43f587f720ee1da41cc828904fe251425184a7176a2dc451781d507c20f8c93c82e701323952253c0070512128c1cc8769094e13f42aa8a3103aa0f841d483e3071e0b9c0d044fd800e2d944008b4c894f14fc5b341cf87ae062401080070afe0e64144827f128a128c9e486790fda1fac3fa87f720ee1ed43b484fd039e2a84713874314b2082c214c72b139e026493c41cf83124f2433c87f50f6a1fac83b87ed0e960e6414981cf094e1a7c51890fd03aa4244214469f8fd641dc34f8a6f204228d234fc7eb20ee1fb43d18189000e1a7c298849d26ba18ec3ee469f94ea20e441e8a8d1f8e39342fd8440894f19e43fb87690fd61d5483b87ed0f221d2c25395070d3e26cc5fa895919d23f1c94a8e4d0ac24cfc2fd85f90a7a07d234fca7528e63372253c6790fda28ec5448a9714e21d0c2ae849d0b1a231a0e7c007039e129c29890c70ffa1ffa253c4a7189513f63d187910312001c13f93c9051215fc27e8bb517562dc45c88a2f178612741f0855d1f5d13f63b480070512128c1cc894504fe13f429f855507c21b3c93c455594364084512453f85262e8445b88b916aa2ebc7e38e4d0ac24cfc2fd85f90a7e452227ecb6716c22d9476a8a1c894f2f4ca398a4e87af06240108abb000d0de67e384e11c990bee2ae8b9a83cb0a241eb41cf98922f44a398a4c8043062400381e50622073c1bc85ed0a8e008417d867880430624003857f03c6129c2a387f70ed21fd43da87ed0f461fac0c480070622155434f8107141a280c50980211416157497784fd1c391a7e5658ae715da2b94182855d0f3d151e35b86050fae151c2c3c3cf0f35129e3fb87690fea1ed455a8a01020e2afa1bcc6b70dea4e3436a884d06f1073e0c4800703ca0c442bf81e30bda19f43f68791094e29043a186510afe078c33e87ed0f22129c302858d0b0a1a7c88585870e76073c58445878d6e19a4355852b27bd129e55c908715790c469858605274218e431989490d9107960c483110cf21fd43da81e50bda2cdc50c892b15e507960f28189062217b456d81890cf21fdc3b488ff0fea1ed43f5875520ee1fb43a58ab314f6389c3a183052a0e010c2c2820f0d960cfc25392951c9a15841d7933f1f8e28c40d78497058e03342c344a795ce21bc57490c72122129c7608feb05a21f4c8964ab395aa280c5658fb915a523fe55988ff14012b6e2928007114e12ac4a64a7b940a283c5068a01148f0ebc7f548ff956a4a9c55f4557851e3b5a0f2c1e503120c4433c87f70ed21fd43da87ed0f461e442f68557148e23fc5718b0b254e282247fceef11fe0ebc72148ff884a421c721869f146228322abc189000e1484453937b096225321f6c52b25d50c463258651062107962f683ed1591062600181e500220b2442a81e5031215fc2ab41899146079400885c50cea15fc47f93ad031123fe0f28011059223fc2e290fb0fda1fd42f685890e961e443d187b5148e45f455b48ff8d7e0e54290946f08ee18b449c8e1b0181079600181e485f7193c328905083cb17a40f2864505f6149442b41e585f629ec47f81e5214a449a55dc521114e296a550ca450d022ffa53dc2fb026a23fe984885585fe0a2472a84a3013205a217dc8a305f515565988ad51632481c59242fb83ca0bec42a85ed0aaa285242ac1e509d617b41f6c3ed14310bee09a84eb05f5155687e8b1087db43f458a43118bda2b7a17dc5ed159107962f4800311fe04d41f683110aaa1d0c10582fb26120e7c3b6828103c9155687e88a317f50fb647f831110aa1552188c00311fe45a43f6874b14f6228c2bf9203062251cc1f64a7b91fe497a3eed0c70fba4d0a52dc47703e221ac31c894891ff000c47f4a4794062b545678ed515a523fe9d688fe9483280c3408ace91ff291c52d86bf073e29048f082ff07b223fc53a942b06b21a045fa4a7597e643f451c4a5b8d7e0e7c52091e114b62e24a158b8694b71afc1cf8a4122d21fb43c887bb14b650ac8438b7894b70bfc5d28b770aba1094725858e9483434c317862d1481291e2f691690fda1d2c3258a5b14ea29ec3a1830528e616143f08499148e228c584942b1615291e35f8a4694f743f44518ace94eb) (ReplayFast.packedGroup 6 0x14c47be880508d629ba192c49d060a42fc3c987c3064a3e1c261496592ca513208ac529168604545fd488b9ace17ac2f48b431116357260dc00317812fee2f68d5c827f079491982e5027d2fe632d865318652fbe52180f517f92f8624e80f51e612f6600181348ff7131c21d46a7a41e00422cfc43d0b3e099413582d91fde3ffc3fd904a8b3f3a8c2cf8ea08d2b13e42a445ff806646f435343b585a2125c1da86950bfd2bde1058eda95df071490b492d853e0f8a3abd27d000d16fe29992c48b6f198434142bb8ada0aec0e0433b8cae0cec57790e88a671e443a589b2866f1d5c19b8533186e0ef449685b72932517c720924a8b6f16fc64e83370a6630dc1b9c3bd0d720c0441485c9241e0a444b343378a6630dc2df8c9d0c8624b4180949d041616dc5f0917d0ea61fdc1ca91c3066e0dcc8388ca28b6f14cc9088c368a6714cc57b85bf22de3272299c5330bd63282299c533194a18142db4a5d92921a922dbc533194a16fc64e892d20725224905923517b20d3452e45338b7e32742db8c9f0a6617bc2f88bd719412f6665185bf193a47bc21a90fd19152f5e945869988fa47ba299c5330b6a2f842db8e130d2616fc64e8699194624bc032882f14ba19e43f6874b064e03bc07a8c8b01e2237c12b46998a6616d499345338b6e384c10585330d3249ac40482e70ed20f7c5ec89c914ba075464d453387520ebc5f0853307b6493418986930b7e32742db8ca3125e0194417823514ba1fb438a8bd707322f6614f8af697af14ac2df8c9d063a0e340ab82571e82237c4ab8c8a8a670ebc5f085b71c261a4c2df8c9d249a328c497806514ba14cc64d4b6d86e609f2195d3f3029e0caa2dfcda30b6e15fc0f18ca51c26327c4968b6d194616fc2f68af702b6082c8a6874306062f84a20923296db15fc0f18ca516da30dc92686bb17c20ebc5eb8af7042616d4867901097af056c5d3d3b90ba52dd61d48a0296db24b45b68ca316e30dcc320839500e52db61eb85ed29f62bda3abc00316e916de3ab8c9d0b6e180c6d1475794c215ac75585b70c064f041059345083e2f8400a8a5d1ee6322c0018b75060a39aa2dbc5b729a21d5c5acc47d26891d5e2db8573193a48dc94345b780062dd42db8ca300221d5c6d18c9d24fa1d0c5f047579942082c9e087568b6f32842db87578bd232722dbcb59194a386461b866100062dd42b5807724fa16dc57b8be104760c1485787570e9645f41058213278232725acce0903c508d633c91690c9a331a110c235044200ca4e1c0d1138509461288070969b49e41c94b3989ee4e542a44b3380c6020c24686f08aeb2ccc59d8b390b3615d4a1a83a71c1915d631c85750aee286a59ccb39085e26b4a224b3b87ae001a59cc357200a149ca248645245210bc1254b3394020782252c4a51672347a598d36922c10d36a48839b27da022429480c1069a057c6c78b2f83f2000c11c41f1a51e18ec0f8491786e2245a352c3990c86296c2b6920b05123adc2518ed724f20b949478e6103ca41cc3524b298426000c5ad4b0f8fda1fac3d190770fb9124e37e877309a6124c7338990894b2ce42524aed88fe1a421a8c01906a12ba62c1816f1a150d2e06091a7036e0d2a56fc61726912b6e016801904712b5e7fc84931ff9262e032875a846700ac22c82c9011602244fa89eb131608cc4a54ad5a02e00ca565c52108fa5022511c53114452ace2908e7a954334548484a9789724a5a53dc6410d6a420a52fc8290c8615b452f491b9052477448d4a758ada0802537d2a1251529862b584332889297e1898a598b26165402b8d56903f01240a1881e867b08e4a55833c949f330c2988ca8948f2a945238bbc886310c421c91bc948f03d467b4a4588d63b0a520c28924660f841d4880922b928fe55680f519fd28c667d80f5155128be58980f5142d28760f18c44812b0c4c919928f05120f2c39f857902c21d3c89480950e550c5618a824d21324bec8e64801884a200250dd00525a920062238659215a0ac43ca852b0f8a20043554a03862648ca500c66f04aa21024ffc04f0139256632984470a6a0ac24a4c313079a48ca3ead4410fa924de129803291ff027419748c7851a0302443d289274206c4a5881bf1c4921d6a1d82768b9b09542e6484d82e645c241cc0530471142e18a850a900317bc7b644e189c200523e8c3130fa11f4e73283d301810f561ea80c080b301e402c46c3802e1252088c12b234a1b0c0aa40598132044421b80588f3f1adc30286c928461aaa3cdc63d1aad078601081e101360f5c00384fd85fa39520f0c02107ae001c0f082c90b8a16fc3cd893683c31e7c01083d7003e0e6c294800703c2181c30985a71f8a4d840af91871bd9078601083d7000e007c3cd872908aa13f423e81e10c721f4c125937a8fa713841cd86390c7618cc2bd941725b213b40a0810889fb0e6c29485df0bc652447e2861502121d3a0f0c6cf03c213f23cfc3d7000e008435b839b26c221d43188cf88f3715cc7a786030d9e52447e246cf873614a4367428385064d0239dc23903f2464237ac219044e5064894422b8456138229fc14b029e4aa2270c39b09c108ae294839b0456451429f46cf821218542ab469f9d42135c793422b82ca08aa30ac16101fa065a08bc11727fd161e65688dc8aaf1ca42f0828f0065)))) (q (q (ReplayFast.packedGroup 6 0x20b401f4297816200f47fd80ff1ff21014246877504a31dbc3c2800f1ea2011401e8ffb08de10b427c857f03c61522058c0ff1ff200f47fd800f1ea2133c271948d01623e2207fc00f00810236a1b85488083137c84b92b7052e148420a922709ed00f601e80ff29ba3ff201ec4811e1202347dd800f1ea205e423e8ff7008a010401e8e7881ff02347dd91bb03b61bfc37380fe830f017c0bbc05d1f1203860a18e788163427c976408d830e053c0bb808d08fa3fdc73c80c30162137c7fe81db213a1b7c07040b19cf2133c23e8ff7001e3d447fc933d04a21b643b986fd23a602c456b935f10f900f699e803c82ef11f40a7817723764cf20bbc00f08fa3d441ff8fab02ee053c73c8ff7008a00f21ffc47d1fee003c7a881411f120344a808ffd23763fe456b899109a61c1c3be91d307df116c7ff41b59322134c383877d23a506ae00c831b251e0272048c00f1ea206d40dd89eb1f7500fe02f800f1ea200fc048872703560afca118ff485a7053c7dd42978e5a4ada0edc00f1ea2133c27395031f1106a603e800f1ea203440d7913926be0afc37f937f0dce1be47dd4191801e3d440bc803f1f1203440d1818f099e064437d80fb09761be411e86e50ed613dc9e18eb31ff2489c22b4191801e3d4437486f8831f003c7a88175a5da53dc37f4041801e3d44235847d090203fc7fb8f090dd21bac373807d018a1c0439180411f5605d40a191bb1f12133c9764041801e3d4406981db00824bdc0d488f082eb003c7a88175037e14442a584cf09c6062e9768f8882eb3fe4031800f1ea23ff456b81a7017a1bbc9af82bf1f1206ec89d410b801e01bc7a840ff801e3d4424080db8df23c2206bc4fb26cd02f626988f080ab15ac79d403d9932030c8f8400f81b6052c73c80551fee0ff409e8f89001e13cc19b90b100aa3fdc267803d07fe2d0a01ec0bd099e052c73c80551fee00f406480710db61dbc36c876b021603bc215849b09821e3c86180d71ff246ec7fd80ff1f560c340ba8257091e27820bacff9099e372c7fe9471256e38d4324920123ed03fe3b586fd2262388c32e947081af052c73c80551fee00f406480710db21dac05e800f09263ff449884f90a423acc4538ffb07de11cc7d580ff00fe035c0f582d2817b042c0a58e79019201547fb803d001e02f48a784f3027a3e240d190971ff24cf41ff8071066e1b6436d84d30e121dac3b78ffd085a15fc0f1854f126206fc27c8fab298a3acc0ba8ffb030f1204784410b801e052c73c80c90216063c0c8893e821701547fb814b1cf200f40b88f0901221ba407ec6dd01c345fc7ff400f80aa3fdc05e8dcb09ee0524267814b027a3eec73c8f89019200f40708071001e1b6437e8ee70fb206a419980cf1f5603f408581710736062c0c391eb1e123fcc14b87e2821724942c68fe281fb03bc08583650042310c65c8d9314d103860a58e7900aa0ff47fb400f807a032426780710db21b6c37e876f0fb2003c21640d9860a26ec86b405581b202f427b847d00aa1aec85886830c6a03f202ac0d9027a3e240a58e7900aa03847fc412588be3ffa07ec9310a9e06fc90d40e19ffa3ffc269845f066d03660a584cf00aa3fe409e8f8901b2036e0a48fba81b339e42438f0908fa3fec518845f091a101406189fb01c2113c8f481a30db2111437e876b0fb2049423880d901b6196c2b285f30fbd038673c80c3006e243a02ac055017a372c89e80fd17820384845856b1e762b1433084f69783000c73f40fd81fa0b247ff40fd81fa02f402a891b22792d0e7fc840123763fea554c29d09ad28c68d08c98817b132c7fb814b1cf212ec0a48fbb017a0ff62308ffe817b032401e80710db21b6c37e876f017a10ac7fc83fd001e425c26784e70fb23e2214bc293052e0a747f8834d1fc527ae7bd8faa93b7486490a8d9c932f1e1c36e8c9892cf068c478c1431f1122762478470911753dc36d487d89c63e223e1cdb10d21155620f89f0893f082c91a43c58c86420217fc16505120bfa11bc0031715087e03287fe830308ac00a4115878a087c0018bc1146204546408aa91aa207540c0823719f60e644af82fd0452107c15e808d21a2189c7d842379aba35442aa8d6b093e08da2aacd51043e2aa41e28cfb030204546408003178228c42f48d67129230aca3989850ea20b9c38c8e55011a3dfa24fc181078a33ec10f8aa9022a32044f5828914b634fc2988fed18560c4c1f0928f0f5622721e2c3c523ca06021e2cd5d0302149408a83c51ad61914640821f155227ac6a881d50bd2359c52d85551a7e0ea447843c58c8a060429293ae8303000c5e08b43022a320410f8aa9078a28c424f82a1030217de38b8719217e1d9c4968326893f087c5548115190207546a843c596862fec5a184350bd647bc6b342ff9c9238a210fc2ff1686087c4978bfa8777265ca0b85e285ff1f6c445421f8d6e087c9068d5c843f1adc9b082370c0a18b491b92da822b04541dc89eb0776030208ad29b022a0bfc35f821f1ace0a243038966843f04548b7821e85730a0415c439d82da17da192c52713b504564518c1b19f60454554921118560c141928d23218a0dc418e887d1aba082c90889eb2536246ca4e83010c1a00b41ce43259686127c96d8d5d022a28c467d8d51242230ac4f583c51ad6195c46f8d3f064a) (ReplayFast.packedGroup 6 0xfe5b686331d5619945fa8003171233bc62585d30bde16d4105815b1d2500f60018b890b2a082c3a185c3191900e61d7926a805707dc1718736802700aca49812c801f00ac73c803f1fee0ff40208ffd007a003c7a8802b1cf200e400982f103b5010601e84df002500f6009800f00e200f40208ffc80e300fc7fb802b07fa39e201ec00f1ea200ac73c803900ea00f47fd848f007e3fdc200800f1ea200ac73c80390db21b6c3b5876f085a11bc2bf84f903c6095a01fc01308160bcc0158e79002600f47fd800f1ea2486401f8f89090e3c2406180411ffa123c0d781db03521bfc7d5870b01ad00fe0bc801380263eec0a0802b007d01163549336807f3e247fc803d1ff6003c7a88e7900720114038803f291901c673c81251ff101160228e791f123fe426784d31ffa04947fc80131f7600f47fd909309f2121c75989971e1101160078f511cf200e47c480d1007a3fec7fc848d00263eec7fb933d036a01147fe84cf212613e475987870dba01d2022c04523a600fe3bc877d213a1b8c752935e80570b4c009c02b007e069c01e8ffb001e3d4406980131e12031437c823d0dd21b94296870103064bb40bb40138056038401f81a7007a3fec0078f5100263fe40568b3300e21c0405e933c8027028c04884bb005600f47fd80e11fee10040078f51008a00fc24781a70106372c06784cf09ce076c7c486ff213a017c0688785016a004c0fa80c91fe639e417c810a80e300ac0078f5101c23fdc022803f034e00f47fd80ad1666451c36e807081a7028c04884bb007a3fec0708ff70802003c7a8803f091e036c78480fb1ff2548c069407180e2523407f8e7881f700f47fd848f1b96033c0ed95230dfd036e20086f9283e11ba067d097003a122406d8689031a033a06dc6910d7613da069c02b007a3fec01f848f034e020c03180ad0ddd028e01e8ffb01c23fdc200803f001e3d447d584fb178e1c443c68e228123003c7a880e11fee011401f803d1ff6028c7d580d302e613ec04880fa819f494404e40bd828602f40c540ad81c23fdc01e8ffb007e123c0078f51019239e40a18f891ffe034422d81b48147003c7a88dcb014606ec7c480d1101e3c2424480ad0192033473c8ff323d60bf40c68046815b003c7a880d100be00ac01e8ffb01c23fdc200803f091e069c295808322721bbc26784d30f0a3fe4237909708ae14b429e8e891c7233ba051c087005603847fb803d1ff600fc24781a70106028c05680cf0242036c73c805d01fa1bc206dc0db1e1200ac01e8ffb007e123c0d380830286011c0608f8905260bd402f913f1fe5048606681d103a653f47f940cf814603840568a71019e03340eb8ff306022922067c0e1030e00ac01e8ffb1fee10040078f51008a00fc24781a701061bc437786fb0f0a03ec06789e102dd036e015803d1ff600fc24781a70106003c7a880c5030e036a056c00f25a21b32051c0e1007e00f400780ad0146019ca6986390952029499581430d6e184c35d875d0bbe001c1fd40ad8056003c7a880e11fee011401e8ffb007e123c0d380831cf203248c040a3810e00ac070803d1ff600fc2478083001e3d44294848b028606347c4919f27d603447f984f7099e07d2048c953178d00ae0488e79015a133c07f8ff9212e0afc01580c101463eac0de8ff5058a0b440c78ff28147024473c803f02863e24051803d1ff603847fb8401001e3d440b9870f0f12388a07fc0bd007d02460708ff707fa038403680ad099e0afc0078ff7007e072407f8ff9212e00ac060809102a903fe0078f51008a028c03886d9007a3fec247843d2012124c7c480ff1fe6185c16c8ffe812300f47fd81bb292a0242056c0a3001e3d440708ff7008a00f47fd80ad1f12048473c81911ff24cf458b419189ce0ff419b418f8c2e4002090c0ad11e103fe16282c1058e3fd47f8900101124742056c0ad057e00f47fd80e11fee10040078f51008a00fc24781a70106034497691c10dfe1e1407f8e79031e3c240858ff305823fc413982ab069a011a085c1eb007a3fec1358fe303de3fc415482910b9611c207fd09d0dbe042a070c0e11f1200fc090818f01fd048626784d30241038607081431cf23ffc22f8ff902f3139c90c4121a4323fe2070c1211f56021c0bc81bb01c200f47fd803f001e3d4402e8039019201c436c8183057e03020bcc121007a3fec0c880fe824300fc01e8ffb001e3d4406984fb1ef62f1c73c870d0e02050c7c4899125da3fe4267921881ff121c78440dba9ee1bba058c7e7034a1d0201fc0b11ffa03fc7fc803f07de3fda01fcffd016200f47fd80ff1ff212340078f51090a121c78480c502f21be437486fb0e02036c4b38143047a3e240c892ed09a200fc438898c81b7049473c40b19ffa003c7a880b1024239e401c80c900e21b6c373848701b5048605881431f1200f47fd80ff1ff212340e4800f1ea2121c78480c502f2064401f8157032620b2058c03d1ff603fc7fc8405091a3fdc14b844b016203240668ff30c2e167a058c03d1ff603fc7fc848d080a02c47fb82510e3e1bfc36d800f1ea20114031808300e239e44b386ef057e050c7c480d102420ffc04280c1284606fc7fa8fab075607621ffc0b1001e3d447fb8045007a3fec07f8ff9091a101412886db00e239e40a18f891e12122c0bc81910a52)) (q (ReplayFast.packedGroup 6 0x42c046801b00921a2406780fb0626160c29086b7114e012c0c0848b0c320304023804f282a22fa07dc52100921adc45380cf0d12040448d86bb0d7e15a2046c0030096033c024818101f6049a025c04b0956148402486b7114e10bc21a894d086e000c93c868912ae504c06786bf020200cc35d80c1051603f2025c10b009614840248689011a24e435b88a7019e040448d86bb0d7e030407ec8bf0ad1012e29080490d12023449c86b7114e033c080891b00962cbc565843b13a60e2420880fd0819012e3f8801b00ae012c9b48274811b000c06780490d12040429086b7114e246c35d86bf08e603ec02d801b11920234685410b8a42012435b88a70d1211dc08e8939118d03f629080490d1224e406786b70d7e1aec34280fd0a9d0406016833081ff0b6491740fb80921adc35f86890d0a033c02d8521114e11dc23988c901f612c42a1847708e6232493c92f90ce249a207dc24524f20e32024c0cf03020116022852101f6033c0248477023a04b4597801d250205b2046c3130ad101260bb808d0a1a0114067852101f605ac00e88c901ae04048e18e4501fe217c029804f00ae0124a6e916d0746454a06bc1f901a502360bb80cf02d6042c022852101f600740b68645114612ac94088ff13da035c0fe808d259a198c2b44177808a033c29080fb02d6007402d895702db4e744ff848a82d714840b587e5219a246a0b5c0cf008a087406984330a42190c8e1822f02d618f4258850f0972425c1c988a711c636dca8f86a9000e08ca0b5c433008a08bc290944724f2246c0b68393038a467c8d580c0808b148402286430b2a16648ee86390c7618cc2b89447065205b423e921a825b0c4446f41258106123405840d183aa2b8a022c0d1023a0112085c521021504864c39242823b148423b88db1d8e178c0b585a6808b148402285c910260304085c01726321252022c04501a21484453810b05f203040b581210a3246cc122410b819e03442908045114e042c30d811d02420304171827306ee0d7c2b4412182d6477c49a411d8a42447c172851902d60302085c521072a470c49c863124860ee406040e196523092022c0d10a4203ec045847300b6144407f80e100360c641278b4d008a07148cf861a81ff016c0458637072607148cf810b008a186a070c52101a203ec02d85110202470c04580cf01fe042c0e180e0821703048cf94e482031a34318839081ff106c29080fb00b6143406791c30c7e0c4c070d3f10ad1035e2a287c081a31484068847701c2035a07ed34d0ad103ee323938081c30e0c28886910c8e016a06bc0cf01a211dc069828b0112148407080d70a8a030206bc0cf0302034423b852108e6038428680d30516081400d8089090211f40609423282628ac34692fb01ae1984337856881af034c1458207040a00b400d87f10112468c06b861a81c3147402d862f2701035ea09850d235241bc2a1868d072e18fc06b811d09ea2ce443a867281af019c27b867f1dee45b2069cb3105210346067852101a21a441bf837b070614648d9921b095612dc06b848b01a610ea06bc521019e034449e8691070614648d9921b09560dec1bf809d01a7006c06982df0522385427b40d3a43618e431a85210a324e84356826d017e46d2068c62f0a4224d48cb8e250c35033e069852107320344348925505da251449c80cf01c20bf43188399128a4ac488f861a81a314841cc80d312721a1435b88a701a2026406b816d01f6476415a80fd0866088207ec3990d0a034c29086b7114e034449c80cf1c7a026c04c80d71c6a02340b680fd1096182c228927881fb000c1cc80fb0d0a034c29086b7114e034449c80cf23b20ad404d809901ae38d4046816d157624fc894839923b20ad435f86b71c7a22fc29580fd07520e2c31d8487256e12ca07ec20b000e04545fc853b17624e3c4018bb30e72307207dc0d30a421adc45383991272038614080c081af0e6490d863d1f4612e2069c0cf0732148428880d301ae1a42069c3990c62504c069936c81af0bf406b8473011644a406dc399057a088c04c82850065035e06784730a220e64016801906362794a0980d3a42e0e42067c5210fca033c29090cd0fca145431784b701a2026449b40d18a420e6449c91eb05720302067ca5b0006016a039c3950c8601ca064c301224a0fc4a0783c705ca0302062c00316a102f60eb8558816b07549ac867d07523bf43fa40ad87a60f54a3140a381ea2a52050c49d014100fe32681010b550076018801d047100f605680a306ee00f4585868311c600fa056c6bb014733b404880a303c2339a051cced01222fd401e8b0b00062e2405a874304160aec0518ced016a000c5c4809117ea1d0c105949d000d028e05680a319cd02d601e8b0b04520cb2056cced01220782051c03d161608a40488ced007a2c2c15d8823000d0246048803d161645bc7494091807a2c2c4ad8075a882280a01ec88101222fd403a8c4b12b62dc49d68ced19d20f5c673856d007901d6051809107b233b40038bf50bda339c2b6803d19d201d4a6840a381222fd40018b8911c633bc2f685eb19ce33ac91a93b917ad024692685eb19d603b467785eb19d617b4673809119da01944ad8693105e237c52f8c74812317ac67585ed19ce15b42f7928b00eb11f42c940718a460bfa020d21107ad) (q (ReplayFast.packedGroup 6 0xca621f878a82f705ec3d090dc862f23cc40d431180aa2e0217fca6917da310c6668fed19710bd68bd82bc83f707ec0194019805e0064013802d0c8616449fd42f38c8610c42c88d5685e3409c81983db1f910bb66d2869083f707ec0fc831721550b4e2678a9d0a6a0b4a028c43b00a20af2172c5e91a410b7e0018b9885bb2aac07a8cfc85b319ac1cc9057079a40fc85d81bf1c4a1ab2169c52d15250b0602b885e81a300f40688a088577058425193610e9e3b5c35085e08573228c21a91ef000d0aae42688b08553223425f41dfa16e03bc0ef820b29fd0a5e03286788523019433e428b8bd2013a143c4eb0029097e5ba83de84b30b743cf42538c9e19dc93b87f484a3395c0c0424fa32a435a0ecc60303b104862f38120848b103c3fd423d8736185211ac57b0fa108ce4a0825884470d7c285421186b63b42103c02d04a507de01383ac83b749e41b5419186ea064208bc6511dda0ebc105811680ab0394027924d03ee081c108805504520e6417e8487057901564a3843527660c4c32180491236076c02a8a6083b7019411a87eb20ee44d432681db044617c464990fd14cd088e970869707524ad412b4211a49a24ba103c04f01ca07dc9268313040e15ac2b7892f009216648ee816b12be0844134825d055e519c2458f970d1e42a2108c1270c3602741f489a0840f164c02741f7a49a29d40fb91c90ada0c4c32184f7136e48fc2ca41f7a1da13da0edc3e71999045e19686d081cb013c0728a33022e48d42b691ef0416107c024820117c62f845ef4117a2de2752072c92f0d764832027c0e5009e30f41b286bf16f6045c1ae8be7060a076c3a88797022e013c61e836501ca323c09d8049119a4c946544117998633043259151009e30f41b28b7b022e2f9c18280e50d7e076e19188cd06020fda08bd225009f0394647804f15fa330c08b8be7062601240ed8ca903ee330403281ef105e1fb49ae85eb0e961e443d18397073647e45bd88cd09220c9c85b82110ee107de08b930e83df01948b441db8092293c65941179966045c0248a4e822f330c0278afd27160a7c00193d116f5039666188a3187a03945f383af022e298c1cd86ed196633048018f76822f32cc02480e517ce228c61e822319850396072924d1981039602788a3187a330c49d864b00ca45a43f587f520ee1ed40248ca91966431c52785ef0d36454c39483a9212207240ea8a630736045c253404f809e30f40728b6d198103960278c3d0d7e0e6449d8cc310aa00448b480e5014a323c274863103b607dc65941db8fd641dc661911126ba0ea4a3d8ca881cb330c49d804f187a215400891690fda1d2c1b28b7b03de2f9c86b88a31199013e0f78be71276330c0f183d9075e081c660800704fe0a246599003066e08cc0ed928f1cc2181c17b818f0e7e0a1c204804f0c7218cc2bc9331073a0394a12423387b207bc1038cc1000e330c5f3863b061a48dc5bd85ef1c9e16d2103c1ef040e2f9a111ca4f1fd908861868399127e517418581da840f0e6449f8cc300060bf42e98b7b0bde16d4105820589120af20f7d24d06263304102945503dd08166618cc10c96019433c81ef0fda1fac1d487a320ee4dbc0ab8cb3197e330c0248ca9149e140c2e790c683fb43bc7e341f7998614d419b852b1c8e293a0f7c0651986087c40e8c3d196614ac661864b2006293c19b8e4714c6075492241b583d62ecc0d4817922de17445d69211004102863c887a3014106a60d48baf036a09fc0bc41b5826a3b8c0d48baf00ee05e20d4c0cf036a2eb42e08b78819f166c5b381a9176a07ac5d989e30fd641dc0678b551f8e17bc0bc8007241607845d640cf8b3607ac0d48bb313c61fac83b87f30f8a2ed40bc81ef026a17c42f48f0526ea1d6c5d6823b0752512c02480cf0ce2499a0f7c59b03d606a45d989e30fee1da43f59077176a194c5b38179052622dc45c81ef1316444492283dd0bf217ec1e041ef96ea05e20f5c1790c821aec92882fd22de2eb42f4813503cb122472a41db873207920ddc3990d920c2c3cf41a991c62ecc0bc88bb0352512c5d681bb03c106a65d981791176076c5d681a911762ecc09a80070aca2de405685ef17361f4c5ca41db804206ee1e9866b0bd21e7c09a41b5a2de05e20d4d44b14b905e60d481b50d3206945d9837703b62d9c0d28bb30352205c5da924d16aa06d42b685df0bde3f1c402879d10061e448f7841f1c2a2de40dd8baf21fe198c5ca90c117422f140bc41db834a2ecc45d8b70837706a40d28bb30376076633086bb22be39d20ddc603035106d65d685ed157d069655f81bb035206940da856d175e18142a080ed0e5241b422a8595023603fa0e9c34d0a81069655f81bb034a47bc0d441b5957e06d40ddc5ed175906d645d8b7f034a4d120d4cfd5157d069655f8fd5083e2ed43258435025a446ca1641918d7a4bfa0c7c39905ee0ae20c6d3e300cd062e340803c830f171432786770fe61dfc833418396e61b320bcd0ad007905de56e8ac7162619b450b416d9bfa11746fb40e181c22b720b5c04908f5047635c9378821715ac3308595268a1aec91d825f0b6d00ae8e7802a8203484461740fd80062e0207dd3b10b29033e1898354811b2fbc5ad404b81721842024c0cf00921a24001810b011a03ec00d83131a16012c288805a8097) (ReplayFast.packedGroup 6 0x4403280dd275a11f4845848706ce52bc1bd434d82fa20a435f916f069a020c040843324220e0c23d80d320490dfe002808300fa0cb42cc847d090e3cd21a6c34d242205f21a6c17d069a1afc041807d010245bc414837f0706034c78e848120490e0e12f800502fa0c049d6920f0b010dfe94d800500220cb406e93ad295e422c243836708ee0dea1a6c00502fa0f5c12f804f11da19441a680110b864eb41b3436b87864d441b3434d8cf2001212fc17d04be01241a687ec86ab23b48be88c0869b1e8c0028041072a1afc03f80831332488c8f0896084bf000c3f6921122de1afc1ca87a30e961c54002867504be0d5402491e102fe0d3424f917c86ab1afc3219357000a0a1c008808300fa122479a434d80fe01f4410923d11c10a1e7db816a84bf0a1c49742178aca17620bfc07f010622b491188b282fb00140bf8217093e24440f085ed10de05f4412807b012905fe0bf8217923a17a4488817d104a512c00a4191800a004433e417f921605f4412800502fe24440f085ed10de0c4c07680712466249c48483a90a62087a0bfc191000a05f44128675205e2364076892e82fb000c452807f009224248058901000a13c44858e1d12090016001817f000a085c12f4005800a05fc0be886f06aa01fc38990cb0bda24442798905121645c448485eb025a24720bfc17d069a05fc16dc00310c505fe0bf817d069a220c4798717217e0d5416d886728e613d443c434d80060d541a6836b036a0c5c471871509e6234c94188ae86d70d541bb817f06d60e0c27a90ff060a17b401e86330e8a21844d7436b86aa49340bf85ed071217ac1aa88ed06d623d447184f3025a402c1bf438982fe23cc38c87670e2e42fc0ea892d22f90e0e92688ea86d713d447043618bda013a0bfc34d02fe208416dd24d06a905fe1a68003103605fc418817d102a01fc04182db053e45f43a490cb0bda488c2f58847107a04b442942db869a05f440a800310360c1403e808105b6082c1098847246a0daa0bfc34d02fe099e024883c82ff00141a68825107e0d540bf885d07124934410417f86aa0d3403d808316fe0d9c41583610a5a41ac2508659088e3a320bec35509ea000c1cb834d000a01fc041807d02fe22cc452881b036a0f0424e81d502f905fe1aa817f04ce0eb41cb800507720f1c4aa803d12020e0c3d088f2878f01fc03e923d20161c5c47390bf28e50eb60bf8355072e0d3403f8083107a20c491187a5217e099c410917d04160f1c536883684cf1ad416c425f869a001403f807d104a229491e890082ff097c1cb826702fe00f410bc4f506a905fe4c9835500fe020c03e92230f561c6c91e817f042e06d21b0c4ef106d099e1a6883f04bf0e5c1aa834d000a020412f882510ba20f41cc853107122084189836110a60a2491983bb04cd0d86002834d104a0e5c41e8389104201fc04192730f4e1f3c1aa80811dc20d841b3425f800a0e5c1aa807f010601f412f89a9124e07540be849d094225cc277898e84bf000c1cb807f01060eb44798713219649cc12f899f0bd245bc4cc425f872e000c03f8083075a23cc38990cb24e622cc38c876703aa0e641ea895501ea3dbc12f88e687ab1bb41aa43ad872e0d54002807f010601f4452890924e61eac38d83ac878f082c3c9849b27fa42b42ad8585083e165c42343c1800622b21dcc4f306a90eb691e84f512010eae03d8a5a8747000c0d4439787320d54290893e86ab0014490834d10b226fc4798713219601241cb89a2869b4fb41d189f3137e01244d1834d11320e641aa88f900fa020418983ab13fa14c41448a030776026c78d43a3a7da0d341d1889887574fb41aa88f9073b0c4c201933326690e5e03f808322e2488c4c484f112dd0d3614993ed137e0d5447c83971346005403f8083140203b41b389fd0ca649cc29887a9100e17b434b89d70bde0d3491a4397852606021aad3ed06aa4fb44df839711324fb41ce89f3074717a4a2589d6873b4fb4002892100e2268c1c489fd0d6e493c8414397852600541cd93ed137e0014490807f010608ac29489a3071227f41cb8749219617b491189d7064a25ba1cbd1892752275a1c4c3af00fe020c939916728990dfe47389a9258225da1b1d0351f960f6c814426786c640720c8c003114900161bf8049000a0644041807f26aa268a0c8c04906fe00144d1852b0a5a14c44c493e513f90016001807b06ea0644459936509ea2554279897706ea1af4320807d010226a42a4853524ee201c1be915d0bde0ea41ca835d26c20fcc1fa93e711ce20f40a0826701ea00147ac419189ea0dd427986bd0c8201fc03e83830f561c6c1c4819112a248f49b08836832301ec1ba86bd09e613d41c19365072a1e8c3d8807f032225cc3fc8340832314b4250807b06ea13cc27a83830f564d941ca871b0f4a1e7403f807d247a489c1b391051056253c79b819087130e0c3d2879d115e22ac456852d202616dc1b3438380fe020c911906b12a10dfe02489bf132601ec35889c506ba23ac1bf84f312f50dfe32b807f0106128429e8e590f4a1e4c3ce84f509aa24cc01e8447215a3af41b3841f268a26ba1bdc08300fa4714786436b8bd6214a1aac003119d0d3600a834d29110cc60f8848326c61caa0f8c28910d607c435085e2861b3874835815708d607c209fc30d027d))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c5d580f51f1a351a03ec88b00dd01ee82485a320810136919828907520f84762403f814249fa002c5370bf220ba000c00500021fb4148803f015600fc00087ed0322001483a88e5009a0ea43eb90fb11f9013601f8005000223ac0c8817d0ec619d41ee90df05ce2084907892e807f00043f69071000900060018001041601f2000c04d000200fc3a5819102fa0f64002807b0d4a00841aa404d8002064401f874b139a0132000c03f00021d2c0c88005129207bc14b904d11a501f601f815b032100fe10b871500fa0004002803f0bda01fc04083670c9a0a5c15c40818e2a01f401f85ed1ee601fe04f817c80fb01f429386450002001403f839b27560dea03fc005221a15d41b3407d8322001433a856d125e074c949404d800a07841aa403f82fa220c47988148003000c01f800102fe1c54431817d000a19d40d285ed062e002c460403f800205fc3d18715032205f41ec8005000606a418b84f100e222bc18688b280170e6c192400184ce001418e817f0e96064403e80810002082c8be800b086e10d439d8b2f0156120c0328f1c801705fc3a5800104160c9c0778e890642189c03d852504ce133403384af247e002a000c17f0a4a0644133874b000210dc0e09101007e11dc005c7a300fe020c005403f8a4a1d2c21b91010f4601fc041832f009a019c005c25f0bda141443f400180f61d2c0bf82a5032219140008031005e12b439484750af210bc20e85870b62139422b400180f605fc002852504ce1e8c38a87bb0322172c03f808300fa002c3128627060a00fc1478cad0152543c01180ab083e01940dc80a700020c7c2c78f031dca26642ee83870a0e3c1c1da8f00814f149403d8191007e0a3c011950f00fe020c05384831e860c7c7d440a9807e01ec0c8828f1f3900fe1828625032201ec054810501f22efc06f874f00664a4c01f80aa820b064403d807f010602047d685e501be1d3a07cc19100f6120c0e080ab007e00cc082809c815703e400240a9860a1894292800500f6543c05480ab0906008c01f80f983c223b2055c08301023f9c18f8f56815301f40408eff063e000201fc00500ca064403d802d11ae15ec360855704760d9c2f7803e801705fc3f590770e96064403d832301de543c0058639095e32b42ab828f0bde08d40c8817d000a07844768fc7290a2772005c17f0e960c8c077950f00f60a9429282670e2a0644266800b051e00cc0548483024602ac053c07b03220a3c019848302fa00140418185070e058407c80a700ca40c482783db1fb9048e0be807f01063ecc0c2838702c203e41b140a980f606441478033051a01fc03e80a90e623ba2054c07b03220a3c3a5832301de0a9405480ab828a1aca054c07b03220a3c019871502c20d7c053c17d000a078404fc84711e626ba005c17f0a4a1d2c0be832301de133403d82a50c8a06441ec807d0102121c7898bbf00160e6c0b082bb094e0d0c46e400b8322191403e808301023c643a5817d064603bc29284cd00f60a944ed81b9177e3c4c005874f006605bc10481bd0366098c78a8ef107b63c42005c08100fa2efc7cb8edf1e2e059c040807d0016133c269854b1e35002e002809f001602ac05380a900fa02049e38123089e170c78e42a58c7a0c0c19180ef1d12142493c426782fa05fc3fb87690e96064403d8289094610a40c8839923c214940be828907b2020c040820b064e0c840778303251e48cc26483a907be0f740e482e72552395496884cd0906406c1af81f084bf01fc0418505133105fe38a819102fa0f64002807b042e05fc52d825f12c2000ca2586a5115a20c403288f30315097e0bf82170fee1da44aa83c10f461d2c03f8083054a082c3dc832082ff085c3d187150322001403f808300fa0204911826704be2664001817f247a0a240f0883d00ca026c78e42a5832200140be89e903c1099e10b808300fe1e8c911871500fa512c12f836b247a20f212fc3ab0321085e10b837f0416097c16d807d0e7a020410582a500060b9c041807f0f46488c0c8871502fa001433a807d241e24bc13388f3247a06d212fc191042e1cf438a817d000a19d403e808110f20a94173803d11e6483c4978830842f097c10b825f0bda0b6e16d808300fe1e8c911887f0e2a064403e923d0456205212fc7a300fe020c4b092230092266210bc5ed10f1064610b85e90321085e10b819180fe06444fc817d000a0f6400381ef0fda1e8c04180491c4226e210bc0050022085c3e687ef0cf9085e002817d07b2001c0c8821706ce01fc041825f0ab618743118625052e1fb43a587a3069a4f041058505064201241b5c00311650d3603f808313ba01244cc92231cb225844d6897c84bf00140be83d9000e064410b8367010602042ec85ef04be27741a687ed03dd0d3603f80830f4601244cc9273135d097e002817d07b21d5a10bc00502fa020c040864d1dc20a5c4ee87ed0bd61c5444f89c5289623cc42e4191800a05f41ec8007079a097c1b381910fda1f2c002817d07b2001c33580110d6e0024a319333038617bc99a821710a602d44dc42178106020410b425f800a05f41ec8563000d05f60be800500820d3412f800506d60dee87d89dc86d700141a6836b11da194412f817d12c619e21b5c00504be07bc032834d02fa0dac4ee434d82fa001494d837f069a) (ReplayFast.packedGroup 6 0xb4e1698a9d14462a1a0f9c1af03e50c5e0a9881e861b1adc30d86ad20de1aaa0b5c04902d6016c8bc9413265a505a174cf5509ed0b968e4804a81cb03945a742df85ca34648b782de85cb0b7c17e82e5013617a472a8d2085cb2a0c17282e9022a0a443fa87b5063e31744958d1285d34934172c2e51a4a078408a86b50c820c7c62e8d1300062e6416f8a7b15060c5c292925085cb0b9468942179f8e393424b83af060a1da43a9820307ba0f7c8be90af019a069c10b42e5980e000c5cc830d05d20b92186c31f18ba0b7c40188090e961da487192a715050ba618f8c5d075e0de4a268d0885bf2c7419182e9022a0c3416f42e99a262c7427a8cd5063e31740018b9911c634941bb924d21fe301c3198305075e164c2ca841f04163ec477693d10e6a1d3407982e90a6e07d218fc325163a0c7c191c5ed1a310c7e1978a830646000c5cc831f268e18cc10085930b2a335420f820b1cd50cbe18f86bd07420cbc1e28d18865f16bc192cb6d063d0c8e0018b99063e0c141ae8c06863f0b7c08a831f061a346218fc04102290c5e66a83171a4a17b42f48b1d2142348218bc1d501ea3dbc60385ed0a662c743b183df0752280c172430d846633541a284da85670bec5b58c8318ba31c444b8a5284270bcc626821303c20aca17dc2f3189a084c48182fb18a607841e9866b0f3e36aa17dc8e304250bce10982210567238c629422185760b64003421385f6313c62a821318a6088489982b30ada01240019235105208bc2c98b6105e6170c61a42f3841631242b6803d120645a43a18b0f179a0bcc18742b3a5a6088601e8c55044214c40248c488443084c62982fb18aa446415983a90bde4f3488e421385f6313c62a8653007a0c34109834f0ba5084e001924d179a08841058b6115c6084c2f58c4d246a3142186cc55007a14d42798c46844300f462a8221188e2d8439c928284430884626830d0442313433188290c86240c2b686e123610c36628916f259d088618681e118a617a462888170bda2b8c18b822116c10c5e17d8c4f0aba0c345e681e118a617a4628881718aa17b4571865b007a45f43a4907725de12642e98e150bde4a2434b853118910c366d5830d249a314a186c57f22660a443f59077007a0bec62780ed1406012462a83a92372312217dc00316c2240c17d8c511e9e53442b981d918a609fc1478ae30bda313432193c11f6e03ec105841914c240bc5e642fba59e17a48c242db85760b64003811505b62b742f58c2e85b70aec16c800705f60b6c20f85990b26082c2ad830d22fa1d2418b92ef093a01245954317883e1664105917d0e92164c2ad82fb0bd60aec16c800725de12740248d42861b000c7c542fb84660aec16c800722e50b6e15d82fb060a3ec400a823305760b6400382da85f7000c15d82d9000e3e2a16dca3f0bd628ba16cc6b7239e4ccc11984f6857729d42b6859328c23edc2a0856d2392190c15d866908720a3c7a642bba392181481c84f6857325245724247848e353a0cad32f1109046e08d86430572065470591ee8573314c4978a791a0600f44b8891b00920ae4671411b886625c41148b1316fe115415d811b25850aee4b88b7f022a2c4c07f920f258503fe12e861701fd0ae60ea82291626082c0018b8f0a624f448488bfd0f621ecc2f5874b0f3a33fc1908a0121da189c310876509aa33620cac22922e502c60f781948003000405842a98002470214bc0010881099e000871c84bf00048c04235800221ea10bc00126e507d600081f4841300048b241f3800244e20f7c0010d89074e00086f6837b000437741b980021bc20d9c0010d8d0696000913e832300043f44187a07a42e482141858d6e0b620c1cbdd17a64a145e7416fa44e098c3048e3920ca05ba0bfc5eb182105f62f48a8e82df197ca0d4167906a51ca091ce41023904162f58d4281f3029c66f40ab961217b466f40a9951e43f467040a7a1fa2a2a04fc5ed1745020e33a892e810332c403fc07f1a8e020c0408d3c810701fc6a3837700062eac27a924d09e6489c6728c151a1e350421283050c5102062798d0f06ee000c5d584f5249a43fc6728c150c66126c2c98595083e082c154407f80062eac03f80650b86171460a8d411d1e34f203fc08301022cb403f8d41140201dc7e18d448103000c5d586750bda34f44978a9321fa17ac6728a751a8901fe00080830666000c5d5867d0fe61f143f6874b134e01fc54990fd2a0e339427891e51a1e34f422382fb01023a5c1678427084607cc397407f85fa020c1af8675125e34f403f808119ca107c08692a9268248740c1408380062eac04f8675182a001c0418743093e34f204fc0a70ba219f43f6874b00062eac054917d013d02a60018bab15261a04672864504163d5469e85250426215c59640a78022170c9d68d40813f484460a408180fe339404084f5182a01fc6728d470bd235142788d0f030e28046a0408186660204041c1e11a8d020603f84f519c901fe040820b00fe32c42128003249a2eac60a8213060a2cb417e837704f614fc3a28a928103020403fc07f1a8d0206001924d175630548be8cb10ea21e5c75e84f31a1d01fe25d86750102000c03f408183c2019469a85ed165a19f41d3809b0fda3a2c3dd874b0f22187c31380811756077c2c6914c810338ec0f0407f99ca)) (q (ReplayFast.packedGroup 6 0x435c06a929507be101c26881a30551043e001930c82170154087810b10ee2dc2087cae102170d8407ec02b00a9039602a802b03c5015607281810216013c07e833300060b6408785eb00aa2ada087c055026903f607e80e5009e004408e8007125e0f641b2810f0ca219e43f6874b039e17ac09a8221a94a1d0a0e7cab706da45f486b90f115e90606085916f009d042e07280fd0afe2cec0f1800305221fb43fa87b5160217a465b8ccb026a042c5338533192613c4955833682172cec001813505221fb43c8874b0f76004404d83a70216324c7c682211f01042e2bf81e3199600442788253066d039607280fd021603941b08181045a08c402780fd05221fd43da81e3039e2bec5708a0703aa01248488af8839f03f414887ed0006095c0e781b50a6600f427883130732012419b82d7194d073e07e82910fd641dc3fb8065062609fc1448a0307c20ea461f91b9039e30e212bc0650092280ca608eb4846303940f180fd030229ac148822d143a1fd43da892b197508b607e80e50082013a0c0c0e506c21f6c0c04221897a077a0c0c0fd05221fd43da81e3160a2bec0c090b515f1084e17b8282837f043443441858736060e1c68ad90715039607e857f0006039419982bb125e015450f81b505762e0c14887f50f6a48440248b5f1f722dda072c0fd000615fc15d80e5125e15b42ca8183041640bc07e81b517063f8450f418381fa000c15d857f01ca060c0be8b5e830715b44488594821f039401d8bca81fb03f490880fd18860c4c0248caf1972043c534818322de078c0278ccd0a623e14026c27f009a194c08a418381fa060c16c81e283072c0c07e8003066617b4188410f81fa043c581801501da24bc1b0410f81fa252c04a8cc922de0a2a07ec0fd03062fb408781e3199a195c0248caf060a06140df8c95093a1b2c3a494730ba229a20c1c183021e013c2af855d199209fc08a41bf830a1afc0c1839923c106165f6810f03c633346218183009e01246578cb90a624f442f4820b02b633220c1d2f5021f45bc08793b302fb15b432191c3090a164a087d16f1606043c65c8049195e3334497853105fd043e15d92fc8217078402740c9815a238c67a40b5816a02b44718cfe816b238c05a8003026a15fc0568d55190a2ab461781d50d6e51cc06485330e921d8c1ef83a90daa4e0c08a8d4302160cd205ac003026a02b407f924d1aaa321455681d50a661adc3b187b107be0ea47c840ad800606fc08e82910fda1d2c3c8810f016a02b40be89b3026905f62f4810e815b071405a810f0afe06fc08e82910fda1e4405680ff0d6e17a455381e3210e20040be8ecd150902d608781bf038a0efc01d81bf05f600f400880ff0169043e0df8011038a000c0c1810f14e608845c5410f8306000c0e281bf023a043c109818524c9084e0e281bf030603fc87e8212821f112409a4103836a062c54a40ad81fe02b4321856b0206183c1f5810f25163e6c20991bb051e03ec20c41f783aa4d644b6939a820702b408e933314c102b60e280ff03ee047400881030426088442486090159088601d80ff031643f405a82fa842700ec0018011036a28a405a8b68820707dc001912b03ee004401d80ff020600f417d8213016b1adc05a4213838a03fc41986090619040e0fb811d05221fb43c8801103c607148438ebd0d0217a45478103150907de30783eb01fe5384146879e838f0c6496f41c5873a04740dfc0ff06a64c2c3cf419588064cd20c1c03b044105560ff801082530bec18784be824b1b4c5c9411d8076001a085c55d0aca358207fc65f0cd213da069c633247103266178d27147e3dc203dc3bd108900ee01d916f06e600ea028d39d00a100ee852830100761a9c90883d700062b0c03d81b5032a305c33b87ed0e9645f4105837104f6053c064407ba4220f5c01d8ac30d4e19dc3fa87b50ab2072408e403b877a1b52015c8e30056012401d402b805607140df80b7105245bc35d8e1501a610cc8ee8b4c80771534015c4f300921aec0858457007600ac1bb93f10c6616541359041249a042c414837705aa00ac471810b045a115c07f403b905200ac17c924d0216096c01d943f00560c0435d803b04d21a0c31a864302924d840f489bd0462246a01dc4f500560c04926803b11c60be436b86bb0c860ddc9f886330c9216542c9820b04d6107c0aa80ef26c2012403d861717ad01ee01583010006493447183a9087a20a417c810b04b60b9c2bf933700f6049480880e517ca04a42238c0120fe302a094c22d271e30b2092c1b524ce26049c78bc280f7000c17d82b3098a26043cc92670ea625a40c1403b86ee1aec34186370076546448d403b804e00ac35d86830c661654135919f0252071c06f815480571aec30d831f029613cc47193f102160b9431a891b0462169c35d831f27e218d4319859308fa121428a88e306ee053c0a58637249a13cc085861b05ca246c0fb83f122de107c2ca802b0416050c21990970b7a01b400180150076084c01e82f10ace07547e68257045a31d42238cda8077369c25f87950f1e1dfc092800f0076095c1918464807740dc7e68f9300f600ea191c257045a499c23484470b3a03d49778a36824b11347b18f5d1e8e3d9c0928f64863f493441486bb0c360c7c728837704f10c7e35d85bb06ee1aec13c802b04f5) (q (ReplayFast.packedGroup 6 0x17bc30185b50416006c0274051875e0ccc010805d2006014454f8d1921fa13c4678405d9a9201462b989d129a1012e1998021000628a47f083a2806f17f43af87ad03a608240308338806b0ccc01a803680730ebc7c7820322b100de01083af0ca2001c33c87ff0fd61fdc83b8769006e4a9c2988379151500de32886790fee1da41d7875b0bf217ec54a933f07ba07440e589ab0ca219e43f6874b07463abc0d240358b86013a00dc32d0042170c47b8c21153e31dc1d78eb11a91003e4778c2716fe078c2e18c208003003c0a98000801f37b4320804f00021a2c34686850c8a003c6f3845b029613dc0a7814305da133c6de8db302ea0352007c641001e3764000868b0d1a1a14322801b1bca052c01b84f7029e050c1768deb099e36f46d980cd034e017c97686ff0e0a1c043c286e70e8e1be46cb84811bd21f9c200848f1bc6388c9098dbb070e375200dc0010c861914a764001806a012c02780010072362a000c0350c8a190c34586c300963614031800f1afa006c342861b08fa361c88f848d1b0200046bf81511ae900d601a804b803600de320864509be13da01ac04f00ee003c32186450c8e00d46ee84871b36135c149829d118a371201ac6410c8a190c34586c3009e117c00d84f709c6003c342847d090e030c30d8de1006a36e4700911f006e12346f882c5035a097a00dc6450c860174025862f0c5619041b4840b090e11f484594d1227a006c007868d00a20d4434585150c6205440a6819d15d1017602780d90096032c23081511b82012c0a6804f01b2032c230868b0d1a1a143e1805d034e190432284f7099e012c0a2804f01b2032c230806f0db21bf49af8db88197054400786410c8a376c6df80cb09ee0514267814d1b6a4e9c6d4405d81b2380c0078ddf009e190c322845f08c237ec6fa8e770816367c9ce80e0809703946de8deb0096036402781a7001e3764065805d0d161a3434286410c8a13dc09e84e702624c041768de708ba379423e80d5018237a437c82bf25d21b92072c1410097013c06c804b08c237b2025c04b0c02036400786430c8a37646f28e7708164e746cb8aa91b8503865548dc681b3012c7418d890c02133c6b98d7f035e017c0078d7d02a205346ba8d71019a4d7c38287010e8e448c0078d7d0d0a186c06c859b0c06182c2d98d79058653e471b82ef1aee35ec149923081b3003c342861b1afa11546ce80311b0e0d7c728848f1af20b0c0dc40c3801e032c0618d9481ab37942438d9680ef01b401c816c8097190432284f6801f1914007864109ed00e601c87331b0900e622d845f1b0500d66d08d9b08be35ba007c301001e190c3158641006a0bf401c8263108215a201cc00f006a18ac6f68039000e5344420804f04ca35fc230847d1bc900e6007803505fa043c17c8b7f00ee370c6f6859b099e0b9c32186410c8e038406a8bbb18f6171c0258d650f8e378c32b86fd225e47cc72e803926d636cc6de92ed01b103562c48dec80ef003c316825d0c2e224a025c6430c82105c63d4035801e18c412a852e801f190c31686450c8e0bf40078089010a0b24a9085d701ca37246eb8da1015a0a6402588951142223c2f88e04801f467c06a80770c8a0c0413780fd021602b49e4800f03c204c42678db30c8a37b405686430d0a013c47b85c321f631dc01a89f6821701dc06a826f0c8204540078ded0b42185c6f740fd8c5618c409b40d586020354087861700ee0bf417c80fd04d2042c07e410f8c5a548400380e48217013c0858dd11b1638146e482cf021e37dc22e8dfd256e139c0a88e031b72370424b8190821f11f424380c11c0236840cf84911e71042e027862d0c82043c085847d2116177c6e780070229043e315830d099e190c342864108c203046bb8d791b1a04c40f6858b0b4235cc6108d5f18ee0454165865113ee43ea085c04f0c5a19046c18df91b9a117c2d08df3022a36742ef800681fb013c32186450c8e09dc6f68d7f003a118422f8455273a40ea01cc6430c8231ec61280391ac9039617e86430c82191c16485d72992372206ac0770c6214ba03bc26504c6013c6bf8ded08c2117c6f2908b1bcd00fe298803e80ab03bc0ee404f8302015406a8e1900ee035402a80fd009e076498a407781ca01dc06a8055005607649c8407781aa015403b802b03b24e2203bc0d500ee015401581d922a501de06a8055021601dc027810f0bd2076465b410f80aa198402785e90d760764649810f06de04d2087c10f21b6299a087c0550c824d8206ac0d517d2047461f80fd009e03940018b7d0bda2bfc06a8cc700aa17a46628ba7021d047607e804f01aa2fa408580d519220d945be8055023a29942f680f515fe093c5598caa823b04ec02a410b89ea015206ac10b01aa2db402a40d580aa00ac02780d5023a17a45ec40d58302068c08e810b00aa00ac2e9804f0bde17a45f5894301aa31020d1c0e5023a332c07e828a8303493402a411d80aa1aec08582fd00aa19040f29250821f015492682fd021e047415b906d06ee09ca08ec6bb055a12042f2863327e1043e17e8205127d042e02a802b009e03949cf804f021e042c02a836110e62c0435d924d1c2a2b3406a85ef0c364bac1738afb0eee2be206ac3af060a194c2ae92e10b6a200c4028809042a083c2c4874b0fc21d643db87690b52) (ReplayFast.packedGroup 6 0x34e2031d44b001d00be001802e80c317440074037806e1a4c007892f1a7601843ed815880bf000404d839b0a52017c8f582f480c3003c01b8693125e35a202fc0af01ce10ea025c39b062651041c59479051a057c060403780020204a02800e806b1094027400f806a000c02588e3006e2d4c04081b5001e4b042798b928097003c01a802b00962a2c696924d181e238c0408f6f1fda03d4252805389e2337a025c035249a012c3a587630e921d5483b803511c6020400785e90bda014c18283af0cae39347e39295215e0f7c1ee833f092e06bc167805d819a0692029c00f181a28e46088ad303aa0f7c1f183a905ce0e641449233094603a2025c5ed0bd200d435d804b147230445698e4f00020c9c07a92510a4a2fca025c03511c602048be8589009651cc27a84f306ee24c463a9048809700d4279837712620b4c824400f806a13d400782fb001e00dc5e8800f149a000c5b280f5006a3dc42798c56806f493401ac00f000600d45b28a4d18ca31b487e82fb0096014c63385ed15ce13c462b8037001e002450194210101014e007800316ca293487e82fb057615b40409293009e082c87d902f0fda1fac5e8874b218626b41908c5714c249bc313910518d1012e007800316ca293487e82fb18d617a40298c66806b000c01a81b5151234cc02e804b1a62014c7d2405d800600d40da8a891a66012c119804f1a5a00dc2f685c505222c943f687f70f761da41448313073209fc82d83911d02273c6979073041615740c486cc809743f401e4035800600d45488ba903aa012c02e82bb0102017c67180f5214e3dbc6868c1321da269448d405f8466012a02ec04b006a350c8b79370809700d469d8147006a34ec02585ed1656017404084f121410176548805d18262674959405d862613c45208d0c8097338c0ac80011522000c5d480f503aa26940258c131ede02049d780d30375012e50183a90b7d00d600780350096017401b80090626017c030867100c601bc5068399051209fc501928f20b60eec2518f9720e61154276406f85221fdc3b490fd21be2dd40554063852617b405380aa80c3017c0078009010200dc14887f50f6a1fac83b8063151617b4030406383aa43f494c8cce80c329f45068b7522b9017e0078009010200dc14887eb20ee017c54585ed141a13c450192af14f9017e14887f70ed21fd43da81d521be0ea4501929909e2137202ec04b0ada08040258035057602048e490fb0fea1fdc3da876900ba43f486f90f920c2297c7b0405d80ba45bc506405d8576020402e8a39171a045a02ec2bb010243ec3fa927714fa472452f404b806a012c8b7828700a602a402e939880a745bc143805280bb43f42f58b0900a710d407888ff00a63d52025c00f001200d40408011009617a454780a903aa13c48cd939a8097003c00382910fea1ed454581d521fa337c278900e806b000c0258135006a17a48b78ba28097000c51281d5009600dc5a982bb1fb20202025c003116a0194076808122aa0ea4501802f0ada246c2c9820121da107c0928b86806f003c00d8021181d00d69c28134805f027c55e400fa42200bc01a800f114600dc5488c131a76338c182804f084a1d1201bc8a3005e00d401080f8805f00dc007916f0d7e2694025891b23ba52740be802f01ae05a2025d16f16560aec0824037807600d48b7817d002208840bf8ad2806b000c0078ba900422e8c8b78abd0bd605f409a400f809e000c27a837509e6003c01a8b93170e00ac99d8ba3174a238c212895900fd00d60158035006e13cc6838c0f02ce2a2a01bc4f50056337a01ac4f5006a17b45b68b08806b003c471808109e60dd40278425006a3a9c3a285ed04160c142f48ad302b6304201aca7d12b24cec546400f89ea13cc00181eb1512303401e81671a090026007866b01da0f3400481c32a3e492ca31400f8d26006c0108007001e00840248c0f11de151c5bf8c051842013c2238fdf182d006e00183330042006c01a8c5b14a2244c0038b6912520bec6379075123e1fb43fa80ef0f461ed415581a118cd00b62bd802d051e0c640e381b120a900d600d83330042000c5b48a5121fa13c417d401b8ca20ccc0108007006a006c7c186790fee1da43fa87b5000600dc5148107019d00de199800700364c2c30280351f0602b471380ef03fe0c3423e86350d99006e001801b0fda41c200dc01b066600845de8037000e1d2c727917c806f0ccc010801b006e2a9201ac01b066600840258aa5006a00de59f86511a9e07540018bbd28ae40ba01ac3330036001c01a827f006d01460018bbc809700d41998007003600dca6d80ad0ae6538402588a9070a137c351404b9df246eca6d403785920ccc0108a9f1abe0554302830d241e11ac3198669290a34648cb83d1235e151469b8f0f1a9100d600d83330042001c32886790fda1fd43d187b5006a389c077803713962a7c6af80ad09e2068416f8d370556352201bc333000e00dca70866723aa096436a40378666001c8ea8e2701de0c7432880210cf21fd43da87ed0f46006c5528a4709e2013c0d08d1f00fe0aac6a740358666006c0018021177a28a45db800703ee06d200dc333000e172c32883af006a006c33c875b0ffe49143f587f7092e069c3aa876907ba0b1c066803680370ccc01a8693000e012c01c823b00a2)))) (q (q (ReplayFast.packedGroup 6 0x41c8ce40fd820e316c630804501fa15742af82df1402317a07ecc63020e316c2f68ae5020a082c2f480fc820b31840018b63020a011403282910fda17b457287bb0bd2163c62f841f18b2280c0c6926f28e9041e0828c61008a0a443f6874b00062d8c0838f5504160c9c0778a7501e104160018b63020e292c0828c60820f043c083892f18b5043e6308907008a043c62d85ed0572423a087cef30159042e1488044820f17b457285e90fb6317a082d0fd05f503f60ad8c5e8003000416040f980022bb2074c0010629039e0008a5881cb000446e40e180024eba06cc0011aad035e000908281ab00049a640d380025012067c00126c1032e00092508187000495e40b3800247aa057c0010d2102ae00f92d4815300049d540a58a0242142a9407f800218e43cd406b904e0176a2089ee808b010c03580ad008a001ca4e804300ba011400386bf22de035c31d812080fb1484007405d808601ac056804f008a004433e87eb20ee1fcc3bf87ed0f22001c001867522de24bc07d85950b26087494d820b083e27fc2f7846900ba01fc00780110cfa1fd43da85510a56156423e841f00fa40bc43284b9090a145203ec0110cfa1fb43c880071196131403e83711e4d027e310864b0ca20c845ae405d8cfa1fb43a5817922fa062c51d404580860174021867500d602b449793c9008901fe0568443007a431c7e94045800247bc20f80ad08fa121494591c30bde184c022800f0cf61fb43f587f50f2241dc3da844305f600f42ac90c721e901ae119804280bb2d64a68404383c200ee01d804300ba01ac2788c5a80d700ec02e8bd50ca2013c637867b0fd6430c3f687a30036010c003810d00d60944007406b8a5a1284835910508d6534463b405d80ba00ec02186b7014a002202ec03b0006010c02e806b013e2ef459f89df0036018481787ed0fee1d2c3b4829f054a01fc1ee409f80d600ec0018043013e01843f587f720ee1d54054409f875e06a480184f1172d01ae01d8007009e309c0358c0520ea1fb43f587a32186012400790c10a7a41a49648c2080d713c4021405d8076010c02e801b025e006c61390750fd641dc035405d8076010c27880610fd641dc02e8c27180a01ae60b800722ba1ff49f7405d808600ec003805d00e201ac13f88f680d70ebc27884a52231017602184f11f7a00ec001800700d619e43f5907700e2003c04f8bbd00ba2e5a04fc74324ea1b42035c0430076001c8ff800307520ebc9198bbd0c7a0c6418d8e2706624f1202ec53d21d1010e01d804f0006010c00d8c7e808702b402182fb16d2017403087f50f6a31f4003822b001e4244637405d80c21fb43c88bd5123e03dc07980ef205e31f448681710392417c04f800f15d6110c1068421036650ac390806a808705c40568043117a2d5c5de83af20e24b5c88c8e5f0fd61fdc29581a7092e41dc3b48561019a0b1c13381cd0a622e5c723800e808702b4003805d073601843f687eb0fea1fdc3c887a320ee1d543da8043184e2fdc0248529182e003c049d0910392024a021c7a30f2202b42e58651060a247c817833f008602a467b8b3f01e60834115800f093a110c21081b3053e1c343c38fdb2296488c44e85008153247c8178043060a194419f87691fb241e41d7911924b6085c2b090af092e0b1c0d385a5047e03340dc82352215017614980ad00c21fb43f587f720ee1d543b4809f17ee257467b8305252a085c2b08fc71fb2393485781af048217e402e409f800e01c4040c0a1001d01be000926280c343ec74f403b809200ec1eb806f11461744851806107ae305c54a8929007901be1b283d7036a00ec5de806380920186a15800e80a713d417d402f86ea3864195400f8002003c9b086bb005d00e618283af0e9900de1e9866b0f3d00be000800f005e020401b81c50a4e0e6c9d5402f80c2027c0078693006e01bc003892f18ce303c4cd802f1a6e180c2b98fd903921b3a017c00f0d26018c149892f013e34b4017800f0d2600dc030806f125e027c6338c0f075e400c68380390482014c18283af20063e3492d8fd920f2446407981d7092e07ca031c09f006e01840378007015202ac0318c67132a303c1d7803904fe34dc12082972231018e03180a8815702a404f803700c201bc0038693001e273400783a7027e2e8a054c09f0d26003c4978b26813f01bc0f0803680df027c007806f0b96029e000809b031e14a41898827074e47ac060934105ea057c1e5826c813f01bc2e58015001d01be037800f002a003c04f806f006e0a443fa8693125e02ac05385ed1a5a000c93b8ba31a0e3e3433880ef02663fa4007852900c200dc2f68c6707360f9414887f70ed2262c1ef85ef03921ca41af93ff01d617fa053c0a90752029a054c00f06260e6c1f28182814f003c294806115ce0e6c1f2803700ca192c4c592450bde072408486cf01d61d3a04fc06f006e003c04f839b07ca0c4c2f68b25030a0ea410f84f12359027e007869307360f94189892f1a72027c4d684a90af615e450d409f8d26003c4978d2d006e341c801807f87520612037c00f00de018c02f40778136149c1d38213037d017e00083a7000625143ed831302d627c4059842f00bd01be000800f00c60e9c01b82910fda1e443a587bb00ca01bc00187db062604d40b58ce10aaa077a037c00f0fb6) (q (ReplayFast.packedGroup 6 0x1440358003246a246c2c981b50032012420f812f0252401c87c8a2080a302b40018083026a3ccc056800922de0142041c0ad001201442b68003172223542c98829083e1b4c5cf80450626039a038d0fb0fea1ed43f687a30f22024a035c5d1015a0024041805121f61fac83b813f014e00240018b69118601c404a800f00d62d5a09fc003036a43ec3fa87b5002a08ac85a800e82770194129412f888612fc0078499110d047654080f519a5040e1d883b30379036e8b792ad22820edc024835b068d00863f590770fda1e8c010853d20d2173c92440cd80220c4c1cc800922d2000c08184f11a22012416b800e814f17440538006812343ec3fa87b50fda1e8c3c88ed480cf3b24007405585221fac86187f30f8a01941998447220a16a42d684d9059e090c38189c28083033403140098012078414887ed0fea1e443da804f008201540568049001e029c843809124220bec2f48d011f7229da02ac00903c2209c1cc806505221fb408e8055083e4ce4105812f085e47843ea80da80ab14940048399016604740f082910fda002403389c92682082c14080551ed5019e2928009073207844138041023a0a443f6813b04163dac0778e8900ce1b349be84af013207ea09dc009073207842788313104e019415e82b501320a1465681330187052c7ce804f0186053409bc457030d04ce2929449004501d64138074825f0bf4004411d800644ac020c1e1001204bc52d81e10012010408e812f006e0a241cc88bf20b61f5483e412f904e0022090c4a3225104763ed800881c70a443f5907700ca262c8888e710bde038a004c0410011043628a800e80c70b1c0d240218fd6430c83b87ed0f46492429e813305a24442004c063001202b417d810d0006008414887f70ed21fd43da83130bda04840688a09162a437c94c83a91f4e2c1a004c10d0afe0024086811d09e2172c02485ed009e008414887f50f6a1fac86190770fda1e8c032812f026e2cdc50c90f915e504de007812f222220bc168813314162b9487c8b18826712847319105065241a2097c00f23b614c49f4411d821a0124007802105221fd43da857f0bda0574791916d0bd200240ea90911691043608680630239036611180d8823b02b41cd81e10bda0244032829106262c54270800f05ae39c47f48b06821b0e6c08684f10a4e4e940f08251062604142a4924107920612082c31309e20652031c003020a008414887f50f6a12ec05685ed0242018c87e8ab521f204bc08b4063897602b40318a18820b00540f082910fda1e44115800f210e013a07ec15702c20e1c522922280d70f645de81a9075e3caa02ec043026601741af83130b990176021806b000613c407e804305221fb438a805d039204142958ecb001e04bc08e81310a6206d40488a9501ea0a8a098d0a3177904be14887ed0f2217b4090853114322b248e58b14824317b414887ed0f221d2c0da80911366283a082c1c900ba010c2788104823b2c34508410580ca4e6c0da818b2942040a07ec4f10159038e1f6800e80bb010c27881e7015a007c02e404d8092000c5dd80e31546003c08280fd009a31ec1088c25025e35946a684f1257633d45a080f5023a0724550411d8cae52641d4880a820b2eec0268c7b13b22154082884481fb038c551812f1aca347432a804d18f6012442288a3001e08941d48d4d0682260c0b989b481c701342e88c7a809b03f40718aa3023a33d407a804d167a0f646a6821b021d04760268049001e038c08e404d81c601340978d6501c62a8c1ec81211a3a012400782251a9a2674612821b0caa05ec092c15726de0ea44da4121825e012400780e315460f646b28d4d043613c467a80f51541038e0978d6501c604bc6b28125025e04846b2412f8092034c007807b1a9a000c5dd8aa3043604bc67a80f50262347487085f4826304bc07f89d9144d04be007852501c20472054c3bd1d0901366a68aa303aa013440c8750809b01241cc800f154603d467a81d513b2149415280a909e235941128d1d0caa013425087c91ac2173c3c0411d9a9a2d04451821b009e13c468e852d09421e042a9846b0f6653443ce91050229043e15085f71efd038e09789d901c601d405340e3802a353408781210456003c07183df0ec61d843d190770d3a1a6c2f7861f20b2537c27f40e38a5204bc189839b0ce204841ec89d9039238ec0758109023a03940cb81c701c504be61284f119ea133c0908d4d02e2043c874883b100620140e4874b0f461d640018bbb252a435c72d80ef21d6417c00741259a9a0e0468e4121875e309418983a913b2061208ecd4d18f62eec0ab89d902ca057c087800f02420f7408e8b3d0136063c06041218ec61d843d190771ebd04761498b4118f60a7c9e88c25140204548dc88030e961e8c88b8320822f0124007410f8a5614d495d8e471a39041e0b2828900e2261c742410598f61afc1db8c25060a0ef46b28657072a041406791e10e922a8ca398cf4820b432c83b8b410092228c00792bb19ea353434b849d1ea617bc4b586ca81fb000c5dd4053820a316c07e805318c6205c847405381fa49345e7800316c61aec0828c5b0bd217b462f8ae503b2174c06b82df18b238542f78a4b0aba041c3a4947300a5041e32b907725de1a5c24c928924dd041601580fd98c2011448380fd006e) (ReplayFast.packedGroup 6 0xd7c27880010cd615242529048809700ec03280030022007400285250d9a51244bc804f0c6a0d5c22c835f030e098418b404180ca0d7c7b4403b84660012008c011044e0864002804500ca13c401d8cad0626014402581570082132c0614051800a0114189803b06be0044114820b05221fb43a584f1009e000c00481b51a220c9c190864f01de189431383071d1201548948d4902561732025c0510076001c008822900120014006804509e208641af822704160a443fa87b50fda1e8c3a58715009603bc74491290f063c7c00784a5055643e402940518076001400882290416011414887ed0f461d2c00684f1000600245148a9515020c9c8b880ef001e3a2478f91288097001c0018009064e3a545b440418022089c10c8005007632b40228e89234a44a201dc04506be0044114820b05221fb43a5800d000e000c0048087010a21244618327137a3bd2011d44912fe0e944e54011800a14940658005004610dc008824509960114406842f083e0a443f9877f00ca013c17e803b00da11a201dc35f001a001c138824d022200ca011c689000a0114292802304aa00ea011c80d000a13c422b8005008a0194027852506be01640c3814b028613340118021849a1d72008d1e50009003600284f100220d14004800d1a3617ac0538b1a802301142678021284e0042013c163001d004600280450042133c008842f288a00840088577000a10bc21b8007015500860068005002210bc21b8345001200844e58015040e4b52010c011009e107c02282910fe61dfc0329066801b011400686350c6619ac3388009110e0d142528549008a01941af9048801b001400884c7000a01dc0028045002210dc2178003068a03a4a5592d5068a011403280090112009c0428889059a185c006401180220e6c00285272892092c0228021012e32b4126803b81660d7c1394021800a092c2939449095a12ac022804b26f9006e255800e80230014293944900221bd4256824a8023082c0088015001e0d1400480050a4e512402282910fda1d2c001839b0626006c0da8037064e44046a780ef10a225e4436401b802a003c1a28009000a149ca24804505221fd43da87ed0e96006c19380ef0aa245ac4bc900d020a347a00dc04506260d14001800901da06145de83a901c5004600284ab0495001e9088044800b00148b78011000a006c1d3800705221fb402880ef0a52026c050819b0033059400740078022006c01d80190416001c0ad80048033001c0028019015a0024817806111de1fb40838080803700ec0208011000a002402e801b00c6210c5288b750041018e03286810031006e00d8019001230a202ec019015a002484a40418076004402080ad000600240984041800e0104066800480830a44002804907320c4c038403b86e209f40024011800a45bc008402180ca192c00282931316087c92286d1092e069c0204011801200ec0088c4d00ca02b467b895d007a3b049bd8fe900ca192c00282931316087c92286d10a72075c0314011800a0e7c9bd805d0ed90016010800506660d24105902f003100160108005065a08bc10e820b015a0194008856d0592006403f803d17fe192c04183210c4e19ec3f58b0f20ee2a5c0074083800a0194056915717fd01fe010800501ba107c03f87510ea61e5c3fb8e2e80ff0084002832d0416037420f80ad00ca0064001809f0642189c6ad40058032011414887ed0e961e4403f80930416025402282910fda1d2c00c80910126082c010822f010601fc1af8321064e0c1c18480f701ea029400a903d268a192c3fa87b5050e411c20080b10bd62a644278aa714aa049c0f7800513ee02f408140b18c961fcc3e28a15142620445028f05024e02c41d889f6814b00842e880da812700842cc80210cea0ba4010807f083e031c007852105221fb43c884bf0932511c21884392782020c33a80d5211649746b1852b1d6a4ad2048c021008a01fc14887ed0f2215b4048820b008a01fc14887ed0f221d2c00c8093012b107c4f34093a3de0082041c07f05221fb43c8874b00420064041809304160c8431384bf083e47ba049c021010615b403f82910fda1e44048c1c1083e04ba041c0ad00fe008400c8675010617ac87e892f1431020e01080ad003201fc33a90fd125e2aba03fc0ad00fe2c549728019015a01fc4ba867505221fb43a580210ada03ec91a820b06420c0c06c84f680ff00f414887f50f6a008403f80830bd648441798015009229dc7dc800e810701fc1489211002a00f43fa87b501a2424408b407f804200f414887eb20ee1fb43d1874b003215b491a820b0642189c3ee811680d70b1c0fa40218086008400480ad19ee019401e86f301c60ea4189835f2522094c669402180a2010c0358021002901c6a35800e804301ac29486c301de02b401082470a520a443fa87b50fda1e8c0328009073608ac189800f093a02947c084a5012e0174111867100fe03ac072402181de01ac29486c3009e14a414887ed0f4600241cd822b001e01c40108d1100ba27bc0cb93ff01f901ae00c80ad00060024098805101ea0fe454a804306be038c1d4813b1d9e0472028cf8d003301ac0288019001208dc0018083145100668b7805100d6000c00c8135254617ac55c8083836a024408b4019808a48448e4856d05221fd43da87ed0f22))) (q (ReplayFast.packedGroup 6 0xdc086405781660154296805680b7017c02d408580fa017c03b404f88c6013a041c45d009d020622f804e80ff1184027407b888e013a007c517001d01de28c800e80eb146c007405f88ee003a024c479001d010625b800e807f148c00740378a3e003a018c02b01a100a60648cf680475484367400d8046017c02085ed009a05f400640238016012c0068095006201042f6804d036a00a4096800f036a00342b68023040247bc048841f27a643e2018c095001a002c02581b50052008c7f68093005a280a006c0050bd600340204023804600dc0188004806f17ac2f4804128960132018c023006201342f687db008100c6005892f004500a629585310a6a003c764809e804b17ac002401781ea429a009c09d03aa01b2005c6b70026002c1e9951f079a0c4c01b90bb08a60922005c01300ea1adc03d800b06a6009418c801707a21754124401780ea1adc01280290181002e009807b0cbe002a009c01307321adc8f0801707a2004c070847f0732144c05b80750d6e03fc35686af0c2e504c2448485052a115c11385da8027238c00b8013024601fc009920f007d004e00b80b70c2e0c340098adf0017001407f82330015004e00b83d10c2e46bc05b830d0c6e504c34780bf08a60e4c07f82330c6a004c00181ff051e11f419e93bf0999004e00b83d1017e02dc03a80490c2e2b7c18691af0c6a18dc07f84530726504c347826f002607fc23e93108027031c13680312112004a024c6b70102483c00b8007017e02dc41485b91235005e00b860d06a60f3c33491af0092152a00bc0c10d6e4c2c175801700ee020632f81530d05005e04480870152547c9858015002e0b9c04088e3009a17b40304081800600ac11980b1014e028405680a5130a02aa00bd30b002e00a40018275047200ac03b407f80ea00ac16d407b80ea41b435b94850c6615ec012407596fe4c2c03a82fd02de01de00285eb00c101d630486b70c3500b6006807700f60e6402f91e1094601d40f887db09fa0e64016808b0132120c019813301be06aa03bc00300f64b9c03d80770afa013203bc04f0092003c03d83a900be17a40028f4f018e17042ae807700fe056c105858f0f7e1e5c843407f80be00f417d8011012207541ef87631c9e4ce203bc3a9084a163401e82fb002202440ea83df0e9a1d84182907700ee46e41e6805080f70a24006405f8d7e48b448b81b7073e4c24057830b018100fe0058004807717a4002400d800a45bc005c5e900990016002916f0015001601f800b001a0214002803b0092003c03f80b500be025c04181d5010213c403d8655094204943bd405f800a00ec024800b007e02d4006808502321ef402f813504164f4404040658bda0132005c00b012e00340428065007e01fc0ea8003026a043c07780f1000d020e03f800d010a001401d8fed009202d2005c03f0016001a01fc117000a00ec03f808301aa001c01f8005007613e405a807f001a021404b81d501b202f404040d9801a0214002883b007502f603f80050076020c04b800d010a075406a8007154203bc05e9459026903568b78065000604d400a800d010a01fc04b80bd01a70754087400180022a6a026c00100990346000811a811b000404640cd800205da063c0010229030e0008a2e817b000451f40bb8002295a05ac0011b3102ce0008d168163000446840ad800223ea055c00110b5029e00089c0814b00044b840a18002248a04fc001173902760008a16812f0004556409580022dba049c00116b502460008b8e810b00046424083800233fa040c001185d01fe0008d5480f70004693407980022f6a03bc00117f901ce0008b1280e3000459a406d80022bc2032c001168d018e0008b4a80c3000444d405d8002307202cc0011911015e0008d2a80ab00046ac40518002340a025c0011791011e0008adc808b0004558404380022c82020c001158d00ee0008d6c8047000451640218002290a008c00114f100362e88001001a003c4518cff0042000c09a824f002100860008003026a228c51f401180020402006c00d073e1afc29080ae801b00044fa8371000201cc5a040058002001403d8c848013170402740058002355400080d3155a000c09a8005147e0754004810f168d002600080d3000a0f6405a916f009900160008d551fae001c0008005168d001e0008b40800b00040698aad03aa000c09a810f046628fa000c00500023d54000804506be001c13b8005001a10dc2178007008601141af810b0fe61dfc032804f0a4a002412a824d09e2008c7ce8ad4801b0014022835f000e019402784f1001a095409b400d8002001c022835f04ed001e002804506be01e40a58143000e1b340108132800f050c002800d008a0d7c03c814b1d12001c8de85cd09e20044023806d0086042c3f9877f00ca013c004841f08ce02ec9638040800f010c01d800d000e0024424891303aa26c2021c14f000a0034000804506be14940088043086e02742178065000e50fc34f827b028205241229429016626f40ed87f0808700340028525289201141af800703d2052405f834b0d9900ee022835f00ca3f3a000c03b00860a443f6874b0e2a00ec03280070012082c008800d000600040778839064e0d7c0fc8a2916d22b041d1901f05363dfa000c04b009200ec02b824500ca00ec00880050012) (q (ReplayFast.packedGroup 6 0xbc021400d80764a1401a92830f223afc067804a800b000c0da8047008a14d403d80350561000602c86350052009c0198003000a00d400b81b5250a03141d789650bd204d403e8001001a043200bc029000a00d4013803b006600e400b803d093642b43ca878f0f321dfc01f8c1917ca0024027403fa0ee53d410b403d806a300c2f6830516321d1406b8a7e802f00140148035004e00cc94285e90bda00ec00b8b1f1812035c18287451509005e0138005006600e40148035250a0b7c00485ed00b218cc01d8001001a1794836801715a20bf406b82a7287228dc0a78d90802f00e48368029004e0ebc7ca8965070e0212002c03b0052009c0198003000a301460b8b57002e033c51e4005805200e40138033002a000c00281b5176e2e5c03d8535039a458ca384005804e016431a80290066004c34980630a5600ac030886d000a0082015c52b000614c403e805b021900a60198013004e004601e804d002200ac11b802919a500ae0268003075e00fc02680630a5614c429a802a805314d403140278016019c01380290076016402a801300bf336c6058035060a17b459180d70e8a2a1a014c0331a3d009e009806500f619640138c2717fe00d42f482b100be30c2013c02900ce3dc407a830500ca01ec01c8087154a009c2678695006e115c820406780ca000c5de8b5d0cb6004c0198b91173e00d403d85e9056204d402fc52b006e017c02c807d0c6a0432032c00b0072000c6168d5f1786004c0198cfd05be126c01a8f71097e0b743cc87530076462406b8b4480c70c141d793d127162bdc19d401783aa005a030cc171ee2344202ed03d2076020474c40378a5a14f401b40019c2a000202cd0ff0001015e2e98000805b00b436b40558cc60002029c02d18e101460168052809b00b417d404b805a2942024c02d18dd011e0168b6a808b00b45b44043805a2f4a015c0010bda17a435d802b1622019c583402b80fa032a008c00100221aec0158bf70bda035c5674011802228d2020c377000100fe1c08b8480771aec0004039a44e000201bc0010d7600ac6a780370012354c33093f0806f000427a80010056353c01e80350d7617b459b80cb06ee121481e40118022009401b802d007a0bec4ce84b50f5e41dc1be85ef000200ac2e98112806f002c00083770022001c014c0290002133c913845719fa00c603d8009208500460088001005613cc6694011807a0044018803389e60002018c00b19b50046000924d006200442f68b06802300b417d81d5005a15fc17d85ed0de62b3c008883a8063000401885e909e6335a018c001006200cc9268bf0806700b41cc82fb03aa004487980010d760ea407c886a806300b400082fb03aa4cfc3b0907703f900be182865b006a1574034402d800200941ca802e804b49340004021814600f200fce2b1eca02047b4401b8e4a3d1200cc2e108da020c8e34005807e001200ac6530caa0b7a009c4f50001003e03f8e9a800f00ac000c00704660002003c04d003e003c016800f002a001c032809c800f003c005800700420134009806500c601c425a93771cc5004e00084f10049001e000800b001e006c29284f1000e017c00c807500264052016c5ed00d9008600a8021001e001c005804d0bda0004278804300c600b403d86550f5e031c83b94d10d36015c02f402d8002007c278806d0086018c04e84b500e100962f680428043007c00780010016013427885ed00da010c03183af00f6011c0638a01000d007e45180008033017c00d8036802702fc2a7400d88d63cb402f40018016004c02685ed001e01cc0318071006a007c0008043093600341b292110199003602685ed003e0032009d16f000213da006c09d0026005c00640118a5614c4033400fa2de013401d802d236e0a24919831b0242056a000c01f0001001600c800e8003000400684f1002200140614011800213c4008800500e50046000839500de01f40068049049e011c002c5ed0bd601340be8004800313c4006831d00920004046802100ba01e406980468003002c006831d09e2133c00880c3017600cc00085ed009a0094105803127a216d401c87351dda03cc29b806a804b48d40124011801a002c86b874b0ec60144008804500b2034c02a401189e2002c00890d70e961d8c028874920ee195c2f685eb009a0014025804080a30274031806d254e01c2025d0d70ea21e5c26185ed083e17ac02691ef00090046008807305f6034c01e404986260034278804b0092030a025d21106260034278804b013a01cc036835f00e2004c94883a907be1d8c3a587910a660c9c85b804d04162452025c3130093088c2f580050bda01342b691c901cd0106033805f0a5629ba019c04b00a1008e01f800e803f002c497801580ca174400f8061002a002c067807100c6009c298868700da0e6c01980471c9a201c3da90910392042411e874f0c26008a019c01f00c2002c0388063004e0c4c01980c70ca606141d4907e8067007c5008014804f0064005803f004e022c05b80b91c7a01da013c01f002a009c1cd949107220e3c31d9174804f00fc00f801500820e6c0e38fc51c0e2ee493c803307222bbc01340418082012403a4077803200fc03b401f8016033c35f801f0136063c060815f1f8a0662006c0030019021e01a86288097012c07a8044806f) (ReplayFast.packedGroup 4 0x41004a00e401d800b0002000c00b80130066001400380090062017c5cf4009800e00140008143027a00e400b801f0026002c0018bc319fa0b7401a801900b9001e0028001028604f401c8017003e00cc00980070016000c68f8d5f148e01ec00c90431d3601fc02e40058002050c0198039002e001c08f80110012001400d8c051842305c03d8015001e410a002c0110012016432480330072001c0288005001a012200dc007002200240008143027a00e400b801f00b218d401992b90026002c001801b036a344403180210a5600dc011401b875e0164324863500564e3a008c0130066001c0084019800204f40a080332572064c0a180130072001c001891905aa4aa47184009800200cc95c8141027a050c0098039002e001c08f8003001206d400d802704f209dc17e820b055e00749ce801906b21cd451d402780b218dc0008143006600e40038003004d006e01d80ce801300d40008033007200ec08f801505be002406780590c6e000401992b90026050409e81430072001c001801b004f009c4e3827b017e0b8c09c805715b5009e83692b900160be401683928037001c001827904ee0bf400e82af273a006c2f6808e802f139c22b40158caa126c29a88e88003001c0148039004e00cc00a800100a2001400680530092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38083 : (runProg 6 (evenMask 217) (s38083,get4 s38083 0) p38083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h104 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38083 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4921,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1666 1),Z5473,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2850 u56 56),(R Z6666 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4226 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),Z5023,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5645,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u108 Z3116 108),(R Z6816 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u76 Z470 76),Z4431,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5254 u100 100),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5785,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z6950,Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4602,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1479 93),(R Z5361 u100 100),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u54 Z2561 54),Z5994,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3658,(R Z7172 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4063,(R Z7665 u116 116),(R u65 Z25 65)⟩,⟨Z897,Z4942,Z897,Z897⟩,⟨Z1714,Z5494,Z1714,Z1714⟩,⟨(R u57 Z2941 57),(R Z6729 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4252,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1092 54),Z5043,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2095 57),(R Z5676 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3246,(R (R Z6846 u28 28) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R Z514 u12 12),Z4463,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5283,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5807,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3471,Z6985,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),Z4642,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R Z5390 u112 112),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2620,(R Z6094 u116 116),Z2620,Z2620⟩,⟨Z3733,Z7299,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u112 112),(R Z7751 u28 28),(R u1 Z42 1)⟩,⟨Z935,Z4962,Z935,Z935⟩,⟨Z1768,(R Z5594 u100 100),Z1768,Z1768⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6756,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4291,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u7 Z1132 7),Z5202,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5696 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4496 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1366 u28 28),Z5303,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2439,Z5831,Z2439,Z2439⟩,⟨Z3545,Z7061,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z748 71),(R Z4668 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,Z5410,Z1585,Z1585⟩,⟨Z2669,(R Z6342 u116 116),Z2669,Z2669⟩,⟨Z3784,Z7427,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4190,Z7831,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4995 u100 100) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1834,Z5623,Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z6787,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4331,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5235 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2221 108),Z5764,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z631 93),Z4567,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1429 84),Z5342,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2515 57),Z5858,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,(R Z7126 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z785 76),Z4694,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5445 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6526 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3835,Z7487,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7615,(R u1 Z13 1)⟩,⟨Z859,Z4927,Z859,Z859⟩,⟨(R u1 Z1678 1),Z5477,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 Z2856 120),Z6714,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4232,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5029 u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5652,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u126 Z3203 126),Z6822,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4439,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1245 57),Z5269,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2325,Z5791,Z2325,Z2325⟩,⟨Z3441,(R Z6961 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z684,Z4615,Z684,Z684⟩,⟨(R u93 Z1490 93),(R Z5375 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u54 Z2573 54),Z6018,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3666,(R Z7217 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4074 u100 100),(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z4946,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1732,Z5499,Z1732,Z1732⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6735,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4266 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,Z5049,Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z5681 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3257,(R Z6854 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u76 Z520 76),(R Z4474 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1336,Z5288,Z1336,Z1336⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5813,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3500,(R Z7007 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z4647,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5395,Z1553,Z1553⟩,⟨Z2634,Z6138,Z2634,Z2634⟩,⟨Z3739,Z7314,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R (R Z7766 u28 28) u116 116),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4981,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z5609,Z1787,Z1787⟩,⟨Z3018,Z6764,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z339 7),Z4298,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5207,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2166 108),(R Z5703 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3322,Z6888,Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4506 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z5838 u112 112),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3563,Z7074,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4675,Z758,Z758⟩,⟨(R u93 Z1590 93),Z5417,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6394 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3799,(R Z7446 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4196,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5000 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5627,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u121 Z3056 121),Z6794,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R Z5240 u112 112),Z1184,Z1184⟩,⟨Z2226,(R Z5769 u112 112),Z2226,Z2226⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z638,Z4574,Z638,Z638⟩,⟨Z1433,Z5346,Z1433,Z1433⟩,⟨(R u57 Z2525 57),Z5865,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,(R (R Z7135 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z4703,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1639,(R Z5449 u100 100),Z1639,Z1639⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6546 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3854,(R Z7510 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4053,(R Z7630 u116 116),(R u1 Z17 1)⟩,⟨Z881,Z4931,Z881,Z881⟩,⟨(R u65 Z1695 65),Z5484,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2877 u103 103),Z6718,(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R Z269 u38 38),Z4237,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1072,Z5034,Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5667 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6832,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4447,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1271 121),Z5273,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z5796 u112 112),Z2336,Z2336⟩,⟨Z3449,Z6971,Z3449,Z3449⟩⟩,⟨⟨Z696,(R Z4622 u112 112),Z696,Z696⟩,⟨(R (R u93 Z1498 93) u125 125),Z5381,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2596,Z6034,Z2596,Z2596⟩,⟨Z3708,(R Z7251 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4083,(R Z7721 u116 116),(R u65 Z33 65)⟩,⟨Z907,Z4953,Z907,Z907⟩,⟨(R u102 Z1744 102),Z5505,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2953 121),Z6742,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4282,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1116,Z5056,Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R Z5686 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3261 u125 125),Z6862,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4486 u100 100) u112 112),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1340,(R Z5293 u112 112),Z1340,Z1340⟩,⟨Z2404,(R Z5819 u112 112),Z2404,Z2404⟩,⟨Z3506,(R Z7020 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),(R Z4652 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1562,(R Z5399 u112 112),Z1562,Z1562⟩,⟨Z2656,(R Z6162 u116 116),Z2656,Z2656⟩,⟨Z3759,(R Z7355 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,Z7795,(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4985,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1805,Z5613,Z1805,Z1805⟩,⟨(R u57 Z3022 57),Z6773,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4308,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5213,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5754 u112 112),Z2204,Z2204⟩,⟨Z3333,Z6892,Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4555,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1393,Z5318,Z1393,Z1393⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5845 u112 112),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7097 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z772,Z4679,Z772,Z772⟩,⟨(R u93 Z1595 93),Z5435,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u54 Z2725 54),(R Z6442 u116 116),(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3818,Z7454,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4204,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1017 84),(R Z5014 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u38 38),(R Z5633 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z3060 121),Z6799,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z446,Z4350,Z446,Z446⟩,⟨(R Z1206 u56 56),Z5245,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5774,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩,⟨⟨Z652,Z4584,Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5351,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2542 121),Z5958,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R Z7150 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),Z4714,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1653,Z5464,Z1653,Z1653⟩,⟨Z2836,(R Z6594 u116 116),Z2836,Z2836⟩,⟨Z3861,(R Z7568 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R Z7645 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z4936,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R Z5489 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6723,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R u102 Z292 102),Z4247,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1082,(R Z5038 u112 112),Z1082,Z1082⟩,⟨Z2083,(R Z5672 u100 100),Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6840 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z485,Z4452,Z485,Z485⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5278 u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),Z5802,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨Z702,Z4627,Z702,Z702⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5385,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6066,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3715,(R Z7270 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4089,(R (R Z7739 u28 28) u116 116),(R u1 Z37 1)⟩,⟨Z915,Z4958,Z915,Z915⟩,⟨(R u102 Z1757 102),(R Z5590 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2961 121),Z6748,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4287 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u118 118),Z5198,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R (R Z5691 u100 100) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3294 126),Z6868,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z545,(R Z4491 u100 100),Z545,Z545⟩,⟨(R Z1362 u28 28),Z5298,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2411,Z5824,Z2411,Z2411⟩,⟨Z3522,Z7046,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R Z4659 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1581 93),Z5404,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2662 u116 116),(R Z6226 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3764,(R Z7409 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z87,Z4115,(R Z7815 u116 116),Z87⟩,⟨Z958,Z4990,Z958,Z958⟩,⟨(R Z1817 u103 103),(R Z5618 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z3032 57),(R Z6783 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4319,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1165 71),Z5217,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2213 u44 44),Z5759,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R Z620 u29 29),(R Z4563 u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),Z5323,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5852 u112 112),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3575,Z7115,Z3575,Z3575⟩⟩,⟨⟨(R Z779 u12 12),Z4688,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z5439,Z1606,Z1606⟩,⟨(R Z2745 u61 61),(R Z6494 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3824,(R Z7466 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4215,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5019,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z5639,Z1914,Z1914⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6808 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4363,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5250 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2295,Z5779,Z2295,Z2295⟩,⟨Z3413,Z6939,Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z4594 u112 112),Z663,Z663⟩,⟨(R u93 Z1474 93),(R (R Z5356 u100 100) u112 112),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u121 Z2550 121),Z5978,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7157,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),Z4719,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1657,Z5468,Z1657,Z1657⟩,⟨Z2842,Z6626,Z2842,Z2842⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7602,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1669 1),(R Z5474 u112 112),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u120 Z2852 120),(R Z6702 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4227 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z5024,Z1053,Z1053⟩,⟨(R u102 Z1957 102),Z5646,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3119 u116 116),Z6817,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z472,Z4432,Z472,Z472⟩,⟨Z1235,(R Z5256 u100 100),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z5788,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩,⟨⟨Z679,Z4603,Z679,Z679⟩,⟨(R u93 Z1481 93),(R Z5362 u100 100),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2563,Z5998,Z2563,Z2563⟩,⟨Z3661,(R Z7192 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4064,(R Z7671 u116 116),(R u65 Z26 65)⟩,⟨Z899,Z4943,Z899,Z899⟩,⟨Z1715,Z5495,Z1715,Z1715⟩,⟨(R u57 Z2945 57),Z6731,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4262,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1095 54),Z5045,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2097 57),(R Z5678 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3247,(R Z6847 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R Z515 u12 12),Z4464,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5284,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z5809,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z6990 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z4643,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),Z5391,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2623,Z6118,Z2623,Z2623⟩,⟨Z3735,Z7300,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4097,(R (R Z7752 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4964,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,(R Z5596 u100 100),Z1770,Z1770⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6757,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4292,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5203,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5697 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z6885,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4497 u100 100),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1374,Z5305,Z1374,Z1374⟩,⟨Z2440,Z5833,Z2440,Z2440⟩,⟨Z3546,Z7062,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z749 71),(R Z4670 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1586,Z5411,Z1586,Z1586⟩,⟨Z2674,(R Z6362 u28 28),Z2674,Z2674⟩,⟨Z3787,(R Z7432 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4191,(R Z7832 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4996 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5624,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u121 Z3047 121),Z6790,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5237,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2222 108),Z5766,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3359,(R Z6915 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4570,Z632,Z632⟩,⟨(R u76 Z1430 76),Z5343,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2516 57),Z5859,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R Z7128 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z787,Z4695,Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5446 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6534 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3837,(R Z7491 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3947 u112 112),(R Z7616 u116 116),(R u1 Z14 1)⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5480,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2858 120),Z6715,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4234,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1060 93),Z5030,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5663 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 Z3205 126),Z6823,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4443 u112 112),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1265 121),(R Z5270 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,Z5792,Z2330,Z2330⟩,⟨Z3443,Z6964,Z3443,Z3443⟩⟩,⟨⟨Z685,Z4616,Z685,Z685⟩,⟨(R (R u93 Z1495 93) u125 125),Z5376,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2576,(R Z6022 u116 116),Z2576,Z2576⟩,⟨Z3668,Z7220,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4075 u100 100),(R (R Z7695 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z4948,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1734 u38 38),Z5501,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2949 121),(R Z6738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4267 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,Z5050,Z1108,Z1108⟩,⟨(R u121 Z2115 121),(R Z5682 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3258 u125 125),Z6856,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4478 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1337,Z5290,Z1337,Z1337⟩,⟨Z2401,Z5816,Z2401,Z2401⟩,⟨Z3501,Z7009,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z4649 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,Z5396,Z1558,Z1558⟩,⟨Z2635,Z6142,Z2635,Z2635⟩,⟨Z3741,(R Z7322 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R (R Z7768 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z943,Z4982,Z943,Z943⟩,⟨Z1788,(R Z5610 u112 112),Z1788,Z1788⟩,⟨(R u57 Z3019 57),Z6766,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4300,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5209,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2177 108),(R Z5704 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,Z6889,Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4508 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1390,Z5312,Z1390,Z1390⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z5839 u112 112),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3564,Z7075,Z3564,Z3564⟩⟩,⟨⟨Z761,Z4676,Z761,Z761⟩,⟨(R u93 Z1591 93),(R Z5431 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2719,(R Z6410 u28 28),Z2719,Z2719⟩,⟨Z3803,(R Z7447 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4201,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5001 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,Z5628,Z1871,Z1871⟩,⟨(R u121 Z3057 121),Z6795,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4343 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,Z5241,Z1196,Z1196⟩,⟨Z2233,(R Z5770 u112 112),Z2233,Z2233⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨(R u93 Z641 93),Z4575,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5347,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7138,Z3620,Z3620⟩⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨Z1640,(R Z5450 u100 100),Z1640,Z1640⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6558 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3858,Z7513,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4054,Z7631,(R u1 Z18 1)⟩,⟨Z882,Z4932,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6719,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4239,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1076,Z5035,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5668 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z482 76),Z4448,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5275,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2339,(R Z5797 u112 112),Z2339,Z2339⟩,⟨Z3451,(R Z6972 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z699,(R Z4623 u112 112),Z699,Z699⟩,⟨(R (R u93 Z1499 93) u125 125),Z5382,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6050,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3710,(R Z7254 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,(R Z7734 u28 28),(R u65 Z34 65)⟩,⟨Z908,(R Z4954 u100 100),Z908,Z908⟩,⟨Z1746,Z5508,Z1746,Z1746⟩,⟨(R u121 Z2955 121),Z6745,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4283,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1119,Z5193,Z1119,Z1119⟩,⟨(R u121 Z2123 121),(R (R Z5687 u100 100) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3263 u125 125),Z6863,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4487 u100 100) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1341,(R Z5294 u112 112),Z1341,Z1341⟩,⟨Z2406,(R Z5821 u112 112),Z2406,Z2406⟩,⟨Z3517,Z7021,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R Z4654 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1563,(R Z5401 u112 112),Z1563,Z1563⟩,⟨Z2658,(R Z6194 u28 28),Z2658,Z2658⟩,⟨Z3760,(R Z7356 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4107,Z7797,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4986,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5615,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z3029 57),Z6780,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4311,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5214,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5755,Z2207,Z2207⟩,⟨Z3337,Z6893,Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4558,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1421,Z5319,Z1421,Z1421⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5846 u112 112),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩,⟨⟨Z773,Z4680,Z773,Z773⟩,⟨Z1597,(R Z5436 u112 112),Z1597,Z1597⟩,⟨(R u54 Z2729 54),Z6446,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3820,Z7458,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4205 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5015,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z5634 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3069,(R Z6804 u116 116),Z3069,Z3069⟩⟩,⟨⟨Z450,Z4351,Z450,Z450⟩,⟨(R (R Z1207 u20 20) u56 56),Z5246,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5775,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3386,Z6935,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4587,Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z5353 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2544 121),Z5962,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7152,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z825 1),Z4715,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,Z5465,Z1654,Z1654⟩,⟨Z2838,Z6602,Z2838,Z2838⟩,⟨Z3862,(R Z7578 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R Z7646 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z4937,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),(R Z5490 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6724,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u102 Z293 102),Z4248,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u54 Z1086 54),(R Z5040 u112 112),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u57 Z2086 57),(R (R Z5673 u100 100) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6841 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z486,Z4454,Z486,Z486⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5279,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),Z5803,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩,⟨⟨Z703,Z4628,Z703,Z703⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5386,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2613,Z6074,Z2613,Z2613⟩,⟨Z3716,(R Z7276 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R Z7741 u28 28),(R u1 Z38 1)⟩,⟨Z917,(R Z4959 u112 112),Z917,Z917⟩,⟨(R Z1762 u100 100),(R (R Z5591 u100 100) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2962 121),Z6749,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4288 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),Z5199,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,(R (R Z5692 u100 100) u112 112),Z2136,Z2136⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4492 u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1363 u28 28),Z5299,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2412,Z5826,Z2412,Z2412⟩,⟨Z3524,(R Z7051 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R Z4660 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1582 93),Z5406,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2663 u116 116),(R Z6254 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3776,(R Z7413 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4116,(R Z7817 u116 116),Z88⟩,⟨Z969,(R Z4992 u100 100),Z969,Z969⟩,⟨Z1821,Z5619,Z1821,Z1821⟩,⟨(R u57 Z3033 57),Z6784,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4320,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z5218,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2214 u44 44),Z5760,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3352,(R Z6899 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z621,(R Z4564 u112 112),Z621,Z621⟩,⟨(R u76 Z1426 76),Z5325,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2507,Z5853,Z2507,Z2507⟩,⟨Z3579,(R Z7116 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z780 u12 12),Z4690,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z5441,Z1614,Z1614⟩,⟨Z2758,Z6502,Z2758,Z2758⟩,⟨Z3825,(R Z7472 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z194,Z4216,Z194,Z194⟩,⟨(R (R u84 Z1022 84) u116 116),Z5020,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1923 u103 103),Z5641,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6810,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4364,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1219 84),(R (R Z5251 u100 100) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,Z5781,Z2310,Z2310⟩,⟨Z3415,Z6943,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4595 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u93 Z1475 93),(R Z5357 u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u121 Z2551 121),Z5982,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3649,Z7160,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),Z4730,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1658,Z5469,Z1658,Z1658⟩,⟨Z2843,Z6642,Z2843,Z2843⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7605,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4924,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),Z5475,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2853 120),(R Z6710 u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4228 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),Z5025,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5648,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 Z3200 126),Z6818,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,Z4435,Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5257 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5789 u112 112),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,(R Z6957 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z680,Z4606,Z680,Z680⟩,⟨(R u93 Z1484 93),Z5373,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u54 Z2567 54),Z6002,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3663,Z7195,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4071,(R Z7676 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),Z4944,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1726,Z5497,Z1726,Z1726⟩,⟨(R u57 Z2946 57),Z6732,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4263,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),Z5046,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2099 57),(R Z5679 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3255,Z6848,Z3255,Z3255⟩⟩,⟨⟨(R Z518 u12 12),Z4466,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5285 u112 112),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5810,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3488,(R Z6994 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),Z4644,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),Z5392,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2626,(R Z6130 u28 28),Z2626,Z2626⟩,⟨Z3737,Z7304,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4098,(R Z7753 u28 28),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z4965,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,(R Z5597 u100 100),Z1771,Z1771⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6758,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4294,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5204,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5698 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z6886,Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4498 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1375,Z5306,Z1375,Z1375⟩,⟨Z2443,Z5834,Z2443,Z2443⟩,⟨Z3547,(R Z7066 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z751 71),(R Z4671 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1588,Z5413,Z1588,Z1588⟩,⟨Z2680,Z6374,Z2680,Z2680⟩,⟨Z3789,Z7437,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4192,(R Z7852 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4997 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5625 u112 112),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u121 Z3048 121),(R Z6791 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4335,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5238,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2223 108),Z5767,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z635 93),Z4571,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1431 84),Z5344,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),Z5862,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7130 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z790 76),Z4696,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1634,(R (R Z5447 u100 100) u112 112),Z1634,Z1634⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6538 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3839,Z7503,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3955,(R Z7621 u116 116),(R u1 Z15 1)⟩,⟨Z869,Z4929,Z869,Z869⟩,⟨(R u65 Z1692 65),(R Z5481 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2860 120),Z6716,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z247,Z4235,Z247,Z247⟩,⟨(R u93 Z1064 93),Z5031,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),(R (R Z5665 u100 100) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6829 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4445,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5271,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2332,Z5794,Z2332,Z2332⟩,⟨Z3445,Z6965,Z3445,Z3445⟩⟩,⟨⟨Z686,Z4618,Z686,Z686⟩,⟨(R (R u93 Z1496 93) u125 125),Z5378,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u54 Z2579 54),Z6026,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3670,(R Z7225 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4076 u100 100),(R Z7710 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),Z4950,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1735 u38 38),Z5502,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2951 121),Z6740,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4275,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1110,Z5052,Z1110,Z1110⟩,⟨(R u121 Z2117 121),(R Z5683 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3259 u125 125),Z6857,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4480 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1338,Z5291,Z1338,Z1338⟩,⟨Z2402,(R Z5817 u112 112),Z2402,Z2402⟩,⟨Z3503,(R Z7014 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),(R Z4650 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R Z5397 u112 112),Z1559,Z1559⟩,⟨Z2637,Z6146,Z2637,Z2637⟩,⟨Z3756,Z7337,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4103,Z7779,(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4983,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5611,Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R Z6769 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4306,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5210 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5707 u100 100),Z2187,Z2187⟩,⟨Z3325,Z6890,Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4510 u100 100),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1391,Z5314,Z1391,Z1391⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z5841 u112 112),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3566,Z7079,Z3566,Z3566⟩⟩,⟨⟨Z762,Z4677,Z762,Z762⟩,⟨(R u93 Z1592 93),Z5433,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u54 Z2720 54),Z6418,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3805,(R Z7450 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,Z4202,Z141,Z141⟩,⟨(R u84 Z1010 84),Z5012,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1885,Z5630,Z1885,Z1885⟩,⟨(R u121 Z3058 121),(R Z6796 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4347,Z436,Z436⟩,⟨(R Z1203 u20 20),Z5242,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2241,(R Z5772 u112 112),Z2241,Z2241⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R u93 Z644 93),Z4576,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1435 84),Z5348,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2538 121),Z5871,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7145,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),Z4706,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,(R Z5452 u100 100),Z1643,Z1643⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3859,(R Z7520 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,Z7634,(R u65 Z19 65)⟩,⟨Z884,Z4933,Z884,Z884⟩,⟨(R u65 Z1700 65),Z5487,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2913 120),Z6720,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z290,Z4240,Z290,Z290⟩,⟨Z1077,(R Z5036 u112 112),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5670 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z6837 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨(R u121 Z1276 121),Z5276,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),(R Z5798 u112 112),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3452,Z6973,Z3452,Z3452⟩⟩,⟨⟨Z700,Z4625,Z700,Z700⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5383 u112 112),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6058,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3712,(R (R Z7255 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,Z4086,(R Z7735 u28 28),Z35⟩,⟨Z909,Z4956,Z909,Z909⟩,⟨(R u102 Z1755 102),(R Z5588 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2956 121),(R Z6746 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4284,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u118 118),Z5195,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2125 121),(R (R Z5688 u100 100) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3291 126),Z6866,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z532,(R Z4489 u100 100),Z532,Z532⟩,⟨Z1355,(R Z5296 u112 112),Z1355,Z1355⟩,⟨Z2407,(R Z5822 u112 112),Z2407,Z2407⟩,⟨Z3519,(R Z7025 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R Z4655 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u29 29),(R Z5402 u112 112),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2660 u116 116),Z6202,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3762,Z7370,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4108,Z7802,(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4987,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5616,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3030 57),Z6781,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4312,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),(R Z5215 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u44 44),Z5756,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,Z6894,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z593 76),Z4559,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 Z1422 84),(R Z5320 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5848 u112 112),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3572,(R Z7105 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z774,Z4686,Z774,Z774⟩,⟨Z1598,Z5437,Z1598,Z1598⟩,⟨Z2735,(R Z6454 u28 28),Z2735,Z2735⟩,⟨Z3821,(R Z7459 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4206 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5016,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1903 102),(R Z5636 u112 112),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3071,Z6806,Z3071,Z3071⟩⟩,⟨⟨Z459,Z4355,Z459,Z459⟩,⟨(R u84 Z1209 84),(R Z5248 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5777,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3388,(R Z6936 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4588,Z654,Z654⟩,⟨(R u76 Z1439 76),(R Z5354 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2547 121),Z5970,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7155,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z827 1),Z4716,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1655,(R Z5466 u112 112),Z1655,Z1655⟩,⟨Z2839,Z6618,Z2839,Z2839⟩,⟨Z3863,(R Z7588 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4061,(R Z7649 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z4939,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,(R Z5492 u112 112),Z1706,Z1706⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z294 u72 72),Z4250,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1088,(R Z5041 u112 112),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z5674 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6842 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4455,Z491,Z491⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨(R Z2347 u125 125),Z5805,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,(R Z6980 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z704,Z4631,Z704,Z704⟩,⟨(R u126 Z1539 126),Z5388,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2616,Z6078,Z2616,Z2616⟩,⟨Z3719,(R Z7292 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4091,(R (R Z7746 u28 28) u116 116),(R u1 Z39 1)⟩,⟨Z928,Z4960,Z928,Z928⟩,⟨Z1765,(R Z5592 u100 100),Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z6751,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4289,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),Z5200,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2145,(R Z5693 u100 100),Z2145,Z2145⟩,⟨(R u126 Z3303 126),(R Z6881 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4494 u100 100),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1364 u28 28),Z5301,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z5827,Z2413,Z2413⟩,⟨Z3528,(R Z7058 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R Z4666 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1583 93),Z5407,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2664 u116 116),(R Z6310 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,Z7416,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4119,(R Z7821 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z4993 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u57 Z3034 57),Z6785,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4322 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5220,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2217 108),(R Z5761 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u29 29),Z4565,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1427,Z5326,Z1427,Z1427⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3612,(R Z7118 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R Z781 u12 12),Z4691,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5442,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2761,Z6506,Z2761,Z2761⟩,⟨Z3830,(R Z7477 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4222,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),Z5021,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5642,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6811,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4367,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5252 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2313,Z5782,Z2313,Z2313⟩,⟨Z3422,(R Z6944 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4599,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1476 93),(R Z5358 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2556,Z5986,Z2556,Z2556⟩,⟨Z3651,(R Z7161 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),Z4731,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R Z2848 u56 56),(R Z6646 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3875,(R Z7594 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7610 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4925 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1674 1),Z5476,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2855 120),Z6713,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4230,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z5028,Z1056,Z1056⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5649,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 Z3202 126),(R Z6819 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,Z4436,Z476,Z476⟩,⟨(R u57 Z1244 57),Z5268,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2321 u61 61),Z5790,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,Z6958,Z3430,Z3430⟩⟩,⟨⟨Z683,Z4614,Z683,Z683⟩,⟨(R u93 Z1487 93),Z5374,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u54 Z2572 54),Z6006,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3665,(R Z7200 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4072,(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z4945 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1728,Z5498,Z1728,Z1728⟩,⟨(R u57 Z2947 57),Z6733,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4264,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5047,Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R (R Z5680 u100 100) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3256,Z6849,Z3256,Z3256⟩⟩,⟨⟨Z519,Z4467,Z519,Z519⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5286,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),Z5812,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3498,(R (R Z6999 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z714 7),Z4645,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z5393,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,Z6134,Z2632,Z2632⟩,⟨Z3738,(R Z7305 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4099,(R (R Z7757 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R Z4979 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z5608,Z1773,Z1773⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6762 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4295,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 Z2164 108),(R Z5701 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3321,Z6887,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z584 76),(R Z4500 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨Z2446,Z5837,Z2446,Z2446⟩,⟨Z3550,(R Z7072 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z754,Z4674,Z754,Z754⟩,⟨Z1589,Z5414,Z1589,Z1589⟩,⟨(R (R Z2688 u20 20) u56 56),Z6390,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,⟨Z3793,(R Z7442 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4195,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4998 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1842 u44 44),Z5626,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z3055 121),Z6792,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4339,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨(R u108 Z2224 108),(R Z5768 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z637 93),Z4572,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u76 Z1432 76),(R Z5345 u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2524 57),Z5864,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3618,(R Z7131 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z796 76),Z4702,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1637,(R Z5448 u100 100),Z1637,Z1637⟩,⟨(R Z2771 u125 125),(R Z6542 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3840,Z7506,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3967,Z7622,(R u1 Z16 1)⟩,⟨Z873,(R Z4930 u112 112),Z873,Z873⟩,⟨(R u65 Z1694 65),Z5482,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2862,Z6717,Z2862,Z2862⟩⟩,⟨⟨Z268,Z4236,Z268,Z268⟩,⟨(R u93 Z1067 93),Z5032,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),(R Z5666 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z6831,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4446,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1270 121),Z5272,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,Z5795,Z2334,Z2334⟩,⟨Z3446,(R Z6969 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z695,Z4619,Z695,Z695⟩,⟨(R (R u93 Z1497 93) u125 125),Z5380,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2584 u58 58),Z6030,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3707,(R Z7250 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4082,(R Z7716 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z4951,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1743 102),Z5504,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2952 121),Z6741,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4279,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,Z5053,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z5685 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3260 u125 125),(R Z6861 u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4482 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1339,(R Z5292 u112 112),Z1339,Z1339⟩,⟨Z2403,(R Z5818 u112 112),Z2403,Z2403⟩,⟨Z3505,Z7016,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R Z4651 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1560,(R Z5398 u112 112),Z1560,Z1560⟩,⟨Z2651,Z6158,Z2651,Z2651⟩,⟨Z3758,Z7340,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R Z7785 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),(R Z4984 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨(R u57 Z3021 57),Z6772,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,Z4307,Z387,Z387⟩,⟨(R u7 Z1148 7),Z5212,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z5753,Z2189,Z2189⟩,⟨Z3326,(R Z6891 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4511 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1392,(R Z5315 u100 100),Z1392,Z1392⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z5842 u112 112),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3568,(R Z7080 u116 116),Z3568,Z3568⟩⟩,⟨⟨Z768,Z4678,Z768,Z768⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u54 Z2722 54),Z6422,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3806,(R (R Z7451 u28 28) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4203,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),Z5013,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1893 u38 38),(R Z5632 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3059 121),Z6798,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4348,Z440,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),Z5243,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2271 108),(R Z5773 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3384,(R Z6930 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z647,Z4583,Z647,Z647⟩,⟨(R u76 Z1436 76),Z5350,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u121 Z2541 121),Z5954,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7149,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z817 1),Z4707,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,(R Z5453 u100 100),Z1650,Z1650⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩,⟨Z3860,(R (R Z7529 u28 28) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R Z7641 u116 116),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4935,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5488 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6721 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u102 Z291 102),Z4246,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1079,(R Z5037 u112 112),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5671 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6839 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z484,Z4451,Z484,Z484⟩,⟨(R u121 Z1277 121),Z5277,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),(R Z5800 u112 112),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3454,Z6975,Z3454,Z3454⟩⟩,⟨⟨Z701,Z4626,Z701,Z701⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5384,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2611 u118 118),(R Z6062 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3713,Z7265,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4087,(R Z7738 u28 28),(R u1 Z36 1)⟩,⟨Z910,Z4957,Z910,Z910⟩,⟨(R u102 Z1756 102),(R Z5589 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2957 121),Z6747,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4285 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),(R Z5196 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z5689 u100 100) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6867 u116 116),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z538,(R Z4490 u100 100),Z538,Z538⟩,⟨Z1358,(R Z5297 u112 112),Z1358,Z1358⟩,⟨Z2409,Z5823,Z2409,Z2409⟩,⟨Z3521,(R Z7034 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z739 71),(R Z4658 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1580 93),Z5403,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2661 u116 116),Z6206,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3763,Z7404,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R Z7806 u116 116),(R u65 Z71 65)⟩,⟨Z954,Z4989,Z954,Z954⟩,⟨(R (R Z1816 u100 100) u103 103),Z5617,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z3031 57),Z6782,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4318,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5216,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2212 u44 44),Z5757,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,Z6895,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4562 u112 112),Z599,Z599⟩,⟨(R u76 Z1423 76),Z5321,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R Z5849 u112 112),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3574,Z7112,Z3574,Z3574⟩⟩,⟨⟨Z778,Z4687,Z778,Z778⟩,⟨Z1604,Z5438,Z1604,Z1604⟩,⟨Z2738,(R Z6486 u116 116),Z2738,Z2738⟩,⟨Z3823,Z7461,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4208 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5017,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5638,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6807,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4356,Z460,Z460⟩,⟨(R u120 Z1212 120),(R Z5249 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z5778,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨Z3390,Z6938,Z3390,Z3390⟩⟩,⟨⟨Z657,Z4591,Z657,Z657⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5355 u100 100),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2548 121),Z5974,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7156 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),Z4718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1656,Z5467,Z1656,Z1656⟩,⟨Z2840,(R Z6622 u116 116),Z2840,Z2840⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R (R Z7650 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z895,(R Z4940 u100 100),Z895,Z895⟩,⟨Z1712,(R Z5493 u112 112),Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z6728,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4251,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1089 54),Z5042,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2091 57),(R Z5675 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3245,(R Z6845 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z493,Z4462,Z493,Z493⟩,⟨Z1296,Z5281,Z1296,Z1296⟩,⟨(R u126 Z2380 126),Z5806,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z6983,Z3470,Z3470⟩⟩,⟨⟨Z705,Z4635,Z705,Z705⟩,⟨(R u126 Z1541 126),Z5389,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2619,Z6090,Z2619,Z2619⟩,⟨Z3722,(R Z7297 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4095 u112 112),(R Z7748 u28 28),(R u1 Z40 1)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨Z1767,(R Z5593 u100 100),Z1767,Z1767⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6754 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4290,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5201 u112 112),Z1129,Z1129⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5694 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6883 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4495 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1365 u28 28),Z5302,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2417,Z5830,Z2417,Z2417⟩,⟨Z3531,Z7060,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R Z4667 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z5408,Z1584,Z1584⟩,⟨Z2668,Z6318,Z2668,Z2668⟩,⟨Z3782,(R Z7421 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R Z7830 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z4994 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1828,Z5621,Z1828,Z1828⟩,⟨(R u121 Z3045 121),Z6786,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4330,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z5221,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2220 108),Z5762,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z628 93),Z4566,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5340 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u57 Z2512 57),Z5856,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7121,Z3613,Z3613⟩⟩,⟨⟨(R Z784 u12 12),Z4692,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5444 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6522,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3833,(R Z7486 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4223,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z5022 u112 112),Z1046,Z1046⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5643,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u108 Z3107 108),Z6812,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4422 u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u120 Z1223 120),(R Z5253 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5784,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,Z6947,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4600,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1478 93),(R Z5359 u100 100),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2560,(R Z5990 u28 28),Z2560,Z2560⟩,⟨Z3656,(R Z7170 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z849 65),Z4732,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2849 u56 56),Z6650,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3880,(R (R Z7595 u28 28) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38083 ok38083)
