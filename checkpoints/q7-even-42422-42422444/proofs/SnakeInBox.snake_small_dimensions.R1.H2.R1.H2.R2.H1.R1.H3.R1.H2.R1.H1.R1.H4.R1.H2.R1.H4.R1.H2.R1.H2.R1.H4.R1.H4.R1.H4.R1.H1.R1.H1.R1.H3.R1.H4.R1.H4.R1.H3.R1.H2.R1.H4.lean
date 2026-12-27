import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s14552 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 999887084514967560) (lf 90117) (lf 90117)) (lf 12550824083) (lf 3449251) (lf 128650377510923)) (node (node (lf 1695903) (lf 999881586957221910) (lf 1695903) (lf 1695903)) (lf 1581121) (lf 3342661) (lf 8633886968994110799916)) (node (lf 4228128799) (lf 52232641470535) (lf 9060679704) (lf 864790090273521716)) (node (lf 58826892337187) (lf 62129856929895) (lf 102263641866298) (lf 1053944574500438074))) (node (node (node (lf 872488965) (lf 8191029990041315360788) (lf 872488965) (lf 872488965)) (lf 11437512784544503578646) (lf 3293455) (lf 864790088797028376)) (node (node (lf 3422724115) (lf 999887084515278880) (lf 3422724115) (lf 3422724115)) (lf 124258908455107) (lf 3457381) (lf 837764096207568940)) (node (lf 53328528793625) (lf 122060489179290) (lf 819754097288069172) (lf 981883681659109428)) (node (lf 1351106279510458404) (lf 974947) (lf 105562176798784) (lf 105561170165824))) (node (node (node (lf 9739988966106397196292) (lf 6493974572352735019030) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 855787295844221082) (lf 3162411) (lf 105559827677208)) (node (lf 84022336846697872777953286) (lf 15906463885) (lf 3424627) (lf 8634058105779951190060)) (node (lf 11476967587) (lf 1859683) (lf 98962757812235) (lf 98964100481076)) (node (lf 11879702699) (lf 8121147447) (lf 119855827910746) (lf 119854284439642))) (node (node (node (lf 11610988677) (lf 8781397859094644441110) (lf 11610988677) (lf 11610988677)) (lf 35738356244511) (lf 3359035) (lf 128649974775832)) (node (lf 12550660251) (lf 16040845519) (lf 102263641554955) (lf 819754093999734836)) (node (lf 1368103) (lf 1630363545429098570) (lf 981884783653765174) (lf 100062269800502)) (node (lf 106114751766673) (lf 17248805055) (lf 128649974775819) (lf 8053981284)))) (node (node (node (node (lf 286731) (lf 12348686344) (lf 286731) (lf 286731)) (lf 169328347856916) (lf 3383707) (lf 8053981195)) (node (node (lf 3288473613) (lf 828755800259641370) (lf 3288473613) (lf 3288473613)) (lf 1441187619047604256) (lf 3195211) (lf 7084369473998944649260)) (node (lf 6375596055) (lf 65427317907479) (lf 837764097751072812) (lf 864790091347263540)) (node (lf 102815948431523) (lf 62129856897071) (lf 102263641915450) (lf 102262635364410))) (node (node (node (lf 2483200005) (lf 720657308937617428) (lf 2483200005) (lf 2483200005)) (lf 9076653869361651826838) (lf 3277077) (lf 98962892029976)) (node (node (lf 14161207443) (lf 999900283486847014) (lf 14161207443) (lf 14161207443)) (lf 12027664488512300269574) (lf 3359083) (lf 864785693300752428)) (node (lf 53330676293649) (lf 53332690034775) (lf 864790088797028363) (lf 98962758172724)) (node (lf 8707709976289488486564) (lf 679987) (lf 1053947875249963072) (lf 119854821228630))) (node (node (node (lf 221195) (lf 8191075027137100775446) (lf 221195) (lf 221195)) (lf 12685107381) (lf 3457325) (lf 6443155480)) (node (lf 100066162565254) (lf 1933452) (lf 3408249) (lf 94564845879340)) (node (lf 12013887651) (lf 7181459523) (lf 1053941278180196404) (lf 864791190724673590)) (node (lf 11745452199) (lf 2023607) (lf 119853613269003) (lf 119854821408858))) (node (node (node (lf 647185) (lf 101165136642070) (lf 647185) (lf 647185)) (lf 12953575611) (lf 3244351) (lf 7517011992)) (node (lf 14698373275) (lf 1728595) (lf 98959536357383) (lf 819754095073476660)) (node (lf 10847144907794593103878) (lf 131407546245323) (lf 100062269456395) (lf 1053942375477182518)) (node (lf 3691421747) (lf 16040845503) (lf 9329115232) (lf 101165002031112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6272586616372495335436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 846777897163571348) (lf 3260681) (lf 94563771711512)) (node (node (lf 5435957257) (lf 8191102054232423186464) (lf 5435957257) (lf 5435957257)) (lf 106115288670369) (lf 3359063) (lf 819749696892747820)) (node (lf 12819112095) (lf 12618104422856248573974) (lf 981879285827190828) (lf 98962489655348)) (node (lf 129205167022243) (lf 16040943791) (lf 102263642062906) (lf 981890279936835648))) (node (node (node (lf 90169886736517) (lf 909828289731313684) (lf 90169886736517) (lf 90169886736517)) (lf 12953526455) (lf 3424537) (lf 100062269456408)) (node (node (lf 29138736029701) (lf 111063023042630) (lf 29138736029701) (lf 29138736029701)) (lf 12175256455500754599946) (lf 3539307) (lf 94564443144236)) (node (lf 105563922088080) (lf 52232909938719) (lf 981883683873701940) (lf 98964100350004)) (node (lf 3288719403) (lf 2023603) (lf 105561169854475) (lf 8053850198))) (node (node (node (lf 1269899) (lf 8191093041535610290198) (lf 1269899) (lf 1269899)) (lf 12953559213) (lf 3375413) (lf 7516897304)) (node (lf 18143619768329) (lf 7449747535) (lf 3506553) (lf 94564845912108)) (node (lf 55528894341157) (lf 195719848542276) (lf 98965375549492) (lf 100062001283126)) (node (lf 1450033) (lf 3080313) (lf 119854821228555) (lf 8053882976))) (node (node (node (lf 1187979) (lf 1071957876451164182) (lf 1187979) (lf 1187979)) (lf 105015911309487) (lf 3408193) (lf 8053981208)) (node (lf 10403094669) (lf 6107586627) (lf 102263641554968) (lf 7084387492795500675124)) (node (lf 12282290339) (lf 1071986469458690250) (lf 100064618807350) (lf 1053942376416755766)) (node (lf 3691405347) (lf 140753462083774) (lf 9060679780) (lf 101165136265224)))) (node (node (node (node (lf 1597575) (lf 828759097855049740) (lf 1597575) (lf 1597575)) (lf 34638307680295) (lf 3162383) (lf 1053936877918584856)) (node (node (lf 11879456909) (lf 999900283084193824) (lf 11879456909) (lf 11879456909)) (lf 4765294659) (lf 3514795) (lf 837764095133827116)) (node (lf 14966579355) (lf 122610245066907) (lf 1053936877918584843) (lf 98963563397172)) (node (lf 8633913991695749628042) (lf 202317723713584) (lf 105558888153099) (lf 105559962189888))) (node (node (node (lf 319495) (lf 828747003898052630) (lf 319495) (lf 319495)) (lf 1414164371814629418) (lf 3326245) (lf 102261426962456)) (node (lf 1220741) (lf 15772246211) (lf 3457393) (lf 94566053756972)) (node (lf 3422855203) (lf 6510338129) (lf 98965106982964) (lf 98963563528244)) (node (lf 3154468903) (lf 135255098540210) (lf 9060532310) (lf 119853479100506))) (node (node (node (lf 9887652990688889487364) (lf 7010510428015306260502) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1548461) (lf 3522869) (lf 119854284357656)) (node (lf 1261025489527685128) (lf 7449731143) (lf 3416479) (lf 94566053888044)) (node (lf 99517413499043) (lf 61029808136231) (lf 837769595309211702) (lf 100063611895862)) (node (lf 11215908654132681342992) (lf 17181802684) (lf 9328951392) (lf 7517028452))) (node (node (node (lf 1302663) (lf 1071939182068793366) (lf 1302663) (lf 1302663)) (lf 12819325087) (lf 3547567) (lf 8043591158634331406380)) (node (lf 103364831690892) (lf 1728659) (lf 9060483096) (lf 837768493448773684)) (node (lf 1515685) (lf 1941739) (lf 864793387331960843) (lf 102261427191866)) (node (lf 12550856883) (lf 3187075) (lf 7517028363) (lf 1071939182068416520))))) (node (node (node (node (node (lf 155653) (lf 101166075904008) (lf 155653) (lf 155653)) (lf 1482805) (lf 3482023) (lf 128651921129578)) (node (node (lf 1695919) (lf 1071939182068891670) (lf 1695919) (lf 1695919)) (lf 175926223028272) (lf 3162439) (lf 810742498443296812)) (node (lf 2080595991) (lf 47834326425623) (lf 810742499986800684) (lf 8043645206227906461748)) (node (lf 58827831877675) (lf 62129856929871) (lf 102263910301754) (lf 102262098395194))) (node (node (node (lf 1409359877) (lf 828747003763834900) (lf 1409359877) (lf 1409359877)) (lf 11437512780695877238806) (lf 3326223) (lf 981883680853491736)) (node (node (lf 10134659219) (lf 828755800930730020) (lf 10134659219) (lf 10134659219)) (lf 178125514752004) (lf 3539301) (lf 837764096744439852)) (node (lf 35736342700049) (lf 120410617757850) (lf 837768495797583924) (lf 8634058110177997701172)) (node (lf 1351106279510458380) (lf 974899) (lf 105559961894923) (lf 1053947873438023744))) (node (node (node (lf 1188959098322862084) (lf 828750302432985110) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 855787295844155546) (lf 3309867) (lf 105559961894936)) (node (lf 84023517546408279781031942) (lf 1933514) (lf 3506547) (lf 981879284283686956)) (node (lf 12013838499) (lf 6913040483) (lf 98965107032116) (lf 837769592960401462)) (node (lf 11879702695) (lf 7986798679) (lf 119855827943514) (lf 119854821310554))) (node (node (node (lf 1417357) (lf 828759098526138390) (lf 1417357) (lf 1417357)) (lf 11732417495893935505438) (lf 3391803) (lf 7516979224)) (node (lf 14698143899) (lf 62128917192721) (lf 9060483083) (lf 8043600170231632674868)) (node (lf 56628540137507) (lf 1630363545429098538) (lf 100064618610742) (lf 1053942375477149750)) (node (lf 12953460881) (lf 16577847519) (lf 9060614240) (lf 128650914381926)))) (node (node (node (node (lf 548875) (lf 122058139484168) (lf 548875) (lf 548875)) (lf 1387137825643986964) (lf 3178761) (lf 810742494416699416)) (node (node (lf 5435957261) (lf 999900282681540634) (lf 5435957261) (lf 5435957261)) (lf 175926222913568) (lf 3244363) (lf 819749695953223724)) (node (lf 6375858207) (lf 65426780905495) (lf 837764092583575563) (lf 8633941016587685855284)) (node (lf 129204227498147) (lf 61030076833871) (lf 102261426962443) (lf 105559962075200))) (node (node (node (lf 4630814725) (lf 8191075026037589147668) (lf 4630814725) (lf 4630814725)) (lf 9076653868811560468630) (lf 3162391) (lf 1053941275965161496)) (node (node (lf 14161240211) (lf 101166881570864) (lf 14161240211) (lf 14161240211)) (lf 12027736546106338197510) (lf 3391851) (lf 8633941012189639344172)) (node (lf 10625756950164884619280) (lf 53332690001999) (lf 864790093830291508) (lf 98962892390452)) (node (lf 8707709976289488486540) (lf 1666396739890462770) (lf 105562176880704) (lf 6711672918))) (node (node (node (lf 352267) (lf 6125057705276382412822) (lf 352267) (lf 352267)) (lf 12685107373) (lf 3522861) (lf 6711590936)) (node (lf 819742003734659206) (lf 1695823) (lf 3424633) (lf 1053936877919010860)) (node (lf 15235113123) (lf 15772442819) (lf 98963563118599) (lf 864791190858891318)) (node (lf 12819226795) (lf 25233924214) (lf 1053962168632688730) (lf 6845923424))) (node (node (node (lf 385035) (lf 101165136658454) (lf 385035) (lf 385035)) (lf 12953575607) (lf 3277119) (lf 8053882904)) (node (lf 8043618172539877081226) (lf 6107619411) (lf 98965106622488) (lf 8633895980591412068404)) (node (lf 10847144912192639614982) (lf 131407546245291) (lf 100064618659894) (lf 100063612010550)) (node (lf 3959857203) (lf 140753999085790) (lf 6845923339) (lf 999880487445102600)))) (node (node (node (node (lf 1106053) (lf 720652910891106316) (lf 1106053) (lf 1106053)) (lf 846776247694688404) (lf 3293449) (lf 981879282806915096)) (node (node (lf 5436088337) (lf 765699902281170976) (lf 5436088337) (lf 5436088337)) (lf 9445602264933595545776) (lf 3490135) (lf 8633895976193365557292)) (node (lf 14966595743) (lf 1794139) (lf 94567328907308) (lf 98962758090804)) (node (lf 6862972516324592599178) (lf 131407344681134) (lf 102262634921995) (lf 105559827939392))) (node (node (node (lf 1105927) (lf 101165002522644) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 3490073) (lf 1053942375476805656)) (node (node (lf 1243006692703223812) (lf 122058139484230) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 14698537163) (lf 3285391) (lf 94564711579692)) (node (lf 1335331) (lf 14967070927) (lf 981883680853491723) (lf 98962892423220)) (node (lf 3288719399) (lf 1859795) (lf 119855827861590) (lf 6845923414))) (node (node (node (lf 1400971) (lf 8781388851895389683734) (lf 1400971) (lf 1400971)) (lf 1581245) (lf 3391797) (lf 119853479051288)) (node (lf 18143619751945) (lf 5302214727) (lf 3539321) (lf 1053936877919043628)) (node (lf 55528357404677) (lf 195719848542244) (lf 98965107179572) (lf 100062269718582)) (node (lf 62126769446959) (lf 2105581) (lf 119856096542810) (lf 8053899360))) (node (node (node (lf 1187975) (lf 855766397270605846) (lf 1187975) (lf 1187975)) (lf 105015911309471) (lf 3440961) (lf 6715425585324827770924)) (node (lf 10805747853) (lf 6107586579) (lf 105562176487448) (lf 837768492509249588)) (node (lf 12282355879) (lf 1071986469458690218) (lf 100063611633675) (lf 864793389747929146)) (node (lf 3691405331) (lf 135255903944894) (lf 8053882891) (lf 855766396733407240)))) (node (node (node (node (lf 1335435) (lf 101164465651724) (lf 1335435) (lf 1335435)) (lf 30239992635415) (lf 3211535) (lf 94565516541976)) (node (node (lf 11879587985) (lf 1071957877122252832) (lf 11879587985) (lf 11879587985)) (lf 5033730115) (lf 3375461) (lf 837764095402262572)) (node (lf 14966579351) (lf 122610245001371) (lf 94567060668460) (lf 98964100268084)) (node (lf 1417261) (lf 1657386792661942320) (lf 981890280943468608) (lf 1053947873035321408))) (node (node (node (lf 581639) (lf 8781343815899115896854) (lf 581639) (lf 581639)) (lf 1414164371814629402) (lf 3162407) (lf 1053944574500093976)) (node (lf 1482901) (lf 15772377291) (lf 3482023) (lf 981879283209945132)) (node (lf 2886000675) (lf 6510338081) (lf 98962489376779) (lf 98964100399156)) (node (lf 4228243495) (lf 2023543) (lf 6845808651) (lf 119854821277786))) (node (node (node (lf 1187981) (lf 747680006079299606) (lf 1187981) (lf 1187981)) (lf 1564735) (lf 3359031) (lf 119854821228568)) (node (lf 1261025489527668744) (lf 7449862223) (lf 3383707) (lf 1053936878858616876)) (node (lf 12148056197) (lf 13208400242012121219142) (lf 864791193073483830) (lf 981884781036519478)) (node (lf 11216124826914795126800) (lf 17249001711) (lf 9060532320) (lf 8053899364))) (node (node (node (lf 1433735) (lf 82468741365782) (lf 1433735) (lf 1433735)) (lf 12819292335) (lf 3178821) (lf 810742497369554988)) (node (lf 103364428988556) (lf 14698569875) (lf 9060515864) (lf 837768493582991412)) (node (lf 1515697) (lf 15906726061) (lf 102263641784378) (lf 981886981401952314)) (node (lf 12282388643) (lf 3195139) (lf 9060679782) (lf 747685501624123400))))) (node (node (node (node (node (lf 286725) (lf 101166881308680) (lf 286725) (lf 286725)) (lf 29140480991253) (lf 3514795) (lf 128652189565034)) (node (node (lf 7600842271574581133446) (lf 8781650060673777647638) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 175926223028256) (lf 3211591) (lf 810742498980167724)) (node (lf 4228112411) (lf 65427317907527) (lf 810742494416699403) (lf 864790090944610356)) (node (lf 90067113590792198824411146) (lf 62129856929839) (lf 102263641899066) (lf 102262635282490))) (node (node (node (lf 2483101701) (lf 6125039689778361270292) (lf 2483101701) (lf 2483101701)) (lf 7010591510958326464662) (lf 3178773) (lf 98962489376792)) (node (node (lf 10403094675) (lf 828759099465662500) (lf 10403094675) (lf 10403094675)) (lf 56630687883331) (lf 3359079) (lf 864785692898099244)) (node (lf 53328528744465) (lf 794715) (lf 837768490630152203) (lf 981883682330198068)) (node (lf 1351104630041640972) (lf 811091) (lf 1053947874981527616) (lf 1053947873974894656))) (node (node (node (lf 1138699) (lf 720658408449245206) (lf 1138699) (lf 1138699)) (lf 846779546229620890) (lf 3391789) (lf 1053947873035026456)) (node (lf 86871553228934) (lf 1654924) (lf 3252619) (lf 981879284820557868)) (node (lf 15235063971) (lf 7181475939) (lf 98962892029963) (lf 8633913996089433210934)) (node (lf 12819243183) (lf 7986798647) (lf 119853479051275) (lf 119854821326938))) (node (node (node (lf 139275) (lf 792716002487304214) (lf 139275) (lf 139275)) (lf 11732412989545260630046) (lf 3440955) (lf 8053850136)) (node (lf 12550627475) (lf 1513262256791076880) (lf 9060532235) (lf 819754094670823476)) (node (lf 56628540203047) (lf 1630363545428901930) (lf 100064887046198) (lf 100063611977782)) (node (lf 864788446912544912) (lf 16577847487) (lf 9060679776) (lf 8053981286)))) (node (node (node (node (lf 286739) (lf 130854232637448) (lf 286739) (lf 286739)) (lf 169328347742228) (lf 3211529) (lf 837764092583575576)) (node (node (lf 2214731785) (lf 828753601639006240) (lf 2214731785) (lf 2214731785)) (lf 106115691389089) (lf 3178833) (lf 8043600165833586163756)) (node (lf 10805829787) (lf 12618104422856248672278) (lf 864785690750451723) (lf 864790092018352180)) (node (lf 129205167038635) (lf 61030076833839) (lf 1053944576446644282) (lf 1053947873035206720))) (node (node (node (lf 10000375941) (lf 828759098391920660) (lf 10000375941) (lf 10000375941)) (lf 106115288719541) (lf 3277079) (lf 98963563118616)) (node (node (lf 1220629) (lf 104465953243198) (lf 1220629) (lf 1220629)) (lf 12027736550504854511622) (lf 3441003) (lf 864785693971841068)) (node (lf 12953329823) (lf 53332690001951) (lf 98965106901044) (lf 1053941275965521972)) (node (lf 8707709974640019669132) (lf 2023651) (lf 105560632983563) (lf 6845890646))) (node (node (node (lf 614411) (lf 828752501456273430) (lf 614411) (lf 614411)) (lf 1548475) (lf 3178801) (lf 6845808664)) (node (lf 18143619768341) (lf 5436465227) (lf 3449251) (lf 94565516967980)) (node (lf 8338730055520019054755) (lf 15772442787) (lf 98965107114036) (lf 8633941017687197483062)) (node (lf 16040452267) (lf 25233924214) (lf 119856096477274) (lf 128649974808672))) (node (node (node (lf 647215) (lf 101165136740374) (lf 647215) (lf 647215)) (lf 12953575599) (lf 3350935) (lf 128650377510936)) (node (lf 10805797013) (lf 5839151171) (lf 98959536357387) (lf 819754095744565300)) (node (lf 10847144912193109417990) (lf 131407411962027) (lf 1053942377423388726) (lf 1053942375477198902)) (node (lf 3557187603) (lf 140753999085758) (lf 128649974808587) (lf 720658405899026440)))) (node (node (node (node (lf 1138821) (lf 828752500785184780) (lf 1138821) (lf 1138821)) (lf 846777897163456660) (lf 3195149) (lf 94564442800152)) (node (node (lf 5436219409) (lf 101165807730720) (lf 5436219409) (lf 5436219409)) (lf 9445602264933595545760) (lf 3318163) (lf 819749698234925100)) (node (lf 10671579287) (lf 6107586635) (lf 94564711235595) (lf 98962892308532)) (node (lf 8633859947400709554314) (lf 62129856716849) (lf 102263910498362) (lf 1053947873035288640))) (node (node (node (lf 73735) (lf 999900282278887444) (lf 73735) (lf 73735)) (lf 105565532897460) (lf 3162395) (lf 102261024309272)) (node (lf 1243022085866012676) (lf 15772278987) (lf 3375473) (lf 94564845797420)) (node (lf 2617548835) (lf 14967070879) (lf 981883684142137396) (lf 1053941275965554740)) (node (lf 4228259887) (lf 1859763) (lf 9060483158) (lf 8053882966))) (node (node (node (lf 1663115) (lf 6494001593950499291158) (lf 1663115) (lf 1663115)) (lf 12685058221) (lf 3424565) (lf 119853613269016)) (node (lf 1261025489527685140) (lf 7449731147) (lf 3187075) (lf 94565517000748)) (node (lf 10773132750418740527108) (lf 1603336999258325028) (lf 98964099989515) (lf 100062403936310)) (node (lf 62126769446957) (lf 2105533) (lf 9060515936) (lf 128650914381920))) (node (node (node (lf 1302667) (lf 8781505945485701529622) (lf 1302667) (lf 1302667)) (lf 12819325111) (lf 3473729) (lf 7084360466799689891884)) (node (lf 12684796045) (lf 1794259) (lf 9060401176) (lf 8043618184630142189620)) (node (lf 819750800901554310) (lf 1071986469458493610) (lf 100064887242806) (lf 864793391090106426)) (node (lf 12282405043) (lf 2105537) (lf 9329115236) (lf 82468069883912)))) (node (node (node (node (lf 1335443) (lf 6124994653782087483412) (lf 1335443) (lf 1335443)) (lf 34638307581975) (lf 3244303) (lf 94566053412888)) (node (node (lf 96767761850508) (lf 87965628399648) (lf 96767761850508) (lf 96767761850508)) (lf 5033746499) (lf 3391845) (lf 837764095536480300)) (node (lf 1318945) (lf 122060489244874) (lf 94566053412875) (lf 981883681256456244)) (node (lf 26941055131685) (lf 1657386792661942320) (lf 105562176749632) (lf 105561170149440))) (node (node (node (lf 1237127) (lf 6051252714582900473878) (lf 1237127) (lf 1237127)) (lf 1414162721943142426) (lf 3211559) (lf 102262098051096)) (node (lf 47830433718291) (lf 129207314768067) (lf 3359091) (lf 981879283478380588)) (node (lf 3422871587) (lf 6510223393) (lf 98965375418420) (lf 1053941276368257076)) (node (lf 7449468967) (lf 8121147495) (lf 128651921014870) (lf 119853613351002))) (node (node (node (lf 11611021453) (lf 747680006213517334) (lf 11611021453) (lf 11611021453)) (lf 35738356244535) (lf 3408183) (lf 6711672856)) (node (lf 1269787) (lf 14966972619) (lf 98965106622475) (lf 94566053969964)) (node (lf 99517413499013) (lf 13208400242012121219110) (lf 100064618528822) (lf 8634058111277509328950)) (node (lf 12953460911) (lf 17248936159) (lf 6845890571) (lf 128650377511012))) (node (node (node (lf 1695879) (lf 1071939182068809750) (lf 1695879) (lf 1695879)) (lf 12819292319) (lf 3227973) (lf 810742497637990444)) (node (lf 103364831641740) (lf 1728661) (lf 9060532248) (lf 8633913994989921583156)) (node (lf 101166882275492) (lf 1941677) (lf 981886979388424203) (lf 102261293056058)) (node (lf 12282388627) (lf 3318163) (lf 8053899275) (lf 101165807435784))))) (node (node (node (node (node (lf 548869) (lf 12348604424) (lf 548869) (lf 548869)) (lf 169328347856932) (lf 3547567) (lf 9060679792)) (node (node (lf 1140957193) (lf 720660607472500762) (lf 1140957193) (lf 1140957193)) (lf 1441187619047604256) (lf 3293511) (lf 6863008545114027376684)) (node (lf 6375596059) (lf 52232641372183) (lf 819749699241558060) (lf 864790091213045812)) (node (lf 90068884478223274941366282) (lf 62129856897103) (lf 102261292744715) (lf 1053944575440011322))) (node (node (node (lf 4630585349) (lf 828750302298767380) (lf 4630585349) (lf 4630585349)) (lf 9076626847213796245654) (lf 3195157) (lf 98962757812248)) (node (node (lf 10403111059) (lf 792724798580326438) (lf 10403111059) (lf 10403111059)) (lf 56630687948871) (lf 3457383) (lf 864785693166534700)) (node (lf 53330676293657) (lf 1826911) (lf 864790093561856052) (lf 981883682867068980)) (node (lf 1351106279510409228) (lf 811059) (lf 1053947873035026443) (lf 119853479051350))) (node (node (node (lf 106507) (lf 720658409120333846) (lf 106507) (lf 106507)) (lf 12953559227) (lf 3440941) (lf 105560632983576)) (node (lf 100065692762246) (lf 15839346828) (lf 3375481) (lf 94564711661612)) (node (lf 11476983971) (lf 7181492323) (lf 1053941277911760948) (lf 837769594302578742)) (node (lf 16040468655) (lf 7986667575) (lf 119856096378970) (lf 1053962167626055770))) (node (node (node (lf 385041) (lf 8781442895090918227990) (lf 385041) (lf 385041)) (lf 106115691405495) (lf 3473723) (lf 6845923352)) (node (lf 14698111123) (lf 1513271052884099088) (lf 9060679691) (lf 819754094939258932)) (node (lf 10846928735012479320070) (lf 1630361895557480490) (lf 100064618643510) (lf 100062404050998)) (node (lf 1466419) (lf 16577716415) (lf 8053850123) (lf 128650914431082)))) (node (node (node (node (lf 548899) (lf 5903633720499123699724) (lf 548899) (lf 548899)) (lf 846777897163571364) (lf 3227913) (lf 864785690750451736)) (node (node (lf 3288473609) (lf 747685503771656224) (lf 3288473609) (lf 3288473609)) (lf 106115691323553) (lf 3342673) (lf 819749696624312364)) (node (lf 10805829783) (lf 12618104419007622332438) (lf 94567060389932) (lf 864790092555223092)) (node (lf 129205167055019) (lf 16040943823) (lf 102263641997370) (lf 981890278594658368))) (node (node (node (lf 11074183301) (lf 101165002440724) (lf 11074183301) (lf 11074183301)) (lf 12416639157) (lf 3408153) (lf 98964099989528)) (node (node (lf 29138736029715) (lf 1071961177267748926) (lf 29138736029715) (lf 29138736029715)) (lf 1663051) (lf 3457387) (lf 864785694508711980)) (node (lf 12953329809) (lf 52232909938767) (lf 981883680853491719) (lf 98963563479092)) (node (lf 8707709976289488437388) (lf 2023635) (lf 105562176946240) (lf 128649974775894))) (node (node (node (lf 1155211) (lf 738672806958759958) (lf 1155211) (lf 1155211)) (lf 12953559221) (lf 3309873) (lf 128649974693912)) (node (lf 13745439023113) (lf 5436465223) (lf 3473785) (lf 94566053838892)) (node (lf 1351717) (lf 128658095751330) (lf 98963563118603) (lf 981884780365398070)) (node (lf 8781505959783715651750) (lf 25233924214) (lf 119855828107354) (lf 7517012064))) (node (node (node (lf 81605370723245044590002182) (lf 999900282413105174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953575583) (lf 3375425) (lf 128650914381848)) (node (lf 10805797005) (lf 5839151123) (lf 100064618266648) (lf 819754096281436212)) (node (lf 11745419427) (lf 131407411765419) (lf 100064618741814) (lf 100063612026934)) (node (lf 3959873587) (lf 140753998954686) (lf 7517011979) (lf 747680004065902600)))) (node (node (node (node (lf 1335431) (lf 828755799320117260) (lf 1335431) (lf 1335431)) (lf 1499191) (lf 3293453) (lf 94564711235608)) (node (node (lf 10805715085) (lf 101165807747104) (lf 10805715085) (lf 10805715085)) (lf 9445602264933595480224) (lf 3490145) (lf 8043618180232095678508)) (node (lf 12819095707) (lf 52232909840411) (lf 94564845453323) (lf 1053941275965440052)) (node (lf 8633913991695816810634) (lf 202317723713616) (lf 105562176667712) (lf 105561170116672))) (node (node (node (lf 188423) (lf 1071957876316946452) (lf 188423) (lf 188423)) (lf 1531963) (lf 3178785) (lf 102261292744728)) (node (lf 1220755) (lf 14698504387) (lf 3408241) (lf 1053936877918928940)) (node (lf 2885984291) (lf 122610177917086) (lf 98962489376775) (lf 98963563511860)) (node (lf 7449485359) (lf 1728691) (lf 9060515926) (lf 128649974825046))) (node (node (node (lf 1155085) (lf 828753600967917590) (lf 1155085) (lf 1155085)) (lf 1548469) (lf 3473717) (lf 1053962166686400536)) (node (lf 1261021641035644936) (lf 6375989319) (lf 3219847) (lf 1053936877919060012)) (node (lf 12148056227) (lf 56631493189671) (lf 98965375615028) (lf 1053942375477067830)) (node (lf 62126769446929) (lf 1941693) (lf 6711672843) (lf 8053981280))) (node (node (node (lf 1433739) (lf 999881586957123606) (lf 1433739) (lf 1433739)) (lf 12819325103) (lf 3522881) (lf 810742496698466348)) (node (lf 103364831690900) (lf 1728707) (lf 119855827861528) (lf 837768493180338228)) (node (lf 12416589989) (lf 1062978719843958954) (lf 864793392096739386) (lf 102261292974138)) (node (lf 12550840499) (lf 3162371) (lf 128649974824971) (lf 999881586956746760)))) (node (node (node (node (lf 7158066364012550996100) (lf 828744804740546580) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11437512784544503578662) (lf 3260687) (lf 837768490630152216)) (node (node (lf 1543675923) (lf 999887084515262496) (lf 1543675923) (lf 1543675923)) (lf 6644359235) (lf 3424613) (lf 8633913990591875072044)) (node (lf 35736342749209) (lf 122060489244826) (lf 94567329103916) (lf 981883681524891700)) (node (lf 26941055131661) (lf 202317723467824) (lf 105559827677195) (lf 1053947873035337792))) (node (node (node (lf 1368199) (lf 6125039690877872898070) (lf 1368199) (lf 1368199)) (lf 855787295844221098) (lf 3309863) (lf 102262634922008)) (node (lf 47832447000599) (lf 8634058124478159274122) (lf 3391859) (lf 981879283612598316)) (node (lf 6644097059) (lf 1585320401457250336) (lf 98965107015732) (lf 1053941276905127988)) (node (lf 7449600047) (lf 8121147479) (lf 9060679766) (lf 1053962166686482522))) (node (node (node (lf 1155205) (lf 8191102048734865047574) (lf 1155205) (lf 1155205)) (lf 35738356244527) (lf 3522871) (lf 6845890584)) (node (lf 10404368998033136959498) (lf 16040714443) (lf 100064618266635) (lf 7084369478396991160372)) (node (lf 810742502000967812) (lf 61030076604459) (lf 981884783385329718) (lf 981884782378696758)) (node (lf 12953460909) (lf 17248936127) (lf 128651921014880) (lf 128650914381924))) (node (node (node (lf 1433759) (lf 8781559988681230073878) (lf 1433759) (lf 1433759)) (lf 7084410014100092207262) (lf 3293509) (lf 810742497772208172)) (node (lf 2214846487) (lf 1720468) (lf 9329049624) (lf 837768494254080052)) (node (lf 1400875) (lf 1957999) (lf 981886982677020730) (lf 102262635233338)) (node (lf 12550824099) (lf 3350935) (lf 9329115238) (lf 87965628104712))))))
set_option maxRecDepth 524288 in
private def p14552 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9341ec419f8362067a49ac12711f723ec1e8493381f203f405280ea925b037411d4267848e099a493c4c9093a0d42492c24707b1240e1a283508b070f2413589248aff02dc07e456587020d1c1b041ab84b20df403181aa8a7b0d141a984a39206128a29ac5350b060c94494857e8a6b249c29a853c8ac30c9c1bf83f08a7b15941e08253009e014407d80ad017623bc29e45358ac224a4027805104a603ec05680bb064a24b429a49318942115a497c04f00a203ea2b0c929064a1582496c8f508b2134c45e492b868a0d4a1b2c18306c923761e388dc9253015402884c2924f015402885e9064a130c2e9492587ea0fba491c3c11245117611d844308b9248e1108407879e101c269414b809e014407c41498292052c1dc49218772052c122491f807204d41fb491d8136044e0898084923723041e6491392260214028824489b313641b149198732245e20184ce922b23ec45e441786860d1c3b4419f833e016420b81849227014c0e5808492230de41b9490f802210320c3c1b1026e06740c3490d822a029c065490b88aa11ca133c26703f208fa484c06301f924161a183529207116410345fd85ea0bfa2fbc06301d203ea2f5c0e90bbb0aec19145c988ca16ee22a88f48b170aec18e454581d20c7a272c4c9079d08562ee83250b920bd410a8465099611542fe82ff015a02ec2a28905041108562f582150b761324255858b120617241ee804d0bee08541e984e5008a0aec17a832306e2039c1a5834d003e241e05c82fe8b7717f445f85ba8b17162c48185c8920b0e8c1e74903864a1772480c2bb11ff0bd418e458b8092012c17a831f01d2162c11e81eb098a151247dc8fd0509236605d8212919707540d145f986fa145e12583d8842b0854024804700960f6412b8259049a151428b858b03d608f42338449034a05442f545a3831a08fa225c1eb04790136026804b055508561eb804d008e012c1be83790bf2145c2fb85eb068a0d9c258844b034a068c0a7815103aa15142d180bb0466085226dc3cb09b3132c25641df83be0a4a26bc3e704810aae1a2836683730aac0dc804289ab0df416344cd8816010a244c34d0911130e17a8322869f0d3c1dc44bd80c60792156c2ad02d5083e0fa820e89770de41bb44af85320042156c8fb055908e60f58238893f081c22984710505030e18380c2825711e4095440f881e010a114c37907b1089611283b1045103fe47d82aa800f00ec00340c181fe0302021c0350085010601a804082cf00e40b341878096061a06fc04901bd0aae01d82aa80b3011c02c42a980760aa2156c03b055905ae01c816a82db00e40b640c3806e030a158c04d056110ce2668432886313342184499899a127a222c4d9088911e626a88ca87ef13541fb447788f211da22cc47908b1112e23c844a892f126424b44938932124a254c4bb095d129e25d84a6894312ec25043fb89b60fea252c4db0951123e26d84a488db11b4247448188da1202008c4d700210eae26183aa87f712f41d5401187f600421fbc3f7002104ee01c813a8967014c46c41c980a607220bac03f02e9066602981988327014c0c9419580a606520cbc053032d032601e80c8819700f406540c7807a031a062c03d018912261a5801e890b069422b844989761122241c37d035110d61be82c2883f135421a40c1813e03340604169807205a2037c41f00dd10a60ee8084883312cc21442e780de0b9c20c41b98906102a09dc1b902750afe24284d70911070e01f81c30109006615f80190109108e211806e891b01bc20c84d50816010a173c4d5091a0b9a465c41900dd131605d82fe897f136425f83aa88d712cc2354437802201bc21b83fa88fb131423e441b883601ba24ac06f05ca232c20c446391fa0a2a0c2c04b0309110e26c8462882f110c24a841691fb132c23943f987f2123a265c4cd09951086210806e91eb07ac104446185061026204846091d723ac103448783d6081a220c4d50881103e262840e887f136c230443b840e105647583cc87ff135c20a43fd875623d424d43f980de0ffc2114007887610fc1fc83fd0816121c003441d883a01ba003c007008523ee21f8495090d23e6037841f028a0302227c3fd089d001e00382aa8857135421548f789aa10ea241c4d5090510de26b841a825710dc095442789ae109a47ac4db0979117e029845e89730ff421f44ab89b212aa22fc1cb032d04ee09d8166889b0764037844d09aa1062201c403097103ae02880ea880f101c22f48e191c2118246bc25311ad23ce02d82c891e30ef41e548ef83d623b61e7820911d71324229c4d908a51006265840108e60a0a474c1d10505239e0fa821091cb02b41044409881211ba471c1270509116e26d845a91c3136c22848df83d2082246ec0bf0441130619286bc886713041d54405880a10ca248c4db0921236e120824303fe065222ac4cd08a923660a581cd0329235e097805b01f123561e380bf0619234e0eb8123051507260e4819488f70a8c008847b09aa0fda468c37905760b0a467c269048110b61258244828b12cc2164143828605141dc48cd82260cda465c4d5091923261be88c784b20f62462c25307b1230e1e683531183132424ec4d9093922fe1df83ce917b0f041e748bb85ee0be400f48b983aa0e7a45bc1ef04ba08e245ac1d50341) (q (ReplayFast.packedGroup 6 0x12860a3824d138e282438e85c1086702ec0ab8212850f051c3988147049a02ec10985e5138e055a0a3c325028d056e2508352828f056c0a3828714121c8c1268269134208fc3a7884b08661b02425c17f10960f3c26484ab13d21afc1c086c2909705444ff47238e46093413489a1047e1b8c0bf88bd099212ac4f4872107021c92143c9a1050e051c504875d8e9e1d74360868d068a07a44a788ed05d2265a3aec74f02a227fc3a78433931e1d72143c14702b6282433c819f8e061b8c45e84cf09a6100c23b8725032b075445c833d0515051e192819f02b628243e383450f521b141268a0b02a2233c13489a101c2243411f875f02fe051c4e88433032a12b40a083630cb602fc425884f06b21f120cfc9a11216056c505819f01d21b143e387910ebe1ea40a8834508660a1c3e4419f849a091407d892102fe015c362875f03d2067a485c15b046a093448581cb01da03a43c8865b0ebe1ea4506c127017e210a505c727141303a4490490b815a0934120825b12421c9c3c8865b12161d7a490c24d04820bd4490474f877e0f043a7415b849a02ec10981790421055e0ad8157140f22ec17f4a0582ae056c00f495b84660842250c4a112b5280e0ce89e88347132c0d148c191820f424a7c3c1129d28060bf837f06c527fe1e588c1918224aa04cc1e50132026c07c400f81d2003c0fb824d124324841f3854493fb0abc15549db81d20bd44ed8323120e27924fdc24d01d2200a4fcc05f01f927de0a8892a8033015400c443383d210cc1748454886707a41e3843293ab05444ea49f581ba03da4f9c1f3097d072e48680c7003a08040e549f1815a03524f7c1d509b127b601582cc833f05440cf49eb864a1b024f4c34506c5242e0f4890a93cf0c9439149219242072a4f2c2b7136d278e19286788a7b07a429e49e188ae128449549df82a214f24eec9d30505242e471890b0411276e12681cb048a0bd40a449d986660acc19044c381d2130a4ebc0e9022127560f487e893a7100c23a49d1810607344e649cf81c20b8419b49cd87ea0cdc1f840a98152031a46dc0ad0425229615782c2902b07541cc480384d2236a26cc127051510060ea8400890b13641e6419f890a081a010c8a5114620544018021033d272e15982c2939326dc11f49c780a2006c0e549c5864a196a4e1c34707020d8a4e0c3c1077e1b824dfc3250e49044612680970482044407b49bd8482090c02989b693770144029824282970b84466407180e201d4098814a934309344d680e5049a26b44d080e1018926e619286c4936f07fc100801e936b04c407c48db8486090402983b111b525564aa851a812f03dc07d80970261236e1fa826911b6090c0e683ec8ea30efc1e0875085430a8400f49a183f209d41e489a104550db611f836d077126ce1fa826907dd26c615b801e935f0ba41d4844691cb02b4476444791ca0bfa0d1c24d088e11cc141828b04b6047411f80fd02fe015c0d1428783aa09342238473116a069c0bf8057047e03f412d811d050d26b60fc8275048126ae0bf89a983f209d411f4941918613241d3894089470e8c25149a78e460c9439649a5817e21324d1c7c3064a1f424d0c147047d25c64b8872a933f017c164499d81e20bfa0e5c2450482072c0ca499b8e3e0c9439449998ec20c943ad493d879e0bfc26480ad1279115622a820b132f02b417f440188020f3248dc91b1205262e0e8898a932b0c943e3494f83d2253a247c48f098d264e1a183bd11850f160f483c507f523a612d88e893230544475c8eb1179263e0a8898d83d210ea4c5c11d051526260f48206930f0ebc18f496992d20fba475c1e911d5261647a820903d21d0a4c1c3250ca525ce4b983ce88970374225498188c60f3a25ac4a5096925fe192873092fb0fd41f5497b868e0ef44a745bb8b7612b226dc3bd09b615924bcc3250e4d25de25684cb07a125d625584b7072d23f647e828a92e725342644971864a1c824b2c90b05150b9e04a82e691c3112c4708486859b0a6c166419f8112067a0d4c37b035117de12685f6818300dc06048cf848e233a259c3f512c90db61b684b292df161c4b6c0490096112a4b5c2e1039a02124b4c3b1047d06960a881a492cf03a40e44533864a14ca4b2c26b1271258e1cf891707a125860478006801f07dc1248240800f003c00341c985ea0c7a0a3c1470391257e1bc834b05720dc20d4c18d0351249e1de8343124e0f320dec359037923f647e83d092bb0754145495b899e0f424acc13502cd255e0c188b692ab181c0ea85ae92a70f0420ac41511bd225e07481f9048104fe1e48896827b04fc09e83fa92a30d5c4a7c3cb07f6131a4a6c4530419252e03c8073026125260678828928f0aec1b8494586fa018c16442b1853a0ac24a1c51b0aa605442f8494188a6081a413c34306a106e603c807302620332007c00f000a06e2066c03d0199127e0f4849e8fd3128c48240cd904e25043f4803d019a1fc24a0c03d0ffa209e41380d101a6207a413c827019e210a3f5c03d0fee200406687ea927f0c9427b40138026005c1be815e92130964484493d88a6082244bc03f007a09d40fc822a900f00f4435880701a2225a49dc03f007a07d4113448b807e00f41358224800f001c0b441bd837a05a2166c2cd08fb0ac4151847d091524e61e483ec926f) (ReplayFast.packedGroup 6 0x191401383550ba9101e012891f09990e964cb80d6861f024404980d885af176c17d82a502720d641ab822502c617941df83cb099e100c264849d098e138c01e80330bc61754482892707320e5c015809505221fe4021840b07ee0bbc4f9429188b600f401983e507c60a4416b82210fe607cc32242d784320fea148c03d05de0c0448f84cd0fed08962ed85630bca0efc1e584c9098e04e416b82fb06ae0894187822f0a720a4425f430f807e00f411381e707f5089609c82fb06b200fc01e8301061e089443783e910e10c3e2f283bf07961324229822f135e14e217dc5e5077e0f2c2638491099e129c01e886b061e05ec1d2886510f6178c1ca835a85af0f242b1429183d604fc2c04139807a00fc2f283bf00fa01e442b8139052202b442f85fd066d0a4601e803f10ba0b5c2f284f90fde0efc27180330272008c069883f12960a34148885905f6042c04781b5091904e601f803d10ba1fbc40e885b0532009c09c80bb0a7104e627c803d007e1fbc2f284e300f201cc01984070ac608c42ce8131107e25cc4768123027207b4322c90f0085101e0f484070445087e0f7825d043d168e12585a28353092c0d443f984920fe20dec03711f103fe1ac80ff0379177e4b288f48aff03ac02d857e83c309a414b81e110051706159831c8ac3071c48e453d84de09b4042451b809e01541634111936e0442260c2f505f203aa088c111003d043608680ea83fb07f407544a9803e03944de41a183060682251c19d050512860288053048911661ea80fc85e7039c17944378382065a1fec1c1038e0dca08ac11501890fe60fb821087c30adc161433181c60c7a088c0b701ca044218ac1fb03fa007a17dc8a7060e2152179c2fb063d072e1db890701d2072a178c74d0c8a02fc3c6428781d20c8a100c6d902a21cea0e5c3b71252279419141a3829e05f20c0c34506c1006616f801882af13441e841478dba05443a040cb87fa241204cc24d04f2038412040218042003c3e88099076e079c0fb81f90e52051c3b04099801e008404c89a10ec10266010800f14121ee43d582eb0fa2026439487cd03d225ec3e54099849a02ec1098021001e17542ec8156801f008400783250f7e008400787df05ea0bfc05d873507f22822007c325013207e40fb81e7076e003c065802113f6266c3a7893c813300845048325013226843ad4099819600840078a0907820c943e083cf099212ac010824d04d208fc0bf89c30f79003e0658021001e02640fc81f703ce0edc4cd8999028f0f0449e40999342008400784c10132032c010800f13320c941e081e90f1e1f040ea88ed117a02b40d14099801e00844cd824d138e003c0108325049a02ec10985c302ad003e0658021049a0bd40748a09125226b40f383b105fe02b4007820908b2134c4ed88bd0acd003e17a800f049a03a44d6823501322822065c021134600842f885f503962822010c14703ee07e401080cb0e5a1f5436589910ec5032e0c080cb04020d14010814703f2128c34786bb09421ac20c0c14703ee0084065820103f2079c1db8181050e0bfa0c0c6e507821c7429d85370cf60d1438283cf0992133c26984ab097e100c23b831505e20bcc39783610556075445c8383070a06044ff828b012618940a9811f086d032e1008021028e07e40f383b70ea20bfc05688ed028e07e40fb824d01d2200c06542018042051c0fb83310e610086010814707c208041fcc1f903ce0edc17f80ad11da0efc1e08756840300844ca80210c061814100814687c300840a381f713ce051c0fb80210a8e1524100c20103fe0edc074832305fe02e44d84287849a0fd4134880301da067e14b817b052900860a383b1004227ec1fa83f880430a1c010814703f2067c192875c833f0a1c010814703f207dc4f18325033d0a1e0a381e7076e0934074854506460abc17f80ad050e082422b84a9055605fc12183e107b209341db80e90a8a0c8c19a89290762276c160807313690a1e0a381f903ee032e11a8099849a0edc0748545040207e419a80cb125207dc1d889db00f613ac28185210a4e14b42a68099017e07544314021804227ec4dc814703ce07dc01083b713f60a1c4bc43f9849a09a440189b3139e0fb2143c15105fe02b44f0820a8043051c01089b90a3e146c0e5c3b113b50086143814703f207dc0ff83b7049a054419280210f521d7c483815f0cb6072c11a89a48043051c1db81e702a2115425681f903ee07fc0748323055e0aac0bf818105fe02e411a815f049a259c074824307c20f6413b83b7064608dc160809900410a1e0a381f70762155c2a9832513b61c9a0a3c287028e0fe436581510faa26843d783bf131a1d8a251c151118610ce251835287f30fe41438147068a282421986b10d7612844d0868e89430bac4a74433850e05441fc8345028e26843a888c287f3051c14383318d9e05444d0853d0ec90cbe17b82fe850f051c12689c7050e1cb42ef8432850f0d142508287028e093419783310e220fd413489a105d608fc372817f0c4a0efc05f83cf0992131c255849106c615841864331849a02ec4ad432f89420a1c0a385c10e220efc175853b0a6e1c1433d8625134222fc37284cf098e134c05f8403092211dc397830d03aa234c45c8399065e0cc414182e5037e0fe22e0c345049a02ec109814f02b5))) (q (ReplayFast.packedGroup 6 0x2ce477806f815a17f2020c08d00f201cc01e806f0a0213ac27783bf117e160c09f84c9098e04c427984f108a6124409488ef090e059401480b3084a106421584110082200406087f680df023403c8073007e00f401980c301fe15c42738583027e16bc098806f0b22049c05685df1092200444888a1113e23d40478303017a0c2c013829908a204f432240ff8186023400188bf077e132422180ff0216094c1fa89b307b20fbc2ac837d04b6141c10d8239064a03740c1855f06420aec2b6410b811a01e403982350ab604c40bc40ff8992114c046807900e600fc2c1813f0262027c05688ef0aee138409381290412083440088911142227c0f680d38532101a061c08d00f201cc01f803d0066154c26e8521117e0efc2c1813f098e134426985270262148c24b8477024e26041428849067e200444888a1036a023c1308303017a0b3c44f841b027a009c257409f807a1fac04f882b01a2208204fc0cf01a62122037c08d00f201cc01e81310b5e1fac093882b019e2122009c3b1075e03a42a2824d09ad000e00185bf0026000c2d7808d00f201cc01e83c90ae2140409882351419000e009800309e6149c1dd83c90ab608d40f488e50371000e00180ff011a01bc27b832909e901be1e483bb011a0b341e784d308ee004c01f81270516074411a81b9015a068c4b94003811a03fc19d83af01fe0c9c16683bb079e132422182270026000c03783c90add01be16683bb075e00160f4893c8007023419c83bb079e133c201800305b60e5a001c3cf09a611dc14581d7050a06d408584c908a600cc037846b000623d447681e904c9000e019810b08f2102c21084b900de051401f803d013e000c0028029004602c44c481bd02ce1fba04fc10b007e00f4021894b0fda1ffc3fd821d013e030a166c0ff064e02341d783c90a4222f426484430a5a0ca429882cd04ba151429142cd8a8a148c18f821f83de24b2094c4d308ee134424b8129067e02541454165813e0bbc186410582ca0d7207fc01301fe0f2411a8105037213d2082c0ff07920eec056852d082a157207fc3c901fe04120bcc127113103fe1dd808d00260f3c263845b046a01cc03c8131076203fc27584f309fa13bc0bc81e907c60f9c47680ad13ae13c412e821f115e0d6445640ff87760f3c263849108b613242298235076200f440380cd015a09240bc88f507c60f9c07f8559052303a4144c24d048103fe0f480bf11aa082c438822305da0b6409a80fe849300f42938a0d0a410416009807300f204c403e803d066e0f2411a81790a4204144374179807e00f443788b31152202c44c830301a213f40bc84ee82af110c10d401382ae004c03e807904920cdc1dd83c9079e132424e83f504a60f64144856b06fa141c2b3815112090a2612983f507b20eec1e784c908a60ec41d78289050e0b341be8290859b114c1d7899711e90a2612982af0636233c14488f5015a0b0407d4289859a1622124c3bb002602340ab83c9079e132422183f5075e0924144831d063e231415780dd02c60fc412d821b0b121564166c58f09b616341bd82918a1226442c2428984a60f241fa832507b2157c0f4837906fa172c2e189df0a2109261fa824704d225a41f8807d00f624941b58392844f25b42a284e0843707ac11d417986ae253a0b1c07d00f60da41c94157811a004c1d7852d0a86055c19383290a620c74157854d09b60aec2a3415787921484009808d0a5a00fc01e815702c6041442e4163811a004c0ab83c90a4214b41dd83cf098e116c0b183a90606088a0b1c52d0776004c1e48521079e131c24888d509d5055e1e485210a8614b426e83bb007a058c0ab82a506b20d5c1e584c9098e12740bc821b0fee221429f854d110221dc1a982e3004e0a420bcc4910a860d5c1e48521077605e410dc30304360fea0bcc3e30a860d6415284dd077600f43fc830d10e20bbc0bc854d1106214c0bdc2e3080d055e1e4852107760414188849302ad041605f84ea8027154c2df8013046215c428080bf011a139c140807d00f200fc01e80330c0e17ec1248289044e0cdc1f3831305ae0bec153830f10c20594166831b02f205ec41d88830be2214c433810505c60544226430f8702234430142fb807a21f40bd887b072a2192166c03d06b21fe443f888310f2009c16642d7807e00f443a885906b221ca144c3f503d20eec1d7832706520fc42e7825b04d20c7c110859101ba1172124c3f5046215c428080bf075e01f403d839307c6089c19485cf063a0da44624227807a05e442889451285004e2df803d07920fd42b882530a020f6405f801306fa250c426408d811a16d210cc9170799023604685da83eb0f2449d408d811a158c2f283bf0baa07d410c8538844b07ac1fd41f5807e00f411781f50792089a10cc5e5079a13241a184c7027e160409cc45303d626bc1fd408d811a02fc27c408d8bca0efc1e584d308ee134420284c70922132424e8139007a13e411285db02c60bec1ab82a505ae0c3c1d481e7043207a40f781f3061a14e42c08327136609242ce808d0fe2035c0bc88da811b138c0198355011e0234144430f8bb60bec152813906b20d5c112816309f217941df83cb09a2101426784030992127425f82e905de0e9418784cd011e0e742f144cd89c600cc1aa430f89c600cc1878355880e) (q (ReplayFast.packedGroup 6 0xb7612e82a885b717e4010421f8e7e269c17a821e85b30edc1d789b30632233a10fc717077e1cb41fa85470a920f2c12984c9099e131c26883d90886100c22d8497037a1bf410f833d0c560bfc05682190dd609ac1e482c7846204ea10cc0bf0431087e1fa872d0e7a0e5c1cf837f03a2087c193833f023a061c163862a843f12cc37583f507e2096c134831f043e1bf2163c71704b609ac16341e187ea091c0f0413b87ea04ea090c14102410b5e4f78680859f251401042cd81ba0c8a163c6eb055307bc46e42a192320f3214fc0ad13e90a761de88f1099204e4263429582a21fa2105c3531262082a068c89b10e20344406427f85760f4c1bb837507660f7418e426583220532105c1eb041504ee09d83ee84c70de449b425f84d204ec4d9417982a21274229817906a500d601b803501b1093e05c82a084930ef421d413b87ea0a54149813b07d908ee0c189c2844f0de44a3406b86f6063412581ac805f093c033802f00d5088608e890884330f4406a840509a1083e126823e8227015416e8112841321b441980cf101107f60fc81fc83db0e041cb41df84ae23620dec37906fa00820ccc05f058d061e1298296830b093c0354137809600d4012819d026e010c20584130882113c0c3818503320764130838308f106660d881bc829305240cc40918122005a0edc39505cd075e0488042837b06740ed41b984ae02ec49741b5848e128203bc2eb0789014602882690a6901d603b80750a6a09fa028c53500a601440d1c2470485064e15b84d482f30e9c103416b8c5e0544335416783d605960c1823c82c70d1c1c0848482af05fc1b382af086905161fa825104d6077a09fc15100f504f60c4842c82770b842b0403b806a00dc01d87f4825304040498422824b0e4c17083ee824307340cc411b916e0974230411584320e7a087c5f50a3e05442ab410b8292064a06fc1ef0475034e34188f50d41030e08d80c88183012c0248810817b012c0d8819d089902ce04b810f01ed029e0538114807300dc01c82228163028c063407b80f6021e1d0843280f725041e64067849e019a035c22d11cd019e116820e80cb25d41b040598366258200bc0350919003e169829d0551001e0ab84708007000c03e8079000e14b42df83d10992114c0078017015a23d42bd813f046a0fd44d98269124a0fb419b81630985005e00180070a5a16fc00783d1098e132400b8235027e15ec2dc85b7077a0d0c09c401787ea000c00385bf07a21324229803f007a094c1ec801704d608ac020c3b705fd005e29685bf0aba07a42dc85b71322143c4d7837b12f616f2007c4f507a21324229807d00f2005c05681b909160bfc2ae82f5066e003c4d9857a802f23d42bd813f12a61572007c3c1011a0c9405985b2800f001c1e3800f09d614040f4808d11da02b417f82f5127d003e00383c7000601f403c80bf001e005c2a988bf098e116c020833705ea154c05f88bf098e124400183c708b6010419388d50752248c12d84d100660f5c20283f505fe02b406a811d033d01061fa83ef1366096c29181ef044100ce1fa88c4804f023c0214017800e003c1fa801704a60f64013837d1285009e0f485fb0fd217c200bc00703d2003c1fa80bf000622fc49184c9098e096c229849107de0c9c4d788d4801f02fc10b808d00f201cc01f803d026208d4066824910861fc442b80ad03d2049c090812510d216bc013892301fe06ec131840f08d1001e046807900e600fc01e8007064e003c09880170066148426f82350ab615c40668807024e22fc1df80ad10861ff4446812912e6225405e80d28067005c03c807d000e0cdc046800f05ea000c09f80330a4e16bc06085768067049c0198553117e134c23b89450a0625742a64033824e00fc01e80330b220bfc05685df128a2552019c8bf0992134c229847711c6096c11581e7088d005e03c807d000e0cdc27584ef0a0204fc1df80b309e1003e00780330a41003e03c807d000e0cdc17a83f50006023400b80330ab209a449283ed06fa003c1b48286802f01e403e8007066e005c019c2310915001e001808d00820ca400389b30b0614842af8559002f03042b840078082023419d808d00060104061807300f204c408580070ab604fc2bb808d0652166c06085ae800f010403980790262051404680030186042c194832d000e0c2418380bd0ffe201c0678829113a009c11a813f002e023c4c085df0b21005e3ff807b002e010c205840d083e23dc1ff80df0276221c44980f10326204c0cd8058800f01040398079026200f44228301060a1fb4421808d0006030c0858145065600cc00388e308e611bc218813d01aa02c405780650086102c47b816702d601ac152864480cb00f409e87ed108a00cc0338065011e059c420843d02ee004441e829f040a0fea003c03d00e601e409887ed108a210c001807b007e096c0dd823504560edc0f38165000e023c0438841097a203a0b2c357075610144f882fe82170cac01f803d0a42149c09f81270a4605140b288450fda042c1828301050a0a2c12d825f011e08ac003855303ce25420b2c12709ba0cac1968033060e1ffc08582850516097c047889d083a009c2074145807e00f441f8307111d042e23984cb117e154a07fc3bf11dd030e04684ef027e13c4020832909ee13ac28080c1877e) (ReplayFast.packedGroup 6 0x127413c821106160b744958903009a1bdc0158017064a031c06182f30de9047e08f81350609047e35989570eed004606b82fb04b201c40208011023d005e05f8017015a0bfc01d886b04121fc417482a503ae25ec20581f303e20fda014c34704f100461e584c909561274008834704f200a4313899b0e5217f409381c480230f2c26484ab093a131c01c8010823f0f2c26484ab093a0a441a3827900521c4a06bc2fb0796134c23b84c90886114c06b8021026a087c0dd8989043a1b4a06bc2fb0796134c23b84c908a60964038804104ad005e05f821901ae047c0918016854f0d1c1c582a706b504161a3838d02090c3e1a382790e010c2e31382dd0df10c1601081b906090c261e584c708b613242218291002200840dc821105ba1bea008c2150cce004439942fd842a1c2432180110f150a4638a81b90f65095e12b821e84f3132422984c7041f26bc1e2401191d600444a941c5815a086203ac26900e9026e0e2809a83b70bf41074137836204da0dbc1b703b5077e4dd81de84ef04fc1a2868b0d0e0efc09c424f85f20bfa10ec2e30f0106ee1e884c708b604fc0dd86aa816302c410e42118c16255c30f41ef899212ac24e8039868a00a6495814f02ad0046014845b03d200e4008415782ae028a0ddc61900421a4c35b82dd0d3d06e61e884c908a60d14127403180be00c20b4c659064a198a07ec27904ee03f209ac1b9042102be0f382910e850046057845b017e23741118135037605a421e801106920bb41fd416583de0592108c0bb04220bfa183c3bf07821d4a020c0bb00810c1610f87010de619dc4ab86e085f70ef417d4303843e054447584870e890c0634481510e910bee1df83c10ea909ce1e4822b02e60492138c27104e60212053c0a70455009e13a802685cf02dc00f42db81fe0c9405685fd0f1d07d60a781f4857b0af41b8429d86860a7212ac18313d105761578322824b04941f64159893612944f4404184aa0bfc02082f905ee05740ac801e85af0f541f641a3825e04b4466800301d2068a169c3f504c50b361e482da858f07ac4ef400f906220d4411882f062e0c1c00742b1813a072a03ac26b00ea072a036c06d01f50ab612980b482970fbc0a583ec84af262446f814f015a08ba127c9af129d08ce0c18381138612d440a422f9212262c0d740a384b2028a059c0a70165087648680b283ef078c0fb4213855e0b32001c0030561073600181cc8423000c169413b800604ea107c003049d044e00181128407000c50341f7800610a20efc0031391072e001853c835b000c16b4111800604420bbc003062905b600181ca821b000c4db40fd8006244a042c0030109007e001801e81bf000c45d40cb86860f0c06540d982a2082a067c28302fe07440d540b5879202d2066c25d093d02d6001826b058d028e1be8063035900b601682fe813f0bd42f54097896e2052046c37b031a09fc28b407d8006122203cc81503aa2772039c95d13a62052036c10d01f9003605180c4800700341088002801b0034119800280d30a641514059829e06ba021c3f5119101060208212807b02ec0ef400d819a0bec107800d09fa0ef41e784c9088601e40018257045e13bc05d8097007a037a01fc381102900f6126800d09fa0bec0fb82e70425009e1268896804723dc2058026801b083c046812700f201cc098800d004600f44a487fe807b023410781270006008c01e800d04ae01e404b8073026201f4183809f066e0c6417f403d807a003417d80cd041e08bc10e855c807b0034107807900e600fc0468131024e1fec0678825004702ec001400d807e00f4006807900e60c0c098883e801b083c101805900d201b418080d902ee13242688453080a035401180430816103447b842702da05a40068135131202d20bbc2fb117e16e202cc30101b20bec066807900e600f41818131108a01644208177107a04d418288bf117a0ab2182c463041d0c0e101820e8603083c101807900e600f409887ec81b3083c06c8203824e023206cc07900e600f406c81311089036617d83bd079e134420280d501b20d5c01180ad05f60f3c263807900e600f400181310406211c17f81d705d210341fd8427014202d217dc0030176023419285fd0b9d0b9e0a7899309f5077e02081de85c7097425188b684bf0ef412f428f8702087a12fc381054107d60e881af84b2018c1be81ae819b01e40398131019a140410784f5000622fc10184c903ea110c27780bb04ae03dc1fc80df81ba037c27841f583ea13aa066c00300f201cc09880bb0199087610e8914842302ec12b82ff076e0842107c5ab041e097c17a84c50005097e03e8079066d083e107894b09e6000c05d809e841f16bc2d08327011a165c194859b05ea23fc2c582af09b616920fec1910489073612382691376097a085c37106ee073408540898112206c04a88188113022404588aa814b029418d81fd041e03aa04dc09b051e079216dc3d707a609d44d48a0107d90afe1e684c909560a840ce836282c70ef40b142b180a625aa0edc2d103b5003e15882bf001d0b4e1db82f705f228140ef400781ba001c14240df84ba037a131c26305b50ac616982b0828b08c40a240c1808e030216bc24d0951087e10f873c83a7074c1c48398843f1c5c39f83bf0e5a0f2c2698477043e1c2c4a282d70c55)))) (q (q (ReplayFast.packedGroup 6 0x25a082c9a904ea0b5a081c1b312b103be010819681cf003c00840dd828204d40af40d98aea018403440d782a207ac06e84c102ce115423240d38c3a060c31f40c982d61872060c1b90c0902f61df83bd0f5902ce128821c81430034059409b8686036204ac0b90bf90246483811081130d0c105408783f209d42d1408383f2088a03ec24d06f2267c02e807786f20ae41614071876601f407385dc807704d401d406b8572007a030c2bb06f2231c0cc88ff03e209fc1ee80e70316048a01dc945001e004401d892900d100ee01d8061001e00441268071046a01ac0a7899312e101ae0358031817200c2035c379126e093403583b305f20bdc03683df00b901ae1bc88f3126e093417f80b700fa06ec036839107be0f6c1b681ff02ea05f2030c3d1027e018201dc03b07a101a61bc82f5013e0aec48385dd0b16039c03e822707c6042a030c2490992114c2638077064a1a3435f8343041d00ee2698477099e100c263800f007604fc03089930e121cac0ca873880c3134c23b84c90886018419286e30dea0b8c381406189a611dc26484430e0a1b9417186f68077092403b8325006f1afc14e8696801f04d4007403586f200ca00cc2f50211003e021800e802f02e44fc400f87ea098c29a8061001e021c01a83af120e0eb41d8825304520f4426484ab025e04b417f80ad016e03b4079810700d6053c00c8085002e00dc157818105560dfc0bf89cd039e0adc0b7801e802f10dc0e18105029a273400b801e8033006401bc2c501e60bfa01ac25307ea08a413183d1099212ac1f783ed02760dfc17081e50bfa0bd405680ed02ba041a007c25307ea08a4131806107a21324255849d025a0324097853503960b2c22f809b051a096c14082fb001e0ebc1f383e505fe02b405b80ed01e6034c083806b0182040c04482c501ae240c01582af006e06041558385017a22ac0488804801f018413683f504c614d409781cb006a0b1403080ef001d00d608981d6801f0fd413182530452018409785350396276417d83d109a2101426384c9025a0324146811d0066017c07982c105fe080c174813300760fa40078095068a230404184bf006a0814274400f801e207a01dc06101e600cc02f83f504c614d4101813305fe0ba41608253045204b417d83d1098e1324064809b051a096c03480950076020a04ac21f02f227ac03b408387a21324255849d068a2304481804d097e00ac050847b05360a644584069905a20cc41b839501a50186030825307ea067a030c25307a2132424e83f504c609bc12d822905020184413890500d202b407b84c105fd01a6015834305f6133c20184a70992041c069838104be058c0f6808306b606c404a806903b2113c23f40d3898e116c264845301a605e408b86ed03ba1c62030c4c708b6132403086290dd21c5415486fa80c3110c229817900c21a72084c3330b81041e10f817911de1a7a041c4ab02f206744f4821e8033020c159811300320fc2081c103021220e2081c103020e21ba08bc4ab02f2087c30f862d047618a207ec9cb010901b64af89110322007a02dc05b03c60272035c3d11182132410f894d015a17f4036406191ea0a7c10d405d84ca06b2027c37904960634035806100ba05ec027810d03be045c07e81f3056a0dd213bc06b04ae01840864087810e2702132c19103bd084e10982aa810f0efc1e080870d1501de364868f0d6201dc35d408782a2021a0edc1ff03b5095e2d188e9035101de1a1807683bb0aa437f405183c60774028808483b70d3413241a385c2068a09bc0b703b5029608c80a4811f023c09b424f930e25f2124c9e30cf5090612689a8814f07e40538240844705c413240c5849e031210ec26b079204ea108c1910221082610483b8824b0f2403f827d024908260a680de82b30564495414382860d3a0f9c391071e02120f8c2bb0bba0c841d983dd044d07be1fa82b1052d07961fa828d119a0fba0ebc2df07d5071e12e86a2838b0cd419841238246014c03e82bd003d07061df83bd0f6505760ae8180822f08fc08b824483770ff40f241b98a3e060c2ca417b869605ea084c109111505ee15c84ba82af0c943e24149864a184a091c37306ea015403e411f864a1962082c1c70725035e438886d072a218a063c48f079902c625588a5030102be0d780a30382052202cc2ab13d20a6c16a847c80830ef41df878a8053053c03d4017856e0c8a008c01100521db400b82fb0796134c23b84c9093a04d410f87630c66049c3b481bb0516074402c8904805304d400b801105f60f2c26784030992114c26380410052008413b86e90ce600fc376404185f61b9c31887670ec224d420b825b064a1d6c4d7897b044a02ba014c2fb0161005e00882fb0e961d3420b81350796132424e87491256053c25586df02ae0c02008c1350022005c014802105f60f2c26484ab098e0bf418780410e0e1e4c16d8772808306e433a86f104761c32014c2fb04b201c402083cb01621c1c0148798816307bc1e5401780220bec1e584c70992114c3cd879f002e008435581350605005e1a185a70f1a16a4178879508b6096402080b1046a087c0f483c50492088c17782ed0f4621b40bd87f080230bec1e584cf094e132422180d70022008408f8135046a0c2408282a7068e00842688405098e116c26484ab0886) (q (ReplayFast.packedGroup 6 0x1124023804b0be60694021851c80070fd4123826905b203a414380130a8a071412183ed0006068c1b781e080d304fc07f813507a2132426784d3093a12ac201847700d20654038406981fe0c940818135033614ac38180af00d21bc410f80d70306240c0a9805880ab0de416182c900be0152081c3d1001e12cc09a837f027e132424e84ab004a133c2018399006a087c50180d681ff04d409f80ba81f303e405d406b803e043409e405580aa01aa07dc1350e2903e647a80a681cf121c05340d98d22003c34a40d79256087a069c17908e212dc0ca40cb826a08d2064c325014d016e097805a81070d3404140c787920412012c0710e81008e0128023020502ee4a287310e5202ec382867b0e5623c42698477099e100c1de85370a761cbc20081d3102a22e44ae83870252024c23682e48177003c39584b306fe051433d8343077a1cbc01a8993057e087a053c77f026a1bdc3be813f128a1a6204cc695038e1aba045c6db07021b72027c28f0e81005e09a803d009e1eec3938017024e1e441fa825300660df413182290d8a022c3e14017809e04d439389450d8a1f2400b845308e225743c883f504a6098c3e1822901171dec16387c6802f04d439386c50116174c2438207131208343bd81e70ebe02b41268021037a0264120810b065e23cc09880170421022e0a887c280fb1fa4030404f826a25fc19289450bd21f5c367804f0042098c1fa879703aa1f440a8807d04b609d424f8764809f268c3bf81eb0d9e1ec417581510196018201ec03d0cd6013c09a803d0cca2714468866f066a2514010808b0c7e07ac17a861d01a6032406b8455064612b44fe404f807a013c33780a71202196a053c03d064a1992027c03d0cca013c15788ff1389013e01e8665014e0c9432d89670bfa02b402740a7807a19c42b28060809f04d404585bb0c7d00f60278669007a00ec085803d007607e402780a7018e02ec4eb811e818f013c323803d007607e432883bf0796134c23b84c909561274045813f0c3601ec0a78257007219b201ec04f0ca20efc33484e5093a013c31e8651077e0f4406384c70cda0d1449581390079031e02784ff018e01a40b440c7809e029c19284350576196201ec08b029e00f2053c663009f031c32488bf0992013c330865f026a0e041a3808b0186058432e80e702f20a741e486150c6a092c053404f818e197432f8649117e13244c9814f026a022c0bc829d0c2a013c31a40c781b2031c09a83d10992133c2698453080611dc045848700f618dc4758631010e042c30b81950c81031e1e880c701b223444c140c7829e04d406c808b01f2031c326863901fe0c9407d40c781b204d407c808b099205e414e80c681f304d404584c902f202c407c804f0c1d03e609a808b099205e407c88d1029103e60d481d10199036606c864d01b204d4045864f11e2136c26482af093a10d432589f70c2103661df83cb026a022c19280f90992114c4a2811100420f2c06c84c8822307ac4d780ff12f603ee05685fd0ca903e632b85fd128a02bc05680ff0c750366045863702f2031e4a2860c8117189c063808b0c51031e4688623064a1892045c62f01b2087c1a283bd1186053c045862d04be058c1c081d102fe031c24140d98c5e087c1a280e711e2132425584b306fe0d8c0bf82670c3e09540a2860a8163042c00740a581b21d7a038c72f014a154403888c900d226fa052c0b10e6e087c03888c90d06098c37f8183068a0f440ad84c902a612742558059120501c639780a5079201c2058c3250e5d01c603880a580761cda038c3f50e1a01c412d89350c5901c61fa870d00e2049c316407187ea1c341e884d308ee134424b84c909561544192828b11f61c940e882f5004e241c37f8261014a0c9c1ee833f016201c411340b187a6152c2a7821f0e6e06dc05840a58dfe0fcc18e858b06fe0294157821f06ca1a0a063c3d507ae094c46489370c42182c30f8255095612dc40a862c81170f3426484ab043e0d1400883c90c16031c1bf808b06ce05fc0c181050c3d022e310821f00220f3426484ab099e100c26984770c16031c22284ed09d20b541af862d0802232c4ae88b9032a0e1404581010255031e1a2825506c6187c0bf82408147096403180f90145030e1de80c706b9029e13a80a68153243406180a9063d03e607d817f0895033e03d81f5019b258c19e88fc800f097400340af813e0082052c1af024206aa048c0110f4a1dc412e878680c301843c28091014a0082048c1110fa601840488784814b1f4c0308785064a027c3e24091849a17fc03183250f8a03a417a816d032609140c4809080c3029408887a100c21dbc12e8135000e1cea030c0a5046e018c03083c90bfe1f4c19287c503260bd448380af02ee050a003c007015a23d42288453087e11c40678238800f018c12c890901f604740034061814a1f4c0308156814b04d439d81110f421b643ed8201090e115c2298449080611c43f281d5116a25740d081a7019a0a0c0bf811d0fc6015c3b7825b014a0dfc1cd833d0fa502961e4893907e60f4c1ea845906ea029407c411180861f4c2ff83250f8a01a409a87d3064a1f14088876f0fc600843c287db0db2060c39d81e905ea080422a8465095a084c0b241118bfe0ab2085c24703f206d405a4107802226ac0b1409782f2) (ReplayFast.packedGroup 6 0xa61bc87870f120e04021401b8f3a011c3d2401586f20df409a8231055a042c00d8053002a043c060815f1145004e1be83d70a3e004c05a86ae80270df41bc806107a61ae41e186cf026a1a1401482810026098c01e86a311c611c409c846e8027096c1be837907a6147c1eb83c9002604941f78337012a02842fe8273076a07ec0bb82b7026d01161be83d307ae0114021879d008f1c3c4ef81eb04c61dd2022c7e1004a051c4ef815903ce07ac0bf823f0f11010e01f8073096e010c093803c80871f440bc80ba807300a40218361007212b42558499096e0114032833d0f2e00fc36740458fc2051c49540438f4a1f9c03c86da801704d4007804f01160e0400587a501a61f7a01cc361095a12c424c8477050a1abc3ce89f70e1d003600680c4806f0c940004035849a07e4138823f0512063c070808480631f2c03486c8805f07fc0fe4011800a0042014c343068e1f7a013c0a50ee100763ac86b913aa1ed2007c7e1004a1e240a3808880171f44053809b0175001600583f5026a094c002800f003a01fc040826f025a08a41c9802707e202b408c80f6803b04d4002800f001600741d789991336265c4a9401d87ea010c0028035004214d4014800b003a00bc0e5814a805f0fd40058005001e004c12d8135060e00f41e58001098e26644cd832508b607a446e87aa8053002c02180350042094c499802901ee03ac055899c805302b409a8005001e002c013c99912a6266a00ec253025e15fc46b401387de0b841f6400587a2133c20184b306fe09ac129800b07ea051411880b5052600140e88399064a1732005c2d3026a094c49480b5001e0c1c1e584c908a6002c08e85fd015a00f44c286e704321c4a005c253125202d40058335066601441fa818700160ccc02d807480170fd4462858305a60bd418e81090a6a002c07182c103ee007400981ca803b0fd40c380ed0bf9004e097809c80170fd418f824f06420ebc16f83ef11ae072a004c0e70175000e3d9800b00c20f44264849d0956000c01c87b6800701841e884c908a600243c581350e2a002c0098779090e23d40a780ad0005004e005801300c20f44269847700121e2c09a871503f200a412b401380760182005c0fb0f661ad409f806080131ecc03080690d6a051401d4007849a0172002c51300d21762000c0010f92251409a87250d8604fc3e04001928a0002001c0a3081208ba000c003000e1b143c8800500021f0c005875f03d20022005c6c502a2075400580c702fe22d43dd844908ea136401e400b8d8a0dfc04b40078006000400586bd0006001401d827503f2000403d814f0042020c14480e500a9001600080050d8a001c3e1400580020014005c13f0f1e07543c780cd0f71001601b86bc8007000400187c30b8e0ab400286530eb607a41e083f512a60f3405684c708b612443d380bf11ba096c1f78327061a0ba417f4005875e0eec1e480050eb5000e001800f0ebe07a4362800982a201f2001c2310792073400186c5000f1dec0a881eb00f9000e09f8036800304d43938001000619e4081871e800704d40a28002800304d4381800103aa251433c4001826a1c9c00083bd0e41000600081350e4e0f342698477022a0a8416887030a5e0a2c1418093020206fc19e84948007003c38f4001800213240094001802604d4000801d088a001c023804b00610006000801d005e04d405d808d0a65000609a8045003a110c29280270092012c221823d07460e9c00e8003118612741a8819b001600240008155087212041514045803a11140038047009604d4018c5051196153a00ec01d005e110c4b688d1019215f200ec453003a053c4c4804d00d600c406e8240806300bc1bc899e803b00c4017807700ce0e9c0378045003a0b9a035c06b000501be1d38045003a080a035c03b0ad10076001802f008a00740ed834d00da058410a837f0185019e0268445005e011403380df0106001c0018047009600ec28a88cb0bdd019e2298446809b001c269847708a600bc022818d02f609dc0178007029e083410380ad03ce168c12d82210509009e09a8026805f00bc001806712ee0132033c6010bc2000c0178135043e04fc28c8003005e033c003402f842a000c02585ed02c617ba003c003000e0f42013c96f0a81001e003802700ce04d401740678006003c03385c50992000c00784530ad201bc46f4067864a175a017c003001e1502013c003000e009c03480070462001c2648443004e00bc02280b2805f000c0248047009602c4285896d0a0a00bc1168067030a037440b80f11111009e2648443026a15044b6810b0b0d001e07f80070a1a000c09f859e800f01ac264844304b2009c2d68003026a001c04385a7020e0852035c003079a0efc2cc40278b3e00ec001401387a2000a003c52912da15e2001c5e701ae001c2b98003004e164a001c0030b6204d42aa80130a3a0124025896d00e2238422180ad029e11c411740138bce035c024804b026a1554009859311c205442f94013833602ba003c0130bce011404f851d000e164c19285d100c617dc0c980e9017202dc03540078006001c2d8409f800616c4025809f0b26046c0ea8608813f066c2f38021064a027c2e840ff826a14a2001c5e70006035e19285d080e317244b64013826a1552001c1350aaa000c2c9896d08ce))) (q (q (ReplayFast.packedGroup 4 0xedc164805f040605c40a680ef08be01fc006822a80270c940098000803704d4001851b055a251416182b511e600d401182c90572006c02b801507a213242298445098e009405d80bd01f2002401880a7135e02b40a7822505fe080c1a08343075e05c43638793041205fc46587ce804b234401b40238006267a00dc3b7005a05da00ac01700270f2400188f30a360bd404a81c5001a03f40b9827b04560f840bb400380260014009837d06f20f4c09a80150006087c36b86d3053a008434f400386fa0de41e884cf0806006c26384c909560f5c01180030da219fc1df834502720b3434e402387a2131c26483bd068e008c36a867d02c604e40bf82410d35008e01180bb0d9a0a7408380a680470d1c0ad892700560f44269847709a2101426484ab042e0c9400080590bfa00f4056812709b224d406d8023011e030a00dc6a900821aac35386a50d5a0d0c48d815b064a136c4f681ec802b0f4426384c900d2070400a87990e0e1e6c1a3813900421dca00ac06903820f442698477099e100c26384c9002a006c01881950fb1006e1a3803f004a04e41318782802b01a41e884d308ee133c20187dd032a1f32009c37d06f20f4c09a80610026005400d8043004200a2021c043043e08cc012404383d6010c14a87de808707ac11989df0fc1) (ReplayFast.packedGroup 3 0x267a005c1bd0a3602dc05c800b003e00340318077004100360de82c8801706f4164824d00c603c401780208013000c468801100c2002446880030022006401e81350bfa02b417a892906260b2416283d706fa0abc05781c5001e0034009800b0072096c04880450131004e008813500a207bc08e801301b2009c3b586ef058e1d1a009c0bf01aa10bc22984ab11be159410f400d803a1c6a004c8d100060044030803d0152004417a85fd01e20c8c16081c9015a251405780f301ea00cc00583d901960f7406840038036000c00a83d10992110c22980130a3604d405d82cf01f2002405380ad029e0bfc05183af0766)) (q (ReplayFast.packedGroup 1 0xec18383cf098e116c19280a70f261eac16e87608017002400b4007801606f428d826305fe0cbc1d982f9001a0b240318021000e0f7c036400d837a) (ReplayFast.packedGroup 0 0x1e800700120004001800b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14552 : (runProg 6 (evenMask 217) (s14552,get4 s14552 0) p14552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h100 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14552 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6790 u68 68),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u121 Z1280 121),Z3333,(R Z4711 u120 120)⟩,⟨⟨(R u71 Z331 71),(R Z7284 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1606,Z3641,Z5204⟩,⟨(R u7 Z713 7),Z2200,(R (R Z4042 u76 76) u124 124),(R Z5343 u107 107)⟩,⟨Z1030,Z2826,(R Z4394 u112 112),(R Z5573 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7050,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1364 u28 28),Z3388,(R Z4786 u76 76)⟩,⟨⟨(R u1 Z395 1),(R Z7471 u99 99),(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1706 u98 98) u99 99),Z3780,(R Z5232 u120 120)⟩,⟨Z765,(R (R Z2345 u110 110) u125 125),Z4254,(R Z5392 u115 115)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u57 Z2939 57),(R Z4450 u115 115),(R (R Z5645 u115 115) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z7191,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1496 u125 125),Z3517,(R (R Z4832 u76 76) u114 114)⟩,⟨Z514,(R u102 Z1960 102),Z3837,Z5288⟩,⟨(R u65 Z843 65),Z2507,(R Z4291 u114 114),(R (R Z5415 u120 120) u124 124)⟩,⟨(R u71 Z1158 71),(R u57 Z3022 57),(R Z4622 u112 112),(R (R Z5825 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z7226,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1556,Z3589,(R (R Z4885 u76 76) u112 112)⟩,⟨(R u78 Z628 78),(R u71 Z2023 71),Z3919,(R Z5318 u107 107)⟩,⟨Z917,(R (R Z2740 u54 54) u61 61),Z4340,(R (R Z5488 u112 112) u114 114)⟩,⟨Z1222,(R u127 Z3247 127),(R Z4659 u112 112),(R (R (R Z5860 u114 114) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z3341,(R (R Z4723 u120 120) u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z7333 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1631 u28 28) u64 64),Z3663,Z5209⟩,⟨(R u7 Z723 7),Z2208,Z4198,(R Z5347 u115 115)⟩,⟨Z1054,Z2832,(R Z4402 u115 115),(R (R Z5584 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7075 u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1392,Z3417,(R (R Z4794 u76 76) u115 115)⟩,⟨⟨(R u65 Z428 65),(R Z7594 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1787 u36 36),Z3801,(R Z5242 u115 115)⟩,⟨Z778,Z2402,Z4263,(R (R Z5397 u112 112) u114 114)⟩,⟨Z1124,(R u57 Z2947 57),Z4456,(R (R Z5794 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1533 126),Z3531,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨(R (R Z544 u76 76) u107 107),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),Z3859,(R (R Z5293 u112 112) u115 115)⟩,⟨(R u65 Z854 65),(R u57 Z2524 57),Z4300,(R Z5437 u114 114)⟩,⟨(R u71 Z1167 71),(R u127 (R u121 Z3057 121) 127),(R Z4631 u115 115),(R (R Z5835 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z7249 u28 28) u98 98),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u127 Z1583 127),Z3609,(R (R (R Z4891 u76 76) u114 114) u120 120)⟩,⟨(R u78 Z635 78),Z2083,(R Z3985 u76 76),(R Z5322 u115 115)⟩,⟨(R Z940 u20 20),Z2748,(R Z4347 u114 114),(R Z5495 u114 114)⟩,⟨(R u57 Z1239 57),(R u127 Z3257 127),(R (R Z4668 u112 112) u124 124),(R (R Z6738 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6920,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1337 u122 122),Z3355,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u7 Z341 7),Z7420,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1649,Z3716,(R Z5216 u114 114)⟩,⟨(R u71 Z739 71),(R Z2214 u44 44),Z4222,(R (R Z5383 u107 107) u112 112)⟩,⟨Z1067,(R u127 Z2866 127),(R Z4414 u124 124),(R Z5630 u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z7131 u28 28),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,(R u84 Z1425 84),Z3434,(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z454,(R (R Z7748 u28 28) u99 99),Z454,Z454⟩,(R Z1893 u38 38),Z3809,(R (R Z5278 u107 107) u112 112)⟩,⟨(R (R Z809 u76 76) u112 112),Z2414,Z4282,(R (R Z5401 u112 112) u124 124)⟩,⟨(R u7 Z1132 7),(R u121 Z2957 121),(R Z4463 u124 124),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7212,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u126 Z1541 126),Z3563,(R (R (R Z4873 u76 76) u107 107) u120 120)⟩,⟨Z551,(R u7 Z1987 7),Z3863,(R (R Z5298 u114 114) u115 115)⟩,⟨Z882,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4304 u120 120),(R (R Z5474 u107 107) u112 112)⟩,⟨Z1182,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4643 u124 124),(R (R (R Z5841 u112 112) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7256 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1590,Z3615,(R (R (R Z4901 u76 76) u120 120) u124 124)⟩,⟨(R u78 Z683 78),(R u57 Z2100 57),(R Z3994 u76 76),Z5327⟩,⟨(R u84 Z945 84),(R Z2766 u125 125),(R Z4362 u124 124),(R Z5504 u124 124)⟩,⟨(R u57 Z1250 57),(R u127 (R Z3261 u125 125) 127),(R (R Z4686 u114 114) u124 124),(R (R Z6754 u28 28) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6982 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1352,Z3382,(R Z4780 u76 76)⟩,⟨⟨(R u71 Z363 71),(R Z7450 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1663 1),Z3763,(R Z5228 u112 112)⟩,⟨(R u71 Z746 71),Z2334,Z4239,(R (R Z5387 u107 107) u120 120)⟩,⟨Z1075,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4435 u107 107),(R (R Z5638 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7178 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1469 u30 30) u61 61),Z3496,(R (R Z4821 u76 76) u115 115)⟩,⟨(R u106 (R u78 Z484 78) 106),(R u102 Z1903 102),Z3829,(R (R Z5283 u107 107) u124 124)⟩,⟨(R u1 Z819 1),(R u46 Z2456 46),(R Z4286 u112 112),(R (R Z5409 u115 115) u120 120)⟩,⟨(R u7 Z1141 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4602 u107 107) u115 115),(R (R Z5817 u112 112) u114 114)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z7218,(R Z268 u14 14),(R Z268 u14 14)⟩,(R u126 (R u78 Z1546 78) 126),Z3570,(R (R Z4880 u76 76) u120 120)⟩,⟨(R (R Z571 u28 28) u44 44),(R u7 Z1996 7),Z3875,(R (R Z5305 u115 115) u124 124)⟩,⟨Z895,Z2632,Z4314,(R (R Z5479 u107 107) u124 124)⟩,⟨(R Z1203 u20 20),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z4652 u112 112) u114 114),(R (R (R Z5854 u114 114) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7271 u98 98),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u127 Z1595 127),Z3620,Z5200⟩,⟨(R (R u78 Z702 78) u110 110),(R u121 (R u106 Z2119 106) 121),(R (R Z4022 u76 76) u112 112),(R Z5334 u114 114)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u126 (R u102 Z2806 102) 126),Z4371,(R (R Z5554 u107 107) u115 115)⟩,⟨(R u121 Z1274 121),Z3318,(R (R Z4699 u115 115) u120 120),(R Z6763 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6796 u28 28) u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1288,Z3335,(R Z4714 u124 124)⟩,⟨⟨(R u71 Z332 71),(R Z7286 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3642,(R Z5205 u120 120)⟩,⟨(R u7 Z716 7),Z2204,Z4190,Z5344⟩,⟨Z1032,Z2828,(R Z4396 u112 112),(R (R Z5574 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7058 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1365 u28 28),Z3390,(R Z4791 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z7502 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1734 u36 36) u38 38) u42 42),Z3783,(R Z5233 u124 124)⟩,⟨Z775,(R (R Z2346 u110 110) u125 125),Z4258,Z5393⟩,⟨(R (R Z1100 u30 30) u54 54),(R u57 Z2941 57),(R Z4451 u115 115),(R Z5647 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z7192 u28 28),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1497 u125 125),Z3524,(R (R Z4833 u76 76) u115 115)⟩,⟨Z519,(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),Z3840,(R Z5289 u120 120)⟩,⟨(R u65 Z845 65),(R u57 Z2509 57),(R Z4294 u115 115),(R Z5425 u114 114)⟩,⟨(R u71 Z1161 71),(R u57 Z3032 57),(R Z4626 u114 114),(R (R Z5826 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R Z7238 u28 28),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,(R Z1577 u63 63),Z3591,(R (R (R Z4886 u76 76) u112 112) u120 120)⟩,⟨(R u78 Z629 78),Z2050,(R Z3947 u112 112),Z5319⟩,⟨Z932,(R (R Z2741 u54 54) u61 61),(R Z4342 u112 112),(R Z5490 u112 112)⟩,⟨(R u84 Z1225 84),(R u127 Z3254 127),(R (R Z4662 u112 112) u120 120),(R (R Z5864 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6845 u28 28) u68 68),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1312 u28 28) u58 58),Z3351,(R Z4768 u76 76)⟩,⟨⟨(R u7 Z338 7),(R Z7359 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3665,(R Z5213 u107 107)⟩,⟨(R u7 Z725 7),Z2209,Z4199,Z5348⟩,⟨Z1056,Z2837,(R Z4403 u115 115),(R (R Z5620 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7079,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1393,Z3422,(R Z4795 u76 76)⟩,⟨⟨(R u65 Z431 65),(R (R Z7692 u28 28) u104 104),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1788 u36 36),Z3803,Z5243⟩,⟨(R Z780 u14 14),Z2406,Z4264,(R (R Z5398 u112 112) u115 115)⟩,⟨Z1126,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4458 u120 120),(R (R (R Z5796 u107 107) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7202,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1535 126),Z3534,(R (R (R Z4870 u76 76) u107 107) u114 114)⟩,⟨(R Z545 u107 107),Z1977,Z3860,(R Z5294 u112 112)⟩,⟨(R u65 Z856 65),(R u121 Z2550 121),(R Z4301 u120 120),(R Z5438 u115 115)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4634,(R (R (R Z5838 u112 112) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z7250 u28 28) u99 99),(R u7 Z309 7),(R u7 Z309 7)⟩,(R u127 Z1586 127),Z3610,(R (R (R Z4892 u76 76) u114 114) u124 124)⟩,⟨Z651,(R u57 Z2095 57),(R Z3986 u76 76),Z5323⟩,⟨(R Z941 u20 20),Z2749,(R Z4350 u115 115),(R (R Z5497 u114 114) u124 124)⟩,⟨(R u57 Z1242 57),(R u127 (R Z3258 u125 125) 127),(R (R Z4675 u114 114) u115 115),(R Z6745 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6939 u99 99),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1339 u122 122),Z3357,(R Z4776 u76 76)⟩,⟨⟨(R u7 Z343 7),(R Z7427 u99 99),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1654,Z3722,Z5218⟩,⟨(R u71 Z740 71),Z2295,(R Z4228 u112 112),(R (R Z5384 u107 107) u114 114)⟩,⟨Z1070,(R (R Z2874 u115 115) u120 120),(R Z4415 u124 124),(R (R Z5632 u112 112) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z7132 u28 28) u104 104),Z88,Z88⟩,(R u84 Z1431 84),Z3437,(R Z4809 u76 76)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z7751 u28 28) u99 99),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u102 Z1899 102),Z3823,(R (R Z5279 u107 107) u114 114)⟩,⟨Z811,(R u127 Z2441 127),Z4283,(R (R Z5403 u114 114) u115 115)⟩,⟨(R u7 Z1135 7),(R u121 Z2961 121),(R Z4590 u107 107),(R (R (R Z5802 u107 107) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z7214,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u126 (R u78 Z1542 78) 126),Z3564,(R (R Z4877 u76 76) u114 114)⟩,⟨Z557,(R u7 Z1990 7),Z3864,(R Z5299 u114 114)⟩,⟨Z883,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4306 u124 124),(R (R Z5475 u107 107) u114 114)⟩,⟨Z1191,(R u126 Z3201 126),(R Z4644 u124 124),(R (R (R Z5845 u112 112) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7258 u99 99),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1591,Z3616,Z5193⟩,⟨(R u78 Z689 78),(R u57 Z2102 57),(R Z3998 u76 76),(R Z5331 u107 107)⟩,⟨(R u84 Z948 84),(R Z2767 u125 125),(R Z4363 u124 124),(R Z5515 u114 114)⟩,⟨(R u57 Z1251 57),(R u127 (R Z3263 u125 125) 127),(R (R Z4687 u114 114) u124 124),(R Z6755 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6996 u28 28) u104 104),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1355,Z3384,(R (R Z4781 u76 76) u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z7452 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u1 Z1666 1),Z3775,(R Z5229 u114 114)⟩,⟨(R u71 Z749 71),Z2336,(R Z4246 u124 124),(R (R Z5388 u107 107) u124 124)⟩,⟨Z1076,(R (R Z2902 u54 54) u64 64),Z4438,(R Z5639 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7187,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1470 u30 30) u61 61),Z3498,(R Z4822 u76 76)⟩,⟨(R u106 (R u78 Z485 78) 106),(R u102 Z1905 102),Z3830,(R Z5285 u112 112)⟩,⟨(R u1 Z823 1),(R u46 Z2458 46),(R Z4287 u112 112),(R (R Z5410 u115 115) u124 124)⟩,⟨(R u7 Z1146 7),Z3018,(R (R Z4603 u107 107) u115 115),(R (R Z5821 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z7219 u98 98),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,Z1553,Z3572,(R (R Z4881 u76 76) u124 124)⟩,⟨(R (R Z572 u28 28) u44 44),(R u7 Z1997 7),Z3881,(R Z5308 u124 124)⟩,⟨(R u84 Z904 84),(R Z2634 u52 52),Z4318,(R Z5482 u114 114)⟩,⟨(R Z1205 u20 20),(R u127 Z3242 127),(R (R Z4654 u112 112) u115 115),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z7273 u99 99) u104 104),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u127 Z1597 127),Z3632,(R Z5201 u112 112)⟩,⟨(R (R u78 Z703 78) u110 110),(R u121 Z2128 121),(R (R Z4026 u76 76) u114 114),(R Z5335 u115 115)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u126 Z2807 126),(R Z4386 u107 107),(R Z5564 u124 124)⟩,⟨(R u121 Z1276 121),Z3319,(R (R Z4702 u115 115) u124 124),(R Z6780 u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6829 u28 28) u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1296,Z3337,(R Z4716 u124 124)⟩,⟨⟨(R u71 Z333 71),Z7291,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3644,(R Z5206 u124 124)⟩,⟨(R u7 Z719 7),Z2206,Z4191,(R Z5345 u112 112)⟩,⟨Z1044,Z2829,(R Z4398 u114 114),(R (R Z5579 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7069,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1388,Z3412,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨(R u65 Z418 65),(R Z7512 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1779,Z3784,(R Z5240 u112 112)⟩,⟨Z776,(R u62 (R u46 Z2351 46) 62),Z4259,(R Z5394 u120 120)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u57 Z2945 57),Z4454,(R Z5648 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z7195 u99 99),Z194,Z194⟩,(R Z1498 u125 125),Z3528,(R Z4834 u76 76)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),Z3854,(R Z5290 u124 124)⟩,⟨(R u65 Z847 65),(R u57 Z2512 57),(R Z4295 u115 115),Z5427⟩,⟨(R u71 Z1163 71),(R u57 Z3033 57),(R Z4627 u114 114),(R (R Z5830 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z7241 u99 99),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1579 u63 63),Z3593,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨(R u78 Z631 78),(R (R Z2052 u36 36) u38 38),(R Z3955 u115 115),(R Z5320 u112 112)⟩,⟨Z935,(R (R Z2743 u54 54) u61 61),(R Z4344 u112 112),(R (R Z5492 u112 112) u124 124)⟩,⟨(R Z1232 u120 120),(R u127 Z3255 127),(R (R Z4666 u112 112) u124 124),(R (R (R Z5866 u115 115) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6847 u28 28) u68 68),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z3352,(R Z4770 u76 76)⟩,⟨⟨(R u7 Z339 7),(R Z7413 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1638,Z3689,Z5214⟩,⟨(R u71 Z733 71),(R Z2212 u44 44),Z4203,(R Z5349 u120 120)⟩,⟨Z1058,Z2838,Z4406,(R Z5621 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7118 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1421,Z3427,(R (R Z4796 u76 76) u120 120)⟩,⟨⟨Z440,(R (R Z7734 u28 28) u99 99),Z440,Z440⟩,(R Z1790 u36 36),Z3805,(R Z5244 u120 120)⟩,⟨(R u78 Z787 78),Z2408,(R Z4278 u107 107),(R Z5399 u112 112)⟩,⟨Z1127,(R u121 Z2955 121),(R Z4459 u120 120),(R (R (R Z5797 u107 107) u112 112) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7205 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u126 (R u78 Z1536 78) 126),Z3545,(R (R (R Z4871 u76 76) u107 107) u115 115)⟩,⟨Z547,(R u7 Z1981 7),Z3861,(R (R Z5295 u112 112) u120 120)⟩,⟨Z859,(R u121 Z2551 121),(R Z4302 u120 120),Z5439⟩,⟨(R u71 Z1171 71),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4640 u120 120),(R (R Z5839 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z7252 u28 28) u104 104),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u127 Z1588 127),Z3613,(R (R Z4898 u76 76) u120 120)⟩,⟨(R u78 Z679 78),(R u57 Z2097 57),(R Z3987 u76 76),(R Z5324 u120 120)⟩,⟨(R Z942 u20 20),Z2758,Z4354,(R Z5499 u115 115)⟩,⟨(R u57 Z1245 57),(R u127 (R Z3259 u125 125) 127),(R Z4679 u114 114),(R Z6749 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6949 u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1340 u122 122),Z3373,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R u7 Z344 7),(R (R Z7445 u28 28) u98 98),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1655,Z3756,(R Z5220 u124 124)⟩,⟨(R u71 Z742 71),(R u46 Z2300 46),(R Z4231 u114 114),(R (R Z5385 u107 107) u115 115)⟩,⟨Z1072,Z2888,(R Z4416 u124 124),(R Z5634 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7134 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1443 u76 76) u124 124),Z3441,(R (R Z4819 u76 76) u112 112)⟩,⟨(R (R Z465 u14 14) u42 42),(R u102 Z1900 102),Z3826,(R (R Z5280 u107 107) u115 115)⟩,⟨(R u1 Z814 1),(R u127 Z2443 127),Z4284,(R Z5404 u114 114)⟩,⟨(R u7 Z1137 7),(R u121 Z2962 121),(R (R Z4594 u107 107) u112 112),(R (R (R Z5805 u107 107) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7216,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u126 Z1544 126),Z3566,(R (R Z4878 u76 76) u115 115)⟩,⟨(R (R Z569 u28 28) u44 44),(R u7 Z1993 7),Z3866,(R (R Z5300 u114 114) u120 120)⟩,⟨(R Z885 u20 20),(R (R Z2584 u52 52) u58 58),(R Z4307 u124 124),(R (R Z5476 u107 107) u115 115)⟩,⟨Z1197,(R u126 Z3203 126),(R (R Z4650 u112 112) u114 114),(R (R Z5848 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z7264,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u127 Z1592 127),Z3617,Z5195⟩,⟨(R u78 Z695 78),(R u121 (R u106 Z2115 106) 121),(R (R Z4014 u76 76) u107 107),Z5332⟩,⟨(R Z969 u115 115),(R Z2769 u125 125),(R Z4364 u124 124),(R Z5519 u124 124)⟩,⟨(R u121 Z1265 121),(R u127 (R u126 Z3294 126) 127),(R (R Z4688 u114 114) u124 124),(R (R Z6757 u68 68) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7040,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,Z3385,(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z7461 u98 98) u99 99),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,(R u1 Z1672 1),Z3776,(R Z5230 u115 115)⟩,⟨Z758,(R (R Z2342 u110 110) u125 125),(R Z4247 u124 124),(R Z5390 u112 112)⟩,⟨Z1077,(R (R Z2903 u52 52) u64 64),(R Z4442 u112 112),(R (R Z5641 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7188,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1472 u30 30) u61 61),Z3500,(R (R Z4823 u76 76) u120 120)⟩,⟨Z497,Z1914,Z3833,(R Z5286 u114 114)⟩,⟨(R u1 Z825 1),(R u46 Z2469 46),(R Z4288 u112 112),(R Z5412 u120 120)⟩,⟨(R u7 Z1148 7),(R u57 Z3020 57),(R Z4606 u107 107),(R (R Z5823 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z7220 u99 99),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1554,Z3574,(R (R (R Z4883 u76 76) u112 112) u114 114)⟩,⟨Z599,(R u71 Z2018 71),Z3911,(R (R Z5310 u120 120) u124 124)⟩,⟨Z907,(R Z2635 u52 52),(R Z4334 u107 107),Z5484⟩,⟨(R u84 Z1213 84),(R u127 Z3245 127),(R (R Z4655 u112 112) u115 115),(R (R Z5857 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z7277 u99 99),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u127 Z1598 127),Z3635,(R Z5202 u114 114)⟩,⟨(R (R u78 Z704 78) u110 110),(R u108 (R u106 Z2166 106) 108),(R (R Z4030 u76 76) u115 115),Z5336⟩,⟨(R u84 (R Z1017 u68 68) 84),(R u126 (R u102 Z2818 102) 126),Z4391,(R (R Z5566 u112 112) u114 114)⟩,⟨(R u121 Z1277 121),Z3326,(R (R Z4703 u115 115) u124 124),(R (R Z6783 u28 28) u68 68)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z3339,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R u7 Z335 7),(R Z7300 u99 99),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1630 u30 30) u64 64),Z3649,Z5208⟩,⟨(R u7 Z720 7),Z2207,Z4194,(R Z5346 u114 114)⟩,⟨Z1046,Z2831,(R Z4399 u114 114),(R Z5582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7072 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1391,Z3413,(R (R Z4793 u76 76) u114 114)⟩,⟨⟨(R u65 Z424 65),(R Z7581 u99 99),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1782,Z3789,(R Z5241 u114 114)⟩,⟨Z777,Z2401,Z4262,(R Z5395 u124 124)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u57 Z2946 57),Z4455,(R (R Z5790 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7197 u104 104),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1530 126),Z3530,(R (R Z4835 u76 76) u120 120)⟩,⟨(R (R Z543 u76 76) u107 107),(R (R u102 (R Z1975 u98 98) 102) u110 110),Z3858,(R (R Z5292 u112 112) u114 114)⟩,⟨(R u65 Z849 65),(R u57 Z2518 57),Z4298,(R Z5429 u124 124)⟩,⟨(R u71 Z1165 71),(R u57 Z3034 57),(R Z4628 u114 114),(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7247,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1580,Z3594,(R (R (R Z4889 u76 76) u114 114) u115 115)⟩,⟨(R u78 Z632 78),(R (R Z2053 u36 36) u38 38),(R Z3967 u124 124),(R Z5321 u114 114)⟩,⟨(R Z938 u20 20),(R (R Z2744 u54 54) u61 61),(R Z4346 u114 114),(R (R Z5494 u114 114) u115 115)⟩,⟨Z1235,(R u127 Z3256 127),(R (R Z4667 u112 112) u124 124),(R (R Z5869 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6902,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1336 u122 122),Z3353,(R Z4771 u76 76)⟩,⟨⟨(R u7 Z340 7),(R Z7416 u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1640,Z3696,(R Z5215 u112 112)⟩,⟨(R u71 Z736 71),(R Z2213 u44 44),(R Z4218 u107 107),(R Z5350 u124 124)⟩,⟨Z1064,(R u127 Z2865 127),(R Z4410 u120 120),(R Z5626 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7130 u28 28) u99 99),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1422 84),Z3433,(R (R Z4797 u76 76) u124 124)⟩,⟨⟨Z443,(R Z7740 u28 28),Z443,Z443⟩,Z1871,Z3806,(R Z5245 u124 124)⟩,⟨(R u78 Z798 78),Z2412,Z4281,(R (R Z5400 u112 112) u120 120)⟩,⟨Z1128,(R u121 Z2956 121),(R Z4462 u124 124),(R (R Z5798 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7208 u99 99),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u126 Z1539 126),Z3550,(R (R Z4872 u76 76) u107 107)⟩,⟨Z548,(R u7 Z1984 7),Z3862,(R (R Z5296 u112 112) u124 124)⟩,⟨Z864,(R (R Z2556 u114 114) u115 115),(R Z4303 u120 120),(R Z5473 u107 107)⟩,⟨Z1177,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4642 u124 124),(R (R (R Z5840 u112 112) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7254 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 Z1589 127),Z3614,(R (R Z4899 u76 76) u124 124)⟩,⟨(R u78 Z680 78),(R u57 Z2099 57),(R Z3990 u76 76),(R Z5325 u124 124)⟩,⟨(R u84 Z944 84),Z2761,(R Z4358 u120 120),(R (R Z5501 u115 115) u124 124)⟩,⟨(R u57 Z1248 57),(R u127 (R Z3260 u125 125) 127),(R (R Z4683 u114 114) u120 120),(R Z6751 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6972 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1341,Z3378,(R (R Z4778 u76 76) u114 114)⟩,⟨⟨(R u71 Z362 71),(R (R Z7446 u28 28) u99 99),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1656,Z3762,Z5227⟩,⟨(R u71 Z745 71),Z2310,(R Z4235 u115 115),(R Z5386 u107 107)⟩,⟨Z1073,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4434 u107 107),(R (R Z5636 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7136 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1447,Z3469,(R (R Z4820 u76 76) u114 114)⟩,⟨(R u106 (R u78 Z473 78) 106),(R u102 Z1902 102),Z3827,(R Z5281 u107 107)⟩,⟨(R u1 Z817 1),(R (R Z2449 u107 107) u112 112),(R Z4285 u112 112),(R (R Z5405 u114 114) u120 120)⟩,⟨(R u7 Z1139 7),(R u121 Z2963 121),(R (R Z4598 u107 107) u114 114),(R (R Z5807 u107 107) u115 115)⟩⟩,⟨⟨⟨Z247,(R Z7217 u28 28),Z247,Z247⟩,(R u126 (R u78 Z1545 78) 126),Z3568,(R Z4879 u76 76)⟩,⟨(R (R Z570 u28 28) u44 44),(R u7 Z1995 7),Z3868,(R Z5303 u115 115)⟩,⟨(R u84 Z892 84),Z2629,(R Z4308 u124 124),(R Z5477 u107 107)⟩,⟨Z1202,(R u126 Z3208 126),(R (R Z4651 u112 112) u114 114),(R (R (R Z5850 u112 112) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7269 u98 98),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u127 Z1594 127),Z3619,(R Z5199 u107 107)⟩,⟨(R (R u78 Z701 78) u110 110),(R u121 (R u106 Z2117 106) 121),(R Z4018 u76 76),(R Z5333 u112 112)⟩,⟨(R u84 Z1007 84),(R Z2770 u125 125),Z4370,(R (R Z5553 u107 107) u114 114)⟩,⟨(R u121 Z1268 121),Z3317,(R Z4695 u115 115),(R Z6761 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7043 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1363 u28 28),Z3386,(R Z4785 u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z7465 u98 98),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1675 1),Z3778,Z5231⟩,⟨Z764,(R (R Z2344 u110 110) u125 125),(R Z4248 u124 124),(R Z5391 u114 114)⟩,⟨Z1079,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4447 u114 114),(R Z5643 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7189,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1495 u125 125),Z3505,(R (R Z4824 u76 76) u124 124)⟩,⟨Z503,Z1923,Z3835,(R Z5287 u115 115)⟩,⟨(R u1 Z827 1),(R (R Z2479 u44 44) u64 64),(R Z4290 u114 114),(R Z5413 u124 124)⟩,⟨(R u7 Z1149 7),(R u57 Z3021 57),(R (R Z4614 u107 107) u124 124),(R Z5824 u114 114)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),Z7224,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,Z1555,Z3579,(R (R (R Z4884 u76 76) u112 112) u115 115)⟩,⟨(R Z621 u14 14),(R u71 Z2019 71),Z3915,Z5314⟩,⟨(R Z915 u114 114),Z2735,Z4338,(R Z5486 u124 124)⟩,⟨(R u84 Z1219 84),(R u127 Z3246 127),(R Z4658 u112 112),(R (R Z5858 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7282,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1600,Z3639,(R Z5203 u115 115)⟩,⟨(R u7 Z710 7),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R Z4040 u76 76) u120 120),(R Z5337 u120 120)⟩,⟨Z1023,Z2825,Z4392,(R (R Z5570 u112 112) u124 124)⟩,⟨(R u121 Z1279 121),Z3328,(R (R Z4704 u115 115) u124 124),(R (R Z6786 u68 68) u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14552 ok14552)
