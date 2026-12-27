import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33398 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 8117414157133615939724) (lf 9150593950447406153752) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 101166210785318) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 972891879459389472) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268844169) (lf 85764591550475) (lf 10268844169) (lf 10268844169)) (node (lf 93469629776035) (lf 5637570600) (lf 93469629776035) (lf 93469629776035)) (node (lf 14698537163) (lf 7674728314962298044424) (lf 14698537163) (lf 14698537163)) (node (lf 2089207) (lf 999917876343980080) (lf 2089207) (lf 2089207))) (node (node (lf 5436219409) (lf 119856096297012) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 1008900880974135340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 118759604977676) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 88520954929289) (lf 1117019160485757030) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 9371954901322555981888) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530023070) (lf 8560009908611962896406) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391797))) (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 12819112095) (lf 7527046286976412385308) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 8559919828922833928200) (lf 13758931077) (lf 13758931077)) (node (lf 13503584176538181550126) (lf 1044936279626416164) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745419427) (lf 1008918473160097832) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 828743704692031500) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058409375531192) (lf 1044946176573243466) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 5570224147) (lf 105558888153099) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 1116998268757737524) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 7674521155976508391444) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 6789122479188201341064) (lf 83566373699608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 136347495612500) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 1044936278686892054) (lf 123709890961617) (lf 123709890961617)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 87046200935750735069642768) (lf 864776896133988380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 8191029983444245594120) (lf 13356277897) (lf 13356277897)) (node (lf 7315726385) (lf 8191210143922015158310) (lf 7315726385) (lf 7315726385))) (node (node (lf 647185) (lf 123154631229480) (lf 647185) (lf 647185)) (node (lf 10920940888539839889416) (lf 1035951066443415592) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 7453178237092054122508) (lf 7449731147) (lf 7449731147)) (node (lf 141304358887615) (lf 8560226109981379395658) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 83418980732527781374738436) (lf 119852807913483) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 126450683002932) (lf 3288703017) (lf 3288703017)) (node (lf 999920078253867210) (lf 8191102047635353419796) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440925)) (node (node (lf 10671579283) (lf 9150359763266782461976) (lf 10671579283) (lf 10671579283)) (node (lf 1564847) (lf 1144037459110920278) (lf 1564847) (lf 1564847)) (node (lf 15570862244) (lf 7453223280784909303834) (lf 15570862244) (lf 15570862244)) (lf 3440973))) (node (node (node (lf 1105927) (lf 83571943833624) (lf 1105927) (lf 1105927)) (node (lf 123708011454609) (lf 8265123215508996046876) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044953874766020804) (lf 828753600028393480) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 2023635) (lf 936849889374634032) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 1008900883591462956) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 8560036924712169029644) (lf 6510223439) (lf 6510223439)) (lf 1157564758855778496)) (node (node (lf 10256777031044682629126) (lf 139647037456470) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363716796102272647188) (lf 105558888316992) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690001951) (lf 999917874464931860) (lf 53332690001951) (lf 53332690001951)) (lf 3326247)) (node (node (lf 103914654638235) (lf 9371810764144247308312) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744825) (lf 118756383612936) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805726941351) (lf 828753601639006240) (lf 135805726941351) (lf 135805726941351)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (node (lf 2214846491) (lf 85765396955164) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 118759067967536) (lf 14161584323) (lf 14161584323)) (node (lf 1949866) (lf 6494001601647080685604) (lf 1949866) (lf 1949866))) (node (node (lf 221195) (lf 85765396856843) (lf 221195) (lf 221195)) (node (lf 29140078370853) (lf 136347495333928) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 972888579313844232) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693419988264583272) (lf 909831590682116158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940557) (lf 136347495333895) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 8486484153190006341676) (lf 1433647) (lf 1433647)) (node (lf 1531287650685304852) (lf 7453340366678639755276) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3178765)) (node (node (lf 119307280507017) (lf 1144050653854679160) (lf 119307280507017) (lf 119307280507017)) (node (lf 136352328261784) (lf 1144026463994544204) (lf 136352328261784) (lf 136352328261784)) (node (lf 193520556818464) (lf 8191102048734865047574) (lf 193520556818464) (lf 193520556818464)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 14966579355) (lf 8486276978811053899804) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 6493920521460625080328) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17114718415) (lf 972874287675736102) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 9060122664) (lf 112711552868493) (lf 112711552868493)) (node (lf 26940786663461) (lf 119852807913512) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769924) (lf 7453151215494289850380) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 208915397509228) (lf 122060287705182) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 1035933476472012864) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 981896874993221684) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844702937114) (lf 7453178241490100633620) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293463)) (node (node (lf 7969822190145161576584) (lf 83568655400984) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 69823350956079) (lf 1144034160575987796) (lf 69823350956079) (lf 69823350956079)) (node (lf 141302345441441) (lf 8560199059796312801302) (lf 141302345441441) (lf 141302345441441)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954589) (lf 9371810766343270563868) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564253833) (lf 6493974564656153624584) (lf 14564253833) (lf 14564253833)) (node (lf 1657385143260479536) (lf 1044953871946678310) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 647199) (lf 136348502523944) (lf 647199) (lf 647199)) (node (lf 10994466657705893576714) (lf 1144050653250650152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 7453205258689818394636) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 1071975472529522768) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 702645114753925252) (lf 136348502523988) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 91880723694654925561987088) (lf 1035947767908483124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999919527894007962) (lf 855785094202769428) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 1286173) (lf 83568521281560) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8486511200076538052698) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 828759098794573850) (lf 61029942616135) (lf 61029942616135)) (lf 3178833))) (node (node (node (lf 581639) (lf 918817895927611416) (lf 581639) (lf 581639)) (node (lf 8265006124671624773776) (lf 9371954881531346681884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044953874766020744) (lf 828759097586614280) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 958517) (lf 972881984928333872) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 1116987273641295883) (lf 1695919) (lf 1695919)) (node (lf 59926403915789) (lf 918828887755554860) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 7305676342096147333132) (lf 14027448525) (lf 14027448525)) (lf 3219847)) (node (node (lf 711652314142883974) (lf 1117012562409111563) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16577454265) (lf 1116998268757901376) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451407) (lf 6493947550754970746902) (lf 69825364451407) (lf 69825364451407)) (lf 3195179)) (node (node (lf 121506572230805) (lf 981868287690965016) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171361) (lf 792710508485935116) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365787996326) (lf 828755800662294560) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 2080595991) (lf 85767678656540) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 5460866824533992112136) (lf 1613893) (lf 1613893)) (node (lf 893005) (lf 828755800930730020) (lf 893005) (lf 893005))) (node (node (lf 1269899) (lf 85767544340491) (lf 1269899) (lf 1269899)) (node (lf 94569074278532) (lf 105558888153128) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162573) (lf 8781650052977196253192) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905775325369) (lf 909834889216999492) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879587985) (lf 139647037456436) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 9371954890327439704108) (lf 7449485359) (lf 7449485359)) (node (lf 52232641372183) (lf 8781541968785162420236) (lf 52232641372183) (lf 52232641372183)) (lf 3326221)) (node (node (lf 119307817394325) (lf 702645108243398680) (lf 119307817394325) (lf 119307817394325)) (node (lf 12752224426) (lf 9150566957436944203852) (lf 12752224426) (lf 12752224426)) (node (lf 123710025212121) (lf 972874286601994262) (lf 123710025212121) (lf 123710025212121)) (lf 3309887))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 85767544537116) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 8559955857719852957704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712428351662) (lf 882806693175001126) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6346382602072256233604) (lf 112159246352424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727649128487) (lf 139646433132584) (lf 57727649128487) (lf 57727649128487)) (node (lf 990906280989720716) (lf 8559955859918876213260) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17181671612) (lf 972891881472655422) (lf 17181671612) (lf 17181671612))) (node (node (lf 1220629) (lf 1144019867529101376) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 5772050484) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 6493974571253223391252) (lf 122610379350171) (lf 122610379350171)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 1116976278524985368) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432213954964602910) (lf 1117019159478976596) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 9445746397716005126304) (lf 1044953870872936470) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293511))) (node (node (node (lf 11074084997) (lf 136348502523915) (lf 11074084997) (lf 11074084997)) (node (lf 88521223381137) (lf 981870486714220572) (lf 88521223381137) (lf 88521223381137)) (node (lf 14027366537) (lf 8191075019440519381000) (lf 14027366537) (lf 14027366537)) (node (lf 958547) (lf 936849888971980842) (lf 958547) (lf 958547))) (node (node (lf 1187975) (lf 94561490010123) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 94563771777068) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 6272631652368769122316) (lf 13893198023) (lf 13893198023)) (node (lf 1153061708313116862) (lf 1071984269159415912) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85772108734596) (lf 119855827861590) (lf 85772108734596) (lf 85772108734596)) (node (lf 105564995961004) (lf 1117015860944044084) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101305037) (lf 118759605043220) (lf 15101305037) (lf 15101305037)) (lf 3326241)) (node (node (lf 18143888187405) (lf 1035911484024455192) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 9371981937213971415130) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 118759605092378) (lf 61029808136231) (lf 61029808136231)) (lf 3342673))) (node (node (node (lf 1630343) (lf 1008889888475185176) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 918828887084204072) (lf 2617548835) (lf 2617548835)) (node (lf 12175202411205714526218) (lf 8781442887394336833544) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147479) (lf 7674737344151785357360) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 105557411659787) (lf 2214731789) (lf 2214731789)) (node (lf 11068532857727317475340) (lf 9371864818334892130348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027432081) (lf 828759097855049740) (lf 14027432081) (lf 14027432081)) (lf 3318163)) (node (node (lf 18143619768329) (lf 1144034160575987723) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819161239) (lf 1035933474257289280) (lf 12819161239) (lf 12819161239)) (node (lf 140202833862875) (lf 8559982887014198624278) (lf 140202833862875) (lf 140202833862875)) (lf 3391789)) (node (node (lf 121506840682645) (lf 1143997876692221976) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695649) (lf 909811794976522266) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720617126) (lf 891813892027105312) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162463)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596055) (lf 1116978477548240924) (lf 6375596055) (lf 6375596055)) (node (lf 13758931139) (lf 828739306377019400) (lf 13758931139) (lf 13758931139)) (node (lf 8523735143) (lf 8191147092427720228900) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217707533) (lf 1008892084880637963) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811084653856798556166) (lf 1116998268757737512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531337228) (lf 6051198665889813790732) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1153058410315186392) (lf 999907981276201030) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1204243) (lf 105558753935367) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 105558888153140) (lf 4228243495) (lf 4228243495)) (node (lf 15101272217) (lf 8781695091172493295628) (lf 15101272217) (lf 15101272217)) (lf 3260687)) (node (node (lf 101715631349897) (lf 8486204919017992585240) (lf 101715631349897) (lf 101715631349897)) (node (lf 12752076954) (lf 9372062994310682837068) (lf 12752076954) (lf 12752076954)) (node (lf 123710025179297) (lf 909828289865531414) (lf 123710025179297) (lf 123710025179297)) (lf 3440961))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 53330676293661) (lf 1035913683047710748) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 6493929528659879837704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944145) (lf 118759605190694) (lf 7449944145) (lf 7449944145))) (node (node (lf 7527046286980775231620) (lf 9060401192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727112224777) (lf 139646433148968) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 828744804203675660) (lf 6376005711) (lf 6376005711)) (node (lf 14093884496544902529086) (lf 999917877820375110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46731190542357) (lf 1035940071326973963) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622121) (lf 136347495596084) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245066955) (lf 8560009907512451268628) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 120407194837147) (lf 7527046284777389129752) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114341567) (lf 1117012562409111638) (lf 17114341567) (lf 17114341567)) (node (lf 6913024035) (lf 6125039693076896153626) (lf 6913024035) (lf 6913024035)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 83571943735320) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938193) (lf 1144000075715477532) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638143185) (lf 828752500516749320) (lf 15638143185) (lf 15638143185)) (node (lf 1007699) (lf 8560181056392919564330) (lf 1007699) (lf 1007699))) (node (node (lf 1302667) (lf 94563637493771) (lf 1302667) (lf 1302667)) (node (lf 1400995) (lf 1144008871808237612) (lf 1400995) (lf 1400995)) (node (lf 16040714439) (lf 828753600296828940) (lf 16040714439) (lf 16040714439)) (lf 17249067201)) (node (node (lf 10256524826167014998022) (lf 126450683002891) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105564995944592) (lf 918839882737614912) (lf 105564995944592) (lf 105564995944592)) (node (lf 1826911) (lf 8191237155624174780436) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1279038238836817932) (lf 864774697110732824) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421881) (lf 9372063005305799114848) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 8191264180520473935898) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 1116976278524854283) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6644097059) (lf 1008900880973791272) (lf 6644097059) (lf 6644097059)) (node (lf 13893214411) (lf 999900281473581064) (lf 13893214411) (lf 13893214411)) (node (lf 17114800375) (lf 8781541988576371720240) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 9328820276) (lf 3288473609) (lf 3288473609)) (node (lf 95119232770189) (lf 1035922479140995116) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 882806691430170636) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 88520954929301) (lf 1117015861950873696) (lf 88520954929301) (lf 88520954929301)) (node (lf 135252682408102) (lf 8486484164185122619456) (lf 135252682408102) (lf 135252682408102)) (node (lf 1008928926708908190) (lf 7010483406417541988374) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 121506572181645) (lf 1143997876692238360) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 792721503602212896) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500754985) (lf 999900283084193824) (lf 66527500754985) (lf 66527500754985)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 9371954879332323426328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 101166210834470) (lf 5033746499) (lf 5033746499)) (node (lf 2040041) (lf 999917875270238240) (lf 2040041) (lf 2040041))) (node (node (lf 684626317392527492) (lf 774704906874748956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351717) (lf 119852807651368) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 8191246156226359771144) (lf 14698504387) (lf 14698504387)) (node (lf 2023655) (lf 1044953872617766960) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 123154631229492) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123788) (lf 1035922479141011500) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 999900281742016524) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 101715631349911) (lf 1117019159478976523) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 8781370837496880168982) (lf 1843297) (lf 1843297)) (lf 3424565))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 14966595743) (lf 774704903452196892) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 5534689829625983565832) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 999917875538673700) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017453136398098442) (lf 1144000076319801372) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15503515811) (lf 1117004865827602472) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 7010429357724455305228) (lf 121509793849485) (lf 121509793849485)) (node (lf 1040507) (lf 118761215950928) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 981890280943468608) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 1144019866924613684) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 972859992816402452) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 7969714099905612644488) (lf 864774695634141208) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953559197) (lf 139646433149012) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961569) (lf 8560145016600784257046) (lf 123709890961569) (lf 123709890961569)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 8043645193033766928412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14564335815) (lf 8559964864919107715080) (lf 14564335815) (lf 14564335815)) (node (lf 7315529777) (lf 8191246172719034187814) (lf 7315529777) (lf 7315529777))) (node (node (lf 253963) (lf 126452897726504) (lf 253963) (lf 253963)) (node (lf 10920940892388331929608) (lf 1117015860944044072) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6375989319) (lf 7674539165976971395084) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388959) (lf 1044953874362597450) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86321931657363) (lf 123154631229524) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362477613) (lf 136347495612468) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253867162) (lf 8560036929110215540756) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473693)) (node (node (lf 14698143899) (lf 9371720692151699734552) (lf 14698143899) (lf 14698143899)) (node (lf 1564831) (lf 1117019159478976598) (lf 1564831) (lf 1564831)) (node (lf 1605796) (lf 828753601236353050) (lf 1605796) (lf 1605796)) (lf 3457357))) (node (node (node (lf 73735) (lf 83566373568523) (lf 73735) (lf 73735)) (node (lf 7084274890716363292816) (lf 9150566931048665137180) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 972891882010476680) (lf 972868788104249352) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2015442) (lf 118759605272624) (lf 2015442) (lf 2015442))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 9150449846254446313516) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 8781397853597086302220) (lf 6510223437) (lf 6510223437)) (lf 3162371)) (node (node (lf 10268893331) (lf 139646433148939) (lf 10268893331) (lf 10268893331)) (node (lf 1387172460461588500) (lf 981890277923520576) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701903) (lf 1044953870738718740) (lf 69825498701903) (lf 69825498701903)) (lf 3408169)) (node (node (lf 121506840682651) (lf 918817892505059352) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 666609718516678668) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 972868789714862112) (lf 131407143297191) (lf 131407143297191)) (lf 3490135)))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 2214846487) (lf 864776894657396764) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 1044931878828441648) (lf 13624729795) (lf 13624729795)) (node (lf 15973564586) (lf 828753601907441700) (lf 15973564586) (lf 15973564586))) (node (node (lf 352267) (lf 85771235524636) (lf 352267) (lf 352267)) (node (lf 10773096719422698307588) (lf 139646432870440) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 999917873659625480) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161204) (lf 936853188446388286) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805715081) (lf 136348502523956) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 9150566939844758159404) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 8560145011103226118156) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149)) (node (node (lf 119309428007063) (lf 1144050653250650123) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819341483) (lf 1008918473160179788) (lf 12819341483) (lf 12819341483)) (node (lf 1585320401457250336) (lf 8560054944608236683286) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162431))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 12819095703) (lf 9150359765465805717532) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 828743704423596040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718383) (lf 8560081975002093977638) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093893) (lf 3489988619) (lf 112710479093893) (lf 112710479093893)) (node (lf 22542605918217) (lf 123151745450024) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 7674512144379207122956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105565) (lf 127557845844072) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 1035933474257109003) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 1008918473160097844) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388194831515674) (lf 972862191839690772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326231)) (node (node (lf 7969822190145161560200) (lf 981868287690604568) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956063) (lf 1035951066443415636) (lf 69823350956063) (lf 69823350956063)) (node (lf 9445746397716005191888) (lf 972891878788300822) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 4630814725) (lf 4630814725)) (node (lf 106113677910169) (lf 8043699236229295472668) (lf 106113677910169) (lf 106113677910169)) (node (lf 15637995657) (lf 828750301493461000) (lf 15637995657) (lf 15637995657)) (node (lf 1657385143260282928) (lf 1071975469710950438) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 647215) (lf 136347495235595) (lf 647215) (lf 647215)) (node (lf 1342097980609806346) (lf 864785690750517292) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027448519) (lf 7674566187574735667212) (lf 14027448519) (lf 14027448519)) (node (lf 1153061708850118878) (lf 8781650092559614853200) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 85772108734610) (lf 136347495596043) (lf 85772108734610) (lf 85772108734610)) (node (lf 106114751783085) (lf 1117012562409111604) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101305051) (lf 882806691967041556) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 18143888236565) (lf 83568655499288) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114325167) (lf 9150593986731289870426) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616103) (lf 972874286870429722) (lf 61029942616103) (lf 61029942616103)) (lf 3211601))) (node (node (node (lf 1122439) (lf 83571944095768) (lf 1122439) (lf 1122439)) (node (lf 8265006124671624741008) (lf 9150620974244193681436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1044953874766004360) (lf 7305703361494888349704) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 2023543) (lf 8560145030894435418160) (lf 2023543) (lf 2023543))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068262641749675245580) (lf 8043699245025388494892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123709085573325) (lf 7453250294686092181516) (lf 123709085573325) (lf 123709085573325)) (lf 3252619)) (node (node (lf 1253401) (lf 1117012563684425818) (lf 1253401) (lf 1253401)) (node (lf 12416508055) (lf 1144019866924777536) (lf 12416508055) (lf 12416508055)) (node (lf 105784551419033653416149022) (lf 828747003898052630) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 103914386186381) (lf 1008889885857841176) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 720657312494387220) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071984270166769830) (lf 7305703374689027883040) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3473755)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 4228112411) (lf 981870486713860124) (lf 4228112411) (lf 4228112411)) (node (lf 11953868503918561476612) (lf 6051162634893771505672) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 892973) (lf 972870989006585892) (lf 892973) (lf 892973))) (node (node (lf 1400971) (lf 85771235786780) (lf 1400971) (lf 1400971)) (node (lf 56627600613411) (lf 981890277923356712) (lf 56627600613411) (lf 56627600613411)) (node (lf 12249124497688531386436) (lf 5534689831825006821388) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303956185273) (lf 936856486981271620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027071633) (lf 139646432870411) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 9150620983040286703660) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 972888579582279692) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162383)) (node (node (lf 101715094446217) (lf 7084252369413516525592) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752224410) (lf 9150593979034708475980) (lf 12752224410) (lf 12752224410)) (node (lf 123710025212113) (lf 8191147084731138834454) (lf 123710025212113) (lf 123710025212113)) (lf 3350935))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 53330676293663) (lf 85767678754844) (lf 53330676293663) (lf 53330676293663)) (node (lf 13893165251) (lf 5903633718300100444168) (lf 13893165251) (lf 13893165251)) (node (lf 7449976937) (lf 891813892429758502) (lf 7449976937) (lf 7449976937))) (node (node (lf 7526974222789667537028) (lf 112155286634507) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727112241161) (lf 123151745466408) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 8781316788803793485836) (lf 1695823) (lf 1695823)) (node (lf 2089087) (lf 1044953873557291070) (lf 2089087) (lf 2089087))) (node (node (lf 46731190509587) (lf 1144019866924613643) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 119852807913524) (lf 1450033) (lf 1450033)) (node (lf 121510733439179) (lf 828750302298767380) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 10404368998033204142090) (lf 1143997876691861528) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1581247) (lf 1144050653250650196) (lf 1581247) (lf 1581247)) (node (lf 9445746397715736690848) (lf 1071975468637208598) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342663))) (node (node (node (lf 13221568645) (lf 139647037456395) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893785) (lf 1008892084881096732) (lf 106113677893785) (lf 106113677893785)) (node (lf 15638143173) (lf 8560009900915381501960) (lf 15638143173) (lf 15638143173)) (node (lf 1007735) (lf 118759605223466) (lf 1007735) (lf 1007735))) (node (node (lf 1302673) (lf 864785695515344940) (lf 1302673) (lf 1302673)) (node (lf 1417387) (lf 981879282806980652) (lf 1417387) (lf 1417387)) (node (lf 14966972619) (lf 972867688861040652) (lf 14966972619) (lf 14966972619)) (lf 1148553160883421374)) (node (node (lf 1237015) (lf 123154362794070) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 1144037459110920244) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101304989) (lf 999900282278887444) (lf 15101304989) (lf 15101304989)) (lf 3227941)) (node (node (lf 10477894764999764770828) (lf 1116976278525083672) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028272) (lf 9372063002007264231514) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798918) (lf 1044936278955327514) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375445))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 94563637493800) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500821782538) (lf 891813890416492552) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 8523800679) (lf 972886382974910512) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 112155286732811) (lf 3288473613) (lf 3288473613)) (node (lf 11068532859376786243596) (lf 94563772039212) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085556881) (lf 7453277316283856453644) (lf 123709085556881) (lf 123709085556881)) (lf 3350935)) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 16577454247) (lf 1116998268757917760) (lf 16577454247) (lf 16577454247)) (node (lf 140202833862863) (lf 6125039690877872898070) (lf 140202833862863) (lf 140202833862863)) (lf 3440941)) (node (node (lf 103914654638221) (lf 981868287690981400) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 909811795379175450) (lf 141300197630113) (lf 141300197630113)) (node (lf 1908841) (lf 909828290536620064) (lf 1908841) (lf 1908841)) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 6375858207) (lf 1144000075715117084) (lf 6375858207) (lf 6375858207)) (node (lf 1679557) (lf 7231754255613330292744) (lf 1679557) (lf 1679557)) (node (lf 7449927759) (lf 8560081973902582349860) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 1035913683047514123) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144904496058220550) (lf 1144019866924613672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058410315186360) (lf 1044943977549987910) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1543675923) (lf 105562176651328) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 981890277923356724) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930329) (lf 6124994653782087483412) (lf 136904298930329) (lf 136904298930329)) (lf 3293455)) (node (node (lf 119307817394313) (lf 9150287705672744402968) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581245) (lf 119852807929940) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 936849887629803542) (lf 141302345490641) (lf 141302345490641)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 1116978477548339228) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027382981) (lf 828744803935240200) (lf 14027382981) (lf 14027382981)) (node (lf 7449944113) (lf 999900283486847014) (lf 7449944113) (lf 7449944113))) (node (node (lf 139275) (lf 119855827861544) (lf 139275) (lf 139275)) (node (lf 57727649128457) (lf 1008926169741606952) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 8559964867118130970636) (lf 7449747535) (lf 7449747535)) (node (lf 14093884496544902398014) (lf 1044953874094161990) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 46732801155093) (lf 1117004865827602443) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719401) (lf 139646433132596) (lf 3288719401) (lf 3288719401)) (node (lf 122610245066907) (lf 6494001592850987663380) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 10537361555) (lf 774702704428941336) (lf 10537361555) (lf 10537361555)) (node (lf 12953575583) (lf 1144034160575987798) (lf 12953575583) (lf 12953575583)) (node (lf 15637979301) (lf 7010483408616565243930) (lf 15637979301) (lf 15637979301)) (lf 3260747))) (node (node (node (lf 11074183301) (lf 83565568262155) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 981870486714236956) (lf 106113677861009) (lf 106113677861009)) (node (lf 14564335753) (lf 972867688592605192) (lf 14564335753) (lf 14564335753)) (node (lf 1007667) (lf 1044953872215113770) (lf 1007667) (lf 1007667))) (node (node (lf 1433739) (lf 981879282806915079) (lf 1433739) (lf 1433739)) (node (lf 1417261) (lf 864785692092792876) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7305658327697637818380) (lf 16040845519) (lf 16040845519)) (lf 17249018081)) (node (node (lf 84023517438318590189256710) (lf 126453166162006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187619) (lf 918839882871832640) (lf 3557187619) (lf 3557187619)) (node (lf 53332690034775) (lf 8191246162823429537812) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 1279039888305586188) (lf 8043645190834743672856) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421857) (lf 9372063008604333998182) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288167) (lf 999917874867585050) (lf 135805324288167) (lf 135805324288167)) (lf 3539285))) (node (node (node (lf 9740061023700435124228) (lf 1116976279800709144) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 1044936277747367944) (lf 13758980291) (lf 13758980291)) (node (lf 16712130791) (lf 972888581998198832) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 9060401204) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511141) (lf 1116987273641623596) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 891813890684928012) (lf 5839167571) (lf 5839167571)) (lf 3383707)) (node (node (lf 84122774184073) (lf 1117015860944044043) (lf 84122774184073) (lf 84122774184073)) (node (lf 135252682408086) (lf 9150566950839874437184) (lf 135252682408086) (lf 135252682408086)) (node (lf 1144037465621479582) (lf 7305631311597431685142) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178801)) (node (node (lf 6936696433977169445004) (lf 8265123213309972791320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595480224) (lf 118757994176544) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032745) (lf 1071957877122252832) (lf 8121032745) (lf 8121032745)) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 8117414157133615890572) (lf 9372062965723380514840) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13356277955) (lf 101166881923120) (lf 13356277955) (lf 13356277955)) (node (lf 16040681643) (lf 1044953871544025120) (lf 16040681643) (lf 16040681643))) (node (node (lf 1138699) (lf 774704900767711243) (lf 1138699) (lf 1138699)) (node (lf 24741763391523) (lf 123151745187880) (lf 24741763391523) (lf 24741763391523)) (node (lf 8043708269824413548682) (lf 8560181037701221892104) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 1071975470382039088) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 126452897726516) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 1116987273641639980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119860928987282) (lf 1044936278015803404) (lf 119860928987282) (lf 119860928987282)) (lf 3293449)) (node (node (lf 119307817394327) (lf 1144040758250029158) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622809) (lf 9372062987713613070400) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 828753600967917590) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 10671579287) (lf 8043555121041219354652) (lf 10671579287) (lf 10671579287)) (node (lf 56630687883331) (lf 5903624711100845686792) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911055) (lf 828755801064947750) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 1144000075715018763) (lf 112709673787525) (lf 112709673787525)) (node (lf 15503581351) (lf 1144026463994478632) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007707) (lf 999913478834339920) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 981890277923356683) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 112155823800372) (lf 16040468655) (lf 16040468655)) (node (lf 12765696389844703002698) (lf 8191029990041315360788) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227927)) (node (node (lf 7969822190145161576596) (lf 918817891967893528) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684992669) (lf 1008926169741606996) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 8191246163922941165590) (lf 141302345441489) (lf 141302345441489)) (lf 3195205))) (node (node (node (lf 4630618117) (lf 83571943604235) (lf 4630618117) (lf 4630618117)) (node (lf 88521357631641) (lf 8486367050803601473564) (lf 88521357631641) (lf 88521357631641)) (node (lf 15638077639) (lf 7453178234893030866952) (lf 15638077639) (lf 15638077639)) (node (lf 7047094321) (lf 972888581327110182) (lf 7047094321) (lf 7047094321))) (node (node (lf 385035) (lf 126450682626059) (lf 385035) (lf 385035)) (node (lf 10920940892388331913224) (lf 1144037459110920232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731143) (lf 972862191302819852) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388927) (lf 999917878491463760) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 86321931657349) (lf 126452897726548) (lf 86321931657349) (lf 86321931657349)) (node (lf 3288702993) (lf 139646433148980) (lf 3288702993) (lf 3288702993)) (node (lf 999920078253801626) (lf 972874286467776532) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490077)) (node (node (lf 14698111123) (lf 864774695634239512) (lf 14698111123) (lf 14698111123)) (node (lf 2089151) (lf 1144040757645852758) (lf 2089151) (lf 2089151)) (node (lf 15570862244) (lf 7453232287984164061210) (lf 15570862244) (lf 15570862244)) (lf 3490125))) (node (node (node (lf 188423) (lf 83572212269080) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 9371927859933582409756) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1044949476048404616) (lf 8191102041038283653128) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 991349) (lf 999900284157935664) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1035922481355735084) (lf 1433759) (lf 1433759)) (node (lf 59926672416805) (lf 9371810775139363586092) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448785) (lf 6494019602851450667020) (lf 5436448785) (lf 5436448785)) (lf 3187075)) (node (node (lf 10671562903) (lf 1008926169741606923) (lf 10671562903) (lf 10671562903)) (node (lf 12819308711) (lf 1008911876090396736) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701855) (lf 5903651740395191353366) (lf 69825498701855) (lf 69825498701855)) (lf 3457321)) (node (node (lf 86322065875085) (lf 9150503878454858579992) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 666609718919331852) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805189808295) (lf 8191102054232423186464) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 4228128799) (lf 918820090991149084) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 14497022075) (lf 14161600707) (lf 14161600707)) (node (lf 1654954) (lf 972868789983297572) (lf 1654954) (lf 1654954))) (node (node (lf 614411) (lf 864776894657298443) (lf 614411) (lf 614411)) (node (lf 11611185315) (lf 918839882200645672) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1044953869933412360) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144808) (lf 118760007991358) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456905) (lf 136347495333899) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 9371927868729675431980) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685190164) (lf 7453376395475658784780) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3244301)) (node (node (lf 88520954912905) (lf 702645107438092312) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819341467) (lf 1035940071327055948) (lf 12819341467) (lf 12819341467)) (node (lf 1585320401457250336) (lf 7305703369191469744150) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244351))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 14966579351) (lf 9371720694350722990108) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 972858892499451912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773452495) (lf 8781442903887011250214) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835717) (lf 105562176487464) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727112241189) (lf 126450682986536) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989769868) (lf 972858892767887372) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 1044957171689521246) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 1117004865827602484) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825607806998102042) (lf 6051252713483388846100) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3408153)) (node (node (lf 1269787) (lf 1008889885857480728) (lf 1269787) (lf 1269787)) (node (lf 1432179870104141854) (lf 1117015860944044116) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 8302034753247350751392) (lf 8560226081394077073430) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227975))) (node (node (node (lf 9463472261) (lf 123154362793995) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954585) (lf 8486421093999130017820) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564335813) (lf 7305631303900850290696) (lf 14564335813) (lf 14564335813)) (node (lf 1657385142991847472) (lf 972874287944171562) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 81605370723245044590002182) (lf 139647037456424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 918828887084269612) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 972865489837752332) (lf 14966989007) (lf 14966989007)) (node (lf 1153061708850118846) (lf 1044957173837004894) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 83572884127876) (lf 139647037456468) (lf 83572884127876) (lf 83572884127876)) (node (lf 106114751766673) (lf 1144034160575987764) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853197) (lf 891813891221798932) (lf 14832853197) (lf 14832853197)) (lf 3244321)) (node (node (lf 18143888236557) (lf 981868287690702872) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325151) (lf 9371954915616207143002) (lf 17114325151) (lf 17114325151)) (node (lf 57731273252903) (lf 909828290133966874) (lf 57731273252903) (lf 57731273252903)) (lf 3244369))) (node (node (node (lf 1237127) (lf 83572212531224) (lf 1237127) (lf 1237127)) (node (lf 8265006124671490523280) (lf 9372062967922403770396) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663051) (lf 972874285662470152) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 7305793455477668479024) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187857) (lf 1144008872412823596) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786292772) (lf 8265060173910305767468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206735) (lf 972870987395973132) (lf 15101206735) (lf 15101206735)) (lf 3260675)) (node (node (lf 18143619768341) (lf 1144034160575987719) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577405095) (lf 981890277923536960) (lf 16577405095) (lf 16577405095)) (node (lf 105785658228184424664121374) (lf 7010456384819777716246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309867)) (node (node (lf 121506572230797) (lf 1035911484024717336) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 792714906532446228) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108013067185733798) (lf 8560081971703559094304) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 6375596059) (lf 1008892084880736284) (lf 6375596059) (lf 6375596059)) (node (lf 1459208065340948484) (lf 6124949611188743929864) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7315497005) (lf 828759099465662500) (lf 7315497005) (lf 7315497005))) (node (node (lf 1663115) (lf 85770967367708) (lf 1663115) (lf 1663115)) (node (lf 56628003282983) (lf 1008911876090232872) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386380) (lf 5682263784414951669772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303956054201) (lf 999906881764573252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14027202705) (lf 918839886160166976) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9372062976718496792620) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 8560199054298754662412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211535)) (node (node (lf 119307280490633) (lf 702645110390882328) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466222497946) (lf 9371954907919625748556) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025179345) (lf 8560081966206000955414) (lf 123710025179345) (lf 123710025179345)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35736342732825) (lf 981870486713958428) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503777987) (lf 6051207670890045292552) (lf 15503777987) (lf 15503777987)) (node (lf 7449976913) (lf 909828290939273254) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046280383705464964) (lf 9060384808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26940786647049) (lf 126450683002920) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 6272568601973985820684) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 8560199086184591867974) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801122323) (lf 112155823800331) (lf 46732801122323) (lf 46732801122323)) (node (lf 26941189365801) (lf 123151745450036) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510733439131) (lf 972865490374623252) (lf 121510733439131) (lf 121510733439131)) (lf 3244315)) (node (node (lf 10404368998033136959498) (lf 774702702281457688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575599) (lf 1008926169741606998) (lf 12953575599) (lf 12953575599)) (node (lf 9445746396616225063072) (lf 8560289131788860375062) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 702645106632753163) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938201) (lf 1035913683047972892) (lf 123705863938201) (lf 123705863938201)) (node (lf 14564237449) (lf 6125057697579801018376) (lf 14564237449) (lf 14564237449)) (node (lf 974931) (lf 999900283755282474) (lf 974931) (lf 974931))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 11745452195) (lf 1008900880973856812) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 8560027917512914272268) (lf 16040714443) (lf 16040714443)) (lf 17249067257)) (node (node (lf 47830433718291) (lf 123151745466379) (lf 47830433718291) (lf 47830433718291)) (node (lf 864788446912544912) (lf 1117019159478976564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832738461) (lf 1044936278552674324) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 1279039888305635348) (lf 1143997876691959832) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 175926223028256) (lf 9150621011627589025888) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805726957799) (lf 1071957876719599642) (lf 135805726957799) (lf 135805726957799)) (lf 3391829))) (node (node (node (lf 22541666164741) (lf 1035911484024225803) (lf 22541666164741) (lf 22541666164741)) (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 936849886690279432) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523800663) (lf 8191246178216592326704) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957261) (lf 9060384820) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 981879282807242796) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 7674638245168773726220) (lf 15101206673) (lf 15101206673)) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 1035951066443415563) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16577257623) (lf 1144019866924793920) (lf 16577257623) (lf 16577257623)) (node (lf 140202833862815) (lf 6493974572352735019030) (lf 140202833862815) (lf 140202833862815)) (lf 3457325)) (node (node (lf 121506840682637) (lf 1008889885857857560) (lf 121506840682637) (lf 121506840682637)) (node (lf 7121298999747529801888) (lf 936833392740794394) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032807) (lf 936849888300892192) (lf 8121032807) (lf 8121032807)) (lf 3277151)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 10805829787) (lf 774704901304713244) (lf 10805829787) (lf 10805829787)) (node (lf 13758931077) (lf 7453115184498247565320) (lf 13758931077) (lf 13758931077)) (node (lf 7449927727) (lf 936849888569327652) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142599) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144907794660253702) (lf 112155823800360) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301387) (lf 6272559594774731063308) (lf 121510062301387) (lf 121510062301387)) (node (lf 1153058410315055288) (lf 1071965575314260038) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1812111379) (lf 105558753935371) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1008911876090232884) (lf 7449600047) (lf 7449600047)) (node (lf 16711884953) (lf 6493929535256949604372) (lf 16711884953) (lf 16711884953)) (lf 3326223)) (node (node (lf 119309428072601) (lf 9371648634557661675544) (lf 119309428072601) (lf 119309428072601)) (node (lf 1548461) (lf 123151745466452) (lf 1548461) (lf 1548461)) (node (lf 123710025113761) (lf 118759605059606) (lf 123710025113761) (lf 123710025113761)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293649) (lf 1144000075715215388) (lf 53330676293649) (lf 53330676293649)) (node (lf 14564253893) (lf 7305586267904576503816) (lf 14564253893) (lf 14564253893)) (node (lf 7449747505) (lf 1044936279760633894) (lf 7449747505) (lf 7449747505))) (node (node (lf 253969) (lf 123154362794024) (lf 253969) (lf 253969)) (node (lf 10920940892388331929636) (lf 1117012562409111592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (node (lf 14093884496544365527102) (lf 1071975471858434118) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46732801187861) (lf 9060401236) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477615) (lf 119852807929908) (lf 4362477615) (lf 4362477615)) (node (lf 122610245001371) (lf 828753600833699860) (lf 122610245001371) (lf 122610245001371)) (lf 3375389)) (node (node (lf 120407060603027) (lf 8043555118842196099096) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114341567) (lf 1035951066443415638) (lf 17114341567) (lf 17114341567)) (node (lf 1900740) (lf 7453205266386399789082) (lf 1900740) (lf 1900740)) (lf 3342667))) (node (node (node (lf 13221666949) (lf 774702701744422923) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 1035913683047989276) (lf 123705863905425) (lf 123705863905425)) (node (lf 15638077577) (lf 8560027915313891016712) (lf 15638077577) (lf 15638077577)) (node (lf 679987) (lf 891813893100847152) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 981879285827190828) (lf 1695883) (lf 1695883)) (node (lf 26941055131685) (lf 864785692227010604) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 7453232280287582666764) (lf 1712209) (lf 1712209)) (lf 17249018049)) (node (node (lf 10256777027746147745798) (lf 136348502523990) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1387172460461703204) (lf 9150503900445091135552) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701915) (lf 7674755343157132083220) (lf 69825498701915) (lf 69825498701915)) (lf 3260711)) (node (node (lf 88521223397525) (lf 8486367048604578218008) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 720650715424620552) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 1044953871141371930) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 9740061028098481635332) (lf 1143997877296545816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11476967587) (lf 1144008871808172072) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 1071957875511640072) (lf 14698520779) (lf 14698520779)) (node (lf 2040055) (lf 8560199074089963962416) (lf 2040055) (lf 2040055))) (node (node (lf 3288604689) (lf 119855827861556) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 1144008871808499756) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 909828289194442764) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 101715094462613) (lf 1144037459715145824) (lf 101715094462613) (lf 101715094462613)) (node (lf 135252279607446) (lf 9371927879724791709760) (lf 135252279607446) (lf 135252279607446)) (node (lf 9371954918371161129118) (lf 972865490508840982) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211569)) (node (node (lf 8117288054694580748428) (lf 9150566928849641881624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933327044768) (lf 792723702222815268) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16712016103) (lf 972886381901168672) (lf 16712016103) (lf 16712016103)) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 936845487771353136) (lf 13624713411) (lf 13624713411)) (node (lf 1949898) (lf 1071975469308297248) (lf 1949898) (lf 1949898))) (node (node (lf 106507) (lf 85770967089180) (lf 106507) (lf 106507)) (node (lf 29139809902627) (lf 126450682724392) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 7674755336560062316552) (lf 1679437) (lf 1679437)) (node (lf 1693419988264583272) (lf 8781695110963702595632) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 126450682724363) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 8265123224305089069100) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531287650685304900) (lf 1071957875780075532) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326217)) (node (node (lf 101715094462601) (lf 1144040757645852683) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184537) (lf 1117004865827668044) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556818512) (lf 972868789043773462) (lf 193520556818512) (lf 193520556818512)) (lf 3506485))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 6124985639985762959368) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 828759099599880230) (lf 16040911023) (lf 16040911023))) (node (node (lf 112710479126669) (lf 94560953106443) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 5772050472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 7305577262904345001996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007725) (lf 1044949475108126800) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 1008911878707740736) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 112155958018100) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002650) (lf 8559964871516177481748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277079)) (node (node (lf 7969822186296669536392) (lf 83568521183256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 1117012562409111636) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 8560181045397803286550) (lf 123709622460577) (lf 123709622460577)) (lf 3227973))) (node (node (node (lf 2483200005) (lf 85770966892555) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910173) (lf 9150449837458353291292) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638143175) (lf 6125039683181291503624) (lf 15638143175) (lf 15638143175)) (node (lf 1657385143260479568) (lf 999917875672891430) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 385055) (lf 126453166161960) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1144040757645852712) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8559982881516640485388) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 1044953874765250640) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 702645114753925252) (lf 126450682986507) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362477609) (lf 1008926169741606964) (lf 4362477609) (lf 4362477609)) (node (lf 990912328639266970) (lf 8560081965106489327636) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522845)) (node (node (lf 8043492070650799079562) (lf 918817891967991832) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325167) (lf 1144050653250650198) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 7453250302382673575962) (lf 1892455) (lf 1892455)) (lf 3539277))) (node (node (node (lf 319495) (lf 864774700399067160) (lf 319495) (lf 319495)) (node (lf 8265006124671624773784) (lf 9150593952646429409308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1044953874094915720) (lf 8560036922513145774088) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 958549) (lf 1044936280431722544) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 1035922479140667403) (lf 1695903) (lf 1695903)) (node (lf 59926672416781) (lf 918828887621337132) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396644407632502292496) (lf 828755799320117260) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3195139)) (node (node (lf 10671546515) (lf 1035947767908483083) (lf 10671546515) (lf 10671546515)) (node (lf 12819308695) (lf 1035933474257272896) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451415) (lf 6125012669280108625942) (lf 69825364451415) (lf 69825364451415)) (lf 3162411)) (node (node (lf 103914386186389) (lf 9371864807339775852568) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171377) (lf 792710508083281932) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365787996358) (lf 8560036935707285307424) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3391835)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 6375612447) (lf 85767544438812) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 122060287156318) (lf 14161633475) (lf 14161633475)) (node (lf 15973564586) (lf 8560036937906308562980) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155211) (lf 85770967351324) (lf 1155211) (lf 1155211)) (node (lf 11611185285) (lf 105558753935400) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1071975467697684488) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303956299993) (lf 1071961177267748926) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14026940553) (lf 136348770959412) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 8560181039900245147660) (lf 47834326425623) (lf 47834326425623)) (lf 3260685)) (node (node (lf 101715631349909) (lf 6346382606463792283672) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819194011) (lf 1117004865827684428) (lf 12819194011) (lf 12819194011)) (node (lf 193520556703776) (lf 7453277321781414592534) (lf 193520556703776) (lf 193520556703776)) (lf 3277119))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 14966841503) (lf 864776894657495068) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 8191020976244990836744) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203773452463) (lf 855785095410728998) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 105557411561483) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 136347495596072) (lf 26940786663433) (lf 26940786663433)) (node (lf 990904631520952460) (lf 8191020978444014092300) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1810621) (lf 8560181067388035842110) (lf 1810621) (lf 1810621))) (node (node (lf 945840594210685075) (lf 1116998268757737483) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040452263) (lf 1144026463994478644) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350219) (lf 6125039689778361270292) (lf 122610379350219) (lf 122610379350219)) (lf 3522841)) (node (node (lf 10404098780955983101962) (lf 1035911484024356888) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719620923834398) (lf 1144037459110920276) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 9445746397716005191840) (lf 999917874599149590) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 126452897726475) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454623) (lf 9150503880653881835548) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077637) (lf 972865489569316872) (lf 15638077637) (lf 15638077637)) (node (lf 1657384043480219696) (lf 909828291207708714) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1187979) (lf 139646432772107) (lf 1187979) (lf 1187979)) (node (lf 11745468587) (lf 94563637559340) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 6125057699778824273932) (lf 16040730831) (lf 16040730831)) (node (lf 1153061708849987774) (lf 1071978771601277022) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85771907383428) (lf 139646433132555) (lf 85771907383428) (lf 85771907383428)) (node (lf 864788446912544912) (lf 1035951066443415604) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853149) (lf 936849887495585812) (lf 14832853149) (lf 14832853149)) (lf 3277089)) (node (node (lf 15944730714125) (lf 1008889885857579032) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150621008329054142554) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 936849887898239002) (lf 56631493189671) (lf 56631493189671)) (lf 3260753))) (node (node (node (lf 1368199) (lf 83571944112152) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 94561490010152) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8560081958509419560968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 8781532981377116962864) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 105562176487476) (lf 1140957193) (lf 1140957193)) (node (lf 11068532859376786292748) (lf 9150503889449974857772) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206733) (lf 8560054939110678544396) (lf 15101206733) (lf 15101206733)) (lf 3285391)) (node (node (lf 13745439023113) (lf 1144034161180262490) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577405079) (lf 1008911876090413120) (lf 16577405079) (lf 16577405079)) (node (lf 123710025195727) (lf 7453178242589612261398) (lf 123710025195727) (lf 123710025195727)) (lf 3375405)) (node (node (lf 88521223348365) (lf 1116976278525345816) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695665) (lf 765696607303057434) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 882806692772347936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 4228112407) (lf 1035913683047612444) (lf 4228112407) (lf 4228112407)) (node (lf 1614019) (lf 6272523563778688778248) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 972874287541518372) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 10846892702916925472774) (lf 1035933474257109032) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124496039062568972) (lf 5903624713299868942348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 136904835801273) (lf 118760544862278) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7674638256168252833928) (lf 918839882200645643) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 105558753935412) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 999917873928060940) (lf 16711950553) (lf 16711950553)) (lf 3244303)) (node (node (lf 119309428007061) (lf 8043483061248158040088) (lf 119309428007061) (lf 119309428007061)) (node (lf 12617859226) (lf 9150621000632472748108) (lf 12617859226) (lf 12617859226)) (node (lf 141302345490649) (lf 8781442895090918227990) (lf 141302345490649) (lf 141302345490649)) (lf 3408193))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 53328528777241) (lf 1008892084880834588) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503843527) (lf 6124994647185017716744) (lf 15503843527) (lf 15503843527)) (node (lf 7449976881) (lf 936849888703545382) (lf 7449976881) (lf 7449976881))) (node (node (lf 7527046286980976582794) (lf 5637472267) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727649128485) (lf 136347495612456) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 6493929530858903093260) (lf 5436465223) (lf 5436465223)) (node (lf 14093884496544902529118) (lf 8560226107782356140102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29139004497941) (lf 981896874993221643) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 126450682986548) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733373595) (lf 8191075026037589147668) (lf 121510733373595) (lf 121510733373595)) (lf 3277083)) (node (node (lf 10671595675) (lf 7084324427007554584600) (lf 10671595675) (lf 10671595675)) (node (lf 12953575583) (lf 1035947767908483158) (lf 12953575583) (lf 12953575583)) (node (lf 6913024067) (lf 8781695096670051434518) (lf 6913024067) (lf 6913024067)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 702645114081869848) (lf 11074117765) (lf 11074117765)) (node (lf 106113677893777) (lf 1116978477548601372) (lf 106113677893777) (lf 106113677893777)) (node (lf 15637979273) (lf 6493992579054663139336) (lf 15637979273) (lf 15637979273)) (node (lf 974899) (lf 1044936280029069354) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 918828887084204043) (lf 1695889) (lf 1695889)) (node (lf 1433771) (lf 1116987273641361452) (lf 1433771) (lf 1433771)) (node (lf 14966972615) (lf 6272640659568023879692) (lf 14966972615) (lf 14966972615)) (lf 17249067233)) (node (node (lf 47830836387863) (lf 126452897726550) (lf 47830836387863) (lf 47830836387863)) (node (lf 105564995960976) (lf 1144050653250650164) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008927827197264028) (lf 1071957876316946452) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3162407)) (node (node (lf 1279039888305635340) (lf 864774696976515096) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 9371981940512506298464) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 8560181047596826542106) (lf 131407277777095) (lf 131407277777095)) (lf 3424597))) (node (node (node (lf 79790579942186610048679940) (lf 1116976279532273688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3422871587) (lf 981879282806915112) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 118759604944904) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798679) (lf 8560181059691454447664) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 5637570571) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 1008900880974118956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229322190992) (lf 972874285930905612) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3482023)) (node (node (lf 1261025489527668744) (lf 1117015860944044039) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 104465954029718) (lf 8265123235300205346880) (lf 104465954029718) (lf 104465954029718)) (node (lf 1144037465621479630) (lf 828750302432985110) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3506477)) (node (node (lf 103914386137229) (lf 1035911484024733720) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545776) (lf 792721503199559712) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274537) (lf 118759605141536) (lf 7047274537) (lf 7047274537)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 10805829783) (lf 7084324429206577840156) (lf 10805829783) (lf 10805829783)) (node (lf 1613957) (lf 7674476113383164837896) (lf 1613957) (lf 1613957)) (node (lf 8523735087) (lf 118759605174308) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 1116978478555529244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144907794593103878) (lf 981896874993221672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 6493920523659648335884) (lf 114912724082829) (lf 114912724082829)) (node (lf 1121531562716496056) (lf 936859785516154954) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812127763) (lf 105562176667712) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 1035933474257109044) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007576) (lf 828744804740546580) (lf 136354476007576) (lf 136354476007576)) (lf 3195157)) (node (node (lf 119309428007049) (lf 774702701744554008) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548445) (lf 126450683002964) (lf 1548445) (lf 1548445)) (node (lf 141302345490593) (lf 999900282413105174) (lf 141302345490593) (lf 141302345490593)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 87045020344130017658339344) (lf 864776895999770652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15637995717) (lf 972859992011096072) (lf 15637995717) (lf 15637995717)) (node (lf 7315726417) (lf 1071957877524906022) (lf 7315726417) (lf 7315726417))) (node (node (lf 385041) (lf 123151745089547) (lf 385041) (lf 385041)) (node (lf 89464347790445215167578120) (lf 1144034160575987752) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 6375989323) (lf 828747003226963980) (lf 6375989323) (lf 6375989323)) (node (lf 141304358887647) (lf 8781695123058330501190) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 46732801122309) (lf 5772050443) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605737) (lf 123151745466420) (lf 35737416605737) (lf 35737416605737)) (node (lf 120410684874907) (lf 972868788909555732) (lf 120410684874907) (lf 120410684874907)) (lf 3391773)) (node (node (lf 14698127515) (lf 8264916047727113371672) (lf 14698127515) (lf 14698127515)) (node (lf 140200686117039) (lf 1117015860944044118) (lf 140200686117039) (lf 140200686117039)) (node (lf 1900708) (lf 972865490777276442) (lf 1900708) (lf 1900708)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 83566373568519) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454617) (lf 1116978477548617756) (lf 123708011454617) (lf 123708011454617)) (node (lf 15638143113) (lf 6494001586253917896712) (lf 15638143113) (lf 15638143113)) (node (lf 111830139851395718072385586) (lf 909828291610361904) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465229) (lf 7674593209172499939340) (lf 5436465229) (lf 5436465229)) (lf 17248821441)) (node (node (lf 10256777031044749778950) (lf 136347495612427) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1387172460461703188) (lf 9371864829330008408128) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701911) (lf 972891878654083092) (lf 69825498701911) (lf 69825498701911)) (lf 3309863)) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 101164197568520) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726941383) (lf 6494001599448057430048) (lf 135805726941383) (lf 135805726941383)) (lf 3408215))) (node (node (node (lf 9740061028098951421958) (lf 85770966990876) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11476983971) (lf 105557411659816) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 7453367386077380771848) (lf 13893198019) (lf 13893198019)) (node (lf 17114783975) (lf 972891880533131312) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436088337) (lf 119852807651339) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 981879282807259180) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107619411) (lf 936849886958714892) (lf 6107619411) (lf 6107619411)) (lf 3211529)) (node (node (lf 119307280507029) (lf 1144037459110920203) (lf 119307280507029) (lf 119307280507029)) (node (lf 135252682260630) (lf 9150593972437638709312) (lf 135252682260630) (lf 135252682260630)) (node (lf 1144037465621381278) (lf 8191075027137100775446) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309873)) (node (node (lf 8117414157133615939732) (lf 9371927857734559154200) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 792723702625468452) (lf 4765294659) (lf 4765294659)) (node (lf 1908967) (lf 8191246169420499304480) (lf 1908967) (lf 1908967)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p33398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x410610f80ea8e33034c06b85808ddf1bbc16540cd8e3203320ccc051033140fe28c85b4a07b045426580eaa077045481cc4cd01d51d5e3ab80a0a06f06040368169003e3eea81ac17b010540ce075802b02d140c619283569f0f018c06680631f0d40be35a8ac6a05b022c7d650038232400a815c7a90df940a6031808d0de2404a813c8110f421e7c1eb50258e661eaa811c40308e93d8e1898f62a043045480e501f8f561ede41487b6a03b024c18f80ea8e27018c0668713104e1bf403d80051ffd3e2e08882648f5b03347c5815a8e2f03343898717104e205c37e87ad00f2001c214501b80de0c840754fb9842602247dc501981ae405e0748352a02b00e40504f899f120332802c0f9097a4012809c4b500c6100c215501180c610aa807c0cd0e2e1c0403d471d8e3a0332806c06302e2056a805c0d3201303941a950078e021f32802c2bb0dd7018c375478f819a1c64402878f0759400e2888fac9fab05c47ea50018e2603327ffcf650531205641788150cbd3ff61d3837e9ff7018c155803d00ed3fe60b880f7055e0c343af4ff780c600fc03c4f6d840e034c07286b5075e0f3c1ab475f80c63e5c3fb875f052e004c0028f6c9f2f018c38287291f2d3e267c4829c9feb1ad41d74ff3900a1e3a3b6c7f70ed93fc60918fef80da08b40b447a7902e1e9a3d9c7930f653fb6091814c8eaf1d5c0664feb80ae0be47f4c27d05211c5638a80cc8f7703343dd81ae9fcf3f1c1eb4fe5820e0d3a7f1c05b0ed13f8603180ef013a01e47efc7010e193f7627f855b0a4d3f4e0728fd29fb70af47ecc76510413f063328fc09faf0cfc1eb4fd580c603dc105823f02b21c943a64fd381a60d5a7e2c1071f893f4608883569f9f1f443c987109f9b016c0a64fcb820e0bf41a74fc986420d5a7d3c08f020e0bf47d34fc7903a1e627e2c2fd06a51a263448fc38d52206c417882c8ecb20343b24f61819a3d8403c4f9581a6037c7ca46f98df21f62793cf270b113f0633686889f7f20f43f3c82f0fcd3ef61a383d2903b207c40e471b8e3603327afc7e3100221023eac82f0fa91aee33a855f0d753d460828f5e907320ec41c8f509f77042c0c080829f73047c7d64fb7899e03aa7dac4db0af91bce08186f28ed309ec14846ef819a1bbc3b44767904e1d9a7d9c2750ba20a7a3adc8170eb53ec63a68701902e1c027d7c06502b13eb603280cd1f1605827d5c1130b4e09aa385c8290e153ea637d86ba9f4f015c0584f9d90521da27c4cf890eb53e160338f9c8eaf1c4c41387088de7023c02680b08de31ecc06686f30e391b963ab875f0dca1bc437e87b11f093e9638b80cc8dd7033438987170dca1bac37e87ad1f0b3e1403d4fa3819a10ac38b8fa1902e1eb27cfc75f0fee1ec27cec27505313e6e201851108613e6608f8f8c9f2f01dc00181588efb02741a4870b10521df27cac04f01053e4e04a8f91899203aa7c7cf8b01993e367c380cc8e4b205c3924f8b8e4a3e2640b87169f0f1c6478981588eff1bc43bf4f85800e10aa7c1c05705213d7e04781ef1ebd1c8641387209f0305ac0414f7f80ca00f407b81711efb01dc7bdc0cd1ec33d8437e4737900a1cda7b4cf690ead3de610881589eef209c3ab4f7580d6020a399c8290e651ea641387a88f771ccc377c8290e291ba60d887330e6e1ba437787150f760334005846e9ee71d241204f7181fa08fc0668f610e913dbe069834e8e4f1c9c402875c9edb056403b8f6b8e423da641386fc8e3f20a438f4f678de21d7a7b2c75f019a1bc438d4f6384ea0a5a7b0c8270e253d7e02a80b09017192437bc6f710153d7633686b91eb73b843434f59804600cc1484f578d721bee41c86fb105720ac3544f5589ae160237cc6f910453d4e05384b09ea319b47884781905e1e0237ac81d0dea1e641e94f4f86660f4a79fc66709f614222c5c6a90b163cfc4164f4d8cfa1b741c1869c9e973d042c44f498b123d1e33384fb0ffa1f5c2844f4584760f527a1c5871e831f5479fc82f0ff53c4635186ba8f070d7c3548f110f051a2e332868a9e7b1d043ebc81f0fad1f963f2883b0e793cee33c86cc9e731f4c79bc83b0fc93cd63f2883b10313cce28987d30fbb20ec3ee4f31903e1e0a797c3a30d613cb62a6847d09513cae3438f298b0e3c9e40e881f0ff93c9636a869a9e47199c27d85069e4309f41cb4f1f87720e4a78ec06b021a020a2c9c40b0b253c6e1ce83969e33034c06b85788f17209c3c54f1787421ac278ac7af1e2720143934f11903e20c2787c0710d3219ec21c4f0d89b603aa785c1270a093c262a884ac9e0f1334782c2230af13c0e33d869e8333042c035819901051fc641387f09e0305e4091814884db1544258426784da034c1334eff8a2e1a8277ec11106a93bee0888ef987da0d5a77bc4e70f52209c3e4459b864a18c22c9c09509a212122bdc59b0b261ac224dc095080e126a2bbc57b01ce15da24dc49b0992121277ac6a907a620b441787969de71554778c3a50d613bbe2aa86b09ddb1494775c6a90fca20ec4154ee985da3b9e3548775101a20ca772c5510d613b8e093812d03fd13b627684f501d53b8640c8edf907620e276ec6650ce21a2a76dc12d038d3b66332868b0cae0d7276bc6130686193a76ac6a50ab613fc29244938c22124a769c3430c260bb2343c6650d0d) (ReplayFast.packedGroup 6 0x445c4b3854d0a6214bc49c8bf317e2401488951178112023435285290fda445c418511b811202342a78555128e259c49c910322261f0c3f55119a226153449c51178cce251a889c08d010e444a88acfc30d15444e27184948d8f1b1c1c951118112021c886510f8112021c1cf889b221b08e40eb510b9fba44143f45109903a1f5c34385070be6441e20885bca20b2074345510389fa14aa880c0670f623e847b38fa5001e0a6287fc08f020a03aa87ec01f052143ee2a68546a1f3016405950f78e161eaa87ac0fb01de03e467a50f3880643c6215902b00f543be111811320713c560328511105e3c540b050ed8082019407890eb02b21c8438450eb83a20272874c30f07a20eb2873c03f01f20aec03d478f861e0f443c750e58aa60812871c03f085643868158078a1bf013405950dd8a763b6a2d9c5190b5b16cc35585aca1b7085c7d750d981ea011424780a0a1af1bf403d50d580aa05327ffc3131ffd434e10f83e304d54346110826aa19f14842bc50cd8062049c21c90cb8bbe198a864c6810d95431e28b8388881b103433147bb81160c543dd46ef81160c5437750c59ed20a62861c3f307d61ac27ffc2751ffe0b2a860c32302220f8c1a750bf89fa14927fdc27120f23fea7cfcf9f053542f608a8356a177073411f50b989721ed285bc06d045603aa85ac59d04d541b602d906d100d0f9e1f386b0a16700e4247807921633f7c04f50af803e3dd20c9c04f032542b61cf8396a1570c941a750a9864a0d4a820c06d2081429e1f190a586463f42851c3171f49428618a87310ece427c00982caa13f084c0d7509d87ba0c8c1ab43b7876e03aa786c22f1e19426e1ff8428a0bb08ac036905ca133090404f870b0e95424626d9090a12f135c21c4f0d86623c327cfcf9f085d42561159000a1273ec412050918d92420a847c02f02993456247809e9a1b34342e68d14a11b00e4811508b8bae10e2253c727053d0066789801883f304240fc84a701650f861f086b0a1131ed438e86fd0f6601ec843c0070851421628881609ee71ed47b95083866218c2840cf210521064e0c98f74880b101421c507f804e0a4283ec5c7087141ee380807aa0f31bf47bb8296a0ef01447ba4fff9ffe1daa83ac5cd20e70ffc215507189b203aa837c7c909cd41b6017814ea0d71c847fc50698e423de2833c3690cc5419608f82090e1a1c947d7503d8d5240d63cf83d4881310243315029842a1ed2811c0771ed63de237dc6fb0d6d0636085818d202b013c7ba5011906240363ff85869f2b3e540b4477d81e6010c171877ca00b1f144185001824605a27ffc75b1ec53fe60b88f789fc30a747cf842a9f731c043c646e9811a1ba23bec0870ef91d5e04387569f67019c7ff4f8980ce3e227d4c6a31f513e6e04690049eff12f481446e580d21b927aec20b1efd20ee07d84e6906f0234811483586323ee2419c0691f6520be25f8f9a905b021c7f0415984160562414c0712079209e105900c903f082c7fc4817896e4042406c0872029201e02d8290900b1a8c7ae407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa296c6a50a5914a635285288a4b1a9429241af811206ba14bc067052d028604380a08593022c16441b1811206c20dac089036910b6034842c885701a4215409d810e0272238c08d08e110a60348428886301a4218442f80d210ba0d9c08903650a6e033829a853f019c14f429980ce0a6214ec06705390586032816082b701940ad415d80ca05720afc06502bd11be046846e88e70234239409f810e027a051c0870145124e271849286c319a41b0435f8cd20d7a1b1c66906c51436333850c8a17199c28545098cce14221aec66906b90b2e04582ca88eb023423a46b78d461ada295c6a50a55149e35285268d1b199434645078cce141a35cc6a30d711af635186bc900701b481a47e1903e1f82400c82f10591efe41787be8ee320bc3b8473f905e1cfa3a9c8170ea51ed641390008dc7209c37147a1904e1ed23cfc7a10f3d1e263d087888ef31e843bc47478f421d1a397c7a10e5d1ffe40087fe8fdb20043f647e390021f8a3ecc8010fb11f1640087c48e8b20043a247d1901a200a3e1c80d0f85197e41d865e8f271e4c3e847f78fee201a3aac7f70ea91fd640287f48e9f20143a746e790521b9a3d2c8290f491aa641b86a8906320d4354482d905a1aa2409c8330d511bb641886a88cbf204c32f40198dda0062373c6e700311b8e3718018a0c7084c18a83ac9ec7019c7b14f79823e01947bc505b8412416a830c103009a3dd27eec6a51fb91aee35186ba9f7701ac7dd4485812a121205cc08f017102d604780b4854f01bc15340b3811e02ca058c08f016102de04780b682d301b40b44edb81223b6a0e3c091038d417e36b86b0a0bb0cc47db505b811204740e581ae8eeb1e140fec80d0ee907ee0fe86af03f5416618780fd07a20d227c0c04d020601ac7c04f078b3a3c1a82bc1ef00aa054282ac2230b320992829c59904cd10e60388438a0a31664827c2230afd41367cb87918fee1e421fec6ab0d5e0fda1fac3fd0d5a0fd2825c2170ebd1ef63c987bc9e3b014478e5035809e40d2824c7090e63209c3985047810e03cc17180430139056608d816d02b1020e037810d01060c84822c38106ad410e04882292075)) (q (ReplayFast.packedGroup 6 0x466640986f70c95465e04a80930c1946563088830a32700e403c8fdf1019464612983f8a31f1be42844cc383a2072c661518d8dee204a3e3c7c70dd9462e89c8506999b073c6665189864e09fc15351879fee46167b58faea3070c848be518180b202d2174c6690f0220041748362a2ff1f9c3fd8588a2fb09ec153517ba2760e94059501f897a100c218901f08e945e608a84f6a2ef019c13886e2a2eb04441f6834ea2e7130420185d1086145c62e8842ea2df023425f87b4a2db0aec71e516b8632086c7d25169820e0bdc05a51678ce61ae28b2c11122c7088407551618222457e11180eaa2bb0c7c1a95077821641da8adc3d522b31e5c3cc8781103a3b628abc8391031455627e8526a2a7444c0758091072d454624584891949453e1a18ef4a29b19248a5c6f71041438687084289f7f3efc293514982260414655514780724516245809ea287148c23751418422047c0d7513f9fbe0272891c7ff1061444e049832901d53e3e24d8ca89b8f046c08f8c94997b1b9c37f47ad80ca1eb25f8c05f0069261e36b86ca93071a0c3314975861609cc16e82c892cf13142e4842a92b3082c7c7815e928f0e9c163839086b3041c05a435186b203541a8493987f207c4358492b87660e42483c555015e0812462c6190bee192244dcedf0d6d054627d81508fd7157c35d8589092b1ffc42041518d7614243eb883e8297054400f814a83c307843a28087092a226c044912283c307844c386a3128e199c41887eb0c222fc243ac41b0b791fae46286031305125624a8975118a260c36d88750f87180c33e8698892b12544b388c5130607844c38089011a14a43f587c30c0616f4208841b092624e2473c4110a0d21d624a896711ce25d44a381e1130e157404680890a521f9c3fd85890fd21f8427e910512b223144c181e1130e19d428a816d0a3a21d2473c8c5130612544b3851b10ea251c882813b120d125646289830a9e0e7c35886dd12561b6c4ba808701161254473861306860bbc3bb87c50c06444c5f8c5bd083624e224ac1bf118a260c2a7839f0d621b6c4ba84950112021c0458bf105a632f224ac54f0d6212540df820297eb199c40944958a9e23144c186db12ea06fc24a4bf18a9e079424ac1e101120234045849508fa15146e386070656136c318449583c2261c2c186a30112023404389390c22138c24a87c510622fd45f884c9021213da1c3c6dd070e1a720ecc74703b144f640986f70c9d44ee08480b4a2731f6441851358aba162288bc4fb0faa141a462c1e1130e231440d88190faa1f9c76f91391272445c4b38947226a11f427c860d0c0e0cac31884cf0a0e10447965139918a20740f089870cca1a8c30886eca26f184488951358a9a19b423e85410c0e185c2ac86b6a2670b4c78d5131a23e1422892c54d224944b62a7912ca25f1fec2c3512d837e150a895c6390d6d14a62ae8528a23f1f64884c8230d154416044808d220613f4427c7e90f8f1f5c28447c18cda1a2a328c41b09610e2e11d858e83c3078436b89750f82208c3ff838b0ca2259c2ac858709ba138c49c841b1e591f060f086d5118a260a1c5c38b12ce194632887438d02198a328c1e10dae25d435286d51306199436c892b0d5a1aac044808d09f214ac3f487ef0fda1f9c3eb874710621fec88886110c26226c49c88e7015e251c28485070262104410284b1046213742c7438b83c21b544c186d712ea1b6449586ab109e02141c584f912b2251c3388651127211f42a2860d0c0e0cac31487430e82444444d81b901d6029c27884ac8e87078436a9105130519460f086d513061b5c4ba808d010e138c30891090f8212521c5c1e10dae25d436c892b0d56023404385410a8611f449c84e30c2212543e387472222447a0f0c65112ea0e2c4b3854b03c10e2e3a186a507161fb432889750aa224e44a386110cce20c23a1c38b0fd607f43a1808701161ac41ce88e705de0d0c1cd892aa2530e7435851218ce21a2c7e3cfc707a9092612c824901d5447e0df889a871b0d0c177438b8ca225d488f911712ce07862b881e10a821984367860d07161ac20f0d121127218444a386670ca225d42b881e10d9e1b2c30286b1071a44a25f7c13d03b10e36044808b071a2fba894c089011a021c41887450f8a12541cf84dd113616c411881d6918b2314343867112b123162fd88c483c3184432889750ae2023404386610cd619e42a18959130613ec345881b0f7e1f5424a850909ba16c42d5851910ea1ac409c81e11135448632889750ae24484892c47d0a81448623e865112ea15c42a286610d9e0e3435851178112023488b511f811202342a591288ca3447c3289125113615548905125a23e1944044808d224a24ac888873d1e6e184449c854d2253445c4b35127874e0f52892d11f0ca21a04044808d07721b3c2ac91250e7a3cdc29489670a9a4482892c089010e448e0ec8907027a251a890c6111271447e32887438d620e743a1511b85a618223a1c61311cd1946328911b12561d0c358511d832e07fa887c6a90ca61a2a3a1c0870116443c1ce874311ce241c0fe82f10512231288dc65122330e6c3585117a206251a5f9c2d307211946328911b113519465f9892b0112023488887430e7a1d1c3e18f372232259c352852b0ca21aa25f9c681011202341dc86cf0ab2) (ReplayFast.packedGroup 6 0x412e07c904aa0ff0d0c1eb42fb85f641fa915c5a30b5248a60f986b0a21319c428987e322111696385809c8b4316842d2507f803641fa90fc1d1243d489617c80b0a447022c13a86e6a43f03c404f52118db63b92824c049209142660e890988b4b1694358520f85c60282900c39f0d6143c63db847087df48341f3c3ef07cd3fee1cf81c69f971e241b14f858472163a4a9c51112a53c961898f849c930aac7fd4c878cf21a6260fcc87091a307a6dcc1bf0725197e340920084f3009400d816b029909de13c82770cbd360e34185f09b031ebc7d08f131f4a00340ad4c67a422319a6bdc7b70eb1349618c875e9a371e041b1488f81be03444474c4d841636e2623c7211f5d30d633686b6986711f43034c23815e12c2447c19d04d521a6201846e8dcb037c068816b04d639222f7c6030dca21a4611888f02de05c406f8dfd01a205ac13585ef09ba01c40358025003611942088c33186a053490288b4986b13ec7a5850a986705ac012801b029a481445e4c23911e21a4372816f02e217bc26e807100d6254c232893d082216247a0850c928b005c00290f08dcb17bc44780fb01be37f4068886902d609ac071807100de01b44a28d7f1b0235ec6b9857f056612dc2e686e5053a0c6c18c8d830d9235e24a2c16b00de01b4012801b02e605346938d1b05663492447c0df1bfa0344434816b04d6038c070806f00da01ac012801b128a310c6208c37186615e40a68d2518460ac4156888f187230d42a7834f05f63f2c102494581be37f4068886902d609ac0358f2518a2488c0358c5300e231340378c470b9a17b40b580250036230c4a2814d120a04ec9024f259bfa0344434816b01c201bc0358025003605b40a68c31184e34941588357185121a6434921690e319e47924869870a17bc4348870a36f0e7c907486980e201ac26e84650836138c43450f7807e01e4871c4150f4a1bfa762c025003614740a64e4980da01ac90f4dfd8c06361a6f1d0f7013d361e33e8383236d32361a383d698db0ffc87145efa44a0e142f7485985520aac63645efa45217bc6c3885901c20344037806b1bc6318c3018c8c9bc721646f182af0566180c07080d106ae3a0a6f1c85901c2034403786031c920aec1ab8e289b0f037c91480d104d63b1491185ef00e2361c6f1922b1bfa180c70291fd0b9a0acc461522b80da05c469282b30c0636c26f1cd8701c203440358c4f0c063494646cc8d05620d5c6364d8780de01b40358c631b0e05c46f1522381c6037c9114ec5a44a0e0c2f7806d1b5e3b1491380df01a248b41358e0302e201bc72380e124562162916c385244948ae15790bd1d0148a61c19224a44f01ac64552258bde3aa407180df244a1b542bf522581c6037c34e92238cf215fa90fd21d243e30ac036806b244305b461d521f80da48740358c4aa43b48740b881731a3d4876699816f1aed486e14f872702c1482e012801b02993b2e1c1826a9a4b22f411d88ac8bdf485c90580df01c615fc2f7806b02d60344036802500363b2c620838304d635fc0b9814d1a493b2e90580df01c615fc2f78ecb0706037c071857f02d603440358025003609ac628816d029a30ba765c16b01be0344012801b02de05c41c1826b029a34da2f7d20b01c6038406f85ef2436171c22c851d0c6215fc43e86191d95486e2f7851d0c0221ca2f7c5ef070a485a44dc89b0ff148660388e988bdf17bc90bc06f00da19f41be5215a01a3c42348c6190d6d17be905887d0d2217ba806d00d1081484e1e9879f108517be2f7838310cd48461548c6e8bdf2164037806d1ffa01c4037834707a61e5476f8f110d7a19cc30b85ef10e5241e1d28906a41f153c0df81fe9a4305c40b98d209893311c1588c48a41b038406883569bbf0acc15d8ddea41719e4900520987720e6c1fd52078a9e1ac2902c06f00d634e469782b31849351e6a38c29056634ea901c2830b894806037806d078a0dfa8ffc2af055638528fec07100de17b28fdc13b1e7d47e638187af0852001c03c51f78c0a179a874c20d21d147d63728298a3cb0e741c9504981ea08540e785231a2a41248f251f384e247c618d8298a0f7139c83d87cca3df1e9c3dc51ed8bba45f26f3cded055e379a8f5c6250bcd47a625091e7880e12128f2c11d039e06c28f1c6810d99478618880f31f49477e05880b523bb0e7c77751db8a4606d28ecc211023e05828ebc06504321c6a0bcc17902d1475629e8592a3a70c4c14f492b8fae1e6247ac39b1255223e47a88870276223a47ac139026e23d2819c06d2065474603782a7005a03aa0ebc7e503ad473e33f86caa39b19bc3434f178dbe3c5a8e5c6550cae46928e4c681233b0ef48ce51c78442444a8e2c47d095d470e1678608a38315742925005a00a124a8dfc3a5015e0c0a8dec417083e00d28ddc059017146e633d91b78dba1a6a862d0c500f546d609c8f3ea36717fc2de51b1874e1b328d7d1230b1146b600c8158a35713bc2da51a98aaa12b2449c54b1125469e1af8789104a1a2a0ecc1d90d5123e62a582649127025404885710a89222e2fd868690db17cc2df486589fa142242bc8571116219409e886c911704e409b88f890af215c445813b1125469628491a386be46863c487daa33f00740168290a33b1b64367519b90261bdc323480b9016204a879c4bd21e5))) (q (q (ReplayFast.packedGroup 6 0x412e0898f529d1b367471c8c771cc63544746831902de412a9cac16906ed4e4e269857ea7234e445a6855b16894e462af855d16794e3e1a08a84a7130e7c9c48393044207fa7e1c6651f854e361358200a7170d1c4d847838cd21e0a9c4c1ff04060414135510f904a443a7ccc0651f314e1e2af900d18694d561d99354a70b0a241ae53838ace30d29c0d14d1f814dfe30c85f50c8d4c2627f9308a5cf4b9c1b0537d837e4dda9bdced303fa1e6c1e95379835a4dde1e28392a6eb0f141c853458d4a4d129b9c80126e31e5c1eb536984724da40ed536f8c2e19229b6c3a71de94dae1718362a6531b5498b47e98fc21fa2961c6d52651469e96186530cb6469a968d2d10d194da633487410e8e3cc4354865b06bd4d9e27f8bc2a6cb159c2ae8bbea587199496153638cca44525ddc66d0ce22eea9b0c66f0ce22f12344c6650d114d7e07381c6a6bb3c9c345510d81364432961d3150dda195c961535b87820e429acc33f1de94d5e33e8662a6ab0de41bf838102d14d4e33488008deb1bd434353519e523f029a7c4ff17414d3627e934b89f62ee27a9c5551ea54d263338800a68f04ec28453438f124d0a9a2c4fd23154d0e32b835ca68304ec8e5533f820a02c299ec13913a94cee2888caea673157c35b51278462449a7a7c3a71e9d4cde341837ca66b1e7c7eb5333850616fa998c53f0cc5462e333918aa65f199c41887d923f54cb68d191faa65708e411a89cea65319e4365532780ae02e2992c39f25054c8e20786629f973f2c354532187360ecc1c947c59dce0bc224bc09b10621f1424b531f827a472a98ec05701654a7e11c903ca397472c94f531b827a472c98653198a0607142a1450b8f0e1e243ec86a90cb2142a98bc3c50d021b3a94ec13d253a142a98ac66922293d262af8f48a627157c8d75035a06a210a988c3c307214c3e78d8391044e071a79ecf3d1e7d4c36968868aa6171adc31a8586a613159c29253078daa4a92982c6650cd2242a981d23507ad4c06018802302994bfe27880eaa5fb1b6c3584fe79fce1a2a122c24501d54bee3f688410d6d4be636c86caa5ef3bac88152f58cfe17c2979c27d0b7d49ce30b9272a39b17d48e652f1883646ca977c37b25db089409481c6a5d70a0c2e1529f8d16206c3c087d5253d4ba632e8508a5cf468428452e5850610442e14f399daa3ce479f52e389de16aa96bc5fd25ad4b8611c81daa5bf4ab428452dd827a0d8a96dc5fd0b794b6689c850a8d2319cc34852d78cf6179a96acf3106c52e6e2ae855f17354b4e09e813b13394b4668d881aa38313f48e052cf8ace2ef24c9c13d0276264a966cf370ff14b2e10e83faa26313ec89852c981ca09aa8abd1570d154b1e09e8f3ea48f04f411c92471e7d4b1620d85c2a26319c4898492b92563cfa6abc421051e170a6a4cd491aae1ad46a952c39e620d7a960c6650cce2ce28b3c61922cd4afe10e80eaa57b1084258495980ca256295dc5cd1eb54ae62fa86191eb54ade1c08376a56b1a8c400881b1f814ace6a78d330b0a354a958c1a508aa0682957c50d255b46841b152ab84762642953c459254d4aa609e82391a694a9e22185eaa54b19e436752a3824a053a950c21d04d14a7e284929d8cba0d7a0ecc667027a076294dc6a30cda44527e1cfc30d194a6630c92978abe3d6a94ac671222947e611c9122a0f703ec83d47bb84261eea377c2130ddd426607890989bcf03ec8fc4ddf9bbe379a8f0c08723c145ae033916a9e2b086478a5293862a0ec2866c4d921993dfe07d8f7e91f3087447c50d38222434a907c043241d488e0339222a3b708548ed51c58a9a47128b8c4c522e1345607a8d14a2cb0c8c8b250eb808243aa859c0f521654a4618a82c8a51f12f441b4833862e20ca417c069105d20b601c882ca50b153c942525d896a497292dc22924b54a361149240a43f010490f4c238aaa308a945c3251df505e610f8178a2f704248bd415980ca0562406c0ef10193c7e1cd8f1e9dff1b6c77f52758db249d2643c6d5190d4a2611490dc83f301540fc4f3b8daa3cea943c5d123e94a160df8544a50706fc1cb528189b649fe19580eaa4fb138c2c3527b8d461a944b846f98df23b7288fc671223e47ea93cc81d0d0d49de2fe869b06ca17a2177cee705dd49d61de91e2a4e70e9c8f147178e2e000400890e0a4e31214306429b928a0a6a937c1711a4949b6327914b0d1949ae07c91f4a4d33dac03c476980a21da2933c109016d416616e9058a3eb25148fa526589b608bc364857ca3a709d48e94dbf8dae1b3a666c05b029d33166628ccd1b7d498e33b86710cea2f6a930c6830bcd497e0868356a27f00e489f50df8206437a7adc66d1eb61ada92ec401091211ba89fc0ef227e01da025c04b0829496e269853d0af9496623d860691f3078c47c81c6a4af0b4c17f525584a60e8c36c83f8a4a70c84153525180b202c278bc2651e2e098a8f8c5d123e1493e2aa8204a49b1e8423847538e1a1d4c145524b83be02ca924c4fd0a0d491e3ea87fb0b1d491635b8ee10d1542660209098a247448c2c752438b2a433a920c53d038d48fe10580fd0f5916462cb85910d6148f645a887f027a22a291dc5050cc533160e881cb198948e609e893ca46f0f5c2c792358ffe1e72919c66106fd48c610c922f8a22056a916c3a706ed) (ReplayFast.packedGroup 6 0x21344b988e124ea25f2470c619124e446c47049278bf60d0430993808c37186c426c06f00e2360a30dc92701a203841ab884d12e631ac63889790cde222c41088250dee1e7c30d4c71868e01c403685ef0ab24b0c4be86191cf2254c6cb4c6b92e6249c1a380d101c20d5c0378e2d0c3225f4635897927ae17ba635c92712e619bc44588250f3e208437b876501a203841ab83470bee3a1c426806f0c3638a415e845325d5186e1a385f71d0e01c4036806b00c20a546388e731cba31ac6c68e7908b2223c229861b1ce237ac73680fb041605c401f8f6098e33a1c036806b0ba21924742864d1b2e31c4308845301f60f5c737817107fe43da743c07100de3a1c73b85d11c554dc620884dd08c94dae2f192449bcf12dc6f3529384264a4a8d5c551235549de2a7941ca4af0e7492b520f81e6483a875c0f121d543862a7942082f3048c0bc451b8cfa1b6c1c2851a9edb0c747b64f8d80ca3e3249cc3a312711e3e106878e9b0301946c048278cf649da1a6c1711bce3c4c413801500064382174c34d05cf1a9c17382e926e10d3640086ed0f2e3cc49b583d686970d341a580eaa8ef19fc31786cca8eb1844400451b8a361a72a39c1131f6d51c63999140a72b17d49ca546f864a4582a36c2390b1151ae6a88c7702de3672a34d45706a53936048808f1c99519e330812ea15b024404990aca8cb040c05a4c3982e605b461c54638e661bfaa0cc66d283151862f08662a8bf1a0c2f6545d851a16faa2dc0d5259151661028201024a3f32a0fc03503760e4a931cffd0de94886931941ea43b157c8084c4b86de198a615d21d18964884615544f8122024c1cb538d8d5a0812726c0cf01b24e32709c095289d15f62be925b19ef08bc1c94cd399a6393467b82e11c2d334e66982dd05c633b2669ccd305be384aa10c1bd2841515e18f83250c11515695e8fe8a8a708940b4543d8b7e50f4a28c05f0b793dbe0728f6e9a2b011468a50fd805e43f2722cc8b1c8e0abc7404c899c8a32241578e7aa89f101c01a52b58cca4ad261fcc3f1a6a30b40b88d22a89b00343da4d7d8236056a61fcc4f187e05cc6be4c4f82da05bc627440f881e12129b2d3651772157c5e5544b98ee398c1578e38a58319a49605419a4c65062a24c379288f062c1bf534f865a0a9a9a5d34f26962e9aa22c1b90a85510e2e88c6ca3ff18541794c6998d231648ff8e0aa8830df4a1fc12b0cc550f63068fe90b7d32160b181a298d350f46344c43988614446425245865e0a9a770c66d1dc12e76336924497372e6c5ce543d856a0aa4630543b92fa25bc2ad8960a87331ec73382af1c792e765ce856717494fb69f689fb0ace27d2a1bc9ff286b156c4fc4c699c4e47fc634471780d21c5aa19c05d029950c633e8378a85f154c97e542d824e198aa15c13b1e9150a606b80e704d519462fe867b0bd909462aa8650848b09441225283a506389c1598c68a84f0e141bc5425931223342fc8984a847184435454218a06150a68dcd1b10114e563088688a6c30e249ca4fc18d0e3f049b0541f8cde2f12941c2b10576318223dc3a505a64a0c16986090c1a135423d8485081e507a8dfc347101511ee1db82d30c1a025430483a5015e15546ab91bf08f60c14192828d06ae0344088803503760802a0fc2d3074a4dd44c1908307210ede16988f4876b0ed41db541d837e151aa0dc2e3227d50663398bc2a82f05bc72454158b5616d42b98248a8271a0c2f454118ce21a229e2d3c51055503e33a8f5f0d6d503633d86db0a2e180434c4fbf8cea159c27f8fbf0d6d46ae36d85172355502e33a8f56a8130e7c1e481b70725501e277903ea69f13f49a7540589e613ac07553d1a7a23b7294ac66525293d7e7af8514a7a3206c40c88230faa1f743ff93d0a2af19b48ab5403835a442aa00c1bf26414ffe3b88796a7fb3f3c27353fb8f421c229f5c23120fd1fa627f87e90a4d4a9636a92a527d615e29fcc0ab249d4fde32a8526a247138c89152e982761bb43c187d725d14fd609d8fcaa7e720049f8c79720fd226e44d8588a7df1e7c83f53ed8aba157c4f95027a04e193a9b7c801074e20249b78f3aa7d71b5479d84db2549423e010908e8fd31fa428a53e989a615e297fc4e925fd41c60389070a7cf06fc9c4513d89c644f29f2c55b0b1110362068438a7c704ec95753e18a3a4f7a9bec39f26f94f7e3018c86a7bb138c1c54ee18d163b8435c53db8dee1e6a885c67122154f668bc811501d20d529ebc55925854f56089826b01ce13da9e9c34306822a3a9e8cf3f0a2a4f3e0b68588a537199494d53cd86860d04549533584764cd435453cb868219229e4c34124d94f1e1a1880aa3330d0c8cc53c59e6e149a7a1cf432491203e3ff880ea7870d0c9e0c34714e54efe1a38a76a77b4e9c02c8202a77746f42de53b986ca0e429c9d3930a8d4ede1a18648a65b04ec996511d833a44729ccc03327314ed630c8648a7674ecc570834714f14ece1a1834115294ec606b857ea75f185c36553ad827621929d5c28915791b8e37187a308294ea611d83d69e533ca43454eeb9dd645529d3c1ff0406041405a51158caa462a887d10f0f120d7432d865722294e9632d835ca74710642e153a18c261a2295ec55501564af29cfc34105d94e7619f83d2a73713ec8c55399805e48ea9cbc6e123b9)) (q (ReplayFast.packedGroup 6 0x1a8c2c487fb0ff21f5476f82771e461aec1ff801921b50e1e0aa804701c20344038806d00d624444b085cf034608c433c89890bde0e1c4988357119a0d1c6c885111ce519e64b0861b00e201ac76e881b10461f543ff88831299173e4b080df01a201b4035887d187e09ac1c18e751311063e308900482ab05544b081310c3601b40358025003625340a68f3f0fb21f5441187fb031e06a411886790b11063e4b08edd070a26220aac13101c6037c2bf861b00de01b4012801b004e053c0a681c902d605542af92270bde391c6d78ea9031e380c07b85cf0632207c7248e811c460a4416d82fd105a345a2e7c55f22ae05460a88948884f03bc8464155804a006c0a6861b0262011c47d893d02aa472c5f9838506b701bc036837c82ab17bc8e5895c808f1a0402341478cc206fc896839f0d8d011e443804710fe17bc982861b0cd626243518147129213ec28987df0fc61f8440088410ffa4c2a0a3c88710fe17bc023814702aa038c06f857f06b61a0c4c0842700de01b46c488951312242c428861b00d6252465e816b0b9e0e9c1d483ab06ee223c0cb8de51a8208f409a8f8c8b9f1fac0a88e41046204c41b481a086b7221c43f85ef008e262448593050c36252427d86a310a219ac0308683130210942e885cf0d6e503c41e88410faa20543ff8f3f02420d6c2c4813f2359225607180df0afe17bc4c4861b18e22522443c04710fe17bc4ae487f8cfa011c30d868117e519e6038806d1d2e14446ce41558c3624b42f786791262157c48f4047828e011c0aa861b123e157c3408930808f0554023887e91073c8c6ac858e90ff1a044a840478c36055402382390c361564441855f0cc21a0489688a2808f055443f8147008d220e3308847a25a2252023c66b0c361a2c412879f07aa0f5c187821b0cc2156440d873f108e208c3ff866500d601842c784b902021ed437e8643068e443c98a91a7008e01ec5ee8bdf111e2f82423d111108d21fe0aa861b0d0237ac47d415582aa186c0a3866b01c6037c34588191dbe25cc34186810afe21fc4948691126121fe43f86810cd61a2c41187ff28da228c40c87dd02d623744b784ff221614547bc94710e4521fe335868b0d02221c2c688230ffe51b40b580e101a2006c0139157173a0eac1d4861711fa22ec46e887f2236386444148dd8cc244b245dc0e101a2006c01388bb11ba446c70cc33f05120d3c1488e1891fb1a2c41187ff10321f7440d87e709fe442c76a85870a2a022425a8f98910f19ac34588230ffe51b43308911110e455c1d3839f225a0e4ca0188fc8b1b20943cf88230ffe08f42c68e8782020f5a4b9c68312e64ae44ab415582aa037c0a3868500de00948ab83a726c105560aa89738d0225820aac14701a2037c135861b0cd6038c038806f00da01ac3418681130a24c42bf891110a621f411d8d7f1bca37fc6288fe702aa1734212816f055e03e44b992d09cf3153c9f34e43837e32461cf8392985f11b4303414781c6037c340857f028e186c6178e430d0639e41d98c909cf31a14038806f00da01ac012801b029a147c7238daf19163ae46b0816f1c5a21ca721c66b12c225341d984fb19224f4443e4c9180de01b495b4c8380e201ac64185d11921051e3408146908f44b442341218242046c28441479cf225442ac8e43185e19ac330912d112a186c06f80d100de01b4035802500360ecc1bb8381117231ac0a38265026e08dc612930d055634ba73ccc2f0c363b7440d87d50abe25442ac8e430cc244b44518e791e7e253273cc13d129939d676e881b0faa47ec4a64e71827624f2737c4fb0a25390e340861b11f6038c06f807100de01b4035857f1222157c7378da51906390c7388861243205c46ff88a907da0abc73a4e7180e20e0474c4e6f8c3623ec488855f01c6037c2bf8c2f0d0a39bc738806f00da362447d838112f139c630d88fb1222157c03780e301be15fc28f8e469cdf38b434189049cdb185c5ce4e2d8ba24aea617c61b185e242c47d85ef0cf237ae2af8910985f1a046174d9781ee08fc6c6cfb100f131c627d807100de01ac7238eb918e220f442087d50ffe141c2c38d59882213742314cbd8c362fcc07180df0afe2524012801b10ee053428f813b1ac130be30d867d13122fcc07180df0afe25244ae807100de30bc7238eb918e220f46c687d523f621da638c66b0d6e17443418980985f186c33e898917e6038c06f857f12ba252427d8851079e19ac036806b00c2009400d851f02d631c42298d8d1e221adc61787fb0faa3cfc098813d113e094c65e4c2f863a161c2c484bb01fe083406687b50e9e1bf411f81c9027a053c6178ff71ab13636036806b107a21043ea87ff1e7e16240988231197b0e040d04c7180e201ac638883d10821f543ff850726e2161a638c66b00de01b478883a7256d254630d943b0abe15744a84c6b90fa157c4374bf39312157c4ae48dda23623724bed14b0d0d25e6038806f1c66144471d4973807a45dc86b48bd997a01ea30dc61b1179254e8c78686924f445c40d484d80e201bca2f461b8c36249c2ff884c924f1a0c30d48e1873a2fca426d1fd0c351946038806f0ca1186e30d80e301c2197c318461b8c3625e442689730bee17bc2ac92c312fa21344b9861900e201b43018db712a63afa426c07100de18042f5461b8c36) (q (ReplayFast.packedGroup 6 0xcc4304508589aa420a81cc53d1e09057608d815ca05740ac253500fa05601f2802c7a90f453ffe07d8ff69fc309f44254fc989b6179a7d8ca57027628ea7ccc10704093e46084810308d13d8627a825d0b693d7e9f6943714053cce341837e9e574a243314f118c461822765d42d00693b161bc837d045651040b44eb987720fda74bc3d30c2e46c273ac6230bcd39c631192749c8f1a9437648278daa209c79d4e4189b651ba70dc47d2509383e26d84d30c0d33de1148cf698cf19fc31185e898bb383c6338c5c9c1f383c15782ab1c35383e70782b51c5536d610882151b6938b603180f9061603323bec3d1061e1df2711c39f072130d62ae8c349c3319c42ad8f2a9c2b13ec33a86bb0abe3d7a6ffc1d1008203c404e8615243d37ae2a58553038d379620084711b4b47bc20a4d89809a51926bfcf2309f63cca6b6d331072d356e33386691391356618c829c9a8319841bc4d378b9a0c647f04d2b898a4a1a65ec03f080212348718c8381de01ea638c20d01fe1c72154cc711c42399c1548e3c98e331c415b82ad1c4d31c670a82b11c1531ae2ae8edf1e6e4fdc35b497d995a34ac0e68d348ea725f4327404380860b8c3a9920e97bb00f45ee4c65857601fa628c03d00f1310663b81711b3930f61b68662987300e404e4c37823e056a614c11f0361303e1d1820097e7134c29e91e697c3148426991e697bf08346b64bdd856a01da534c03900f105560aa8c391851267664d8fff193926161d2942e92e7273c4e5855f13a925be085821f04d525862fe85be92a304347e4494d8252514a493c04f029923f6085826a91bb134420584389177440421588a38022005c7d94895a2ce0d1c9094887910e2e044f082371491221e4438a69046a280a443c23b04722672441c4c70976161a43fc2a305211a6e33e869a8777134c242424b84960eec1fa485389061502428c38104a60fd2425c05f1c25211e3fd883d2256161a421c6db0a2e1a6240ac9270f811ff62918dc28ff30c3493546c7843a02440898f908cf307d491445f183ca071a2e7c063201d163601d811d039603dc2c5c1b128c601e2025c489009515961b6840c8ac7043c035822f2071129e25e840308510f6e08e820903610e1e094928c86b70f941ed86b0850f086484242338212132424f80b3004612120aac17302e234720a8c4e30b1504d609891b6824303e403d40618cbe0066023861b00e201bc00c81211dba206476f80611222157c5ce86170be21a444824061808e055400c812106b6186c030813502a226140cbc5ff1099054676e88191dbe01bc33c86ba826b05540a8801880c3011c0aa801902421a1428f835b01c6037c2bf861b02d6065c0ce80610abe39b41c3406186b606740cb816b0b8e186c342806110a62334a1283811262253498f88a3026a46dc4a841359dba206c3ea8f3f027e04d427d88230ffe20643ee88210eca19c42c6935d0b0e14542898233096e05642128f8d0e460a5419c86e7050e0af21c3c06f00da01ac2af8b9d094e36246f28c65070e3502253c07100da17446418dff1b4a356c1c3c0f702b200ec93442798f4e1052090c04702aa006447d812102a2258448f87c1104a1e7c425861b00e201bc036806b00c205ac49e91cb026a04fc13c85650ac60e1c1ea8ee107a608f418887ad1f4a3e843808079186e45c461e438780de01b47fe427980de01b47fe91568243011c09041518d0a147a090c0df00de00949aa401982aa00644ae8ec5003225740aa81210a3a21ba090c01911f639c400c895d02aa011c0b5861b01be03441ad8697070622e448f826b0476481200cc61b0032242c488855f0bdd0066090801902d605540238cbd02d6037c30d80d10bde157c0a8826b12621b9411d8697119a481409d894c82a30e0c1ad412184f200660aa861b00de01b41c380190262065c09085ef13120ddc1d3815082430e1c0aa861b0a3a2fca00cc38702aa038c06f857f008e186c253851d033a01c4037806d00d60184982898917e6214448589490032173c1c0820b125a08f4496894909f619d442888c90d8e1aec90a883d107e210c3ea87e10f3e0f4c19c81210a261f7e25b8f8c8d8f01bc33cc3a7288d173e27d867500e201bc036806b0a2a503c6208d891b4a1f7c26285d101ee1f546368f228033314469b8de51bfe35fc01d81350031129e1c3861b00da01ac0d08231094e2fcc4c4806f00da16243fc8edf245a1aea253c51d02a90e1e2e7861a82ab038c06f857f0c3605541c384a68b9f21dc63585ee894f01b403581a728d631ac754438782aa038c06f857f0c3601c4037806d070e1a8c2e786650cda1f0440c8edf0cf2157c35d92271d72391c6d78d610632143c716811b042e05bc7d78277094d19e62e783870f82206c3ea861b02aa038c06f857f01a201b403588fb0cf2254449e87fd10de30fc09d82650a12072436347fd927a1f0441187ff10361f54038806d00d6068c118858f2396137491c84630822141c363c4f9108d19e6038806f00da01ac75c8e471b5e322c6b08b9d22ae38b4262842f0236085c0b787af1e26056a2e7c38702aa038c06f857f00da01ac2e7895d070a21bc61f80df01a23b2a2e7c61b00e201bc036806b00c2157c2f792271d72391c6d78d61181e214401d816f023621dc0d182311292006628786750abe) (ReplayFast.packedGroup 6 0x3dd40b58083034a4ac422d8449194a32ac65383ff096e10ac3d78f131ef2057c64a8511195e08a47e4949ca08b1a0c6499425192e52a40868321006e014c6508365194652cc8228ca5196232aca128c9701fe019408694210892329c25b83ff29061eac7d087a52926105464e91f71ab950866558cb108c2178ca1054c5821a4112a61c4b701f65314a61803d007e3264a63c5bb1949531603486fd0e021ea421585c7231232741b883750cc6328ca49821b042632bc64a8e232511530e07d84b700d250dc03c816b129a325404494c10b8e17642158cb31f420dc4651831d04263e92a60d183291a3262a5fc111208152f6331840902561412a5dc4b5080211c2a5cc605193952de201842aa96b00347d754b388b632b2a58c639195552be31d8c9ea84b32b4a1d8cb108b6509465554ad81d2039435986b5195e525c2bf54ab8642327c197944e8027085c032921b1f4a3eb43ad8013053d486e006800f2435476614f872723b152a610594a8a94f529c64942738bb232c406b80d301aa033c1398c11021e52747aed439195509ce2ec8cb101da00f415c807b0dfa1d9c1398975193d09ce08a8cab04e612dc25d8ca70bc632ca139c111192e045465580ed0e421ea42e3808b04e6329c40b80151eba031c18a8ca306e2324c0b88fae9ebb018c7ae87b52953324c10694a786e2328a139c115195600f4a1b85c70dfa3ddc1398c9b0bc6177465982998c7232c2139c27306260aac14c54a3822a32aca5280ed021a30440888c972946326c06a94a9194e529c15354a98222325c0868c1102e2082c0458063022a32ac076834d0a22314465786fd0e021ed4a4983171946424465954a78066035c21c54a5896a12dc65488dd194d528e0b883131c9152862218caca35b08bc3648605235a1602a4fc7af1e26057aa4ec06b021a03aaa4dcc9d29330bd41a854978b2a32b2a4ac20d061e1ed2a49c08b062a3e92a48c183194118be06080c9096e12d425c84bb194e32a46578cb3012a2374720862f193d40861868313193e408464e548f899e1b242ca857ea91b0aac650948b86d6326aa44c1851fdd2fc62048bf0a90f01bc5ee8077193200dc13d803f006a10246525485a83a3282a41c42b12ce171c2e68cb3193649140108f74a9031914658547f825205a2a3ec39f21c951ee867925ca8f318f464f5471807a50da180c27f04f60c04a37c3a1060951961ee8ca0860309fc13d895106014cee786933a8ac7130c2b18caea8c73f44a29c3ed1941513e31e8cb2a88f0ffc65254458c7a32aa81bc21f206d50ee22f8caca84b5094a1cc645193d50de07d807aa84b3284a10832502163be2a10c639196550761b58c92a8070dac65053f786ca32829f6c63b1961117615882af1962304431e845d195547c62e884c51f421d6c215801723e14f9e656819f833e3282862c10106360abc6954563897a12dc6548cab012a158a6efc5cb133a377a6acccab0b8e0c344ce919700e60ccc38984b7097612e46538cb3195e01c43178c97022e3c34651881f192608b46ac499d8002003c862462f8b8e088c26b80710bc6175c64d8cb1061a0ac48cb862f21de03ac655810b18224f9c4ce8ca8a7cf023425a87129ab30ac42e38d591eee1bf463293d782d605a49e8c12b130518be2eb8cb10c5e088c26b857f0b3a4cf29b8c0bd042e324c4a6816b03024d8603f8c10933b178c64d85d7196201c48cb8e41193e0ac4302899ca67b19146555331a312327298acca1031632b26f4c5d107fe131421845d58baa198a567c5851bd128e61ce8a3894472da4523813d164127c651e89f0937726ec5678a2302762872567c13702722b3a4ddc9bb131e04f44da530b8a9e5112982c555095135769828d5d091a32aa982c48f091232a2969c17102bd4b461ff8966a50713649b585e3006610e290cc11b1f19464e04592189c4307bc7104f1b81de464a710c055029d382602e814e9bbf0c6c15987129a8f26844d3813d1319350e26c84389a7746248c1830498bf00542144c5994aa388471e82ab18f5295652a82b3055a316252ace0b0572318251ccf1b044e0e424ccc99914aa04ec51c4c53a50650e2624cddf1892314a51ed2d3267a28f262bca1518ad317609b8a52909f13f44278524942b285411d82371415285654a82351429315e4d689a304722632618c595022606741f4822304d5309e6a38c2718620abc6a14c279a760ac46134c5598ba317c7048c5518ba317c7048c5698bf317415b82b9055a317a62ac2b118a94aee30a82f0a56f08ec98185889fdb01747f65287887616f2942c4e30b1d49ae04d813d03b548e6049922981220e62662c13d0f05075611a88310e8a07524beccc512f93d5e3368f56a44f0254047841b0955393635586ad1c99486618a8f8c9a770acc15d8d3aa2733cfc3339138a42b14149ab521389c6491a902c39b289d453e309914e8933026c24c51fd86263e22704c2b305760ae470451ef8126024478d51b1874e0e628d6c57f0a96151a8c7c09301220f141cc5177839a09028b8cfa10855452e04980912295455e0498091073a0e528a5c39b07294096417902523b539d633f8e74948b29248b38a4485a30e7489682d1072144b601a81c5072544ae01882d32236183478d84d5038a1212885c2d3073a495c18281070165435e8c48608a11b))))) (q (q (q (ReplayFast.packedGroup 6 0x327422a842f194a3e843e684e70c0a35726efc15f19561dfc64b84b701fe0d346088cad0042377c64d4f6d82be32ac3bf8c97096e03fc1a68c11195a008464d83190026377e2e68d3788be32c23bfc15f195612dc0108c9b284a08741118221182232546578ca301f6144441a415f82be52cc608415f82be1c5e65884591959057e0108c9b0efe057c07b8c97043e324c1118caf0442328c38b82b30b9a144469b80171f3d057e3bf802119360acc10394a1194e173445d8319194625440af8d819ed601fa4a8c2210456325c0b88c928eff008464d82b30182176c65784c30e2f528465345db8042326c103822d045e088c6498ca324de325a2e0c8dd1951159607e80f905bb325ca128c1082bf081c1158227045e324c6e3922f195d00b6110822b044e325ca6b8c928043500c016943b19620084659815b995a116ca5840d98bba0a9a016c0211966324c6088959005a056a010cc9301b2039401082a702be4dac2ec8ca70aca30440b88c971942087411182211b8e32bc65182dd050d012e64f8cad08b64cf2010c0d30042012c9f38f748097012c649802d805a32b216ec7230e563e743d985c104de09ec13f8c99193a4a4416d82dd22ea327a2e0c2a726d6171c653819f89864cea0adcc970442328c1118caf043a325406c804b02be32cc7bc84c7063a1ca47c3879101f23db2025cc970442087413f8398805b304406c80f702e2067c659815f04f609fc64c8c9d007a01dc37e87050e421dfc0168ca3009641646c0402d840e089c0168dc702b5067e608817129a6067c01e8c9907861c5a0cfc17101b203dc103819f00ee00348c2419f92b2018c06c820701ee408c7be8c95063a089c65140d9a90a03940cf8c1101b225640b88cb3192e377c10e822304f645f46e38caf26d6171c65382870a22130c39587b3085d067e0cf943b0546054c2b2ccb10106327c2de84512679067e06980e522fa0a9c64c80211eea50ec65882b71942327c1c0895081b3081c0728c1101b245f48c48c991bbe327415a948d1966022c18b8c9f192632847c78365217a15946558c97294a03ec10e8dc71f1903660cf8cb11822171c2ec85dd0bb632cc65384c50b82324c10f8c9701ee31b406c8ca49df30d4c64f40d981be0364151948d02ce2fc464c45c1833e32c42ec8cb30bba329c26285c1195e08bc1118ef89f1f304465082b5193e0fb41ee8ef98aca325a2e0cca70a22171c10385c0885b1cac3d9933a833f304406980e50576328464f836b06ca324c0258ef9192d057e07282a70bb232c49b58ca70b8e081c0698cad02be067c2168caf0986500c64985110b83527c99d442d845a08bc1118c930096325a0cfcf7508aa01442e0415f99620594649815f0a2232bc1178223192e067c025415f81ca059464982a70b8e081c0af872b1e261ecc381819f182201f4003842c9bbf326415c82b51b0332c46c08c9e92b332b44ac8f8f192d25660b88c931942522c6ef8959196205c46498447194e03dc10380630456328c18e8225192a02247d28fa129aa114ca23842aa9ab17442238ca69f1f25646588f8f1941256665089591959377ea698cac92b3534c6ef8c9b12b25072a69c4c50976329ca63c4431955377e2e582b30636081ca638c93043e325c07b8ddea98f0c6c1038171192e08741118221192a32bc6518089053a3e243ae80f91fe63db67b68c9e92b305c464b8ca112b232b299dc511085d25664ac8f8f19614b4e9498c9c9f1f039477d8c9f0c7a1164655495981a6039431d8ef9193d15960258cb1182203dc65180e70e2e326415a8c9f194236046598959194e17742b24d8181a603942ec90a906ae4624a374959840e0c7426289590a2232bc1148c951b8e02247c649599b0225640458011193a10c42e391888e2f012c6588c1101ee03948f6917d194e171c2ec8cb3098a31b4a63404b982203dc651820701be036499d8cb329aa012c15c8c99194209ec8c194d306da171c65386630e2e32bc1148c951b8e3fe48c3872b1e2632943d9870317e201e42818007102e10ac65584bd1f1d012e99d8cb3182203dc10394d9193200f48118077192a1bf437f82290e421e9465792d31f5e144400a8ca7195a178c21e88dd08863294654804b1955536699d8cb3182203dc65194d3194e1c5c03f8caf0dfa08a439094d79ff23252a6acc1101ee328c1038c9f05763e5ca67c79121d14cee99d94aea89b2f7464c533b982203dca678c95045232bc263933b040e037c06c806329aa0ae464c8ca104f60db4331812d17e232947fb9187289a1bf2a6acca3195e03dc1038f970f223db2826c0f707a20aec82683aea9a703942f1917c8e2f03dc10380d301ca14442618717061e0c5464f8c9d29a30bd41a954cfa6763044a678ca7098a3e1aa67c11f267630447c384bb1956081c6089187294710ec6524f87823e02241038f86a6770c741e18ca284e701c48cb80eb064652ba016c27f193a09ec64c802d004e528c2f182732676329aa51c27f193a09ec64c8033005a009c6a18ca70a2232bc65684db1e1a1b2411794a320a2523c08b54cd8bc6350aa65d197290653269fb8ca2a9070c3c18e8c9f19660454267901a85370acc2e6829aa84305ac7d78cad0416067464b504589a632ba7e4c2172925020e6499425192e52a40868321232e0a9c2e38683208a) (ReplayFast.packedGroup 6 0x41f66258c9300ca10b4018933d06420c8c18f8c9b1946327410b808b20fa3e9416e94a119551c9e39391d2a67b312c649842d02320094015802101d6527407681111822325c0b8820b1f5e3e3478980010e0601e2998d04d1966178c153507d8eb641f48e95291a1ce32c239cc7390f221db439a875b04ea4a4414b833f20c54b4e65485c711b920de25984d909b613546538caf1952148c41b51db80420ac41598c9f293a30428d6c0250056008407682dd01d6133c6554c4b989632822f2c5e50cc511ce6559149022a043c64b8c9f182205c4632442da35a32cc8ed8ca708e6032c08c802125a6171c311862528c204ac2818c930b0232bc2168286a5a711cc184926f805e0a9a8d6c31d235a328a8edc473299211cc018831d299a32ca8d6d3f708e7326c1898c9d0632328c1c7926f063632cc0108473195e1b248d685030b0111ce64d8313193a0c6c659860519520c64651838f192a00948108cab0196046429191db0e761ef423a847308064544653928b887a32b2937cc9b063632cc26a8ca909b2329c20184db195e0c4c64e83191946032c08c838f192a148c8ed873b0f7a11d2810c31b196600842679020a4d3086c1b38ca2a45f086410a820f1926325464b8129004252440b452238a06260a8ecc0331a8645c68b88cb2a2eb086410d94a6a2e33e1c14c50db863614442e891d8a09b12ec26284c11956329c65480951051020e3598c97041603b40678c9f065e00840398171022e32841b28ca329060f4482683af19621e342ec870122fa513200ac2170e02019416e9493193a1bf43d48153001a00543da8319061e326c64f8083182246242e385e3102e329a041c27f2312176404150a5842e019416e817120ea429437e87010f521c847d7800d002a3edc6599283194e12dc40b94930b8e4cc2852c2dd00f141d610b806505ba00040038003007a3ebc64c872b0e4a460c3d985c7102e329c2f18cb31f6f12ec18e8fa49f3f328c10b8c9304263254094820d192e00840c1816882430abc090442f8b8e10ba638cca5194e0ffc25b8069012a0b7401084d31f3e32cc7db8c9718e201ac086949d203640741918c9b193a328c2e8820d22e2524a638c09509a63e7c6598fb7192e329c65284dd1822119463885c70ba2435c64d4c7187fe12dc03482dd18da10ac0b581710f66328464994c3129a326c1b38c950636328c0448c709f6f329c25b8ca505ba1374010942502223044231901b0b32326c2e88c6d02d6514c1354f9f994e32941928f9f28c6325a7cfc02109a60c94a4e8c11096e0b747cf85c718da05ac0b88c9327a23fba7cfc03f07fe12dc03482dd0c0a424464e8ca30116083418a85cf1f4a1c543808ff702d605c464994c11fde326c08c9222989704ac6254dc78bae23725f2c38119412f8e1928fb692b306147d54317862e086c1078ca3192e5194852431785ba13140348317011603343da871d1e261bf43d9895917c6174464d9183193200f403d94c11926144462f828697c7022c18b84c512b201a416e871b1ece1c743d986eb2676324ca6088331935256603482dd0e3a1ecc3da86fd0042171c40b933b000e324c9eb807892a30c5c16445db8b8e176c64d832106ae0d4c389c3a11a75176ea1d8c110b8e12dc16e80690042174465984db064a166c84886b31946176c80e80eb193a024413a86ef1929176e18c806d1926085c650928b241a325c1e78171075e1e347f98725296a0332217c5d12312326a0afc63b196500b67b391d28043057c65582dd085e329c0108c9b005a12e4657822d0452088c6498c95192e1c4c60885db02e23fe41598f1319621c0c6e3402d805a3044389c42f0b82329a016c959192e057c65582dd005a0224000800d192a08941138c93194605c493490da805b256464b815f19560b7401680211936081c5f18be51f3e32c415985db0e2632bc18c830d0b0a328c4a8807f0e061d3c121863f1de93e7e2178f8f994e3e1e2238cac9b8f3fdc21f8ca492b3057c65582dd005a008464d8207284a087c10e82211822324c64a8dc71946022418c87131f1a0abc6508959193e4a2c65942dd81f603fc16e402d885e329c0168c110b831124656402d805a17026c0c2791f4900b60108c9b06320a5465189511b0200b22e0c5c7195a10bc65380211936081c223843d19623294159803f0b9e02342e0442f82be32ac0108c9b00ce081c07380e5096e10bc649822b044a08b410f8ca3192a32bc64b83190112161407f8fa5019a1ed47d08ff30f923e1c60884e7195a3e3c6598f9f0b8e17343188cb10d66114c6528d5d20b318149694f9fa3ea10ac15983ff1962114c6524f8f82be32ac7c38c110042326c033842f1926087c64b80ff096e089464a8089040e08ac65183191f4a1c047d089590ba201e4003842a9f0f057c65584b7085e324c1128c950112081c0108c9b00ce087c64b80ff0456328c18c8ddf9f4a1dfe7d08ddf195910be0af8cab096e008464d8067040e32b43bf8c9701fe10bc2888caf045e08a46518c951b8e0c640448fa51f1a3e840b88f6d9822377e22f8455196241d4652442f82be32ac3bf8c9701fe12dc0108c9b00ce081c7b68ca3044e32540448ddf1f0e3e947d0842e9f0f377c0af8cab0efe325c7b68ca3045e32bc2c284b701fe0d346088cad0042326c18d83131966)) (q (ReplayFast.packedGroup 6 0x326c2e8861706e632bc0da8c95004a00ac010808d03c232a4269853d01d64bd438c4739875e326c1b98caf036a32541398ca7004203a439c808b011a3274654832b0a7a32cc2c085d125ea078239cc739193e03541d78c9b1896324c032842d0232007c7d28f8d0eb605ac3ef8cb3065632747b182af1eea30423efc273194e10b42e8845d05391ce61d78c9b04e6329c6258c9300ca10b4192831f196632742e8808b0e3b3d948e943af86e632bc39c8327193a022c2168321193e15946258c9300ca0cb465182170e3a1ef43fb871b0f2203a401087df192e0f4410b85810d660eba3fbc1b5192a09cc65385210a7a4a3c65447df8e720c9c64e808b085a0c8464f85651896324c032832d1946085c38e87bd01d20dcc65781b5192a09cc6538cad0b32158c7828ca90a424a3a39cc1b5192a04b40178983054d1c9e26d86c920a1158e269903888e70094015802101da0b7407584cd19550dce2398c9b0ac606d464a812d06e6198a2b1c473193600bc2b18565193e0c843fb85c7054d158e651856304e6329c08c8c4b19260864288842d1f5a11d4659837b0d021ad44b1456388e6326c0da8c95025a30f2239c473193e09cc6538563196617443938c4b19260864288842d02321fdc90d8fac8e4f09cc6538c4b1926046418f8c9d0e4e0a1a399c013194632841ee8fd08ac711cc64f8c4b192608641398ca70a2210b408c8325235a11d47d644739896324c10c8273194e0194216856508e630442b18cb308ea377a2b1c5651896324c10c8273194e144421685d108ba10c2239c5651896324c10c8273194e144421682af08621744659847308eb022c0468c9d0c0a32a2239cc4b192610b410c82732006329a218d101114610c20dac475194600ac3998c9f036a00940108565106e03ac2398c9b189609cc6538c930fbe12dc2b187388fbf02242398c9b1896324c1088733193e159441a85c7085a3e2415782b1195a34dc60844758e6611d464f47338e6632cc6258c93042202241398ca7085a0464012802b00420c948d6883701d6527408881151822325c65581710fbd20de3998cb31896324c108808904e6329c032842d0966135426d871d195232bc3d984030a2210a241acc9f036a11cc64d8273194e312c64980250056008423a8ca3106a12cc25b85630e7203aa41acc9f08ea328c2b287331966312c6498211011209cc653842d02323eb42888759a12232ba23ac1b50aca1ccc65984731936312c6498211011209cc6538065085a009401580210eb21c5438d883520a61edc3c88511193a32bc656883701d61814654840308ea148438c85790d6616641d783d1192d1d661398ca71896324c012802b004212cc25b80eb1956043c39cd1491822207c64b41b58aca1ccc65984731936312c649821104e6329c2168119004203a4198832b1946327439c9053036a130c2908caf0c561602399c733193e159482c47339c1e03a41398ca708e6326c6258c9304220464010831f193a09d486d883320b232bc656875905ba1ccc65592430369418e8098ca8a0b309cc65384c51896324c108842d0112019438e87b30e363d9c2398c9b0ba20a7a707c273194e13142398c9b0ba2312c64982110112019421687f718e31c6c38e8f670f660a7e14f801708551fde1398ca71896324c08c80250056008407682dd01d632ac26684c9195e3c546544473805e11cc3fb856524a6327a3fbc1ad0fee31c4193832d064232746519053193d31c6239926e8fef09cc6538c4b1926009401580210966131426184b7196632bc655832f28e640ec075810f025e304428180830e3111ce9fb84728c431b2438c4473989606b4a33847305ba15946558c9f064252cc85e837b18220fb407b8c9688e7171c6518473196217641398ca7196613146258c9304220224032842d0232009401580210e361c747d687910f6614446578cad20b2188464f903b08be32ac60890131952114c63846219896324c2e3847319621764659806504e6329c2628211085a022438d81191f5a32b42888caf0fee383c31080210d6618f42bf85951955414e1398ca71896324c0448211023210b47d68cad0a2232bc7c6816b00ca1c6c3c887150e66427c83181c90f1e0f3c8298c96a0b30c9ca558c9d195652b49494473994606b41398ca71896324c012802b004217cc998832f235a416425984b701d632ac8a48473021e325c37e906b182141666258273035a17cc998832f235a171c64982110112329c032842d0232008438d871d019a1e443d98f13050e32bc26d842b080632a482c86b324461602998d4670bcd4a462658caa8bcb04b42f2415f8bc6057a8b8c38f193941f60b88c9684e709cc26584d922e232aa139c2731e261c0c2e08c11288e326c83e8c9f195a10f42239291194941f6017802120fa0c8499854478b8230441398f130e061ca47b3842d27ae511c64f80c120f9511e21693e705663e1e7c38cb0a7cf4cf403d53d7855e048499ec005052d09ce6258c930062008499e8ca327ae03241058211192e3254096843927ce432c6559149196611141398cb0a7cf41f464f80310872432ca2753d7a67a328c6258c93023200940158faf0b82304465681710886111c64b8cab19624594a1c533d9896324c08c8025042e3ebc2e08c11195a05c42218447192e32ac658862f2872) (ReplayFast.packedGroup 6 0x304401080e9096606d48fa8ca7060320a4a5841b5809630440da829e82b7465c0258c11004201d41928cab01d60b7425984d909aa329c65490130f623d9c18085c121e600f464c918302b6326a2e0c04b18220acc15c8c9b23063262180c021232e01d4655804b1822135465484d9194e404c3d987070f623d9c25982dd064a056c64d85e10602500c03c8c9319423bec83e430180963044009803f007a329464c829b84f62fc20adc04b05363042029c3e3192d012e02585c70fbe056c0298c9e82b7056ca1d9480809750ec65887ad0b82329ca1d8cb10602326c2e680530095056ea598caa80a71704653815b1966465ca128c9700d6008403a83250e4e0d5c65580eb19520f3c16e84b709b6100c657842b041e16143d78fa10e9e1f3412184e702d645440298f748603056c659943b1962465c0358021065e49143ef80eb099e32ac18086451df11f7ea1d8cb10f5b04340878f5c8f1b01447f4415ba876056c658477f993e32643b3c31f29a11d761888fa48e730d4c16d89508e674114654472789aa0c94a4e46e7896e41ca149cca719360c3403482dd096618f465984d509b632a4657808d245e22ec38d87b50b9a3d9c37e8cb1052632b222eccb309aa32a426d8caf011a01a416e84b304f609fc64c8c9d061645d438d876d12e90a6622e84d919660a6424ed1d901b1117622e802123a110e601084d708720c8422e91d08873135c64f843900664914a27449b8042117480d4475993e4fdc651922908e652a42b2801321d21e343c887011f2e521c1ba8c9288e705c4a42445d8222325c08a8431995610be650836b06ca324c8528ca2885b0c34380875b27ad0fbe26e82af061a159403185c7133a1ed46ac84bb1962175c65943bf8992181a1d7c1691925062e2888c93031605a21b9c32f0bb2474217dcca3079e3fd20dac0f7036a325a14fc0f7192e0a7c656819d19410a7e14f8c93232e159464f82dd1956008403981611052329c07b8c9701da0bec85a826b195e144443784ec85f7159464f80f728a6325a14fc0f7192e159464f82dd195600840b58cad28a63eaa139cca5089a32b20b0cc1101ee325c0b081b5a922004c010816882c303dc64b8565193e0b746558021192632841f6816102d63eac65641618aca327c1908c9b05660c9465985cb063e32747928f770dfa1d7478980bd1f5e000c03e40c1880613043d4842b0ba2326c2e380690f421d9c04680c1193a4a3c2908161193e0c84153826f059505863b38013004215944ba87b5292a326410b821b0426325c8be8c93195e3254074816925da09542bc40c1880613043d4842f0855020e107916e80eb04545f1402d992e30440b88075005a327c0388ca7097a32a406080cb00de326c65080d10966392464c82fb07de15ec24e84f680eb465c0108075064a40ea016c06f005901d664b8c11193e01d4259802101d6207c64d8083292e12cc010857e80eb0cbc016c81f1935004e1398ca7036a32540968013098a130c25e84b7196632bc6548cab0cc61b0ca4b925a802706d464a8c4b192610b408c8025005600841b98caf00ea004c0168cb308ea136c075816119564524821810f192e327c6088171247d058614f8161192d0a7e1398ca7075e326c0158025005a32cc1b98caf1c82327c14f942518221fe42e38c4b192610b40328075002611cc23a9089042e4244651429f805a32cc1d78c9b06e632bc012802b02c2325ca128e4118220abc64f4161802600b4659847506e632bc2398075075e326c1398ca71896324c032842d04160d347d2877f182100b61b98caf002611cc03a81b5192a09cc6538c4b192610b408c801f004a00ac010802d193e410c6558161192e082c1a68c11293a04342698f75195205ac04687ac82c3004c1b98caf005a327c03a8c4b19260ebc64d8473085a09cc65385d10e6500b61398ca7075e326c2e88373195e004c23980751896324c216802500561174218820b192e50948778c11218a32aa009c075075e326c1398ca71896324c216829f005a0efc65985d10026328c1918329193e327422e863d1e4a32ac3b087b322e637a4654849b194900b603a83af193609cc6538c4b1926046405e8565193e0c9418f81611966327439485d100590efe03a8c4b192610b408c83310656328c64e821720590a7e03a8373195e06d464a8c4b192610b408c853d1952023414f83bf19660cc465182171f590efe0da8c9506e632bc29e8ca90a4201d41d78c9b04e6329c2e8901e853f01d41b98caf1896324c08c80bd02c21c8c3db87f680eb0ebc64d8373195e09cc6538021195a01d416e856508e632ac64f80e90b2a0c9418f8579196632742e891d31af61fda03ac273194e312c6498cad075e326c1b98caf036a325408c8025005601d41058217192e328ca1285990e4e30442b18cb319521744201829f21de32ac8628817193e1ebc8b083e31e2650a4a108ca0853f166406a80e920a23c141df81bd254101d61398ca71896324c65683af1936019421681190e7232cc23a8fa50e2a3e347d087010eb60a7c2e68425196201d4149d3e70fbd01d61d78c9b04e6329c6258c9300ca046414986e700ea3db214fcc4b192610b40328fa50eb63e841d78c9b04e60a7c65347df88be304239cc739075e326c1398ca71896324c032842d0ba231c41398ca7075e))) (q (q (ReplayFast.packedGroup 6 0x4c010827482c3004c0108161019209cc13ad31502d105860b08cab0096304402985650182326c18682af04ea47d20abc16b002600840ab83ae852706140b442758b9a1c5a139c1611956014c0608c9b061a012c60882af0aca324c65082730b8e09d4659871723ea3e6c2618ca9195e00b40b08cab0b3a3c1c2b18cad0a5e30c40ce820320a909d60258c1100a6030464d830d055e1594695427380a6030464d830d00963044157856504e632cc2e884c503c23e22139c1611956014c0608c9b061a012c60882af0e2e17347cd8ca90c0a32747928f770dfa439c13941618846014c0608c9b061a012c60882af0aca00848628293096e32cc8fa85c704ea3274049832b01d601b4649816110920a7e0318fa50b9e1d6c99e4161842e058465142758182326c0258c1100a60c3413a842d0ed60b2a0b0c2190eb1037629881c68183014c06e832f1966511406e80530096304416e8327193a022c1968ca3065e32cc18485650096304431d8cb1088a113c6538ca5098a00fc03d85cf0dfa086c109820d018232bc64a8c97195216742b140dd80de008406e8cab1f2632a414f8161194d0b7615d8716853f0374655806f0042132c14f416181ba32ac037802102c232bc266829fa32e03aa14cc48708e1058606e8cab00de1c5c029804b182200848cb80eb099e32cc2e48311245e3e6a06ec05306660374a1c8cb081bb014c06e815b8bb2513a06ec0dd194e014c199802128f20a9c22e91d081bb177424e40538096304464f815b1962014c06e8cab02c2326c19085dd0531058606e8cab193e014c03880210602058425d84b5196632a4192809501d5058618d829f193a0c4c045804b1822037465582dd193e0584031871c8637328464f909d1f3d0c0614f8c9d04ea0c4c0258c111942037465582dd193e014c03180e90966135c26c8caf19660c04934821919250c06045871b0eda1ce214fc04b18220a7c155877e853f037465582dd193e014c038816100423284180901d053e12cc26b84d109b232646578ca9196609c404691f306363d9c1b98fb28603328406e8cab05ba327c029807102c2056c658804b1822018c0108c9d01160c4c792875b1ece0c8c18080eb0966135c38d8caf06e749a48eb8c928603025418088c68647327404582dd009630440318325064632cc6518f9f1f6d0c062eb860e853f1d9c64f40dd993e056c658844500a7056c38b80dd194e05840108cab053e32a41808c9d0126407480d8c9b077e01b4649804b1822014c7bf831908e5014e105821700a50c06653816100963044655829f1952404c3d88f670602474c64d4301858e0a7c06e815b196200841b9860e853f329c65584b70096304416e80dd00c6008404a901b19360c041df8c9d06ae40c465083231966328c7cf829e877f0084906901c8603037401080952036326c6538161060232cca5c84b70096304416e806319420f746518f9f29260c5e3ad91d2860312dc0258c1105ba018c18d842f0556326465083ed07ba325c651820d0ece327414fd4930eb620ca06ecca701d20a7c1ab9017096605840ad804b18220c0464d9453192e03dc06e8cab062e32cc26d84d5077e32bc6548fa1011a45ac239d46519450c5e0258c11063610bc1558c9919420bd41ee8c9d1f3e0c5c7bf873281bb012c6089453192e03dc25980e901c603740318013004240ec2649021195e32a4107808d1f4a3e844178c9317ca05a2217c04b18220b7469543bf8096304438b84d520c632aa180d0170d5e056c6588d3b0bb20c041df8caa860303a40258c1128c60bee2178c96853f03a41ab83e7194106d626e8d5d080250dc0c5d24d0df9014e0298ca282c3058464d818b206206d20c5c1611936062c85481b599661744653815b1f0d062e0ad8cb11f1e056c0b08c9b0e2e32ac65885db195e32ac25b842305ba0b6c0ad8cb1009630440098021036a32642dd82f5194a118c64e83ff01165194651916b1f4232840c584288517135430641b5855609c401e943705161d5438241618b8e0c848c1918902c232ac85e946f06a505862e3815b1962462464e802102c232cc19091d1036a329c0258c11062e176c6574161864242a4389835682b7012c608919702b6171c2e081611936126c8c187ad193200f40da8ca70b9232cc03d84d509b61bf46548caf0f52129c6508511283906d6190804b18220a64948416182b6465c01085cb0b9a32cc653832520e1056e0258c1102b601bc64d82b31186056c2f9884c82b7465c0258c11002600840ad82b30572170464d8c991942406c190827b06da0dac259829f17e2329421b8ca718da11cc77d8c9682b7056c65991970096304401081b502c2326a0dac1b502b632cc8cb8021203612cc1808ca70e4e32ac26484cd299632a4657804b1822100c4b387af1fe6023419091750dd603dc14f8c9706e20bec7e84727809630448cb801305ba1c9c64c827b0d062fc465286e7007e1ecc383943686030c848cb8021060106d68cb804b182200840da8c9b09360c848c18c990f5a1c9c6538829053232aa3d6c04b1822500c14f47278096304401e84b321e601ec65486fd09a61ea4657933b290906d60ad8cb3232e012c608802102c30c6c0da901d01d632740b08f251eee1bf43938ca7098a47d2393c04b182201ec01f928b194906d618d91970096) (ReplayFast.packedGroup 6 0x2c3c2718aee875f0254269915e86e713bc13643239b36353c0b78c7486372edc2af8bc886270e6c1fc430d84524fa2180c66106f50bee4a6837a85bb01bc14d42cb988237da14ec615092d0a5e30a809b0f890a2e17582878eea0d7213fc6170c1109d616c93ba84e70b4c306427188fa18320dac0b102123cb20b0c1090161057e35286671dd5055e35186191015048625c821b0f6903661989162818304942f8405381fa1d72025cd6b039a32e201ec4b901ea122c29181b10e761cdc3de870f08de001c04f402d8d564e32010c0ff2171005602c8e1280270a2c318400f820e0bdc8ae400588f2181a001c0050042326ca648053022a32ac0108c9b002609cc649804b1822003c64b81710006032c06380ed063a41d465980770dfa00546234021994209cc649804b1822003c64b817100a603b40108c99007a000c18c8ca3062632740099023071e3252010c0030632328c1868c9f07ba0c4ca4d40138006012c608801319360c3418c83130556327c6518c9d193232841ee94988027003c64b800300a6033c0258c1100424fdc651830f290610c464f400f80a60444002cc9f00060c3c651830d27ee326a001c003001e329c06482731926014c07680d701aa033c0258c11000a326c00984bb096a32cc654840b005a044464b81710ebe476c8458cb0805b000c0028c9b0026137402980d1009618bc08b401384e6324c029804b182232ac8a48115192e207c64f4005801e329c029804b1822001464c80131956452408a8c97193e0ad423a827f088a32c4016936b196500b6029801319560454a574013801e329c0258c11097212ec6578cb30bc610e2002c05301aa003c65391ed196209ec153800502be327a007c2731926014c02584b7098a130c6559149196600b4657400580a603540108115209a32ac65984b70bc6329a001c00319364fdc06040038006001464c827120f2001464c804b182200f40018274800b000c1398c9300a603440258c11002603640b88c972292003c37e82dd194a00143b0875b0f660484045808d193a3f846544121809630440298273192605c464b914905ba329465680ed00c63e940ab843d194e421ca1b40058006014c1398c930096304406c8171192e452400786fd052e012c6088005286d003e060804b182209cc649800300a603b40318f77001e1ed41088f6322e23252007c00f052d036600180c104e6324c06c8121042232540b086fd1eee3d8c8b8416180a603b402593608243000c02980ed0096304403187b50dfa01fa06cc2731926014c076804b1822030c3af400384e6324c02980ed01ae0354067804b1822018c15791db0556327c6588c990222325c0b8820b02421ed437e80d900063e32090c2731926014c0888c970416012c60881710241036602980ed009601e460840c184e6324c651821700a603b4068804b1822004c0608c9b036a022c046800d193a32a413f80d9194a212c64c81611956452408a8c97193e05c40ad41618026022c64e827f011a32a402980d1109632640448c95001a00041398c93009613740b08c9f022e32b414e86fd0e4210f46538287195e0a7e2cc8562853b012c60882b504eb014c076807a82b73ebc7b58bdc81b306d4006800104e6324c10b805301da012c60880d9193e044464b8171230a01e206cc1b50116327400682731926085c029804b182203648a48c9702e23ebca67872881b3056c3d4948104fe014c06a918901b20a720adc04b18221bf48738cb102b646220dac2731926085c02980ed01aa012c60880630f6a3e9437e8fa104ea05840da8c9f194a0b7487382b5196232648f6917d053b329c2e386e684eb014c076804b1822018c6559149022a325c3c78c9e836b09cc64982170096304402980ed01a2033c0098161193e32841b6829b193200f415a85ce82c3014c0258c1102220bea060c2731926328c10b805301da012c60880630182349472482b3193232c409087b51f1a1bf400180788243014c1398c9301da012c608800d1f5e16ec7898ca50e063fda060c2731926328c10b805301da012c6088171192e044464f82af053e000400790790241014e0b08ca70602014c26b922f195d014e18082cb19560584653807100a603046498217042208646518c95195e0244786944e81830b2c655827502c2329c02980c119360c340258c11055e004c010816902d60c6c37e8f77052e0a7400285c711ba101465481b519490c6e0258c1100a6030464d82af0aca01fa180c27502c2329c02980c119360c340258c11055e15941808ca5007e173c4ce808d25a50c0618d8c9d012609d40b08ca700e2014c0608c9b061a012c60882af0aca018c01083011f4a023465484d101d60cac65983230b8e2672191c161194e030464d843f03c2172c658431b84ea014c0608c9b061a012c608856500c6022c7d283018096304402980c1085a326a16ec03f286d0b2e13a8161194e01c402980c119360c340258c110aca018c01084cb05961c5c8cb80eb0656327404582dd1f4a1c0487394a285bb0b2c0b08ca700e2132c010919701d60cc4651832b193a012c60880530182326c1578213041a325464b8f631ed24dc2165ccb302c2329c029844527d909d66568161194e10f465294c70096304401f80c902c2329c02980c119360abc25a943719521bf41f788dc84e7)) (q (ReplayFast.packedGroup 6 0x4d3c92280db01aa3dd40b591bd0232064c75f8e771cb23abc25d8101042e464a0c9c1931f5e085c7594193896e1c940328e831cb63acc0808fc88197032c22a806b0b8e0a940c9836d0e561ecc6ae819f1c0a3b3408583ae86db032c22a827b00d60db408f8ddc86db3de40b590771c09064e22a84411d75047e04891bd025a260a065c0a308aa110408f80cb23120cb46b181590e561ecc75d85c70c0a3572065c4550462054c051819301963c74a6281a481971da42208455023e064c8be86830b8e03fc105823102a6028c028806b06da3dd40b581a506ca358c08d81590e561ecc0658d5d1cb23abc75a84b52325357625b8dd686db0b6c081808106061ab41d08699071234148768d54865b110493041938882115408f80ff0416028c028806b01aa0cb47ba8d6302d6032c08d8ec31d76396c75984bd2325047e22884551d8d032e13d8e13083635746bd8608814711540518127187a3aaa051c06b04f6212c1b68455088211440288e2d1eea05ac8de809101b645f42e380a31d6e3b0425e8e488147028c042809100a23dd40b5819306da37a422a844101fe047c74d40a381b645f42e3808f012201447ba816b06da37a422a844108a2032c7248eb701460b6c3b44e499bae1ebc7898f791bb9375ea5b8ec2814702fc6878eb51bae122c0e690650145047e10584b71f1a047c6ee4e2d84f601ac06791bc86eb049c4c1436d80d60db4401812306ea033c14d436d80d636840c9836d019e383ea16829a82f705ec0918f949bd3063422a8e049b771844271864b0c2e4b0c2ac927c9af3180c43a4d738b6a088c2d54c9f993e1ef2405c6d71b7e16bc40585aa999b333470485c29acf09cc26a911a9acb097408b4c4d989a08241088d72989b31346b34bdf97be084410582171b752f7e5ef8209042635e25efcbdf1ac9378e334813d1f9510c621883989bbf01bc01a9223054d35ee26a924523ce140ca304d5da3121a0c8fb4d59838a140c0974d4581264a0269fc089205134ee5a98567167d34de1bf83811fdd34ae035804f1d95348e2408d229a4b3b2431d8e7e9a47152c2b7854480ef00ec07b817300ed33a61a88e609967022c1858fa49963426c01f900e995f022c0438ce8995b40d48b34cab895a49442544ca989aa479a653c611105532960c182669947138c32745f98cde17e43434a598bfe16fa51ec4d5090927c651e89f114b204dc59d4ca1874a1abc0858f16829f006c012806b029d327e3138606993b51749dd4445888a4a1a64dc13d109d053e0a781a687db0fb44f4813d1399326664c8fb1027204dc59c4c9993de266c09e89d2885b04dc216865d0f05309669c8c25057634c264bc6670cd22c5a64ac6990711324e18c83151c490d868d0836099074d945e9499d84122672640c613276d202e089880a905f1544417458d8412163263fc22f291d31c633a933898cb022c7164c4b81f23192623c2af22d921a625e886889eb1224a5d443989ea10e224dc3850935310625b909a9873135c8284c37822a42aa4acc21f12b10a4e10f829294d303bc534496f8072320a0c0c18112dd0f6e0e583da84970e041254c318d6650625eec68517b918b636b862c8bc707742f14c2da8963a322bec4d30af930461cf941e97cb19a48874be38c264662285c6670a152f76336922097b31544a034bc98a9e48025ddc6070c1a136493f4bb58cca19a45a549ed820a492a186c53d0619267607891769333084461b41e985be30e206ec229024a07a406e49518aa213bc20d84a8918f13742369304917719bc9ca48a3847248da29dc661233a14ec78f45b98b721b8a44dc74d0e4a0562426cf271db91016235840508d1180630091b88e0b0e8c3824849a3120e42298c6110a6120de2a8905e906b4534343442d8cce10b2419c411236520be28c92e28c6f18dc1e948298c261bb2405c4cf01b11fe6309939e8fef04f428647df81363b9c17947c78c46181a3e2c39f0a9e06fc9d347bd8c1a181c19586308f63035c06a94610c611eb6088826a85030b641404157868e055a3c7cde11b0a05c4630478d8cce1f1a39cc73923391dfe11c90268ec31b641cd8eb88ebf19a49fa475b8cd24ba22b2c0690ac91d6611786c90eb21d6c26d81bf0b010d3625b834c8ebb082c120475b873e08023acc54f0aa649922c6c1730b191d5609b813b147d06d613885c3238a015c17c81b48c5b19fc2b9862d0d951cee20d85c48e731b641fc83f71c821b32399cd451a4630b469a881f1a7d1ca6640848b18fd1c9e07a80391bc6404a38ec9990e3a04e409e89d08e3b27b409b8b368e2f041405b47138dbe4462382c38123210bd617a878c8de3164c23184c909091bae25f91428c5f080402a81fe8c1f016c02b82028be30e74169912b08f64c3a2f1c125043a071a2eec0550165176e2ae889a8baf15748bf8526860b183418284d523d117069b28bd88acb4b4426286f08ac70b4c1ce83048a63138c323452f8cd23bd2258d32111ea0ecc094918906fd12762fd888b068e3f6a24dc51d092f19f434f42c18bf6222c7ec82c088eb1aac25843ef8ce22ed45dd83ef0cd61b5c1e286cc88e708d481e445d874a07fa1f7c3ef177510e612e85b288633fec1c8442f8ce219bc5db442d82721f1a1f7c6710cde188c5db43ed87ba294409b8b3287bb04e409d8a34877f) (q (ReplayFast.packedGroup 6 0x384068806f00d622b41ab8c528b7322b42dc85ef125a17ec35b8389125a247c30d86710d0e20643ee881b0fce1f540b5891b105e13ec9ae8f3f124638642938515041603fc0e581a48d6f1adc07080d106ae16e4037806b11a6146472246b78bde24b42fd891f0ce21a1c40c87dd10361f542dc86b71262223c2b889231972219c48d48d38bde0e22433c4ff0ce201c4036806b12a63c8c28a81310822118c2ce81a3189e219a447c5ef125a17ec2dc80e301be15e4417c61b125a247c338868710461ffc93e891510361f5448d8f231e52104426e8f2c8bdf1adc49885b90bde191e28b93de8b73191c49488ad0bee038406885b9125a1adc4988357115a038c48f807100de01b4035802527be4f846bc86030a2e223c433891509ee16fc6218c490c36138c7e68d208c8f16e4328892c8b731adc49885b9125201c4037862325e916e62ac86b7126216e430b8647196e186a323c58300c116e648f866f0bea1a1c41086f710361f542ac85b90c3620bc433891b23f623ba2dcc5310ab62454491847d0c1a246c7918411238a3cb426e86470c26234c17c85c28b6f16dc2dc4cbb80e201b4675482f80e2247c33785f50d0e208437b881b0faa1adc498806b0dae146441789150c22191c26e8cc308c532de36b90c88d6f32dc48f86b7198232e235bccc1125a19b4345881b0faa1acc07180e100e201b435b8cc71976171c30c863119d73af42888db2998f01c403585f308ce330e2088f23123532ee038806d197636c42888eba997717fc4944c63856a318a35bccc1125a19b434588191dbe01c4037869119761ada660c6b301c60384038806f281a145c49486310c323af472585cd0c063b4265dc6171b0624a265cc519071132de3598018992b0b641cb4c3d80d601b40d348278c46209a285c50b06be196c32e92d897bf09ec2df47ab891620323b4c091257d1c969c88d3b168d18862a585048203188467f810119e1188607980f51cc10d863fb813d06c11696247804507fe1b9c8028414886314f42184371810e0234660436d8a72134c207432d873a0e42190c7230f4a105217ac4b50916139c7e780a082a7022c043808d19d500f60a9803d0b790a6e03484c51f45054e13d85ff023f491486b40cb8dae51da051c6630097140c025408184aa154c22e404b8a0200d201ec05100d6465c0408f7501aa45f4341829b285a054c04080511eea03548be868308ae465c035827b08820a6c08c840920c241dc06582f501460dec930811f1bbe0c843108d771ad6366465c8d9f0096082401e40a388ae028c8cb805101023dd406a917d05ea032c0a9868300d6110478e829b01ae034c830907706da0cb493094610a0639d42c0436d88ae0db2196c36502324984a30812d17be16920a9c45700a202047ba80d522fa1104051806b232e1a0c1b880cb02a60a6c08c85e70cc60c84281832d06f611540288f750c42171c78e84410c8a39cc73d8f151d010cb622a84570146020478e80511eea03548be832d06e2032c1b286451cd10dc60288f7501aa45f4341919700d6383a196c06b00a2465c0408f7501aa45f4341829b285a01ac02884570882028c8cb80811eea03548be8683065a47dc14d811908aa171c78e80cb130604b428185e70c461c640a986450f550cb604080511eea0e9c06a917d0d06115c22a8f1d20c2054c1bd876906061ab41d08c94810309ec22b80a301021144922925308aa349422a83708103115c035919701020cb4341844124c21c940cc837b0c4a03623d5cd911b9639cc73d90251d011c96028827b00d6465c1968683082e0a4408f8d2b256217861b291e48b4b19146b486451b2634746ba8cb71b1e072c01e43718c8a18e4742432da32e09ec03581632379069644d823e8197032c8cb845508a2014483b8f1d1eea418407681a505ea36ac1968bdf1c0205640b68cc30e4a1d3411f8eb107a239fa196c45508a20d9475142f58d0601ac9e8829a834b11446af40cba32e014413d806b237a04b40658f7501aa260c8be40cb84f601ac8cb91bd025a032c22a8451034a066475141a5987a06920c9ca7b06862a62065d19704f601ac17a40a388a2032c05181931b590bd609491bc832711441b58ea681470cb4197827b248a171c2f082f506da110405180cb032612dc028806b082e106c1b880931bbe047ca5e8d271b5236546b894b702021eac38585a519760be46c445a58082073c8a24371882e09ec19692450b8e0bd41b684410146032c0c984b71aba024404783711a4e36a46ca8d8b1ae232eca5b810100820b7c0e785a50f550dc6028802b04f649142e38fbb06e20daca3085050a42395c6858ded1cfa39ac07f8315198d342e080830b1d42331e0478085012212dc03494b70f563e843db8fa510d2122c6858213198d3576196827b248a0bd41b684410196064c028806b237a4f4420b92450b8e0cbc25b80691b5236546c58ddf023e0234a5b8101061635c47d08fa5040e36d410984db0b021b246d1432d85ea032c028827b00d60cb415380db01aa3dd48de81631b2a18f46db436d86420cb486b432180a201ac13d8e13083635ea17ac05108aa032c17a8e051f7636c217ac0a3046209ec78e82f5064201ac92f83812562058c425860c8327369c1b58e9a819711542288ec708aa110413d805100d6032c9299189054e) (ReplayFast.packedGroup 6 0xed61da8390929315442da493d8c4a189c07549318c4a47ac2688606925b1a0479591c883af075c29547398d020e0439c49298d5a1b32491c67f0c461b4a48fc1cf1059246e48d891f0916122467c491f9d22123c67e406f80de307c244848f1839246e67f8e9f091a3a4a48ac39f078a50246dc92a4901f154c4074911820e02da00cc0191a891da600c876881470064051404b8032012a485c0191775241600c8c9c8e73006439c4275803209d21d7c019075d23ee00c8f92802b006400a48ef80322fc2425c019109501d600c807481b3006406c42d180320b42476c01922590d2e00c834a91cb0064a3946c780321b1a469c0191c81233600c8c10848b006412248c98032384a1dac0190769230e00c94049173006497f48b5803246f2458c019238d22b600c901c915300648b0489f8032444a44dc01922a5224e00c9164911f006487f42498032092243ec0191e1903ae00c80ea89db00642764035803200d243bc559262d21ce11c907e90df08e4646486ba55a47ea422c39d1089219e11a83d6909b156c4264861835a44ca429c2390c22448a422c2d326e9203e00c86d72829202e2718611202119568c5865526c5092e07280d306a6092a3eec3a7229d1ca673a85930f8d02e605c91bb00ae170a37cc01928e630dc5fc46e5a8ae3f9235bc54b25f9197e26d857e8ca300645e49197036a09c421082d90145186e00c804b10a600d22dcc0190ae2224c40584128a13188c88d44138ae2261a1fccf4728d90d3e83f93db19010c1e186860682b70b1c13f4155901e14c20a6c3bd24a9038605391a881bf1a9477640d181f2056a064c2a3282501c6a1f816880df1ca460d406d87fe104a035c6df04be0fe2030d27d0a62156430b92f8804b3c4c6f3401980c2006436f91190032037c0128deb2641009e35286888037145c7a640198036006406486030711006e013801b00da01c4037806b01a203841a7829118a9038e2af92b680db01bc035807101c203441ab80e3003203242dc806d068e0e240a68c49241605520a6c01901be0344135898504c5038e030801901920c1c071887d27be0e22071c5b900e20064183834701c203441ab80e30ca2053443943078192006486341a1896e10a2040c521090901c6030808100e2145c46440e380320e240644071810201c430188c880e30204464807100d6119c20d846901a2038c27b81978cfa210a040c0c90d0a00641c4404783fe45ec0fd40198342006434080e1032e038c02385190c62020446188cd11724ae430c8cba810302040d080190cd616e444588250f3e206c3c08681008e146407080d106ae01b40358911191a08c40d1813106c60a0c144925711d902060d080190cd616e444588250f3e206c3c080c9008e146407080d106ae0da40cb806d00d6006c0408905191a08c40d1813106c60a0c14488e523ca0e7495181e5060d06860648019008e14643408197070a23244c089890103065c2dc80e101a20d1c1ab814c8033020400c819701920e144c085b900de01b41bf83a70cbe22544c44019810200642f981970b7201b4035861b120a0d1c0d086b7103620943cf8c8d04621e0428446b78d0e19c44ab461b8b7202041a385f9104a1e7c037806d1ffa0f4a284c35d06be0a0c09881a308a6170a040c0190be6065c06483851192230c337868710361f5445a80610a3222e427d850900da01ac098923d04aa068a00cc019266603241c288c9115201c403580610a32119c20d88b1005318445f240198b7e0a0c00d80270522186c06483850cc616f42088949121600a4012895d0a0a1adc3ed878906c604c409e865f113e00640df80808d6f3c8c4a4461b80de01b47fe85b9032e186c48285f9104a1e7c1e983470b71186e2dc83470b720f4c3cb87810b720384068806f00d617ec1ab8c6f1c560684155835c8bdf185c88d41a180de01b432b9262817b02f403c414f8df23c8a0a6c0e301c21acc30c86311d0903260a680c910d6068403040c9a42e03240a7890a834314642f7414f81920534036806b029e08c443081a111f604c4898414f80da01bc1bb83a7019216e489088fa819316e490b814d029e018409f813d026201bc03685830c36146443b886f0ce23b7427d88250f3e1b942ac87dd111e03244bc8d84819301e4381874f108a219c06482410d6e0f52447c0f701f23f9a433c0790e061c043a7916b07aa20be10782408fbb01c4036806b1876144463946e59dba20943cf88190fba19c42c185150d6e0f541e9820b01fa226c120461b8b0630f443b861b10dd1ade037806d2459186e036806b0ce23b746ce8c77104a1e7c30d820b01ee3634120461b80de01b40358fe707aa0ccc1d38c2c829f472c0a745ef80da01ac2f7414f8b72485c0a6861b0cce01b4035802510ee06a40d3814f046238840e48c77181a3404174882c8bdf17bc0d4461ba39621dc28c8060829b485c2dc807100da01ac012801b02d6186c0a6946b18561b942cc86b71216257409d8d1f1a9a14446a946b7a68201ac036801b02d600940a68c2b046201bc417461b82d616e4037806d00d6009400d861b029a30ac11886b7127920be47d86b786ee3b741d38fc68c37485c4a445ef84aa053a2dcc5b90bde485c49645ef8bde24a42dc806f00da22b42fc88191dbe0ddc32f83a722ce24c22f7c5ff0b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a41744305860a1822299c6a3207913660318f7c8997018c45e4275812609d2235c48b0e4d114607e94948043083c0104427a47223b2168d15705a10f869558a3687b320943cf88210dee0d0c74b8c8087930f241e3889a86b3108c73742fd85fa0d621daca7306862a3a1d0ca7320fe2a3a18dc6df04be2f620d4c1ab024606a2166c1c319ee15120e0c39d07220e4c16681c101d50c0e18d855d259d0c061cd83b485ff10dc2bc42a78f822dd2152c30305fd0a8e33686b8830f19540c1c6590a0d0366304860d0c521212023c0d9008e0ef41d3886d05060f8418082a312ba19045f2417da1fa3d6491d404787c20c0406c86810be6011ca2e8cb7054a058c153837e808f0f84436842701b21a0434285f321fa3d647f4829104f6198c1bc837f0a0a0e841c49449030e05940c1817d287a09c462485330a7e011c1ec43a18d020de469b91c884c30d2c13083a107f5109e2f9945087c3465c06c886d0996017c97886810be60f84a2e80a30e510f868cb80d910da132c2f9868121fa0b74633437580ae016c102432f87421ce2180c5fb0bc10a962fd83e126821362151c5fb08d509762a986df1e5d0936009860881b317ec06c8bdd10da0a0c1f085e10be616f4208868b10361e043ea835d0cba141a06cc86d232e17cc15180d90d0a09341c486df04ba24144c1812d264109768d9841700be1a0c87e829117be03242f6843b087a432c3108505287a14e42d5424d8d0621b48d9805f232e036412680a3116a0a442f98c9d236609748cb84110d060a8c2f98983285a510409582a506f60884276832f28d611a44d989a713560c04211866d0ace35fa197c5a90b4644a212ec4110d06260ca16812b06f630ac1d389b3134e26ac18092490ace20e43e9424d8d0617cc5ef8ec481b3465c8d9886d00be17cc3418c9d0546146412e842728ba24140518375049a036493085ed08d20cbc47243758a321a0c64e83751909036638c8683232e17cc21b843b1eaa03ac15280d90bd1109e436825d0546465c8d9805f0d0617cc1488bdf019211442f68617084610ec86584f901b2156421340d98a3210e42d6818301b20dfa213cb9d22122ae212ec2a30a32465c2f9825d18de241212ed1972366105c02f92f10d0617cc1488bdf019211442f68379287a10ec865825d090a14e42d942a38bf60a8c21345e18bea2a1a0b3c36f02ce01c226cc5f5135d11ae2fa8a96884f2f742fa8ac715822ad4351863287c317d455643d98bf617d450b437d81aa03a427b43018bf626a2151c6830be6132c1be8427232e132c20f841706021a1428f85f308d20a8c34185e91d8a260c1c483cf07b2517448280a302324334095812d06fe0f7c1f043d98d061a1428f84171d8a0e242f985bf08d210dc4c192f1287a43f424285330a7e11ac1ec8f3302d2087c0698c0f230225f42fd8a108547109c34283010a3e17cc234928325e21a0c265841f232e0a8c05184458b26181a180c4cb0d0617cc180837d993a16fa180d19725e217cc180912b12090c062f98683060217a431384cb083e465c20b886d050617b48658617087a10dc20892f1287a3fa424285390a7e0df41c084d9074e0d9c77085e1046209142228a4c8bc3068c2fd81311562472c54544d98996107c20b830110da3fa42f986830bda10dc978943d090a17a4865853f07310df62f98683060217a431384cb084e465c2f690cb087a10dc2e3837d1a8242dc0768c771d4637447548e391ca6022410a84b9056647f2180d1970996107c21392f10d0617cc15180a3060211a42c992830c0d0c06265841f232e105c15180350be610f49308617130604b426c85bf0506178434184cb083e105c8cb8035285a260c97880a302c64ac41808231074e1ec4770884d22b617ec545484d96ea2df44268b808f630d6c129855689b3132c20f82a3052221b21f0c577183e380c6ed8d611b5e322c0e58fd487b30f641f044cb8be616f2228c68317be032426c85ec888b3b848ad8a48884f1a0c8cb85f3099621fca2e85bf0b7a0a3c22892f1120a111420b844d22f213dc93085ed01463e4406981130f623ed4093812b025a321460f8c3f1d02109c15d8c8a8997132c267926090ff1a0c2f985bf0b7a111420f887f0bd932e65ac861515b5109e68b8c8b1b5e109c6ed4c49a32e17cc202846901ae312265bd1970be622d42de4a119422283c504911f13190a9e153924523853276220803d0bd931be0b1868306fa00f41ba81a6949b2cec0a78b4494932dac524931b164528a651486151499285e5438a17263e2ab2181d31d060515d663b8d5102e637da1e6c681079a15d43674c1182623042627c13d0f1930466088e4298932374485454b8a961ac2621c3010cc5303e12383a30a9e06e431780b5181d11aea19892708d530f606993b098771a0c1bc837b054a059c8194c37a22e20f20c3c379030e0dfa616c3cb01d5307e7858c3f1ebd30761e083c301d505c66cd817118e9306e84c82f29823449c8db4bf1a392136c93a4bbb87664bbc990414d8702053212ec25d01b11f7e30a87de8b73152c2dc431387660c4a38cc719087126263088e46930f0e7c4c2d377078a26064a6837e92f30a8ca2f4739877a1ce2319c55f0cca18ca4aed15907a5012e13e804a8c67211c400863f0c664e1a4abc4fb027a4b9a4a9c1250291) (ReplayFast.packedGroup 6 0xc4a17ac65710121e049c24187812202542a24167873e4dd20aac61115e1036652c80d908f6055206cc5c3109a059c1a885bf08a622f42088187008e1a3417a80d92312216217ac84d26fa05520b1c9810725050e1cf812f8376050c0b18ee3025d0a8607a82f4830f05540b3868506d6061c34085c3232e16fc229844f071216e44078ec5064e03620c3c16702aa011c34688250f3e206c3ea85c30822199423d818704620da415081830741061e0aa80470d1a206c3ea85c30822061a1b5c5c30b7e05542a9825506d61b5c2da436b82aa170c12a804708221a3440d87d5030f0da4346881b0faa207433281870e322ab21b4c47b0a6106a6332818310361a1c329911483071f540c141558fee05520d1c50d24920f740b2c3ed132d05560b386850b7e465c2e180b903520554133814b17e21a0445e8453089e0d441c481170cc60f14340837b0da618a4112897d18ee15d44c6415586d206a405c85c3232e16fc0b38bf10d0222f422783510cc613e4369861702ca462408f802f199a059c1a884530822011c0d181ab046231dc0aa41a382ce0d44669804706d61a340d1881b104a08c43ea879f02aa141c6858ada82cb1a046a0837f194a059408b86288da7181c1b686d2835306a41b4c3c517e106a6342816703520e245f88681079a01c41bd41a9817222f42df85c3089e059c1a88d65232e114c20880471a420e9c1e283c1183a09348c4838f1a2e348c0d4823117ba1a1c40d8819104a20743c087d51dbe1e7c1ea8a711972291494e8acc8353058c0d481a306d250b2690c0b9117a16fc2e1844f02ce0d446b2919717e20f3436b862923c529c63328801256a1a945388d2097e3170c426c41102ce011c150884c884f23d49909189084d22f62e184570b7d109e976837687fb19947ab416782ce11ec3fb81678b86059c8cb83b311ea0b6455d41678b86107c20b8a5907fa059ca2b901906a6109c45e8f192391109e1cd842682cf0e6c0b385c30b7e115c22983fd1a6e155c35886d917e134de2e1841f082e109e1d988f505b2109a0b3c39b07fa059c2ab8a590b7e170c20880471a8a1ac401786d9023e1a3433f8d3682cf0e040b3839b1a89059e0a581671ab135162e1919714b2331c68b4bf18b8610440238c771a6e1a3254fc93d0c11216642c8a9e84c31b7c1de927517e20f34130862887fb09741fe87f79426170a1fec39b0fee1b7c35883b3062621fc1fe47f78dbe170c2df87f70d5e0fa42dac4530b691fde2a580470b86097420885bf264224b452c8cc70cfe1fda69dd2b515152aee20f841711992a7e40d87d5153e124c5559249157534de642881d10361f543328aac8a631844298467f917a114c22b901910b1124e41086f710361efc24941ab88ae114c0d581a91c11061e0c392b51675104e31686230cfe1f1c20991e6994718446514d2b8dee328a576c6110c262bb2566c6110c262b3263bce1f18ee0ad47314d2789b6181a692c47d04e50c161ce82d30609284e88580590ac52136346881b0faa321442647f78cca1a3440d881d0faa2ab450987f70c2629ca690ce47157d1fde92487f71505284e5099249141d21360c3884c953f2a749248a9e9a3f194c93c4ae988fa30cc3de895d099e32aa0c1c183100114c657386131e462ba2249c4930a62347623686170c0d345e14088b49a173f5c9e083d6998f46249dc42a18b7e114c22b835110b2462408f82a1049929c65be8fd71619152e36f854a8327331c0c9415599a629e40aa8a709a032864551809b14f533de27189a4998f0d1c6634cf188f203aa675c2ed27fe4e72647c613191d18ae30793a68c5318ac31480ea85fb015c17e42ff8cfe473c36685e7045e0bfa573c6130c222b9a663c34115c5330e1638cc188da18323bfc3470efd32ee23e854d0a8a1afc6194cb7890a181a647c3411069322e309861115dd26e63098611137105560aa9284990b184c3088a7099070d1c7f34c6f8c264f1a631d323095d316e21085c281b30364203860c989350b401a4c2b8c52181a40fce071c96323c6d9881f1d09307e204923a9137226c1c94a278476289a607c0471f852f4626d87bc8c8319042544a27846a289a54bca9717a208ec5334bd78d461a945e94aad8dda061c5564bd193be2a5c523434f846a0d3a5cec09b05dd2e0635685b096ff453c4ef4a87950e266a563c5190d5e1ab47b045b5889e16d2560c1bf0a9e1404241854692bb035406b86308df71a8c37d430386062572556c6a30d4a2ea2219c40b08661ef254bc237046a2dfa543ca010472277a526c6db0d3929269a6878c942f039c3de4a119b1208024c9d3930a850c0e1818bd10ab62f124aec30317ad17069b285c11906156c5e348ed813647fa45ed1e70f79226e4a683769107220c2e585cd1d39220e71985c91c7d21fe088946890b321fc42c8c5b055e385a43fce2918c63832170ce0b19b20b84712484da56a2ac241cd00904c91ec62e885a48eab00ec01c80028e5303dc12145b98d0216e2393c2490c5d1c6609a91a68d73138c3088531250a49f432788830622083c7b846558a324bc420d895109de0dcc46e86f308c5190646e84628c4f08dc570462186822b722f0c9930eaa275a1f0d32b07c1070601581c083d303bc0f4434d81ee0d321e6c6d707990dc6044837083e306440f8814a85d3)) (q (ReplayFast.packedGroup 6 0x4c841d98dfd001e00b44a686b10e260f9c1f8806b0aae092e1ba82908357316c6a6406b80d60a4402d80510a3e3264399406b8b7e170c28f8c990296115c399402d87660e6c44d400f864e23d416b9205076e0ecc1cd838104961ac4258800f10a20fd4213825b090203aa007d3210736481439c83b3070201ac1db88f50962496c1b482d9193a0ddc6fe800f10fe06aca00802d0b8205fc75441ab91ea0b5c1db92052032092ca4e83b307360b641b48c9d070221fc199873900d637f40b58327058e109c5748c8b03560a0c96083f7062e3ba458a8ad7057e2c3a18bc6a3062e2d5a0d5c3f718b206ac2e144b187660e6c47a82d906d232741c08d41240a1ce419383b7101e1ef42a0901910a2109a1b4c8f5076e4c841d9868306d212c41c0885917761c140dd885104a6003c0168c1f1fc6170a258c4b1076e1a0c1d9839b0c0e50f42ec816289634c843418663025a4c8c1b4850487f70d047744369a6420da429f898287ef2b0c4238ac886d31a0c99081c503864d541db86070bb250f2193c3b7064e50041b493210a6e071429a86ab07660e6c4c186070f7a257480c83f707f60e0447c432787360ecc99083b70d5623d416c920509621c140f183fb20321aac8ee85571eb20a44242805f2366327419387bc8aaf2aec2e144b1a6420edc1cd83b30d5619fc0e38edb130612c487e85c3083615d42ab467fa0164b2a2bac683073623d416c8c9d0d020edc99083b31bfa097438986df0a963b9421383810aea29242df867f0b85292687e8bf7142e37aa2bac575190a303c64c8a4888672374219943c87470e8c36c8eee9abb08bc44f4d598c264f2a6a9c39f078a4dd462d82d91a9b4e8c466452d8c2e1ad4303846d0a5928e635493430d11284e1ce8d2505a6446c1398391210a44cc51c8edb13050c1623d82d30b860c141388a129a8b08eca154d378f021f5469b4d4387020e6c6634d3786be19749a34cc7998e058a691c3a711c10bd63098c8f05ea4f2a4a3d14f128e3ba2618c5fb191d24a69ba83c512512fde7ac90fd26be12125eec28f051a00d2426c67d07111d563aa8078908303dc03f434980d2023425e8fa481fb03f41719047046a0d223e1c3ff082908161028201024a249a38bc5170f851b2e1b591b287fb1a8c1fe457b8a9a3494574451397ba056c77444e98dae2f22166c39f0a9e11f470d82cd0af62132255cbf70e2e2f9a212ced718623b4a190c41b0b864bc43de860d0c0e035c27486cb0956015c912415989f619cc2af8c71125a503c41e883f10821f543f087ff1e7e144c2c4804902b210941904d218abe13ec638940f107a21043ea87ff279e3cfa637c6131dd230c46374d1f8cd23f2a68bc48f1dee1b9a079c0f31965317e25a84891075130e39087a90a22130c62f92309a1f0d041a389b69523088411193068c6350a44ae92c90c6118863108a7506862a42310c3470c4133ae19f8cea9a171eb40728fd099e34c8c2424a4d8cfa2932669c06300d231ca10ec4c7098a3a62101c6ad0d5600b4101821d11f93336267863099771a041de83789327153c4c94cb99c66130c71d4cab93e2186438e4a4997ae29245574ca5933e0d0c4d144338bfe23742198d430c0d327e9a792451e7532768c4934f072131de07c90f698870a342e14c378d46504494b863526a1308e89a8f4110c902be0578c22986317cc9994abf8d4a156c40548c78ab6231a4abc61315ad211e35192c1156e2a8c2af880a862f0c5c4ab42bf8d46204c37b82bf160a2f0c2fb8abe857f1a8c4008c310abe241c5898bb1051213ec89c813d108e0afa463c4fd0d4a4d1480880df0822231a616c61718661b4a5e8c6130bee18645e84bf18c06126a5eec61317a346349e544958abe09ee2c384950d21047e13d811e978f19f4017811f28811c962ac90e10e492bc630989ba85f70bec1c942bf90021aa48c58779057d2afe1a093b4955b2ec409e8a6a8ec73f7496693e4884f109c3418bba862f50045eb42bf90121d8c1a087f90c9e0bcc68a90b30e1a0c5c15f49578d46196c5e38bb312ae29b2538cafb027a28aa2ebc4fd0bad29160e882f2932f19f46214361934e26341b089a0930f27bc5d6823714ad13ae4a6899288f3035c23c84eb1955260633e8ec492fb1a8c90e492d986e31c2483c6770c32241a0b0c05702c1241e2af86fa917b449423e880e90d725cc4e7927d138d0d561aa8efd1f3102b6056841d06e521661d9837884ab154c12a903e825f0e7c2aa812e815f02bc1d28555120e1ae4100484d9e12181c30680a70031203e5e886068c371fdc1cf861a8fef15541cf87f70d6104be0a2812f0cbd1fde0df8cba89e313c47a9471988f2181c365c479099e4c12219c43508651ae609294328cbf496430482d9006905160a293f88c67182430382d719e1186e2aa847d1866386c166865e8ba3208c3ff88210dee206c3df91370d7116e62dc88cc8ac733842e88d0e87930e7416985630152023c1c89311079218a423c860a8b730b641c842ff8c460bfa2dac6df07363b922bac6a30d4a2afa2b9c2c70c1914c636b83cd0d0218a436591e30ae630b2286c6650f2e1e6468f8800889f23847a7925687db1a8c37643dd827621aa1d0c6750c650dee35293c486d7115c64e4369925a4c82193c681130d061e0c3861a81d303a464f43138702) (ReplayFast.packedGroup 6 0x19fe1c78dc28cd7311c4b740778666040c0828c611bc219ac71e8c53189601dc0b5878f212a34f2335c0fd1c6e10fc27a8e308bb303f471b80ed09ce122c2448cd91c62041c2ec8e26801703f471b8e3b001633640818107020a3184713866b0c8a01ec71e8e35087e317c718466b98c2018c6f080fd1c6e12e407687c90c97028469f816b0f1e17064a68dc28143018c3e687c90e020084000807880f703f471b863d0c8a38fc6e38e3c801703f471b8e3b097203b4043800b1b0a019410c87b50b81002e04380fd1c6e38ec25c80ed01ae0354067800b1bc2042ca5f8c611c4e018c01c807b1a7e04846e18e2f014241ec2478e310bb3191421f8e3c8143318401c8e2701fa38dc0768c470c1629a437f870b0bb20282305c16b129901ee01c80fd1c6e03b437e87c900f6139c62385d9891e10fc718444b98c200e40318e27010e03f471b84b901da122c15084e705be1f247128d3f0242370c1c78e2e8017021c07e8e371c7612e411885d90f420084005844b1c6a122c238444b80c6318407e88dd0892112c2d68e3d1e06011c4bb45d981fa38dc07685c18f92155e273848f066f38c4183c43d1c71062669e83371c69043e0c48d848213181471285bb12ea382a07ec0ed0212043c66c8c6100720c1c03c80fd1c710cde0e481cd1b860494920423f8c0a389207ec30701fa38fc0878c61022637840848cd9022a389c26e80ed0aea08fc69e84430aad08fe381874f0dfe1c2c37e80631802300c0e890eb1bfe090411f81e9066e38943029011010638d22bac20f041a38ec63f8e2e8aaf38cc381874f060e03f471f810f18c2018c0898de10212336408a8e2701da034c2ab84bd197238d42ca8c7f061a38bc6e183d12175155e37e808708a238bc63f8e3b0986361429ac17f20010c1e0878c610226378406984c081fb043c630810919b200e40898de101da03f471d830700f213160b5878f02e63fc469e4307898e38cc26280fd1c7604547138311021e3184031810919b2021c0898de101da1bf418387b50412370a263c4431c7103f60898de1041e042466c810f18c2131c08a8e271c7203f4718806323c21c0487384591c79142e6308de109b329a4260c16b0f1e10ee0b98534860f1bfc38586fd01fa38c408a8e270622043c63080630212336401c808702263784076830708a21ed4717820b1b0a02842468e35070e07240f4843a8143028416f843b871e3892183c0d301aa033c26284c11c6638d48ea853d11863c6207ece39087638cc26281151c4e0c4430b810f18c2018c0848cd90072021c0898de101da034c18391e10e0203f428584d900ee14de0b5878f0a6b400469e450b8b76311a07ec08718c2018c3da877b0e2a1c2c01c8e2718d2382c07e84d8860f044c6f0820f041238ec6e18595060d13a690f8d3c896327ac11c899488433d6487e850486ff1a04983837f08423fba23ac39f037e390c1cb83a7058e33aa210c67d284d09c6146828f014502ae0558421095d061e98c81b504e20b64210818688af283c5408137134d109623d8a12826b2d542128845084a04d422b861114262e5a22bcbdb0d4604d45568a6b07e22ec2213c1ad23c90a96a2b82a4884b04d45358b1317622d54556835f07ef184c1f8c3f525ca378a1afc6590cb6469209ac00f07e22f541cf8b8308f62c4c3098343026a182430b835f172e138c32588110f3e0f4c1d3839086bf04d430483f1073e003c8ee86e10d820e4209acbb1058e2d54334847b1626184c1f88bd5026a2e5c30d83f6826b2d5423d8b130c26003c5c183f117aa138c21287850f362fd483f86a50cb608c45e7813506bd10960fe86f708491016932857d0c150fde5e788c717850fc65aa83f10c260fda1f8c405074e0e7c2198bdb072606b42138bcf0d4a19a44158f3726ce0fc429344338aa60e7c82f4427874e390a202c427179e101435184e917b5109e35284058cd2003c5c1914f07ef11ec58943f58cce142a1f8c56717850f9e2ae91c11a3a1bea1d9c2890ff10e0607b8f7286fb3d642e1436f95462cb41448aee86d3157c8068c70864f14f41dd43178802123437593fb013d0afe0ca943284b70df42024257963a0d0c56a421d8116428a035c5210aed00de5388ad6805b095c075400f801e011c1cd88f505b20da464e8327076e1ac436c802d0cc219ac343843310421d940359401117a02e406c829100b6017c028803704a60a0c10e4253901e150210ed321038650041cd86b10db21c4c47a82d7240a0ecc1e7860524b6120407580ed04a6226c0b5825b07ea0ccc08a821d1a92352c9598d4f0006123c5ca421d857e08747478dfb18fa341c10d81d11b2d087615f821d06de0c5c6f08df11bde1ec46fa4317841e074418b436f99b233ec60c944319f10c5e11f8d970e9a31cc63082c523e10afe7528d031d2a31e46fc81d12165094e1cd86b10db21c4c6fe838107ce0fc41b7851f103e32ac399406b84a64b1412988f505b20c9c1b4839b0d621b643898577193a0b5c1db932107663fac148805b00be014403584af0b7a11d421392ed0c0a11643638381187e3d7c6b08cab1d9d094e47a82d9064e0da4007839b0d621b6464e83b72642036487e806b038e2fdc50b406b87660e6c12583f104a6226a016c39b193a0ecc6a18858801f0e6c47a82d906d232741939205076e))) (q (q (ReplayFast.packedGroup 6 0x1ea471d8c410a22067e1498d848313117c71c410d82d603f2079c4bb097238fc4698e3a81db05ac00580ed18c203cc6c2816d202a34f207ec00b1ee903ce0b5894d01da31840b5800b01e603f471c4107801603f685784551c62370c69e81cb1fde38ec22d84491c6e32e407f858501a6418466c40f381da3184005880281db01cc1188e3901e605cc69e878f02d603b407e814b045607240738dc31c76048c07b94331c6200fc6a08379261619f498090d50a3e33641b98317090a38d207ec07304621302076c0730462182c3c740d5860e38ca069c48f27fa3452067ce39018f1124719407b98c2008622a8e38802716346e14011896a38d2005ce390016043471380fd1c6e191422f8e3c8017041c66c80fd1c6e0044719800b01ae03540678c6101a637844548e27002601ec06380211bc200e41ff818914d205ac07682790e1903b606780d701aa22a42cc803901da027c0e482670ec241420c4c03921c5031e7138e0b018e3f7c90740138016041c06780d701aa004471980d31bc222a47138487020e336407e8e370016122c71a836d01aa191431e8e3d1c7e18142ea86630d86004a069ccd918c200e407e8e37096e03b46018231033e03cc38687350e9a1ee43e6806d1c62034c273899d090e122c085cdc317e638d2069c0fd1c6e160c78c852101a6122c71a853d1b86073410481b281a703b4069921f013e21a40c4406d94d21bfc3d286fd0f5200e424790d91882487c03686132271041e005801102060414079810b1c62041c71380fd1c6e19142298e3c821704146f081071c4e040c63080fd1c6e38cc25b806901da00fc63680790b8e1bf438087a10c7a38fc8488e2f041a524c27a843b1c4903ce6f084c518c1004607e8e37088e38f40088cd9020e020e3228e268023035c00584471c7a10f471880fd1c6e123c0418e270222043463080f30c7238fc008840d0d86166a008ce3101fa38dc2478097001603b486585df002238d425a84e70b0630f4364837881e737843e687cb0e021c2c21f84e8802314e41b6826d1e31002e07e8e371c76002c2c28de11c72044471380111c66020e223807b81fa38dc3228e3c802303f471b8e3b09c6004471a80d301aa035c07e8e370b0a37844478cd90222389c04182df00f5020e06980d501ae03f471b85851bc2223c66c810b18c200e403181111c4e12e4076880d0e1a3e84380866b12de031c19d87570ac23104010c5bb1c61004607e8e370b0a37840888e2701a6035406b888f19b2042c63084b90806122c00887ab0e1a1c247d087a1094e156c237401181fa38dc24584710f721c041a0896e801703f471b8e3b0972002c719801119b200846f0810b022231847138039010638d4245844b05420cd483d4083821631840888e27010603f471b84b901da03cc27387cb0e16203416f823e81e70444713810b18c2021c03480fd1c6e12e407680d3091e18147188e25061603cc3b58f9d0eda1c0438a91d714d208546c2816b28fe370a079c2df061601a4164897504de382c42582f901e6085410c8dc30252361217cc7010b7619aa084c1791b090086041808700d203f471b84b901da083c17c80211f4a1c543e4819f1f3a139c630848b091e043471a8e311c4e19140848e3c85f3020c07e8e3709720be4630810d1c4e0c3c1858e2f1c4a11443e587b70c0a38d4201848b0dd619fa228c0fd1c6e03b4273848b0877181471a42f9841e020c30b80fd1c6e12e407680d71802300c0cf87cd0fe6139c243848b0922123c71a8e3123ce18142908c930ada502c2b5419f80e608c4069843a810703f471b84b901da020c71a84030916139c87887ca810738fc0418e27021a0444034819f05f110ee38084d8833f020c71381111bc2083c0868c6101fa38dc25c80ed01ae187430f8d171c62067c3e687f309ce15b4243852123cd067e0698fa10e02067c5348d8502d610ea17ccde1010e03f471b80d300421bf4285408381fa18f471b4011801638cc71d80fd1c6e041c71380110106090e31e8e3e810738d40818c6101fa38dc71d8243010638c2121cc5f0f961edc27a40838c1a38d40828de1020e389c0818c6101fa38dc04180c705f216eca1e40c798c231a4a388e0a8107100c046820f00d203f471b84b901da034c37e87030f52020c228874f202610a471785c70a220cf44ae8d8504861b14038c16b00e101ee31e853680ef181471f4011820a378410781071c4e01a407e8e37097203b403b86450c7a38f471f86051c4a0c2c65980111f4201ea008c1071c4e01a4076801107fe1c547188f9d021101ee07e8e37020e389c31e8e3f097203b42738487020a3784107810318c2035c40b85c70c0a257471286b318ca1fd42b68521081e1d0a03bc1051bc2040c630806901fa38dc25c80ed0f92192c08385d8801738ec00580771c6a031c66c810700f6389a063ce3b001601dc71a80c718c204342ecce2706220c2c29bc23f1c7d031e03b8e35018e03b403d8e270222378429b8d3d02e607442abd09314d114de07e8e37097203b421f87070f26155a21fc07301a610fc534407781fa38dc25c80d30bb21f343e587010f6e1c2c03b8e27020e04440868cd91bc23184245921f0a6e29a221fc16b20021e3a03bc0fd1c6e0c3c1858e2f1c4a01dc66c86c11c6210fc335844188823182360d25d0a46) (ReplayFast.packedGroup 6 0x8a471a806d0e0229a403f8cd918a631640f28fa680db465c0058349061203ac26d8042804b00040bf8d850322378471b819518c20d342888e3b003a002c6018e311ffe1bf437f87210e1601b466c8ff91b86079406e830d09521772000ce37001600940f98001029501760058487091e177466c4001803a000471880731bc207248598cd903ca370c044820903e900066f0805d00023fb46c24001887a38cc25b845519a6318422980ff003a082c1a685110a3e38ec43881270e0629a403c807f19b200046298c59019a0c247e241278aee148410581c90e6e30a435c8dc280bb10f471984b708aa334c630845300ba378407f800b0292254c08c81270246370c6268d8501120d34288851f1c7621c42bb852104c61cdc0d881cd19b243e425090fa84c7318400e8703019a0c24534807f19b2314c127cfc518b1009671b801d0016093c718805d08aa10f46308e3304c641540a48f011c7604646c28511004a48c2131ce3718c203ec719801d039207bc0ee8cd91b8600e453486fd0dfe1cc4385809f228e121c71a94331fda04646c28211098606c45f08e3a849f093c0c68c60849f052c00e81c903de42cc66c41f581fe00740058c6100c600fc7ff8d970dfa1c0c1e7874f048213843da8309067a0d5c71341f3a02a31820d9c00b036507c600e85771ebe38ea0d9c4c909ed03e626684f681db26646e1402ba05629a200ece39005633640d98c6101de018c043801d1c6e03b46f0816b0016169c07c826520aa081c110821f1c7638bc6c284590886113471e8e33197238c428883ff08523e843d98fa50e0e0c3c649896f1c4e1d9c52a40f9803a38dc2268e31088638cc1ff84591c7a465c0e480ed1bc2169c0158cd903663184077808702d6002c0f9866b12de389c52a8d0b214e03e43b382471c5e370c649807503ba078c71f8d3d0aca05bc10d8d8503e238ea0f9c02b19b206cc630803901de007471b800b0dfa1bfc3d4870b12ce027c71f8487099e13da07cd1971c6600ac66c81b318c203bc043801d1c6e03b46f0816b1a16429c1238e2f00ea084c71f8883063a0a6a06dc18d1bc100ae00e8e370056023e0b48c608057007471b808f093e38d424380db01da378401581df1b8607bc69e811d03ea07240b5816f1b0a38e44ac826f03e20d6c8618e3b1c5e389c25f8523061e03e4374408f82d603b46f0802b03ea07bc69e81b318c205bc6c28e3901b6007471b895903e238ec221821f011e116471e81f300ea0f8c1f982fd1c7e1b4444192a71c5e316481741f3803a38dc0768de1005607bc69e81b318c238e42218e33089a38c41ff84591c7a05ac0fa816f1b0a036c4ac81f11972077c6e1826f043e00ec044811d011e389c62980f90996173c4a2830911ca220a0d9c01d1c6e05a622d8e3881b703b46f0801d01b638da015c01d1c6e03b46f0816b001600ac13280db8b4e38e2015cf810056318200ec16b003a036c8308c6081b705a406d80ed1bc205ac00581b304ca168c71c41b3803a00ae0768de102d6087c0158d8482d305ac00580db01da37840d9816904c506ce00e816b20c203b46f0821f1b0a036c0b58c6102de052c69e41698366036c00e80ed1bc205ac005824f03e6318413c8f51267e34f400f816f02d2361213cc00b02d603b46f080db0366093c78b41f39e2e1bca0d9c01d02d641840768de1001605ac06d8265043e361400e8c61005705bc01540db803a03b46f0816b001607bc69e80db18c205bc6c28e39043e06cc13581f32862147a0f9c1f503e60f9435841f1843e52240958cbb03e109be0768de102d6002c10f826b042a084c71d8e2f29120ef409581f189d615da0d9c01d01da37849158e3882f3135430e8e3e81b73e0400e402ba0ae34f200ec01d01b603b46f090a706ed0076015801d18c1010e31c8e3e805705ac0768de1043e05a400f80fc803b06cc71980ed1bc205e469e8cd902d625346e181cf01b6087c0b4802b01e60074718800b1c72114c71e8047008638d40c488830bd604d477f90d32861010e245846b0bee010a0d9c01d066d062619284d5208104362dd8c5281b700747188e270c8a38f42298e38819f25346c24043807250dc37f870b01ea027c83d81c90b06099200eccd901da378400e8043019e036c853914b1fa1033e0768de101e63184031848f02d6429c06782db21b21c443c9883b0b06342c1f983eb021a3e2c10f8d851c7205bc69e81f10d6104360768de107d60fcc16d90d90e1238bc07982470696043418e8e3f0d6224e446984d503c634f471d8e352092370a086ce2f01ea021c0b587b5042e084c2e08d84819f03b46f090a71c5e03cc630806301ea021c00580cf0392345438487a106a6402c184831f0f6a048410b82131c7613d46c28dc31c6a04a421840cf82d603b46f090a71c5e03cc6308063091e03d4043800b019e1f2c3e487b706a60c243da8121042e084c71d84f51b0a370c1c38e34819f20ec2c18838808700746308cd91c4e033c3d3801d18c2389c66c8043019f123c38687b9101a18f416f8e3f1c4a1814a5d8e348087389c630848f008a1c0433587c31c66111c71c401d99b2123c022810d003a007c0288e0b031238f40678e270552483c021870d002e09e2067c1b3019d08fe2248e388367123c02280ed1bc2108c1ff85a5082a38e444187a311a6)) (q (ReplayFast.packedGroup 6 0x3ac2bc8581153e227c0654013800234f410f822500263782004c01d021e014c02f812718c20024713803f18a644fc16d80d2807f043c2dd80528013049c08682db18c2043c029805f000234f401f811d1b86024408d8d850012046471b80f500820074005805d14d2121c24587011c6a101c464832704fa38ec71284b9021637840c490c11c7e38bc10d821c824f00840874053821e0084029810d98c20074416403f807e38e2069c2df1fd23892029c2db012e002c086915d05c100fe71b80011a7a010400e812718c200fc71a848b00b900fe0938c61021e38dc07a80011a7a010404b801d087a38cc3aa805d0dfa1bfc39087310e3e05040298de109c600fc71d92311b0a06144a68dc3042a06ba01fc001003a03d404b843d1c661d543838793096e101c04a8599007e0c3406940539c6e00740008d3d00820174248810f0822042c0298e3b0b060c349a283db1b85049e22a810f9c6e38c400e90b318c2000469e80411c72031c68a870d0f4e123c3e140d38a42034c6e1410d98c2382c00e8e2718d2506a085c0011a7a07442c2805281a7000469e81cf023a1bf437f87310e16034c0d84109800234f46e181cf18c200740058e31216638dc71c84c901fb169c27b40d3800234f40e7800b042a084c71d8e2f09a622c444980d281db03b422d8c6081db03b471980011a7a007400580f701fa1bf4381874f021207240e88cd90466499c29e8e3b0986361411288fb05a60e749ad41098992002c27b801d0b061654120820f1c7503f607b80011a7a00ec00e807881db116c63080f7000234f401d8dc3003a01e438080ec81df000469e8487093e487c66c40ed800234f439a905a819f144406780db8a22043c71c40a1800234f400e822d044608a46c28de11b86072c3ae4045803a002c02d8e35012a237422380451c79016e7ff900718bd015626b88dd0a7a111c6338580808b18e449e8e3e807f134c1dd91e9090e336407a84e6800338e4000803f0a32052a01fc0010b0600740e4803f19b201540f781e51bc2370c10480451c62016c71b80ff04821d343808fff18c238e40ca80fc80b700fc66c81f701d9011601f8cd903ee000406d803f19b207bc6f081e51b86082404481c90002160c00e8e3701fe09043a687510e021e4c0228e3300d212dc7b9802118c2210462880110676382c17e8e26808b110401f8cd903de37840f28dc3041200042c1801d039238dc07f82410ea21e4c3a6870100e621046288e0b00220bf40864011890e128400884e6807f00040e48583008a38c402d8c610142378401f8e3700a703bc00e8a6900a61c0c71d874f105d00fe01f8dc303ce03b600080db8b4238e2069ce2503d2389a01fc0a11bc2016c63080010b06007401f899c8143016c0ee8dc3021201fc630801d0dfa29a203fc01d20d1016e02280211c61011602280ef01e2036c6304045839200042c18e39008a361402d845b089238dc71984b701a5016e0e48583003a31848598e370b4e378401f875c808b38e400081c90b060074005812302fe3fbc71d880318c242cc71b85a71bc2083c2ab403f8e9a00ae3808a6880030074000807f1c6200ac01f81c900b6121c24f8cd9008a023c02eca6901de42c202dc001036600aa01fc02b0002002c01f849f0bb900fe01f8c6102d2000201fccd9000200ac264803f003a000401584c9001613dc2438f1b05b641b201fccd9003a29a437f870b0016382c27b84871e36483c16d82e11c4e402c456402b80fe38c4000800b1c6a00ac091880318c238e422c817f007e052402a805b00ba336201fc07f1c62002c015880318c200fc71a801d0392028466c8a6901de123485840a1805638e4091817f1fde38ec71a8001088638cc25e84591c7a002c4018c6100fe38c400e81f903de07946f08dc30a8a03dc2918c6d0bee26aa015c0010056116471c402b9b0a38d40158e3880bb316465e402b80fe38c4000801d08b6110c6308e33097a028401584a7196233643d78c5318b23c4c02e8fa6814300042218e33097a116c630808d00fe38c42888e3b099a02840e480dd1bc2064482788710a3d0376266919700ca007400580f704163fdc37e87310f6a0c2407582292282370a050c001099a110c71984bd00fe38c422d8c61007e1004005807d0dfa1e8414c84f680fb318400e807d14d2314c62c8fa719b101fe000806d889a38e202ec1e501d900060008e3880a703fc00e803914d21bfc381870b0e9e027c8a3899d090e042a012c20f01fe00743e687cf01421c043a78a6900fe31443948cd90672382c7d38e26800338dc00e8001032206540bf8de118c236140128e33087a38c47ff86fd0f42017471d806d00a6370a02ec01d1ffe1c1c3c987030e9e03fc2c284b90eba20ec0e4805c80db135c186822928f638d2029c01d01ba3ffa012c001032237840bf8d850416065463080631c6e03fc60084b7069a14442878e3b004a114c8cb806d1b860224003870d0e6a3e940298e27024e336401c81cd013e1244614914701bd014e0058053061e38fc43e8e2e824f00040ca8c6100c606446f0817f1b0a082c71b80ff069a144471d802508a601b46e18089096e001c7d28309003a093c42080dda0d61bf2003ce3d0846318400e8fa10e0229a403c807f19b2001c6298c59102e220c1928fc480db38f4630801d061a) (q (ReplayFast.packedGroup 6 0x4c71b858501fe12fc00e848900b6139c63087cd007e3e840d040078026009466c80191c6e161407f820f003a002c22a8453000e1d343e680110481004e00c820f002a38d40008d3d003a01b47188049002638e422d844318c238cc07b80790e020d22009c013011d00fe00c8001019e144406d80831c71004e05f80011a7a01b47188049002a38d400c84bf003a01e437e84c71c6631b42618e391b0a116401f80131c7a389c8cb80751105004e00a8e35044a1ff4009403f80160c3c18583111c5e389471f809320b900460e4801121f1006671c80191c7500960008d3d03a2002200cc03f002a38d40128e33080612f403480011a7a0074005844d08aa114c71b8c611c7a03fc01d8079232e001c37e87a90e4210ac441887d1c5e0834a498e25003208a41168dc31b0a04747d7403f802a38d40128e33097a01a404680011a7a00740058e31007e133422d845918c238f407b8c6d1fee465c44186fd0aea1ed418480eb045208b46e18d850396037201fc0251c6238cc00a8e351c6e12240008d3d009212f46f24025802a38d400e843d1c6210042218e37096a12242248c6103163ffa00ac0011a7a38e40218de1004a33640e880090886009466c80431bc2000469e81d10012005471880491c720074076848708b6017463040258086378401f8e3b041e011424f8e37007e01dc0e48045093e38dc0218de1007e38ec2c284b9009a38cc07f84871c72139c224802518c100fe0268e3300863784022849f1c6e03fc71c80011a7a0154224844711ba370c630858d0a4200fc2c18c670aed01de0218de101fe007471d80c70b0a090202ac22900a901360008d3d008637840508dc30412022403e804d008a127c71b8487002a38c404a800b01620c24075822f1c5e0c7403b8c92816312dc1ff806901fe01246c040a180fa01142518e39014207ac358859706190286026800b012a01f411480eb0a7a4a3400f80b103820f1c2c0407d808a127c71b80151c6212dc0218de101fe121c0008d3d003a38ec063820f0b0a090427381c903961f340128dc31f4231840678c40809b011424f8e37096e010c6f080ff090e000469e801d09a611dc71d80c7041e161412084e70392072c3e48dc309864bb46c240458086378400a8e31000234f400e800b00fa38dc07f804501ce12cc26884d309aa38cc71d80c71c7e083c2c282410392072c86f80b31b86318400f8fff18da071c37e85210fe218642b64045808a010c6f08e39000234f40268e330b26475429084491b861634630404d808a38e40508c6121be36241d28591014231846c490df0392013403e8e37096e01a402280431bc203fc0008d3d061a370c22e811d0a9e15e41178e2f0f76389430291690195028603e8e37002a38c402280431bc2000469e801d1ffe1bf439880a10b060c3482d8dc28143007403e8e37002a38c47ff87030e9e12dc03480450086378407f8095000234f400580a101d60c2405b8dc30a7a0c9c2c080230c52446c05a40b7811208240e58380808b010c6f0807d1c6e03fc00a8e31000234f400e800b1802300c71d84b9041e161406382410392072c86f80b3016e370c63080231ffe009424284e70dfa148465387a90fe215b476f80451c661b9c6919166808b38dc00a8e311c720114113822506ed031e00a8e311c7200743a687011ffe31840638749003a0054718874d0e023ffc6308fa11c76010c6f08e390002310406780db0986020e0838d8480fb010c6f08e39088603b2021ce39001601f466c80430992127c07e4043802a38c471c8095003a002c71b80d318c203ec07780f51c66134446e81091b0a010c0758207230d010e005801d012a38e471b80d301ea38cc26888dd088e04246c280151c6231847ff870101ca38dc63080fb00c6002c0218e2f042e020c07988ad29263892041ce3d010638da021ce3d1c6e0cc402141098526061460e8c3a81eb007400a8e3101a631847ff86fd0f521c0407d80631c72002c37380f51b0a008410f8dc30112042410a82131c7638bc26983af07964142084c4b7012a002c7d2830902f203aa07ac4b71c7203bc00e80151c62034c6308fff0dfa1c8438080fb00c6002c9188e3b0b320c341d78dc3061202241088fa481df000469e81190236067a069c07d19b238e40cd906080fb000471c80151a7a01f46e181cf0012116c6308e310092007402e8487021101f600a8e311c72000469e801d0042361408d829f1c7601f42638e331972014a03ece390042361414f8e3b0432000469e811b00ca021c00a8e31009200740058e37001203d40e480d3097238cc26887690892111c1848f7b00f9034e25b8053a462144439587b32135005671c80011a7a007400a8cd9087a38cc0368e37001203d40e881cf1bc2370c22a8c610eaa1bf40108d8509860a7c71d402182520a4a00ac05900161284059802123d2153c00a40219c72114c2268e371c7a135402140159c72114c00584a12302517400a801d000234f40108c610076113471b80fb00f21bf402c80b323d243840de80528197090c71340538392370c04a8001001611741d782cf1c4a4284717887d0c1101062ce84f6807f135c2058593090e02540008d3d0016425c01f80a10452088c117874b0e921d446e18de11c5e1c2c3c981cb01de428471b8e250c0a139c25d8e3e807f) (ReplayFast.packedGroup 6 0x2d3c2fa80fb0cde1a243528b470fee03640798b4f0cde17d4343881d01f619944818e47168e153c56081bf028e0e7c3158f210c1e312207dc0f3169e19bc56a8b530c3217d46478a8481e703cc07d91b281e7188c3e38ad50c26011c7388b1d150a14347de83a71246478c35680f301fe43f4946937681ff011c56a86130b8610440d4800a81e7011c0798fc281f7104407d8b5281fb0a5c661829c81f7002c40a8b3e81f3105c8d940f5912a2a12079c6a30d4a2d4c9be8b4681df198c86e937681db1ab4355835481cf19a4309883081bb015418240db86820d0c54d40d59a1e3292069d32d0cb64cba067c4fb25bd032e20885c4818f0f7400540bf8c3217d49c040bd8ac6346205bc571007f1b5c98b402b8bc228ba010c2e903b5005e01084870056005c4e9402b9af2008601589d3007e00844e340b597be327a010c0b5190e18446c389c50a2e0082021d357078a48cc095837e807f00ac30189d2805702d434280d9005617fc08f8681001e0f141c48378805700ac05a804313a2272401f89ca8057272c4e389cf09c6184405a8edd10461ffc2c78231008e00ac9368f850666271436c9208816b02dc4ea8603032e02d205bc9d3016e17ec4d040b793aa274c33680b7138e18443518688816f02dc4e98487002d02de4ea80b50aa250348d584ef0a2e180c39d841b0c82066477f40b5816a27244e589cf090e4bc44e8861902b102d64e489cb0d6625cc4e789c710d6138c3fd827b0faa2744059c8331e4502c63528800812b1544894402b939619c44e3861110be273c34385d1104200ac6954017938e025497889d10cde1a1c41086f71342016c00b847b136a184c6ac93c90c2e1374a2a8608802f271c20d92f113a2016c14189a1036a19944e686a5138e02543378687103a264441489b510421f443b2881b0faa2064431885f1392068c27e8865009204cc2db80170dc60ffc2f785d2802f199400b8277058231dc15e40a18462323204ac5f525e22742049c17d0b7d00de56b8afb006e0fd2047c13d07e9020ea2885be80ff0ab460a407d99aa33841558c2080f7185437640779eb23fa493840759eb21212036c2d526b501a633a855f09f61a8c3339313227225f441886fb1f52083407f87e309760c7490c851480bb08f4743858e80b74b1406c405584e60a34147912b090600d2029c7f7036901362798f52808b159c27f93831a3a1492021c4130b790106981946c807f473440d87d5220e3c8a010c3cf1396008428f89d3252a0e2460640219396356c01f8603004100fe4e789d512e61a8c4054021939e356c4e486d500424a143fd9107030500866ad89c907c200841cf9207139900ae1a389a080431a944e788310fda4d14208855b1daa404423684dd09124c144e340198abe30da008c0470d19002e00c8bab00222d94555800b074e0f1444a8bae8017002c4708af68033002c57b839d003200844b040258c0621c2010c0190042002c57b894325b60a34978912b116900860108bab00321b545d78aab0dba2d940058af71a462252010c011004200948c4935b22f9009600c867d16ca2eac0128985175d009655580190cfa22541d381628043006433e83850a3a1a7200cc0191759007614192c48033002c57b884511c22ebc00ac3a70bde3b82008c00b076e2bda005c00b001e2d92005caab0686002c1e782db06a2004400a86a30d4a30145d78ba5070a0f1479d937d13d6185c1a78a52802b0b6c1e7800b06860d440088b350027184c33482890a25004633e89430be617dc5d585bf0b7a2fc4365898321fa3d647e682dd13d62cd42828c271cf23172005c613175a011c95a8baf0d020f141a1866300161a943298ba5185a20d2005cbad008e2cd433286890d52195c3c49385155500261a1834114fd001e2e68e5c800338e40038c610002005471a801d088610f471b80251c61001e71c8449000338e400880071bc2002400a8e35000234f400e800b05260614010812b20aa370c71d85490a460592008c0071bc2002410f80151c6a000469e801d03920044630803b1c720a4c0c280ef004204ac6e180130b32169c71d8e37042a148c07d858a8027001c6f0800b04d632ec4c981f08023001c6f09037001338cc0038de10016361400980110a2238ec71c819b20aa07248308cd908b60022008c011002a38d47198403097a00ac6c280011a7a00740ae40139b0a38cc00a8e35000234f400e8c610076004c00c84a6805743c43914013807e31840088d851c66144471d8e39000234f401d80151c6a38cc20184bd003a004c71b80fb031601e2009ce33000e378400a8e35003a3c1c0098521094a21a466c802b0f7100fe0008d3d18c200ec0088d850236005471a8e33080612f40038de1003a38c40298e3b007e38dc78385211b4a21a201fc0151c6a0074012cfff0dfa1e8427a4013800e37842cc800b01f100460008d3d1b0a046c00a8e351c6612f40038de1003a002c24380111c6e004c71880531c76133402040198f5e1ecc7898707017a35f2009cd85002201b471b4011890e005471a80071bc2122c2448cd91c6201644f68dc3002203ec03d4011800234f400e8e3908aa318401d807900fe1bf2003c019002638dc2c280151c6a00740038e33002238c402d823f18c1004606a8007802238c40038e388023005471a84030032))))) (q (q (q (ReplayFast.packedGroup 6 0x2340438dcd19fa06dc060400d8cfa01f49919357285a1412001c67d00fa11ec1cf808701160e5c988839100ae0d9400180c102a633b434a869723ba33c42c991eb0179000e1cf839108f601f402b8085010e022c0018f590c1218340ed84d523ba307434a80a719d9000e1cf839108f601f402b8365072e06ec33e80850502000c01a93230c19000e1cf839108f601f402b8367070a4c4433e800d0186021c0458059000632d466881e90f5a23f46728c1702de03420f4c15327f233c426a860880af0e7c1cb8167011a021c0458e4f19ce15f40ef8e5500ae07a402cc0590b8507a60458e11011a393c0438ce70416083c47181e901e9015e045808d1c9e021c67380570416083c4bf820512c901fe09d800a80fb0e7c10481bf08f6056403d839f0cfa390c1138397074e0f0c1b2838505b239e4403807f00fa229c45588bf10b622cc467866904761854299407d810e01f4349920680fb315410e807c80ff153c1cf88fd00fd01ee23d88d50cfa01ec11382251249089e1cf808501120234043854f1c8606fc1e183c11b9a32fc1cb8481111e0b6431780a2844b23c4044808d0d4a247488187ed01cd01ee23d88d501160e1447888af0cd20a2403d89250d4a184c1fd407b8cd24df40ac8e791266245c09886a325aa01ea10ec31f1fc9086604587710251084e1c28e5484230a24457420f959e3942105c49f2275082636a9206840f180c2de42058ace25520fcc6030b7d07de043808b025107d6043808b0252184c77341f3851222da0a3cdfd028d078609c8016828f24341cd81e11142051c044808d010e152c4b4894b22061f945f741f197de24320f0c25d028d0696881894a828f02146fe81f110f20e6c39c8dfd1316257c0f081471bfa07cc046808912d2252c88187e70ff61fbc3a381f1079e02ec06180870cea3ce49f287e9121a2fbc0d241f3828e07846fe89690ab6257a0f8c1471bfa25a4486894b027644120f0cdfd12f5051e6fe8146817b0784043808b017a07cc66b8cdb0c0a172467140bd83c207c4043808b19de181405e41f3810e172c2e68d110c0a32ba0f8c08d010e343466e4147828e50044504147921a051c4c586a30112021c0f581f103b2252a0f8c61311d107ae69280dc828f37f436c839b077214ec4af81eb114206fc93b8147072a181436641eb921a0224043894b027a3cf45f741e9851222fa0f3ced508da09ca0f2c6a5001e21cc58d41dd89de25220edc609147a18320e3c0f5002e0f8411b8a2e83832a6450c8ac915861a8c94f41bd952e2a1a0dac05f00a2118a03fc159037e284203ec07d00fe304c1598cce80ff0ae403f418d829641840c6820483671a8c5e841b19a3635620d1c6811b7d06860ee814a833f067c4c789b7047226fa0cfca270c4e287a0cdc4b113ad06662af86a3074230da0cbc609049a257415241958a2e1b6c3018699109a1a820c8c66509c644f4329875283170d1c6514029850600a20c4c84508490616798881d06ba195c445418388ae04e409d8a0882ff348c1ea4119935205fc4d8867102321994345881d030626943088989135602dc4d986a32529060e4d4817f136219c408c868b10361f9c2a8841b09de2544389804708da268c02d8f2d050626ac4d3810b220621844cf417f823205e636d8716823305e430181791af204642df85bd050610440bf865b06c105fe08c898d134a18444d68cf7134e199c0bc91f91b0e268a08cc9ad19ee04640bc89a902fe26cc24a8369135e185c2de843d25ad05fe4d389a909f626b467b817f0b0e1fec3ea91070a0d05fe0bc86d5135a156c5e489aa823305e44d4811903064bc44d7818502fe26b44d38667120d060e08c817f135a269c4d4866702f233dc0c485fd190e25f44d94119935a05e44c68183134a062433d85fd0d32321c36e89b31346099c3518118831326b467b89a902f226bc24a8185a7be26ca0c1cd7902f105fe309847b133d05e64d489b10ce226b44d3851f02f24bc44d780470d0e206c3ea8f3f253226cc6a383a308f60e241a880d51cc505e64d889a5135a269c33880470d0e206c41187d50ffe3cfc0988cf7250a386411889ab236e351a06ed19701b902ae2aa80aa82d3154423c4165842230a20aec68112510566166861a800b1894002414f8d4644e20a4c6610da5050633381828267185424c41298c260e32093c2e305ca4da208dc39f285d046611c8bfb10a5043e30482c71da5015602a85f0821b199451c40ff8cd21bb41fa8f310822480c1b140fd8cd220a414492d481eb03cc1db80fb01ea2d3c595861101e614241ce911b04e60b4c6b38b530c2e03f41fe8b510cf64d5c6b6840e81f703d49788b4e81eb03ec5a98b1d01ea03f669180f281f72114079c0fd04ae2b5430980fb169e03cc5a88a8506a217dc30185bd1816002c59f8411273503f60798dfd16a103ee07d80f3104e2d4207dc0fb163a2d4c35180f316a219ec56a85fd0b7a16fc498841105064bc4595800b0c2a199c5fa80fd03fa28dc76982c70c1a479c23a8a8481f703cc5a8838301e618045a840f381fe28dc07d80f3169e19bc3328ad50c2617d4343881b103a1dc4086810f1656036404d8283271e0bca087c05308222cfc0a7800a821b2d1c352882881ff2b5430980fe82171a1c40d882102131dc437b81079da6056c64040ff81e6) (ReplayFast.packedGroup 6 0x208c3ff88210dee2404340927500c2185c07a83ef1862098456940b5a7be1b5428b860305fe02d402140bda79a4efc56f405d817a2f4c02e8dfd16f901760018b4d017a2f4c33e896d17e2180c4ff884317522f3409d823b01761cb43cb87fb02ea4ea41ea805d0b1e162410b830f09721c6c3c883b0817b2d3402380bd161a184c5d481a925ca2f9205ecba908f64c7c53240bb827634da046c61304724fca045c51f1aa10226141805a810f2aa46fe8b6302f2002c5f889e9068e4adc2ac8b9b26522ea2042c603108501f611d800a80f7138c30885c30b7e10442f9818f1a3a466a031c063001e277a031c06313fa1a9400b83cf0cd201ec4f286110d521de403e85bf050617c44e0834316fe3b4c3ef83a7058e388c4cd407d8be626c4031807b002e19a44fe86a513ca18444008809068e004c32485ef138101ee03d839f00c627f400b89ef00fa021423d89c0810b1a94334914f01ce0e9c3f68395035a3304881407d80c627f403d839f0d4a005c334887b058e0b4c4e0861306863ba48a78283074e170c62d84190b7101ee4f7899b002e04f403189fd0d4a06241fb89c080cf331432e8c4e80c727bc0318a05016e28041e780170a3e019c031937d1409019e4cd826702964aa2031d38b00ce1acc03186a3002e19a49b68e4280cf005c4cd86a30d66018c4f78c9907e1018e3098611138210944f24059965a28ec04d8ad6802b0f7c133400d80ce018c16140038006003440d8010801b003400a8003108a1f0403e868a801b1dc400680870116021402c88d903e623da02cc2830006036402c807a810b04a400a878100063b64468407d8ce2258a018c0dd0be10056018801500fa24d4692807d00620054412879f128223dc3f3878101120234042828306ba1974295407d806201f2042c44f001901f604680890fce440c00a818901ba24da00ac0150506021402c807c810b1dc4006808701162364175833f116d01f646b807b91a2023404487e72206237c39f808717de056444240158fce1cfc0018089011a021c06c801500b3021c10c800c806320943cf8003090e016403d80d9011a02243f391030f021dc439f800d010e0a0c01888df11a22fbc1b18c11110901ee243807b01b2000a03dc487010a015202cc4870ee2000c04280d9050600c402a88d88063021c04592ba803f0b4c0c48196802b234446c8bef220622140ac88de801b003c478801511aa184c043808b001a206c3b8821105e10056001884511c20054499400d8006011c34386711241000e006801f028e003400187410fae23c448e92c712410036018800d11a200c400688a7000600c4006805911c644443a2879d10dd0166006800300620224043805910ba08d409b81d30e8a1e7464688a6801b000c018800d010e022c1a181290eee07f43a2879b22220f5c11a80bb017a01f403d40bd80620034144807a817722fc28d885a80fb19a41a18087011601f203dc0f30a36005a001c0310006051c043808b110a22344488667111201ec440828900fb0a2c32d81f480f7000c0a3888d0062221419f888080632114018401f8006051c0448087111a007c47840598a360032018c1eb00060224046808700b225c4452894f22061fbc3a3803080b3016403e807b03d6002c4b28089011a021c88187ef0e8e2fbc07a407d80f607ac93d80bd017624fc05e8089011a199c88187ef1e6e1d1c1ce8ca700f902f600686db03d6022404389412252154449b861103b223fa05dc0890bde3efa03ec00d0112021c908807d17de23ca03ec00d242224d203dc00300b2226400681eb073a48442f8405983d60034001814701120234045858300b222344528897073a14a42ae87ef0f3e0b4c4708405074e084c7a2885480b3051c0f58089011a021c02c8971126608e40eb84ff12c5016602c91110e8a1e7411c817e80b307ac0a38089011a021c47889250a521fbc3a3801e80632fbc489401f97de2472006c00d028e24bc00188a1010e022c00f88e90c2604a43bb81fd0e8a44444bd80b71316252c3518bf4803f07ac006c9691296000c4508089010e07c4044808d0e7a3cdc0d2400380060234044801f0ede3cdc00681a512d1003600f81fd000611ec474800d016e262c351861317ea252a00fc00308f623a40a381f7125d0036001800d08f623a2006c003121a000c00689690d4a051c497866903e90036001890d0cd2051c497861b26fa390c49d898b074e185435193591195000e0a3811b00fa19f400f800326464852001c00300620e3c03d847b073e0234043800d19fa342402c8cc903c61ac434a8d1280b3023404380bc801b000c018838f001a0b5c03d847b073e02340f681df0d6203b402c8e891be60f4472f40598d2650f2018c00d000602ec0628089011a32440188d2906e237341c2836506ce3fac8308dc51ade3704a0b8c448063007c33e932300fa485200fc00d00060b5c33e807d08f60e7c0428089011a021c00f8031037616e49bb83c300b20e146e68cbf0c0a082c6ea8dcf0dca18f46e440598aee06ec0428089011a4e24355855500b233c40758d2906e2376408181051ebe31140b98dbc80b306ec00f80d72852477c0fd40578cfa0e14663400d88f6000c03e800d00ae0e1433e807b011a021c02c8371071e178c6848cc9017b0f441a88cf280b350b486a40578112)) (q (ReplayFast.packedGroup 6 0x1a042aa8d5311de1c6407580a7209603eca2c81450205031614a80c4821f211408780b70d02016c20d837327323e0a087c84501b21a0405b817c821b0624018410b8c220542082c6cf09b61b3207dc40918c503e636c911881e7306c68f40c39bc6009a05fc0c301e604d406c80bf12b60152079c60301862e3405f8ab5001e2dc4308834701e603e435280dd176d03e605f8b41001e2dc41ce852f074e015a079c0bf1682003c5b880c3171a18441ce8ab5068e21c45e286a30a5e0e9c33e884906f1030e5a0800f16e202fc23d8a5d173e04f4061931f026a1b5436d8bc5177a08e46118d25176d030e05f847b14ba2e7c09e800f16e2030c2a8854d177a2edc11c8c23108a2f12061d129017f2c0c05f8b03001e2dc455a833f018627dc309835102f22ef411d93a90f3a1ffc5cf8667266a0e2c94286a317f213745c68bc504ce50a4a2d8a91111e0942061cb0317e202fe09a8b410c262f941448ab4804f01145b4802700322d9a022c02716ce4bc45ac802716ce503400584e30c22325c5b080f312fa2daa013c0450c2e18645b5802716d20f1479d4027817e2b6c3098045162e185c023866f00f20364619802716c502fe0228619108a2daa022c0f916d6011456d8a8f192e06ca022c0bf16d219f402240bf81f22dac48c80111dc220841d386f7017e238456d40bfa572086c30980bf26fe0c3c1a284b901860eb207cc0f90c26042a07cc0f916d219bc07c80fb16d103e654785f701f20414085c84515b5041658b8d59051206c440485e10ee20ecc163816681f7011c41a884501f5040e1cf85b881f74f4c56d40f98a3603ce00589150b064f7c36a800b147e2c5c64b851d13ae052c2f08267046e2fac0798877235d03ce308861316b2062456d40ed8f0619743c640db873e06fc3e2854f0c1d024e30980d0808b0e741698d6704e606246b68cf08033016c00c92f1232e015200cc01110361e0402d828300320d7432d8665130620042ff80830d06016c9788047287a024c7f4853f1e221824022861723622012059c66d0215006697880190067188c1e281491305006601980f50022206c3ea8047016600645938833092500ce2ff80db00660e9c341801110361f5402380c106ca17a430b88050165011630981548067036c008881b0faa02cc9788033159a4a6a019c03301b64bc4008881b0fce206476f804501a102ce5a280b316750346008881b008e199440092b50d4a0172022c611164e2ca40228b2e8067034434191ef05a200cc05140db8c5a02dc34192f10c4633c430340d1851e355c06c40c38f22030a03cc2830c262f92034c04705ea061430b877300f1002630986650012004440d87711002184c03482c700b60a0c1764069808e194c13f88348007000c03440cd80063dca064c0030241031600180cc8187000c38d40c18bfe16f43418a59232e17fc0609261083e25e497880a31952107c30682d31fd103063418a5906d6105c06091971306011c2ff92f1086e10f478180c5116a2f7416e8c1f04fa0324960933706f23b1411583a7066203ac633943d19160db421c800f264a0d4462981c0818303042ff80c30b7d0316095942d28d6069c03140c38bfe517c01e8c7b12f24bc434191970b7a24c404180f9130622d4051812b025a50b424281db1b42374c6aa943d1fd605bc16d891f1a0903062ff8eab087a16f205ac0db15ca0d1c53e407980f21822050cb050c2619a4354879f20fe08c440981fd068602842f988750b7e2e3c14187df00f6347c1798a5f177e04c404b947c81430d0c0098ab680f7138c3098be3102601ec30b81fd0506043a044c6f719450186236943c80770174422805d00c202d4007803b16f6022458583430c262ed430482c7014203042f98013157903062df82831dd102be1a18c6e81132c2c5bd86130c2e022430680af101232042f985bd10ea32a2057cbb50f02200432d93851579022658582c70112028632d93ab050e3b4a044cb0b058e185c1a18bb518dd00ee02e800f0076018402380bd0c26022406c82830142194c08640a181b20a0c3098687106a206c30b877105da0b1c0ae408981124bc4309842f0d0e20d4085881b0c2e2a4c3b8815d00f30b1c1d9403b80ba003c0308adf008e02f453b80a125e22c2433785f90dea206c41088250f021d943cf805b191a0a0c106849d06c60b1418c8173007603dc1d88fb900f10286575861103220fbc58386f5106a1b5c9394061816a2d2c54185fb00c22c6c1a380a11652184405780f507de222c3a9881b104a1dc43ea879f0182036451a828311da3ef46918ad281831b5c5948b4b0aa62cf45998f23091e0364778828305e62b4a057c61116360d1c2fd8190814301845a58a83018228d405080af1dba2cf2057cb1b16962a0c2fd890110421bdc05782310476005c23d8ad31902185c09740af904a1e7c6468b1a81432d2c541806116360fbc44588250f3e028403080fb0dae2d2c54180c1146a13bc12a83ef11162c6c2fd80af15a61a041ec40c196360d1c06080fb07de1b5c44588250f3e0f5c433823117b2005a060c239191a1e6440e85f925e22d22030cb4b1506018406080170636053407a8901065e28d45a585fb15a6184c28692f1169219bc0f2868881832a0c59985fb0d1a206c3ea83a3146a46d459e406196522a0c5a585fb0d1a) (ReplayFast.packedGroup 6 0x2a8414180a281bb391c01d40db8a8200ea061c6d723c5008611a8137004102f605e82e926d102f617392e10e821d14798879d06c6049c1eb40b7a36e00ea057c669105502b633491be8127060c6a34069815a35e40568069148202dc5ad8b1900d22904057828301262dd423d86a30cd218448ca83ed1a3e1fb4798813106ba195c06d803b07ce009a049c069148211ec05680691482024c05bc11b16dd024e5ad809310121fec05686211b7502be0fc80ac80d302b40fc8b19015a0a0c0578b75016e276409b80270c0601a205bd3e1015902be5ad8b190c22030a049cb19015e2dbc049866928ea2d6a057c6690f7e1e040568b5b0c22138c40086a30d4a196c5ba803b06ba1b5406e828317922b742e18a41082204ca056cb19015a29045b9931f004d02b65b98665015a20740578b750d4611ec4148adc815f00245b940ad96e6002415340a38c2a2f92049c6a30d4a2dd403dc0b7007501a62de85bf08220a0c957405d8c8a3992025cedd1e6a079a022c54d0075001e01d80c10096001c2408c2a800f01140258009026a1a0436c85bf232e0174482811f06a2064c0008e67081a001a02ec04b0d02020c8cb802f0145012e2df804b0c12020c0948fe8809701743559083210a01a4025825280d3120426d854480bb0174356839280bb1ab4355804b04a618141c8404b8b7e465c330853f04e250f2022c0c110e21aac04185bf232e0114306804b04a501162df811f008a198434f851d130101162de804508aa125a022c4811af221c435686b7010616f402292f30cc60934347825a808b2f1c464403b80d237f40348603007601745b680450cea024c5bb855f00f63484638892d06d2276c41f841109ba14743f0835908c101ee034805d0076185c30c8b7925e2111496b405d80ba01a433e80851af2081c01d8b3301ea2ca420486a30cce01ec0ed82d315a5021e28b8a4c80bb01a433e8085010e04bc056805d00d22c1c5f889bd15ea351457f4087825e024c309805d015e01a45f886a3010e03fc09d89fb000627ca057c60300d1024e0bc806880ef0a2419f8669128d01a6049847b00ee0044412879f10421d9440d8781008e003c05e806915be2b4c53b8c8d07a60e9c057801d012608c453b8ad3232e0d8c1628173137a0e7c1c882d9028a0a440d540af80ee0044412879f001e2b7c1e98c8d041a236c41086f70eca206c3c080470126072406c8aeb02560a0c0c5864f0c920d8c16284df063a03ea034c0770022208437b881b0ee2011c03480af01b20a0c08340af80ee02bc034c00f00ee2c6c0348a92815f004441086f710361dc4023801d020d01de03b80ad88f6024a03bc12f015a008c03b91b314b2107c7f44077815a008c163805d17ae2c2c09a8619176a02bc0078b7a804718340ed840708fe008c03b85c2815b024c4b5841b09e21c64054404d809a02a61cf8c1d0722324416b81b701d5024e056812d1772298c0498147174e4d2c09e8c4f1e7e196c8d14093815202b4049851b1695030e35180c2828f024c05481470a3602b43098b0a828f02b404981470db618440c48b90828f02b40498095025a18445c8412d8152146c04940a98152003c04980ad032a018a056c0ad028e0044004805d02922894691812c8293024c023800900ba1a8c2c183ef274102b6008881d001201743518665015a04344148af4815b4c7c05641478022206c3ea80ad001e290c01392c716d904b635186651036206441288011dbe1e7c31b82a2815b002406886130c222b4c0c48b28815302a409680ac81530524049858301520fbc51a8235028d05260078a43163604dc056c0a90126160c1f7805b05064c32054c093015205ac007819481532d2c531803b0d4602a458593ab0c26378c5d340a9812600ec0078b7b14c608d40a492f1026a32b41d384ef083609b40b5839d015a310c054832d157a0e247ba8c9d1fd60bdc6344149969600ec0078b7b14c604dc11a8bb50d462e44a1186110f3e11cc0ea907f074e109c585414799062a0a049c093025e0174351814714c629840a488e1144a28d4334800f148601ec6bc8a4a82930e9c0a38a61001e290c097805d021a28941a183d30f2a3b7c35d8a5a828f04bc0078093028e05240868ade8293024c0978147029204345834149829219a4049812f028e01740868b0b04721a8c0a683d70f2e20046bc812a829b003c05e4149812604bc0a3810d15a5051e02e86a3001e051c07a8b1b011a199c5994147801e1a8c334814716f602345e541478c2619a40a3808d00ce002a0a3c00f00ce0112049c093025f1acc01d4093821a01740498b0703322bfa096c13702762942095c6130c222baa02fc3c502ce354c648805f1fd104460888268825311ec00fc39d003d04869b78ef4821f0d0400940fb81ee05cc06640ef9ab2056c3fc4069851201a2029c6d7262e0f3434080ee801303ec340805b050600245f2866300a6211457384210a9a30cc32886bf030d014e008881b0f02006402d8283001203ec1b1813d0d020d74331865d17ca1a9c3ea88451eb243f428285070822014c3098a2911762882004c011104a1e7c07d810f001e03d4004884514de2b2c4378a1c80bf15540db8091073e017c1ba904b0c5218ca07dc16705ae4df442286810cc603ec21080d881f7059c16c839f26ee06eca04918f078a))) (q (q (ReplayFast.packedGroup 6 0x1b84123802c832306440cc81b08143028409341a788f60e7c340866326ee06ec0c981b708120df2058c0b11d3d06560c9818b036906163ba88ec8037097400d81490dbe097c189417f81ba034414480108223366c0b68df481633a942918dce814b015402480a50266453c02a8049068605640588001014a04cc17782c700520e9c0888231046a005c1c886ad0d5e14642d741338d461a9403d806c822301540dc8048816302942a880550092056408886d700f61a94058879702662f8c26e93eb0b6104ce03d86a50dae185c3ee86d0822301540248343022206b405285510052056403686a30d521e7c099827f058e0bbc0e6907e82671a8c5f184dd229e41fc1d3823117020e4a088c0a500aa01240148159022201ec03686a30d521e7c83f8231046a005c0998be309ba16ca099c617035e181a088c0dd00aa012405285510d4a0444118813300da05640c2815e82671b5c2d884dd0d024ebc5f1411180aa056405880db8f2e41fc02440a581ea00a40888055047205fc052808d009102961e7804902661a8c352806d008a06fc0d78195034e036c1a181910c1a181c19582d90c521be401a80a5095905fe01480f5047201540248115221a1d143ce817e822303d41e78055009206b40de86a5068606fc08a800109c60444603926717d106fe02281af036906f602a8049005203d411c81b982b220043cb817e836f1484282403b8a8600ea0dac545007506c62a3803a835f11f401d41ab890200ea0d4c1b90075069e0e1803a834b14e401d4199890600ea0cbc56f007506560e2803a832706fc01d41918a0200ea0c7c5030075062e2a7803a830f465c32f410b8472042a02ac1890266015418241858ace049a0acc1590c22062408a418388da25420bfcfd7004505f623d815882233dbc014800101d208e4488811127b2332a0bac41b25e219020b7c0ef0472031205ecef5020d016611c80bc8003000402c40a180020282031c00100c5059e00081bc806f000401b4135800204d20aec00106dd056e0008d0082b300044ab4155800229c20a9c001130d05460008c8a829b00040c94149800232620a3c001077d05160008a2282670004487412f80022422096c001113904ae0008ba0824f00045a1411d80022e1a08dc00115dd04560008b2c821300045c7410780022d72080c001172503fe0008a1881f7000452740f78002299a077c001145503a60008b2081bb000459c40d980022b0a068c00115f503260008b0e818b000457140b380022c52051c00111d501e60008b8480eb00045cc406f80022eca036c00116ad017e0008a4680b70004536405180022a8a026c0011609012e0008ab68093000456b4047800229ea014c0011475008e0008a88803f000454c40198002297a008c001155d00360008a568013438401d40018012003402d8001073e154c358847b232e01e47ac90fd01f606dc008802305b20b5c7f4824b116a13b402882590b5206d4378890a8023465c20d87190099000600880010075004602d800d08f601e2000c01110361f5400088650a421a14006847b232e003c02f8ae701a100060238019001a11ec008881b0faa007c02d811f00520004924846d08220124306860701d21ef47f58fe9199a12cc0288de500de1234244804a808f04c4023800d0d4a11ec02d80fb0aaa2b9c6074047808e1a14006839f03c61ac400786e0808f1a14006919700b60e7c023806d23ba106c927871909e21b847f5830080db00340dd86a50a4211ec01182750be62b9c7e1404780b6003423d839f192a01b2000c1310a421a14006847b003e016c0e48019005249242088049008e3f0440d87e7220642fc0d68215023a06bc39b800f0dc2477401180011fd607ea000c47b073e32548ee807500460b5c387811f232e072433c8f59014609140008607191233340ce891b0202027c67e40018966132426886f1033a00040808cd3018a0c0a051c631285232da03ac051052101b67c181fa803f016c006847b232e402c80c945701d604547e2825100f2006403a87bc801b003400c8009003d0036004800f005217ec00c8fc110421bdc40d87810ee2016c14180ef001a28b456c8363027a2bf2006c0290bf600647e0881b0ee2208437b805b050603bc3c0929b0c2200345668a2106c604f4573400da536184401485fb00323f0440d877110421bdc02d828301de1e042bd803b064211b40068acb15b64b7450f400d904a1e7c410876510361f9c01485fb00323ef464683470752003416280f700da186435a90bf15f101b640c8edf10421bdc7ad8c350c9a15a4064906e8097337c1578cf4805300a4036800914fa016c14180470022003c40d882102122a6a014c02903d600ec025806d00122ae2036c06d03d601b4014803b0aba39b488d40798a9e06fc07d406d80524a6c309819914e900a60368011103a199400480790052286c1f68613084a281a014c06d141203640148a0c80f3002402380a301b2465c02a8c8500f234ea051c009001e011c212805b0506028c03cc01110361e04141807906c604f4539406d88f601b2051ca7f151602cc537406d80da321406c80a30aa6004440e866501f606fc06e40fb873e183c840406d814600241cf92f109de4af496282911fd201b412640a38d0a2304007847b0146017e02f9396814711ec53c80f501b2) (ReplayFast.packedGroup 6 0x20c257800502c1006e09e8058802b006c00a8611003a047400f8611014201d42ae815908f609cc07d846d1935007e308801d0212007c308801d014201d408e801509f6157c01084110a0e24b43ea8635225d008600d8611023a09cc0cc91970b860a0c5ee815900120184067401f8c2200740508075023a006c00a81090042181c4078617003d00863088109014201d42c181ab0afe0394169827f049a007e419892c803b062400dc00f029a056430980c501a20054353800502de0554026892b07ad00560028015031200c400ac0150c2605442da80c8802b04340a892f10c26043406481350c2605440b481590d4e013400d80b30caa005200dc6770d6618643de846d035e4c242b392fa802b006c002800100c6005409d8681003a0e6c8ce80f90ab201149d687d31e6e4de48aa401d8296099c0b3851f1a690056095800500360074000851f0d0205240a58153011634d4133801507d21b648e486b10446026c022401d80c647ec3ed87890276000400e836280370004277801b0836489c7a985308037006c00085510dae446200dc1490dae00042a8801b09de16c42ac807b0d4a018c011801f001a009c06880210e8a039a00fc001003e01ea011c6d7012a000200dc0230036166401f4023800213bc36b802280371b5c000855109de16ac2ac807b0292006c00fc183109d006e118801f0035008e33c8250803f00042a884ef0dae35cc0ee861320be03446508174803701ec35286d70cd2000400d809501a203f4008401b80f61a9436b8001003605240138ef30d524fbc06840138cb606141ae4001908a000408d811500a2004c352865b00f64e1400281010f0203ec3cb886f001e041a009c0010236004c0078107073e014408a80a100ed004e00081150cd2046c028815d0152028407d800f020e02f40538ee9011a0e9c09a82c70202068c4c1928907310006007800501520d441e28013003e01240748127004604bc0148001050a00d401980f5005a08e42554033806a028403d80c3034613fc30b8559006602e45f34033a6b22e745f1837b09ca137c377401f80260f140548351014219a40198289003e012c07f815b006a02345ce80d9058e01ec0d1839909fe15640d6837a806b02e45f4403380260a0c05480a1018a011c07780330d4a01ec43680aa806703bc334918f078a1aa43cf886710de018c06483cd00a6030c5638628802702a41a880a100662ffc5fe80351a3e05541a88bff17fa00d440981fd0fbe0bcc07f80970112004a01ac0490fbe00a2019c3c506a202a40199327026a02b4024802900022f9c01a40ad8cd202b4023803501fd02b605085f70112031407780ab00f6030c3528617015902ae06481470efd02262fb8669006a029c352865b00f60d7404480f68153003c0a640a78bee043a044c0890f09028e0c78904814321140a8409ba19e04140354083808a06bc2544061823a04f407d403b99fe373c0e78d4e806b026c1a8814d17d21f7a016c0e9005202942ac810a8027296409a4005873e004c1cb82c707260e9c990802d0076199c3528005229e1a94309881303fa0282009c1ad005a00ec352847b034e0014009800f032a01340af856700da064403c4013802611ec0ab401388f6003c0a681ad005a00ec33386a5000a00d4074801f0c26004c97b85f300c100d623d9197006a003c0a681ad005a00ec0028083032205f2041c6670d4a4bdc77a846d074e02ac0814035837606b4016803b0cce1a948cb8005006a065404185f310264bdc37b846d0c0e185c640846d0c1a0b1c01686a50076199c0078195102607f400280a181d20ecc00f4035806a0b64304860d09aa0202026c0a100d10016016847b015e046c1cf80df030e168477785a9001e0d442a980a3009a00144c180a91dc6029c7a9924f057e045a0c3c04d032e0f0c23d80af0236037c1cf80050aa6028c1e0898311864af412480a91dc616b40538759030d065e1cf8393037601344c1847b015e046c0db81579eb24e8a026c47b015e046c1cf80df001e20dc05980c5008e04d430c8895074e0e4c0d68fbf009902be308847b001e0314023834702ae04d406f8553073e0124334898309f210cc05986a3005a02bc354852f1e6e1e7c1d383d707260e4411881ad05b214b4125886d237d055e243847b008e003c06280df02a201240ab84330165055e33485f702ad037e00781a70dc211ec0d391dd019202cc06f8617028e0da402640dfa3ba037c0cac47b02a1037e016803b09fa199c23d81a7016630bc064855d01bd06461cf802d0cce1a940738343229e1fb41d38393072206b4163910308da181c30b8c6e82870d0c1cb8393058e0e9c9bd403b80760974013847b01a2184c008802d0d4a0e7c03b80dc807703740d3806f005a002c2ae847b01a2184c352839f0cd220ac76f803b08da181c30b86bd18d60e9c0d68392807711ec06886130cd2069c01686a50d521e24037800b0aba037c32e9385002100b60c990ad073e062c358802d032a32540c8803b031e0e4c1cb803506521c9a01dc39f0316064464a847b007606c42cb859f035e08040ff862f1b12233401a81230286419c1658062832b065c0d58194805b0e7c0c586b1034e06d401681ab1a4e06520dac39f05ae42341ca402d831606441cf8c95005a18bc4668035072e002461e8d5c805b)) (q (ReplayFast.packedGroup 6 0x1f6c3cf838b007e034a007c02101ea0014501800b001e034c0198088800b011405580210072014402485bf000e113403585671d8a0014756918300b900860108bc10d4627d407a800b003203b4308802317150086012802113f22d1411d8ba3016302ec3cb8c8d0081008605f80250072011405586ad00420bec1d38895023100860228025047602ac01080bf0c32176c00340958ff602469d48643071500566488015035a1d8a009d06100260252015c09100560784013405180a2011475540518be60142057c07100b217b2028c03900a102b633386690011004e35586ad0319003e00780128057003c01540018c8e0002055c69b000102a6090800080af015c00040a7801e516a052c00f038d028e00780d48143003c0cf40438086000204fc82700010276007884c8137003c9ea4099801e343a04ac00f0405024600785e0811f003c62b408d801e2852045c00f1c9902260078886810f210c0004085801e50a2041d3df00010206438800080ff321c000407d9e1e000203dc51d000101e634c800080eb1b6c00040718cf60002037c00f16bd009e007802680db003c5464069801e282a033c00f04cd019600789e080c7003c58f4061801e29fa02fc00f1645016e00789dc80b317f40004055801e0d42029c6970001014634f8000809f003c565404d801e26da025c385000101261038000808b180c000403b801e348c1da4025801e01a200ec00f21a1004604280008013004451840058002009400080050c063a9a002c001001202442f98eff0cfa126c00e80050146198a01cc67d0001002600080090a3a3a8a004c0092266011200ec00900890016004800d00090026000800f003a31d40b580091bea05cc0b88ea31a9e145c09190951f9a435401d85351d16387467f81c91fa6398415a877c80130004004821f0cfa01c2004c0010c0600040078039003a31d4191816b1d46145c1338d0b1cc250a411888711d4e119482782bb28663a9402080090e4a157400940398002003c00e8c75064605ac6cd8ea30a2e099c0f78cff0072342c87a81a11b9e39840e4844710e23a9c61c82bb1d4a0104024863b00d20da454a403b801e007463a816b04ce052c6fa81731a9d00767518001008e05ac025845508be21c401d81111a9e013c493930102963dd409280d709e230f400e80088077003c023816b20c2012c6fa817b129a353c0fd803b003208ec015404b800205ac043800f000223f40c08221132d0126032833d0686027438487311a7e15a40b24047810e0002022c00f01aa33a2020cab100372ae40078a8b003604f401a8ac51536491c06784e305064b14552401b9572003c27d8a1b00822a6c5458669008a11ec53e80b506a2184c0698119008e462c354914f0822006a023c6a5180a30241cf8193223901160008a8b0c22034c5f8811880832a2c3348035158a010450d855503162a9455f8ab88083003c0208035158a2a2c54d823915723d2c96340419572003c54d8a8b006a2b142ad804503162a949098a1a807f190c9d4401b8f3e41fc975801a806f064c9de40338c2611ec58840118052003c00080330cd2009c0a580350016099c0088037026e2fac6998d3510a61a5c69c803f1af22a7201fc34710de228c3cb863f26a500de00780010cd2009c08c886f0f2e1e7c3c086031af216fc4f18283274a508a01ac179000100ce0078001004e2a041a38029002e219c011879b0f3a2c9437b87ff0c2200b4323940d1676231459b402d801e009c9ee800a80532fc400040239af20002010c6730cea02fa00fc55b09c63d0a00ec0810161006603f80f4802b064c6484013801604ec05d879700260d449d98c0507ae03b43098ae08027000401280c1025100360069435140500362b3800c8023009c03e819a801b15744fa400580d63a92001c1bf035e06a445c80e101d500060078003021a007c002814500be009c00a800100f21a8c03340018002023c208806922721a9400e4003821a0064008800d003e001400a800300b602cc0478de3068610443528013003a01d2001c0050032005400f8011001a19a435186a91bc6347c3cf8779025a03bc09d907f1da6000c1a1914f041a0b1c17983a901e609fc04c80cd09be2f8a00cc015000a007c0068283021a170c208808f003200da008c001001a001400f801100421a9432c865b00460d743c387d90312239c00e402380020a0c1e4801901dd00860028011003e000424386b3001a19a400a86a90f3e21140778343229e41fc00c801b8cd2006a008c01f001a005409e80ed027a0d7a006c00d021a05fa006c011003e00140068669002a0084037810d0d4603443548d1f0a5e02343ef879f0ef204dc1d580f307ad00863348015108a034401086a91a3e1e7c3bc8a4507ad0086352865b00f60d74005878104724fc2008c3470021007e06e8005005203a43338005002a015405280490ab20d0c0108023024e13ec00f802d269204cc02080f4805b015406d40238cce01540248343014a156400a806d0d464d243cb883d0d2204d4341907f039607440af82ef0cc606942b940218cce00140528559002a049c01083f901e900860999138803f08e407a81cb06f601ea00dc20d102607f468f8ee905e604fc18a80f1013e0ec43c5870880330a2407f40038eb6006c00c800300b500760d780450b86) (q (ReplayFast.packedGroup 5 0x16fc208828327c5002e0118033001600b401586a3001e00bc01b803b018e0a0c182403b8c222e2a01bc75f07ea0a0c065402f96022bb4069400f8c26003c144875e801700b4019800a805b00ac017802b0d4602ec3cb802c805f08ec334802f0f020d8c14186a3047600bc4008613006e157c3f592b7068e00ea01bc30515e500be3cb87fb0b12157c6468aa6805b1d6c05d809480570044015802f15620d1c0118b890066002c0169235275100ce01c8086805f00ac008802f02d60084043402f805e2f0411d80b0805f02ec3fd879701a618440488023172900ae0088027007e0092002c0570009008604e8004800701640014013804e004c9b94003800a000c0108049087a107c20b80af06ca465c0814021800a000c0ce8071010e019a001c005000601c403c8075009611ec033401f835a175c0c9401d8c264dca009d3c3004d000e002807100f201d402580670026022c001897908d2119c04d81130812107400e88cc80070014038807900ea01fc0258085209e019c04580a70d5a1aac21a91b3003e00bc4c1908f036e000c01b401f883e0a4452c40118106001402985bf108a004401c90fd233e0b74021401b800a012c033814b000202844dd8d391a62006c15b8d2c803734e46128d31007a0ac46974011800a014c2de400f800a012c08c80f51566034c005400786860d1c5374001800a02740088001000e052c1a182db00aa019c5f68d31011e03f40524001800e009c000801702320a2406780248003009c003814b001e000414483630f0e1f648fd80248003001400080670296001c013800f011a01a469a8053004a47ec06787db05061d1c39d926b00d900060a58007004e003c000801f00d2006c35186130859007e0a58007004e003c14483630f0e1f640138f3f0049003e16d8035000a018403380a51a6a014c0128f3f0fb61cbc0bb805500e63092003c02b000e024c19f82db015a1c74007805515e217dc00f800100ce0064054823b17f1007e049871d015a06cc4f8400f8126005c144833f05b602b402a8af10bee06cc4f880a917fe001c38e8093015a047c0d9804313e1001e002809310ae0b6c04e800715e2005c52c8f5921fa016404f91b3126227c447786a312f210f403e86ad00ed001e16d8af114b20014049885705b602b404e90fd00b2027c8d989f111de1a8c4bc843d00f201d499a8018800b00140228080800b011c060805100f6001402280ab001e008400f8d5b0046001c55f89e6803f003c01080331676011405580230092001c5978411003d00ce3348033008a02ac0118007157e2e22019c033007f034c308802300dd00ce8fd87d50ff6) (ReplayFast.packedGroup 4 0x8a00a401a8011000e000c002810d002e270c309811900020a241cf807702861a940c94005821a001c08c80550036028c0018005004626e2002c0210d46005c29783a7073e42b4002816307223244a1e85bd0b7e0b742f291f680070434003804d0c26004403286a31ab6005c409882b0d5207f479b878902320a2404c81b301fa0ecc9c2800105e6016c09882c70cba025c1cf8003072e02dc87281ad001a149a003c039010e043400380090276009c00c823b00161a8c334801300462b9a005c02b001300241d3800702d6003c470800a801f0044004803301ea0e9c007801d002a009a00ec011001200cc07a800f0072007402f855f1a4219d430b861900c6179c21191071afd00760088009006603d400783a7002b08ec00a400f874e2d140128b310476007c64840098022001c01980f502d6003c4f88009027200b4519400f8022001c019847b001e03d400e8027004a00b670a816d0fd50076351823b0fd62b448a786671661003e56c8b3b00be0104309939d0f2e05042088048801700044dd40078016001c008812880174bc401880078016004401c8087000e009c012804f00be184c0a7400781ea08ec0038b3b15b22d14495907e800f001c07a823b001e038c598400f8d46199c7a4801d15a1002e00580270b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33398 : (runProg 6 (evenMask 217) (s33398,get4 s33398 0) p33398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h56 h64 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33398 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z702,Z4887,Z702,Z702⟩,⟨(R u1 Z1666 1),(R Z6409 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u100 Z2700 100),(R Z7479 u44 44),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4051 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z5078 u84 84) u90 90) u106 106),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u117 Z1911 117),Z6858,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7727 u44 44),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4284 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R Z5278 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2126 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨Z577,Z4702,Z577,Z577⟩,⟨(R u91 Z1426 91),Z5637,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2453 u107 107),Z7200,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z739 71),Z4926,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1757 114),Z6729,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2851 u53 53),(R Z7529 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨(R u91 Z954 91),(R Z5141 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1957,(R Z6891 u28 28),Z1957,Z1957⟩,⟨(R Z3123 u122 122),(R Z7757 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4435 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z5350 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z7048,Z2295,Z2295⟩,Z3422⟩,⟨⟨Z593,(R (R Z4752 u84 84) u90 90),Z593,Z593⟩,⟨(R u126 Z1541 126),(R (R Z5759 u106 106) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2491,(R Z7255 u28 28),Z2491,Z2491⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z780,(R Z4982 u107 107),Z780,Z780⟩,⟨(R u100 Z1848 100),Z6761,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2891 56),Z7602,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4164 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z994 u28 28),(R Z5173 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),Z6926,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3246,Z7835,Z3246,Z3246⟩⟩,⟨⟨Z462,(R Z4559 u106 106),Z462,Z462⟩,⟨(R u56 Z1195 56),(R (R Z5385 u90 90) u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2342 u125 125),Z7104,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3454⟩,⟨⟨(R u93 Z637 93),Z4782,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5801 u107 107),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7314,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3674⟩⟩,⟨⟨⟨Z88,(R Z3986 u90 90),Z88,Z88⟩,⟨Z804,Z5029,Z804,Z804⟩,⟨(R u100 Z1865 100),(R Z6808 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2956 121),(R Z7692 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4226,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u56 Z2038 56),Z6969,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z519 u27 27),(R Z4618 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1312 u28 28),(R (R Z5608 u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2408,(R Z7167 u44 44),Z2408,Z2408⟩,Z3506⟩,⟨⟨Z681,Z4837,Z681,Z681⟩,⟨Z1639,(R Z6015 u44 44),Z1639,Z1639⟩,⟨Z2657,(R Z7413 u28 28),Z2657,Z2657⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z707 7),(R (R Z4905 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z6519 u44 44),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7490,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z875,(R (R Z5086 u84 84) u90 90),Z875,Z875⟩,⟨Z1925,(R Z6870 u44 44),Z1925,Z1925⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7735 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4305 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5287,Z1129,Z1129⟩,⟨(R (R Z2159 u44 44) u46 46),Z7003,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3372⟩,⟨⟨Z581,Z4730,Z581,Z581⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5716 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7224,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z746 71),Z4932,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z6737,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2865 117),(R Z7584 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z289,(R (R Z4126 u84 84) u90 90),Z289,Z289⟩,⟨Z971,(R (R Z5149 u84 84) u106 106),Z971,Z971⟩,⟨(R Z1971 u118 118),Z6895,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7763 u28 28) u44 44),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4450,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5365 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2319 u46 46),Z7062,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3428⟩,⟨⟨Z597,(R (R Z4759 u84 84) u107 107),Z597,Z597⟩,⟨Z1562,(R Z5767 u106 106),Z1562,Z1562⟩,⟨Z2499,Z7281,Z2499,Z2499⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z788,Z4990,Z788,Z788⟩,⟨(R u100 Z1853 100),Z6782,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7628 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1046 u53 53),(R Z5192 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z6940,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,(R Z7845 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R Z488 u106 106),(R Z4582 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1203,(R Z5392 u90 90),Z1203,Z1203⟩,⟨(R Z2347 u125 125),(R Z7128 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨Z652,(R (R Z4789 u90 90) u106 106),Z652,Z652⟩,⟨(R u93 Z1595 93),Z5818,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2619,(R Z7343 u28 28),Z2619,Z2619⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z808,Z5041,Z808,Z808⟩,⟨(R u100 Z1869 100),(R Z6829 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7701 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4247,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1095,(R Z5259 u107 107),Z1095,Z1095⟩,⟨(R u100 Z2057 100),Z6975,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3320⟩,⟨⟨(R Z541 u107 107),Z4643,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1374 91),(R Z5615 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2415,Z7177,Z2415,Z2415⟩,Z3519⟩,⟨⟨Z685,(R Z4860 u106 106),Z685,Z685⟩,⟨Z1644,Z6059,Z1644,Z1644⟩,⟨(R Z2661 u113 113),(R Z7424 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z716 7),(R (R Z4912 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6713,Z1712,Z1712⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7502 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4083 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5118 u84 84) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1940,Z6882,Z1940,Z1940⟩,⟨Z3107,(R Z7742 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z368 71),(R Z4310 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5297,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2207,Z7021,Z2207,Z2207⟩,Z3380⟩,⟨⟨Z585,(R Z4735 u90 90),Z585,Z585⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z5730,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨Z2481,(R Z7244 u44 44),Z2481,Z2481⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,(R (R Z4942 u90 90) u106 106),Z758,Z758⟩,⟨Z1791,Z6746,Z1791,Z1791⟩,⟨(R Z2876 u120 120),(R Z7589 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z294,(R Z4146 u84 84),Z294,Z294⟩,⟨Z977,(R (R Z5156 u84 84) u106 106),Z977,Z977⟩,⟨(R Z1976 u118 118),Z6899,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7787 u44 44),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z440,Z4466,Z440,Z440⟩,⟨(R u71 Z1175 71),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,Z7071,Z2325,Z2325⟩,Z3441⟩,⟨⟨Z621,(R Z4766 u84 84),Z621,Z621⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5781 u106 106),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨Z2504,(R Z7288 u44 44),Z2504,Z2504⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3967,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z795,(R Z5013 u106 106),Z795,Z795⟩,⟨(R u100 Z1857 100),Z6790,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2936 57),(R Z7647 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4191 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1054 93),(R (R Z5199 u90 90) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),Z6947,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3261 u125 125),(R Z7851 u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4590 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R (R Z7133 u28 28) u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3475⟩,⟨⟨Z663,(R Z4794 u90 90),Z663,Z663⟩,⟨Z1614,Z5831,Z1614,Z1614⟩,⟨Z2632,(R (R Z7358 u28 28) u44 44),Z2632,Z2632⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),(R Z5062 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1894 u53 53),Z6838,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3021 57),Z7713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4263 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1101 u30 30),Z5267,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2069 100),(R Z6982 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3326⟩,⟨⟨Z551,Z4647,Z551,Z551⟩,⟨(R u91 Z1384 91),(R Z5620 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2430,Z7186,Z2430,Z2430⟩,Z3528⟩,⟨⟨Z691,(R Z4867 u106 106),Z691,Z691⟩,⟨Z1651,Z6269,Z1651,Z1651⟩,⟨(R Z2665 u113 113),(R Z7446 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z723 7),(R Z4919 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1744 114),(R Z6721 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2830 56),Z7519,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z263,Z4095,Z263,Z263⟩,⟨Z940,(R Z5125 u84 84),Z940,Z940⟩,⟨(R Z1950 u46 46),Z6887,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3118 u122 122),(R Z7751 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z387,(R Z4429 u106 106),Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R Z5343 u90 90) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2286 100),Z7036,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3386⟩,⟨⟨Z589,Z4746,Z589,Z589⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5752,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2487,(R Z7251 u28 28),Z2487,Z2487⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R Z4947 u90 90),Z774,Z774⟩,⟨(R Z1817 u107 107),Z6753,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2884 56),(R (R Z7593 u28 28) u44 44),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z298,(R (R Z4154 u84 84) u107 107),Z298,Z298⟩,⟨Z986,(R (R Z5164 u84 84) u107 107),Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z6907 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3233 u64 64),(R Z7827 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z453,Z4535,Z453,Z453⟩,⟨Z1187,(R (R Z5380 u90 90) u106 106),Z1187,Z1187⟩,⟨Z2332,Z7080,Z2332,Z2332⟩,Z3447⟩,⟨⟨Z629,Z4773,Z629,Z629⟩,⟨(R u93 Z1583 93),(R Z5794 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2522 57),Z7294,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3978 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z799,(R Z5020 u106 106),Z799,Z799⟩,⟨(R u100 Z1861 100),(R Z6796 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2943 57),Z7671,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4215 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5207 u90 90),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u71 Z2022 71),(R Z6961 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z514 u27 27),(R Z4603 u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5598 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2401,Z7149,Z2401,Z2401⟩,Z3500⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4829 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1633,Z5852,Z1633,Z1633⟩,⟨Z2646,Z7385,Z2646,Z2646⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4043,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z827 1),(R Z5066 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1900 117),(R Z6845 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z3045 121),Z7717,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4276 u90 90) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1108,(R Z5272 u106 106),Z1108,Z1108⟩,⟨Z2083,(R Z6993 u28 28),Z2083,Z2083⟩,Z3337⟩,⟨⟨Z573,Z4666,Z573,Z573⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5627,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2449 u107 107),Z7193,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3534⟩,⟨⟨Z696,(R Z4875 u107 107),Z696,Z696⟩,⟨Z1655,Z6307,Z1655,Z1655⟩,⟨Z2675,(R Z7450 u28 28),Z2675,Z2675⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z703,Z4888,Z703,Z703⟩,⟨(R u1 Z1672 1),(R Z6411 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 (R u100 Z2706 100) 114),(R Z7483 u44 44),(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R Z188 u84 84),Z4054,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z864,(R (R Z5080 u84 84) u90 90),Z864,Z864⟩,⟨(R u117 Z1914 117),Z6866,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7728 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4288 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u118 118),(R Z5280 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6998 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z578,Z4703,Z578,Z578⟩,⟨(R u91 Z1427 91),Z5645,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2454,Z7201,Z2454,Z2454⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z740 71),(R Z4927 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z6731,Z1765,Z1765⟩,⟨(R u117 Z2862 117),(R Z7561 u44 44),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z271,Z4118,Z271,Z271⟩,⟨(R u91 Z958 91),(R Z5146 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1959,Z6892,Z1959,Z1959⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7759 u28 28) u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4438,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5351 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z7049 u44 44),Z2310,Z2310⟩,Z3424⟩,⟨⟨Z594,(R Z4755 u84 84),Z594,Z594⟩,⟨(R u126 Z1542 126),(R (R Z5760 u106 106) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2493,Z7263,Z2493,Z2493⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,Z4983,Z783,Z783⟩,⟨(R u100 Z1849 100),Z6762,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2894 56),Z7615,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4170 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z995 u28 28),(R Z5176 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1995 7),Z6927,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3254,(R Z7838 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z467,(R Z4564 u106 106),Z467,Z467⟩,⟨(R u56 Z1197 56),(R (R Z5388 u90 90) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2344 u125 125),Z7105,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3455⟩,⟨⟨(R u93 Z641 93),Z4783,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5809 u107 107),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7322 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3987 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z805,Z5034,Z805,Z805⟩,⟨(R u100 Z1866 100),(R Z6814 u44 44),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125),(R (R Z7693 u28 28) u44 44),(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2964 u89 89) u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5245,Z1088,Z1088⟩,⟨(R u56 Z2044 56),Z6970,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3317⟩,⟨⟨(R u91 Z522 91),(R Z4619 u107 107),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5609 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2409,(R Z7168 u44 44),Z2409,Z2409⟩,Z3509⟩,⟨⟨Z682,(R Z4849 u106 106),Z682,Z682⟩,⟨Z1640,Z6029,Z1640,Z1640⟩,⟨Z2658,(R Z7419 u44 44),Z2658,Z2658⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z710 7),(R Z4908 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z6527,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7491 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4060 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z887 u50 50),(R (R Z5087 u84 84) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1928,(R Z6878 u44 44),Z1928,Z1928⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7736 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4306 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5290,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2161 u46 46),Z7007,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3373⟩,⟨⟨Z582,Z4731,Z582,Z582⟩,⟨(R u93 Z1475 93),(R Z5718 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7236,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z748 71),Z4935,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),(R Z6738 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2866 117),Z7586,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z291,(R (R Z4127 u84 84) u90 90),Z291,Z291⟩,⟨Z973,(R (R Z5150 u84 84) u106 106),Z973,Z973⟩,⟨(R Z1973 u118 118),Z6896,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3202 126),(R (R Z7764 u28 28) u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4451,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R Z5366 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2320 u46 46),(R Z7064 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3430⟩,⟨⟨Z598,(R Z4760 u84 84),Z598,Z598⟩,⟨Z1563,(R Z5769 u106 106),Z1563,Z1563⟩,⟨Z2501,(R Z7283 u44 44),Z2501,Z2501⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z790,Z5004,Z790,Z790⟩,⟨(R u100 Z1854 100),(R Z6783 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7629 u44 44),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4183 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5195 u90 90),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u71 Z2010 71),Z6941,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3258 u125 125),Z7847,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4583 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1210,(R Z5395 u90 90),Z1210,Z1210⟩,⟨(R u126 Z2377 126),(R Z7129 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3470⟩,⟨⟨Z653,(R (R Z4790 u90 90) u107 107),Z653,Z653⟩,⟨(R u91 Z1597 91),Z5821,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2620,(R Z7349 u44 44),Z2620,Z2620⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z809,Z5049,Z809,Z809⟩,⟨(R u100 Z1870 100),Z6832,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z3018,Z7703,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1097 u30 30),Z5260,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2058,Z6976,Z2058,Z2058⟩,Z3322⟩,⟨⟨Z546,Z4644,Z546,Z546⟩,⟨(R u91 Z1375 91),(R Z5616 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2423,(R Z7178 u28 28),Z2423,Z2423⟩,Z3521⟩,⟨⟨Z686,(R Z4861 u106 106),Z686,Z686⟩,⟨Z1646,Z6111,Z1646,Z1646⟩,⟨(R Z2662 u113 113),Z7437,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z719 7),(R Z4913 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u36 36),Z6717,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7508 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4084 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z921,(R Z5119 u84 84),Z921,Z921⟩,⟨(R Z1945 u46 46),Z6884,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3115,(R Z7743 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z369 71),(R Z4311 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5305,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),(R Z7023 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3382⟩,⟨⟨Z586,Z4738,Z586,Z586⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),Z5736,(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2482,Z7245,Z2482,Z2482⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z768,(R (R Z4943 u90 90) u107 107),Z768,Z768⟩,⟨(R u100 Z1792 100),Z6749,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u56 Z2879 56),(R Z7590 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z295,(R Z4147 u84 84),Z295,Z295⟩,⟨Z980,(R (R Z5158 u84 84) u107 107),Z980,Z980⟩,⟨Z1977,Z6900,Z1977,Z1977⟩,⟨Z3211,(R Z7792 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z447,Z4467,Z447,Z447⟩,⟨Z1182,(R (R Z5374 u90 90) u106 106),Z1182,Z1182⟩,⟨Z2326,(R Z7072 u28 28),Z2326,Z2326⟩,Z3443⟩,⟨⟨(R Z623 u29 29),(R Z4767 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5788 u106 106),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨Z2505,(R Z7289 u44 44),Z2505,Z2505⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z796,(R Z5014 u106 106),Z796,Z796⟩,⟨(R u100 Z1858 100),Z6791,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2938 57),(R (R Z7648 u28 28) u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5200 u90 90),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u71 Z2018 71),(R Z6955 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3263 u125 125)⟩,⟨⟨Z493,(R Z4594 u107 107),Z493,Z493⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5402 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),(R Z7134 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3491⟩,⟨⟨(R Z673 u30 30),(R Z4797 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5837,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7360 u28 28),Z2634,Z2634⟩,Z3707⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨(R u1 Z817 1),(R (R Z5063 u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1895 u53 53),(R Z6841 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u57 Z3029 57),(R Z7714 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4271 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1102 u30 30),(R (R Z5268 u106 106) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2071,Z6986,Z2071,Z2071⟩,Z3328⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨(R u91 Z1385 91),(R Z5623 u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,Z7189,Z2435,Z2435⟩,Z3530⟩,⟨⟨Z692,(R Z4868 u107 107),Z692,Z692⟩,⟨Z1652,Z6271,Z1652,Z1652⟩,⟨Z2666,(R Z7447 u28 28),Z2666,Z2666⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z725 7),(R Z4920 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z6723,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u56 Z2831 56),Z7520,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z267,Z4103,Z267,Z267⟩,⟨(R Z941 u27 27),(R Z5126 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,⟨(R Z3119 u122 122),(R Z7752 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4430 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5344 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2287,Z7040,Z2287,Z2287⟩,Z3388⟩,⟨⟨Z590,Z4749,Z590,Z590⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5753 u106 106) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2488,(R Z7252 u28 28),Z2488,Z2488⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,(R Z4950 u90 90),Z777,Z777⟩,⟨(R u100 Z1845 100),(R Z6754 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u56 Z2885 56),(R Z7594 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4158 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z989,(R Z5165 u84 84),Z989,Z989⟩,⟨(R u7 Z1987 7),Z6915,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3234 u64 64),(R Z7828 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z456,Z4547,Z456,Z456⟩,⟨(R u56 Z1189 56),(R (R Z5381 u90 90) u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2334,Z7096,Z2334,Z2334⟩,Z3449⟩,⟨⟨(R u93 Z631 93),(R Z4774 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u91 Z1585 91),(R Z5795 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 Z2602 114),Z7298,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3979 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,(R Z5021 u107 107),Z801,Z801⟩,⟨(R u100 Z1862 100),(R Z6802 u44 44),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2944 57),(R Z7683 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4221,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1076,(R Z5237 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z515,(R Z4604 u107 107),Z515,Z515⟩,⟨(R u57 Z1244 57),(R Z5599 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2402,Z7155,Z2402,Z2402⟩,Z3501⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4830,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1635,Z5868,Z1635,Z1635⟩,⟨Z2648,(R Z7392 u44 44),Z2648,Z2648⟩,Z3715⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4044,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z6846 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3046 121),(R Z7719 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4278 u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1113,(R Z5275 u106 106),Z1113,Z1113⟩,⟨(R u57 Z2086 57),(R Z6994 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3341⟩,⟨⟨Z574,Z4667,Z574,Z574⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5630,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2450 u107 107),Z7195,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3545⟩,⟨⟨Z699,Z4876,Z699,Z699⟩,⟨Z1656,(R Z6333 u44 44),Z1656,Z1656⟩,⟨(R u56 Z2684 56),(R Z7452 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z704,Z4903,Z704,Z704⟩,⟨(R u65 Z1689 65),(R Z6495 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2761 117),(R Z7484 u44 44),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z194,Z4055,Z194,Z194⟩,⟨Z865,(R (R Z5081 u84 84) u90 90),Z865,Z865⟩,⟨Z1919,Z6867,Z1919,Z1919⟩,⟨Z3071,(R Z7729 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z362 71),(R Z4294 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),(R Z5283 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6999 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3357⟩,⟨⟨Z579,Z4706,Z579,Z579⟩,⟨(R u91 Z1430 91),Z5652,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,(R Z7217 u28 28),Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),Z4929,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1779,Z6733,Z1779,Z1779⟩,⟨(R u117 Z2863 117),(R Z7568 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z286,Z4119,Z286,Z286⟩,⟨(R u91 Z961 91),(R Z5147 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1963,Z6893,Z1963,Z1963⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7760 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4439,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R Z5363 u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2316 u46 46),Z7050,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3425⟩,⟨⟨Z595,(R Z4757 u84 84),Z595,Z595⟩,⟨(R u126 Z1546 126),(R Z5761 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2497,Z7275,Z2497,Z2497⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3895,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z785,Z4986,Z785,Z785⟩,⟨(R u100 Z1850 100),Z6773,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2897 56),(R Z7619 u44 44),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4171 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z996 u28 28),(R Z5177 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1996 7),(R Z6928 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3255,(R Z7843 u44 44),Z3255,Z3255⟩⟩,⟨⟨Z477,(R Z4570 u106 106),Z477,Z477⟩,⟨(R u56 Z1198 56),(R (R Z5389 u90 90) u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2345 u125 125),(R Z7124 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3456⟩,⟨⟨(R u93 Z644 93),(R Z4786 u90 90),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5810 u107 107),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7326,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3988 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5035,Z806,Z806⟩,⟨(R u100 Z1867 100),Z6815,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4234,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1089,Z5246,Z1089,Z1089⟩,⟨(R u56 Z2046 56),Z6971,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3318⟩,⟨⟨(R u91 Z525 91),Z4623,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1372 91),(R Z5610 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2411,Z7173,Z2411,Z2411⟩,Z3512⟩,⟨⟨Z683,Z4857,Z683,Z683⟩,⟨Z1642,Z6031,Z1642,Z1642⟩,⟨Z2659,Z7420,Z2659,Z2659⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z713 7),(R Z4910 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z6555 u28 28) u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7497 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4071,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u114 Z897 114),(R Z5116 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1931,(R Z6879 u44 44),Z1931,Z1931⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7737 u28 28) u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4307 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5291,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7016,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3375⟩,⟨⟨Z583,(R Z4733 u84 84),Z583,Z583⟩,⟨(R u93 Z1476 93),(R Z5720 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7241,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z749 71),Z4936,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),(R Z6744 u44 44),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2868,Z7587,Z2868,Z2868⟩⟩,⟨⟨Z292,(R Z4138 u84 84),Z292,Z292⟩,⟨Z974,(R (R Z5152 u84 84) u106 106),Z974,Z974⟩,⟨(R Z1974 u118 118),(R Z6897 u44 44),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7766 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R Z5371 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2321,Z7068,Z2321,Z2321⟩,Z3433⟩,⟨⟨Z599,(R Z4761 u84 84),Z599,Z599⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5772 u106 106),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨Z2502,Z7285,Z2502,Z2502⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z791,Z5007,Z791,Z791⟩,⟨(R u100 Z1855 100),Z6786,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7639 u44 44),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4186 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1051 93),(R Z5197 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2012 71),(R Z6942 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3259 u125 125),(R Z7849 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4586 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1222,(R Z5396 u90 90),Z1222,Z1222⟩,⟨(R u126 Z2382 126),(R Z7130 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3471⟩,⟨⟨Z654,(R Z4791 u90 90),Z654,Z654⟩,⟨(R u91 Z1598 91),Z5822,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2623,(R Z7356 u28 28),Z2623,Z2623⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4012 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z810,Z5056,Z810,Z810⟩,⟨Z1871,(R Z6835 u44 44),Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z7705,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z334,Z4250,Z334,Z334⟩,⟨(R Z1098 u30 30),Z5261,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u100 Z2061 100),(R Z6978 u44 44),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3323⟩,⟨⟨Z547,Z4645,Z547,Z547⟩,⟨(R u91 Z1376 91),(R Z5617 u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2425,Z7179,Z2425,Z2425⟩,Z3524⟩,⟨⟨Z687,(R Z4863 u106 106),Z687,Z687⟩,⟨Z1649,Z6127,Z1649,Z1649⟩,⟨(R Z2663 u113 113),Z7442,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z720 7),(R Z4914 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6718,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u62 Z2792 62),(R Z7512 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z924,(R Z5120 u84 84),Z924,Z924⟩,⟨(R Z1948 u46 46),Z6885,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3116,(R Z7745 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z370 71),Z4426,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5312,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),Z7025,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3384⟩,⟨⟨Z587,(R Z4741 u106 106),Z587,Z587⟩,⟨(R (R u93 Z1497 93) u125 125),Z5737,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2485,Z7246,Z2485,Z2485⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z770,(R Z4944 u90 90),Z770,Z770⟩,⟨(R u100 Z1794 100),Z6750,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u56 Z2881 56),(R Z7591 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z296,(R (R Z4150 u84 84) u106 106),Z296,Z296⟩,⟨Z982,(R (R Z5160 u84 84) u107 107),Z982,Z982⟩,⟨(R u7 Z1981 7),Z6905,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,Z7821,Z3231,Z3231⟩⟩,⟨⟨Z450,(R Z4515 u106 106),Z450,Z450⟩,⟨Z1183,(R (R Z5375 u90 90) u106 106),Z1183,Z1183⟩,⟨Z2328,(R Z7078 u44 44),Z2328,Z2328⟩,Z3445⟩,⟨⟨(R Z625 u29 29),(R Z4768 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1581 93),(R Z5789 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2506,Z7290,Z2506,Z2506⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3975,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z797,(R Z5016 u106 106),Z797,Z797⟩,⟨(R u100 Z1859 100),Z6793,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2940 57),(R Z7649 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1060 93),(R Z5201 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),Z6957,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3291 126)⟩,⟨⟨Z497,(R Z4595 u107 107),Z497,Z497⟩,⟨(R Z1232 u120 120),(R Z5410 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2394 126),(R Z7135 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3495⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4798 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z7361 u28 28),Z2644,Z2644⟩,Z3708⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),(R Z6843 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3030 57),Z7715,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4274 u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,(R Z5269 u106 106),Z1103,Z1103⟩,⟨(R u100 Z2074 100),Z6987,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3333⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4655,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1387 91),(R Z5624 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,Z7191,Z2437,Z2437⟩,Z3531⟩,⟨⟨Z693,(R Z4869 u107 107),Z693,Z693⟩,⟨Z1653,Z6273,Z1653,Z1653⟩,⟨(R u56 Z2671 56),(R Z7448 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z733 71),(R Z4921 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1751 100),Z6725,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u56 Z2832 56),(R Z7526 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z268,Z4113,Z268,Z268⟩,⟨(R Z942 u27 27),(R (R Z5138 u84 84) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1952,Z6889,Z1952,Z1952⟩,⟨(R Z3120 u122 122),(R Z7753 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4431 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5345 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2288 100),Z7042,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3390⟩,⟨⟨Z591,Z4750,Z591,Z591⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5754 u106 106) u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2489,(R (R Z7253 u28 28) u44 44),Z2489,Z2489⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z778,(R Z4951 u90 90),Z778,Z778⟩,⟨(R u100 Z1846 100),Z6757,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u56 Z2888 56),(R Z7595 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4162 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z992 u28 28),(R Z5170 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3235 u64 64),(R Z7829 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4554 u106 106) u107 107),Z459,Z459⟩,⟨(R u56 Z1191 56),(R (R Z5382 u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2336,(R Z7097 u28 28),Z2336,Z2336⟩,Z3451⟩,⟨⟨Z632,Z4776,Z632,Z632⟩,⟨(R u91 Z1586 91),(R Z5797 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7301,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,(R Z5024 u107 107),Z802,Z802⟩,⟨(R u100 Z1863 100),Z6804,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2947 57),(R Z7690 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4222,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1077,(R Z5238 u107 107),Z1077,Z1077⟩,⟨Z2030,Z6965,Z2030,Z2030⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z517 u27 27),(R Z4614 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5606,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2404,Z7158,Z2404,Z2404⟩,Z3503⟩,⟨⟨Z679,Z4833,Z679,Z679⟩,⟨Z1637,Z5971,Z1637,Z1637⟩,⟨Z2649,(R Z7393 u44 44),Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4046,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u65 Z843 65),(R Z5072 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R Z6847 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7721,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4282 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R Z5276 u106 106),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R Z6995 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨Z575,Z4670,Z575,Z575⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5631,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2451,(R Z7198 u44 44),Z2451,Z2451⟩,Z3546⟩,⟨⟨Z700,Z4881,Z700,Z700⟩,⟨Z1657,Z6357,Z1657,Z1657⟩,⟨(R u114 Z2694 114),(R Z7470 u44 44),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),Z6515,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7485 u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z866,(R (R Z5083 u84 84) u90 90),Z866,Z866⟩,⟨Z1924,Z6869,Z1924,Z1924⟩,⟨(R (R Z3092 u44 44) u64 64),Z7732,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4295 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),Z5285,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7000 u28 28),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3359⟩,⟨⟨Z580,Z4707,Z580,Z580⟩,⟨Z1439,(R Z5715 u106 106),Z1439,Z1439⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7223 u44 44),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,Z6735,Z1782,Z1782⟩,⟨(R u117 Z2864 117),(R Z7578 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z288,(R Z4123 u84 84),Z288,Z288⟩,⟨(R Z966 u84 84),(R (R (R Z5148 u84 84) u106 106) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,Z6894,Z1965,Z1965⟩,⟨(R u62 Z3181 62),(R Z7761 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4442,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R Z5364 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2318 u46 46),Z7051,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3427⟩,⟨⟨Z596,(R (R Z4758 u84 84) u106 106),Z596,Z596⟩,⟨Z1553,(R Z5766 u106 106),Z1553,Z1553⟩,⟨Z2498,Z7276,Z2498,Z2498⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3899,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z787,Z4989,Z787,Z787⟩,⟨(R u100 Z1852 100),Z6780,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7627 u44 44),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5186 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6930,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,(R Z7844 u44 44),Z3256,Z3256⟩⟩,⟨⟨(R Z487 u90 90),(R Z4571 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u56 Z1200 56),(R Z5390 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2346 u125 125),Z7126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3458⟩,⟨⟨Z647,(R Z4788 u90 90),Z647,Z647⟩,⟨(R u93 Z1594 93),(R Z5816 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2613,Z7337,Z2613,Z2613⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3998,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z807,Z5040,Z807,Z807⟩,⟨(R u100 Z1868 100),Z6816,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4235,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1092,(R Z5258 u106 106),Z1092,Z1092⟩,⟨(R Z2052 u36 36),(R Z6972 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3319⟩,⟨⟨(R u91 Z531 91),Z4631,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1373 91),(R Z5612 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2413,Z7175,Z2413,Z2413⟩,Z3517⟩,⟨⟨Z684,Z4858,Z684,Z684⟩,⟨Z1643,Z6057,Z1643,Z1643⟩,⟨(R Z2660 u113 113),Z7421,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z714 7),(R (R Z4911 u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6689 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7499,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4082 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u114 Z909 114),(R (R Z5117 u84 84) u106 106),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1937,(R Z6880 u44 44),Z1937,Z1937⟩,⟨Z3103,(R Z7740 u28 28),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z367 71),(R Z4308 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,Z7020,Z2204,Z2204⟩,Z3376⟩,⟨⟨Z584,Z4734,Z584,Z584⟩,⟨(R u93 Z1487 93),(R Z5723 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7242,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z751 71),(R Z4939 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),Z6745,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2869,(R Z7588 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z293,(R Z4139 u84 84),Z293,Z293⟩,⟨Z976,(R (R Z5155 u84 84) u106 106),Z976,Z976⟩,⟨(R Z1975 u118 118),Z6898,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3209 126),Z7780,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z436 u89 89),Z4463,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1174 71),(R Z5372 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2323,Z7069,Z2323,Z2323⟩,Z3439⟩,⟨⟨(R Z620 u29 29),(R Z4763 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1578 u27 27),(R Z5773 u106 106),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2503,(R Z7287 u44 44),Z2503,Z2503⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,Z5010,Z794,Z794⟩,⟨(R u100 Z1856 100),(R Z6789 u44 44),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7646 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4187 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1053 117),(R (R Z5198 u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z6946,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3260 u125 125),(R Z7850 u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4587 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1229 u84 84),(R Z5398 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2384 126),(R Z7132 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3472⟩,⟨⟨Z657,(R Z4792 u90 90),Z657,Z657⟩,⟨Z1606,Z5830,Z1606,Z1606⟩,⟨Z2629,(R Z7357 u28 28),Z2629,Z2629⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,(R (R Z5057 u84 84) u90 90),Z811,Z811⟩,⟨Z1893,Z6837,Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z7711,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4262 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1100 u30 30),Z5266,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u100 Z2067 100),Z6980,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3324⟩,⟨⟨Z548,Z4646,Z548,Z548⟩,⟨(R u91 Z1377 91),(R Z5618 u107 107),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2429,Z7182,Z2429,Z2429⟩,Z3527⟩,⟨⟨Z689,(R Z4866 u106 106),Z689,Z689⟩,⟨Z1650,Z6247,Z1650,Z1650⟩,⟨Z2664,(R Z7445 u28 28),Z2664,Z2664⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z722 7),(R Z4916 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 (R u100 Z1741 100) 114),Z6719,(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨Z2825,(R Z7518 u44 44),Z2825,Z2825⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R Z938 u27 27),(R Z5122 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1949 u46 46),Z6886,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3117,(R (R Z7750 u28 28) u44 44),Z3117,Z3117⟩⟩,⟨⟨Z386,Z4427,Z386,Z386⟩,⟨(R u7 Z1145 7),(R (R Z5342 u90 90) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2285 100),(R Z7031 u44 44),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3385⟩,⟨⟨Z588,Z4743,Z588,Z588⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z5745,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2486,Z7247,Z2486,Z2486⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z771,(R Z4945 u90 90),Z771,Z771⟩,⟨(R u100 Z1797 100),Z6751,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u56 Z2882 56),(R Z7592 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z297,(R (R Z4151 u84 84) u106 106),Z297,Z297⟩,⟨Z983,(R (R Z5163 u84 84) u107 107),Z983,Z983⟩,⟨(R u7 Z1984 7),Z6906,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3232 u64 64),Z7825,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z452,Z4523,Z452,Z452⟩,⟨Z1184,(R (R Z5377 u90 90) u106 106),Z1184,Z1184⟩,⟨Z2330,Z7079,Z2330,Z2330⟩,Z3446⟩,⟨⟨(R u93 Z628 93),Z4771,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1582 93),(R Z5791 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2521 57),Z7292,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3976,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z798,(R Z5019 u106 106),Z798,Z798⟩,⟨(R u100 Z1860 100),Z6795,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2941 57),(R Z7650 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4211,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5206 u90 90),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u71 Z2021 71),Z6959,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3293 126)⟩,⟨⟨Z500,(R Z4602 u107 107),Z500,Z500⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5417 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2396 u106 106),(R Z7136 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3498⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4828 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5846,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z7381,Z2645,Z2645⟩,Z3710⟩⟩,⟨⟨⟨Z162,Z4042,Z162,Z162⟩,⟨(R u1 Z825 1),(R Z5065 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R (R Z6844 u28 28) u44 44),Z1899,Z1899⟩,⟨(R u57 Z3032 57),Z7716,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4275 u90 90) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,(R Z5270 u106 106),Z1105,Z1105⟩,⟨(R Z2080 u120 120),(R Z6988 u44 44),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3335⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4665,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5625,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2448 u107 107),(R Z7192 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3533⟩,⟨⟨Z695,(R Z4871 u107 107),Z695,Z695⟩,⟨Z1654,Z6305,Z1654,Z1654⟩,⟨(R u56 Z2673 56),(R (R Z7449 u28 28) u44 44),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z736 71),Z4924,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z6726,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R u56 Z2834 56),(R (R Z7527 u28 28) u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z269,Z4114,Z269,Z269⟩,⟨(R Z943 u27 27),(R Z5140 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z6890,Z1954,Z1954⟩,⟨(R Z3121 u122 122),(R Z7754 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4434 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5347 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z7043 u28 28),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,Z3413⟩,⟨⟨Z592,(R Z4751 u84 84),Z592,Z592⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5756 u106 106) u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2490,(R Z7254 u28 28),Z2490,Z2490⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z779,(R Z4981 u106 106),Z779,Z779⟩,⟨(R u100 Z1847 100),(R Z6760 u44 44),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u56 Z2890 56),(R Z7596 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4163 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z993,(R Z5171 u84 84),Z993,Z993⟩,⟨(R u7 Z1992 7),(R Z6922 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3245,Z7832,Z3245,Z3245⟩⟩,⟨⟨Z460,(R (R Z4555 u106 106) u107 107),Z460,Z460⟩,⟨Z1193,(R (R Z5383 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2339,(R Z7103 u44 44),Z2339,Z2339⟩,Z3452⟩,⟨⟨(R u93 Z635 93),Z4777,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1588,(R Z5800 u107 107),Z1588,Z1588⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7303 u44 44),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3985 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z803,(R Z5027 u107 107),Z803,Z803⟩,⟨(R u100 Z1864 100),Z6807,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2948 57),(R Z7691 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u56 Z2033 56),Z6966,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z518 u27 27),(R Z4615 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5607,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2407,(R Z7163 u44 44),Z2407,Z2407⟩,Z3505⟩,⟨⟨Z680,Z4836,Z680,Z680⟩,⟨Z1638,(R Z5991 u28 28),Z1638,Z1638⟩,⟨Z2656,Z7412,Z2656,Z2656⟩,Z3718⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4050 u84 84),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u65 Z849 65),(R (R Z5075 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z6857,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3055 121),(R Z7723 u44 44),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4283 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R Z5277 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2095 57),(R Z6996 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352⟩,⟨⟨Z576,Z4671,Z576,Z576⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5636,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2452 u107 107),Z7199,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3550⟩,⟨⟨Z701,Z4882,Z701,Z701⟩,⟨(R u1 Z1663 1),Z6359,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z7471,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33398 ok33398)
