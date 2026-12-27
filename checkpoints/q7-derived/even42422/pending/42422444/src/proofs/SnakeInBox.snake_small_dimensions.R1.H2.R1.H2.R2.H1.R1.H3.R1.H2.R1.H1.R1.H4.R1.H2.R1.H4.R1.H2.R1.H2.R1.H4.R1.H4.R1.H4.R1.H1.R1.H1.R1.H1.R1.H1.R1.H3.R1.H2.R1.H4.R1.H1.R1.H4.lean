import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s28742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116994970222805003) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 6845808692) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453641) (lf 7674755336560062316552) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007229) (lf 972878685722574886) (lf 2007229) (lf 2007229))) (node (node (lf 352267) (lf 7084387479601361141788) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 1026922976333447226) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486509076) (lf 891813890684928012) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227943) (lf 1044943977549987910) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 136351656640566) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1026940568519524438) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 8560262109091584475156) (lf 8523604055) (lf 8523604055)) (lf 3178841)) (node (node (lf 102814874558611) (lf 837764095536480300) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 828743704423596040) (lf 1581121) (lf 1581121)) (node (lf 1908913) (lf 7305658338692754096160) (lf 1908913) (lf 1908913)) (lf 85766739034123))) (node (node (node (lf 1597573) (lf 1026937269984591883) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 837769593094619190) (lf 12013854883) (lf 12013854883)) (node (lf 6107553867) (lf 7231790286609372577804) (lf 6107553867) (lf 6107553867)) (node (lf 3449251) (lf 891813892698193962) (lf 3449251) (lf 3449251))) (node (node (lf 774704907278172292) (lf 1026906483658915868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 1116998268757803072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106488855) (lf 8191264172823892541452) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424565) (lf 7969903271426765963326) (lf 3424565) (lf 3424565))) (node (node (lf 117108525670533) (lf 12885737536) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 972852294557827080) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 7305658333195195957270) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 1279039888305635340) (lf 954857687458938924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869299194305052832) (lf 828750301493461000) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2007219) (lf 7969849211738563002400) (lf 2007219) (lf 2007219)) (lf 14228185172))) (node (node (node (lf 4630585349) (lf 10469408796) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642884) (lf 9150539923744552026166) (lf 125355869642884) (lf 125355869642884)) (node (lf 1495239061718728716) (lf 6272586616372495335436) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 3244303) (lf 7305766433879904206896) (lf 3244303) (lf 3244303))) (node (node (lf 2214731789) (lf 1116978477951549468) (lf 2214731789) (lf 2214731789)) (node (lf 12953460881) (lf 1116998268758048832) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 828750302298767380) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375425) (lf 8191327254005001420868) (lf 3375425) (lf 3375425))) (node (node (lf 10805764233) (lf 14630469718) (lf 10805764233) (lf 10805764233)) (node (lf 855787295844221082) (lf 134702523777060) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280612) (lf 7305793441184017317910) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408249)) (node (node (lf 8117288054694580748428) (lf 100062403674164) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899512387) (lf 8191102041038283653128) (lf 4899512387) (lf 4899512387)) (node (lf 8523817079) (lf 8560289137286418513952) (lf 8523817079) (lf 8523817079)) (lf 94561490010123))) (node (node (node (lf 188423) (lf 9150359765465805717532) (lf 188423) (lf 188423)) (node (lf 10994520702001000833034) (lf 864793389882146874) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6107603027) (lf 7453232280287582666764) (lf 6107603027) (lf 6107603027)) (node (lf 3277083) (lf 891817192172601406) (lf 3277083) (lf 3277083))) (node (node (lf 11879587985) (lf 589876) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703188) (lf 125351171489864) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 8191147083631627206676) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 828750302433935496) (lf 94562832252972) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823350956087) (lf 1103509465208782916) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 828753601236353050) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 10805829787) (lf 1116998268757737524) (lf 10805829787) (lf 10805829787)) (node (lf 47834058006599) (lf 7231979435594699227144) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905775456473) (lf 8191246171619522560036) (lf 136905775456473) (lf 136905775456473)) (lf 136347495333899)))) (node (node (node (node (lf 548869) (lf 981890277923356683) (lf 548869) (lf 548869)) (node (lf 12953329809) (lf 119853613269044) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852101) (lf 8191327221019652587528) (lf 48933703852101) (lf 48933703852101)) (node (lf 1720444884832141374) (lf 8191210143922015158310) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1400971) (lf 8043618171436002656284) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 8412697184591615311930) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330785941) (lf 999900281742016524) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195179) (lf 999913478834339920) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8456552534) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827034) (lf 8191048005539336503318) (lf 1827034) (lf 1827034)) (lf 3440987)) (node (node (lf 120409073868947) (lf 864785692227010604) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 7969660047360073564168) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1007735) (lf 828755800662294560) (lf 1007735) (lf 1007735)) (lf 1026906483658555403))) (node (node (node (lf 1597575) (lf 125351037157387) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 7822284278442500816950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860392116362) (lf 7969660049559096819724) (lf 119860392116362) (lf 119860392116362)) (node (lf 3178761) (lf 1044936280029069354) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 954848889755303964) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 9150539929242110165056) (lf 3154468903) (lf 3154468903)) (node (lf 65426780905495) (lf 8560226075896518934540) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359031) (lf 8191327250706466537534) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 704584) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 666609718919331852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024035) (lf 828755799991205910) (lf 6913024035) (lf 6913024035)) (lf 3457383)) (node (node (lf 103914654638235) (lf 94566456410156) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 7969714090555602108424) (lf 4765294659) (lf 4765294659)) (node (lf 1859795) (lf 7674728328156437577760) (lf 1859795) (lf 1859795)) (lf 704523))) (node (node (node (lf 9463472261) (lf 10469572636) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1116992771199778870) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 7453178237092054122508) (lf 5436465223) (lf 5436465223)) (node (lf 3178773) (lf 7674728336952530599984) (lf 3178773) (lf 3178773))) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 1026937269984591944) (lf 3959857203) (lf 3959857203)) (node (lf 16644776148) (lf 7969714097152671875092) (lf 16644776148) (lf 16644776148)) (node (lf 3522881) (lf 7969930297422576746566) (lf 3522881) (lf 3522881))) (node (node (lf 14563860617) (lf 1032278) (lf 14563860617) (lf 14563860617)) (node (lf 12953559227) (lf 1103500666968145956) (lf 12953559227) (lf 12953559227)) (node (lf 128108474425541) (lf 7969885235038023893014) (lf 128108474425541) (lf 128108474425541)) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 102260353220660) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6778691653) (lf 828759097586614280) (lf 6778691653) (lf 6778691653)) (node (lf 8523800679) (lf 7305703376888051138596) (lf 8523800679) (lf 8523800679)) (lf 981879282806915083))) (node (node (node (lf 1237127) (lf 85767678754844) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 102260353335354) (lf 12550774955) (lf 12550774955)) (node (lf 14295916739) (lf 7010528436916257636364) (lf 14295916739) (lf 14295916739)) (node (lf 3440925) (lf 999903583229689918) (lf 3440925) (lf 3440925))) (node (node (lf 1204243) (lf 15301640244) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 136347898544200) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253801626) (lf 972878684514615316) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391821)) (node (node (lf 972878685320429704) (lf 94564845518892) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 69823216705591) (lf 972891876976427088) (lf 69823216705591) (lf 69823216705591)) (node (lf 1621361843598295112) (lf 909828290133966874) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3539327)) (node (node (lf 10671579287) (lf 125351037042740) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 8191210127429340741640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1121531563521933528) (lf 8191327236412815376420) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 864791188308672523)))) (node (node (node (node (lf 286739) (lf 116553870278667) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 125352782102580) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 5682263784414951669772) (lf 48933166948361) (lf 48933166948361)) (node (lf 3187075) (lf 7969885243834116915238) (lf 3187075) (lf 3187075))) (node (node (lf 80999653353768227677749252) (lf 864776895194464284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 1116994970223165498) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330671253) (lf 7969849200743446724620) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457325) (lf 1044957171689521246) (lf 3457325) (lf 3457325))) (node (node (lf 46732801122309) (lf 12483084346) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925142) (lf 1117012562812010586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376071249) (lf 8191075027137100775446) (lf 6376071249) (lf 6376071249)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 864785694911365164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691421857) (lf 7969669054559328321544) (lf 106115691421857) (lf 106115691421857)) (node (lf 1007715) (lf 855785095008075808) (lf 1007715) (lf 1007715)) (lf 11543085067))) (node (node (node (lf 1335443) (lf 1026940568519524363) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 954863182198407222) (lf 55528894275589) (lf 55528894275589)) (node (lf 7315480645) (lf 6272568601973985820684) (lf 7315480645) (lf 7315480645)) (node (lf 3293449) (lf 8191327239711350259754) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 1116978477548617756) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 105559962075200) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 6051207677487115059220) (lf 5973401685) (lf 5973401685)) (node (lf 3359035) (lf 7969885260326791331908) (lf 3359035) (lf 3359035))) (node (node (lf 84023517546408279781031942) (lf 16643981384) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559963) (lf 134702523645972) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 7969786155846221561878) (lf 1859779) (lf 1859779)) (lf 3285391)) (node (node (lf 103914386186381) (lf 9150611975841031946284) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161584323) (lf 7305649318299359805448) (lf 14161584323) (lf 14161584323)) (node (lf 991349) (lf 7969885240535582031904) (lf 991349) (lf 991349)) (lf 15301959780))) (node (node (node (lf 10000375941) (lf 125354795368476) (lf 10000375941) (lf 10000375941)) (node (lf 100066766635142) (lf 981884782781349942) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989319) (lf 7231844329804901122060) (lf 6375989319) (lf 6375989319)) (node (lf 3162391) (lf 8191246178216592326704) (lf 3162391) (lf 3162391))) (node (node (lf 5436219409) (lf 119858310889516) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 119852807929928) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002698) (lf 7969732111551181389844) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227975) (lf 8560262136579375169606) (lf 3227975) (lf 3227975))) (node (node (lf 14563942549) (lf 14630764634) (lf 14563942549) (lf 14563942549)) (node (lf 12953559197) (lf 101166479269930) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867797004484) (lf 8560262110191096102934) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3375485)) (node (node (lf 4228128799) (lf 1116994970222805044) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 855785093397463048) (lf 116561454579844) (lf 116561454579844)) (node (lf 7986667575) (lf 882806693040783396) (lf 7986667575) (lf 7986667575)) (lf 100059182432267))) (node (node (node (lf 9740205138888510980100) (lf 85770363109404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 102263037689914) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 8560054939110678544396) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178785) (lf 936856486981271620) (lf 3178785) (lf 3178785))) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 116556688965716) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853149) (lf 7969876226739257507860) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 50031738724379) (lf 819749695013699628) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 5903588682303826657288) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859755) (lf 8191210137324945391642) (lf 1859755) (lf 1859755)) (lf 10470088732)) (node (node (lf 14966579351) (lf 116554004594740) (lf 14966579351) (lf 14966579351)) (node (lf 13356253318) (lf 7969876220142187741192) (lf 13356253318) (lf 13356253318)) (node (lf 1121530463204868280) (lf 8560054953404329705510) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1026920777309929483)))) (node (node (node (node (lf 1106053) (lf 9060728904) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 7822257256844736544822) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 6272559594774731063308) (lf 57729796874249) (lf 57729796874249)) (node (lf 3260675) (lf 8560262118987189125158) (lf 3260675) (lf 3260675))) (node (node (lf 6346382602072256233604) (lf 864776898818342940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846773498580123812) (lf 105558888218688) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002017000365523092) (lf 7969876222341210996748) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244337) (lf 7674737351848366751806) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1103464381204840456) (lf 12953526455) (lf 12953526455)) (node (lf 193520355442768) (lf 7305649325995941199894) (lf 193520355442768) (lf 193520355442768)) (lf 3490145)) (node (node (lf 18143888236557) (lf 1116987273641525292) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 7231817306008113594376) (lf 106115557171377) (lf 106115557171377)) (node (lf 811059) (lf 972878685319921696) (lf 811059) (lf 811059)) (lf 12885426187))) (node (node (node (lf 1089541) (lf 1117018059967332363) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 100064014434358) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436383245) (lf 7453160222693544607756) (lf 5436383245) (lf 5436383245)) (node (lf 3244301) (lf 936849889374634032) (lf 3244301) (lf 3244301))) (node (node (lf 1302663) (lf 9150566931048665137180) (lf 1302663) (lf 1302663)) (node (lf 1369129474381430800) (lf 9150566950839874437184) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8120901719) (lf 7231817312605183361044) (lf 8120901719) (lf 8120901719)) (node (lf 3506491) (lf 7969903274725300846660) (lf 3506491) (lf 3506491))) (node (node (lf 10805764245) (lf 125358553464916) (lf 10805764245) (lf 10805764245)) (node (lf 105015911276699) (lf 1103492969715548186) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971941) (lf 936849887629803542) (lf 59930430971941) (lf 59930430971941)) (lf 3424627)) (node (node (lf 121506840682637) (lf 100060390408244) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 828753600028393480) (lf 15235342531) (lf 15235342531)) (node (lf 2040053) (lf 8191291205416773091360) (lf 2040053) (lf 2040053)) (lf 1138790))) (node (node (node (lf 13221666949) (lf 774704902646890524) (lf 13221666949) (lf 13221666949)) (node (lf 100066766635142) (lf 864793387868880954) (lf 100066766635142) (lf 100066766635142)) (node (lf 663625) (lf 828752500785184780) (lf 663625) (lf 663625)) (node (lf 3293463) (lf 8191327243009885143088) (lf 3293463) (lf 3293463))) (node (node (lf 14026940557) (lf 11543756844) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 8456421448) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 8191102047635353419796) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408201) (lf 8191327260602071187536) (lf 3408201) (lf 3408201))) (node (node (lf 12416458889) (lf 16643981414) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244535) (lf 134704671424600) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 3473789)) (node (node (lf 6375596059) (lf 105558888153140) (lf 6375596059) (lf 6375596059)) (node (lf 125358554259588) (lf 936849886690279432) (lf 125358554259588) (lf 125358554259588)) (node (lf 13872496543863466164312) (lf 972878685588357156) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116553870114827))) (node (node (node (lf 79174032212100) (lf 8043600157037493141532) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964941) (lf 954865382429720634) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623812) (lf 8191147079233580695564) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227941) (lf 909835988728627270) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 12214517814) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9150611997831264501844) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087639) (lf 7674755343157132083220) (lf 6376087639) (lf 6376087639)) (lf 3539285)) (node (node (lf 85232590957989897477251082) (lf 819749698637578284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583414) (lf 7674476113383164837896) (lf 105565935583414) (lf 105565935583414)) (node (lf 893029) (lf 7969930273233320935450) (lf 893029) (lf 893029)) (lf 85765396856843)) (node (node (lf 4362346525) (lf 1117009263874179124) (lf 4362346525) (lf 4362346525)) (node (lf 57729259987013) (lf 7674737322161552801800) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007725) (lf 882806693175001126) (lf 1007725) (lf 1007725)) (lf 954865381221548043))))) (node (node (node (node (node (lf 90117) (lf 102263037575179) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 136347495612468) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745223) (lf 7969930263337716285448) (lf 57730333745223) (lf 57730333745223)) (node (lf 1810621) (lf 999900283486847014) (lf 1810621) (lf 1810621))) (node (node (lf 614411) (lf 837755297430192156) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 102261427191866) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237843) (lf 909828289194442764) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 12214845494) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1117012562409111638) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376054815) (lf 8560289130689348747284) (lf 6376054815) (lf 6376054815)) (lf 3277145)) (node (node (lf 120407060603027) (lf 9150422824656682041388) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 7231790284410349322248) (lf 35738356162593) (lf 35738356162593)) (node (lf 1712305) (lf 7674593220167616217120) (lf 1712305) (lf 1712305)) (lf 954848888546885643))) (node (node (node (lf 1138823) (lf 1117009263874179083) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 9150422830154240180278) (lf 15235080355) (lf 15235080355)) (node (lf 6107521091) (lf 7305577262904345001996) (lf 6107521091) (lf 6107521091)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 1116978477548503068) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 105561572573248) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470487) (lf 8560199054298754662412) (lf 52232641470487) (lf 52232641470487)) (node (lf 3473717) (lf 7969930293024530235454) (lf 3473717) (lf 3473717))) (node (node (lf 954848892909928580) (lf 136352327729216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 1103509461182251016) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7674593214670058078230) (lf 6913040483) (lf 6913040483)) (lf 3457381)) (node (node (lf 1279038238836817932) (lf 981879282807259180) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869299194036617376) (lf 7231844327605877866504) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2023651) (lf 8191210140623480274976) (lf 2023651) (lf 2023651)) (lf 14227767307))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 954863185017077814) (lf 1368103) (lf 1368103)) (node (lf 1495254454881517580) (lf 828747003226963980) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 3260687) (lf 7969849220534656024624) (lf 3260687) (lf 3260687))) (node (node (lf 3288473613) (lf 11543150636) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 105561572819008) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901705) (lf 7231844334202947633172) (lf 8120901705) (lf 8120901705)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193))) (node (node (lf 12416458903) (lf 15301640278) (lf 12416458903) (lf 12416458903)) (node (lf 855787295844155546) (lf 101166076616740) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678058756990325784612) (lf 7674728322658879438870) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3424633)) (node (node (lf 8117414157133615939732) (lf 1116992771199516724) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5704851525) (lf 8560036922513145774088) (lf 5704851525) (lf 5704851525)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495)) (lf 819749693805658123))) (node (node (node (lf 319495) (lf 774704906270769180) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 9150449853951027707962) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 7969741114352389636108) (lf 6107619411) (lf 6107619411)) (node (lf 3326235) (lf 909831590682116158) (lf 3326235) (lf 3326235))) (node (node (lf 14027071633) (lf 14227767348) (lf 14027071633) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 1117018059967332424) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 855785094202769428) (lf 120410684874907) (lf 120410684874907)) (lf 3244363)) (node (node (lf 972865490509791368) (lf 94563771777068) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823350956079) (lf 1103500669249847366) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273498697) (lf 828755800259641370) (lf 57731273498697) (lf 57731273498697)) (lf 3408255)) (node (node (lf 10805829783) (lf 116553870278708) (lf 10805829783) (lf 10805829783)) (node (lf 56630151028807) (lf 7305766411889671651336) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905775456441) (lf 8560181053094384680996) (lf 136905775456441) (lf 136905775456441)) (lf 8456142859)))) (node (node (node (node (lf 155659) (lf 1026926274868150283) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 1117012562409111604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874309) (lf 8560262102494514708488) (lf 57729796874309) (lf 57729796874309)) (node (lf 14093884496544902398014) (lf 7305793449980110340134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1663115) (lf 8412553052910864777244) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 9150566947541339553850) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 1044936278015803404) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244331) (lf 1044949475108126800) (lf 3244331) (lf 3244331))) (node (node (lf 46732801122323) (lf 12482953274) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 136347898544214) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967062686) (lf 7305631311597431685142) (lf 14967062686) (lf 14967062686)) (lf 3473755)) (node (node (lf 6862900449933387776138) (lf 8412580083304722071596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 7231799291609604079624) (lf 175926222913568) (lf 175926222913568)) (node (lf 974947) (lf 828759099197227040) (lf 974947) (lf 974947)) (lf 1116978478555529244))) (node (node (node (lf 1204363) (lf 136348502523990) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 864791189785149494) (lf 1351717) (lf 1351717)) (node (lf 5436432453) (lf 8191020978444014092300) (lf 5436432453) (lf 5436432453)) (node (lf 3211529) (lf 8560145027595900534826) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 9150539909450900865052) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 954868682575216704) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 8191327223218675843084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408183) (lf 8560262132181328658494) (lf 3408183) (lf 3408183))) (node (node (lf 10256632915856606773254) (lf 14630469704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957843482) (lf 134702523580428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876195) (lf 7969759134248457289750) (lf 1876195) (lf 1876195)) (lf 3178857)) (node (node (lf 121506840682651) (lf 8412697176895033917484) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (node (lf 1859763) (lf 7969876233336327274528) (lf 1859763) (lf 1859763)) (lf 14630469643))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 100064014549046) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 7674539165976971395084) (lf 6376005711) (lf 6376005711)) (node (lf 3195157) (lf 7969876242132420296752) (lf 3195157) (lf 3195157))) (node (node (lf 5435957257) (lf 11543314476) (lf 5435957257) (lf 5435957257)) (node (lf 3557187619) (lf 116555078336584) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 6493992585651732906004) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8191291226307494019142) (lf 3547567) (lf 3547567))) (node (node (lf 14564139159) (lf 125358956118106) (lf 14564139159) (lf 14564139159)) (node (lf 12685107373) (lf 101166210785318) (lf 12685107373) (lf 12685107373)) (node (lf 128108474425509) (lf 8560181045397803286550) (lf 128108474425509) (lf 128108474425509)) (lf 3539321)) (node (node (lf 1302559) (lf 981886979388424244) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 7231916385199915925512) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523800663) (lf 7674638258362913259556) (lf 8523800663) (lf 8523800663)) (lf 1026915279751708683))) (node (node (node (lf 1368199) (lf 981870486713958428) (lf 1368199) (lf 1368199)) (node (lf 12550758563) (lf 981886979388538938) (lf 12550758563) (lf 12550758563)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (node (lf 3473693) (lf 1044939579503476798) (lf 3473693) (lf 3473693))) (node (node (lf 1543675923) (lf 835636) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 981901273039814740) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 7305793440084505690132) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457357)) (node (node (lf 972878685320413320) (lf 1116987273641361452) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823216705583) (lf 1103509466014089296) (lf 69823216705583) (lf 69823216705583)) (node (lf 16712016101) (lf 936849887898239002) (lf 16712016101) (lf 16712016101)) (lf 1105931)) (node (node (lf 12819095707) (lf 6845694004) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8560145008904202862600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1121531563521933496) (lf 8560262117887677497380) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 954863182198259723)))) (node (node (node (node (lf 548883) (lf 9060401224) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 8456552500) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 5903624713299868942348) (lf 57729259970569) (lf 57729259970569)) (node (lf 3195139) (lf 8560181054193896308774) (lf 3195139) (lf 3195139))) (node (node (lf 95117487743109) (lf 864776896133988380) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 102263037935674) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834406084) (lf 8560145011103226118156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3522861) (lf 7305793463174249873470) (lf 3522861) (lf 3522861))) (node (node (lf 10182836931262867980292) (lf 136351925076026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 125352782119012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376071201) (lf 6272631657866327261206) (lf 6376071201) (lf 6376071201)) (lf 3375457)) (node (node (lf 8043618172539877081226) (lf 94563771940908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389105) (lf 8559964864919107715080) (lf 106115691389105) (lf 106115691389105)) (node (lf 1007699) (lf 882806692772347936) (lf 1007699) (lf 1007699)) (lf 425995))) (node (node (node (lf 1597587) (lf 1026940571136852058) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 100061330079798) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730061) (lf 6493929530858903093260) (lf 5033730061) (lf 5033730061)) (node (lf 3326217) (lf 855785096081817648) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 85770363387932) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1116998268757917760) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603593) (lf 7674521155976508391444) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391803) (lf 8191246189211708604484) (lf 3391803) (lf 3391803))) (node (node (lf 12282159251) (lf 1032264) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 1103500665894404116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 8191147084731138834454) (lf 1859747) (lf 1859747)) (lf 3482023)) (node (node (lf 121506572230797) (lf 1026915281496997932) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 7674584199774221926408) (lf 15235326147) (lf 15235326147)) (node (lf 958565) (lf 8191246169420499304480) (lf 958565) (lf 958565)) (lf 835591))) (node (node (node (lf 11074117765) (lf 10469818396) (lf 11074117765) (lf 11074117765)) (node (lf 11208507526) (lf 1026920779055136822) (lf 11208507526) (lf 11208507526)) (node (lf 1712209) (lf 7305631306099873546252) (lf 1712209) (lf 1712209)) (node (lf 3211543) (lf 8560181059691454447664) (lf 3211543) (lf 3211543))) (node (node (lf 9731940489) (lf 125355869110316) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 125351037157448) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844703002650) (lf 828753600833699860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260743) (lf 8560289158177139441734) (lf 3260743) (lf 3260743))) (node (node (lf 12416360585) (lf 15301656676) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 134703329247300) (lf 12684992669) (lf 12684992669)) (node (lf 1099005867797004452) (lf 8560289131788860375062) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391869)) (node (node (lf 6375612447) (lf 102263037575220) (lf 6375612447) (lf 6375612447)) (node (lf 125357547602052) (lf 882806691161735176) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712130743) (lf 891813892295540772) (lf 16712130743) (lf 16712130743)) (lf 102258474123275))) (node (node (node (lf 9740205138888510980100) (lf 6863008536317934354460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 954865381355978810) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 828759097855049740) (lf 1744981) (lf 1744981)) (node (lf 3244321) (lf 972885284000301124) (lf 3244321) (lf 3244321))) (node (node (lf 5570224147) (lf 105565330604086) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 8412697198885266473044) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832803997) (lf 7674737328758622568468) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 50031738740763) (lf 8043600165833586163756) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 828739306377019400) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663147) (lf 7674728324857902694426) (lf 1663147) (lf 1663147)) (lf 10469212171)) (node (node (lf 14966841503) (lf 981901273039798324) (lf 14966841503) (lf 14966841503)) (node (lf 1630342) (lf 8191237149027105013768) (lf 1630342) (lf 1630342)) (node (lf 1040507) (lf 828759099599880230) (lf 1040507) (lf 1040507)) (lf 100064014286859)))) (node (node (node (node (lf 1138821) (lf 8456306699) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 837769592020877366) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745161) (lf 6493920523659648335884) (lf 57730333745161) (lf 57730333745161)) (node (lf 3285391) (lf 828759099868315690) (lf 3285391) (lf 3285391))) (node (node (lf 702640716170477700) (lf 954848888547246108) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 792728653582860428) (lf 981890277923422272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 7453376395475658784780) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309873) (lf 7969885257028256448574) (lf 3309873) (lf 3309873))) (node (node (lf 10537312389) (lf 12885606464) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 738665113934135304) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520355442720) (lf 7674584207470803320854) (lf 193520355442720) (lf 193520355442720)) (lf 3514795)) (node (node (lf 15944730714125) (lf 94566456295468) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 7305604282303086018568) (lf 106115557105825) (lf 106115557105825)) (node (lf 679987) (lf 999900283084193824) (lf 679987) (lf 679987)) (lf 589831))) (node (node (node (lf 872488965) (lf 125352782102539) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 954863182332723254) (lf 125355869642914) (lf 125355869642914)) (node (lf 7315529741) (lf 7674521151578461880332) (lf 7315529741) (lf 7315529741)) (node (lf 3260685) (lf 972878686393663536) (lf 3260685) (lf 3260685))) (node (node (lf 86871083401350) (lf 981870489130188828) (lf 86871083401350) (lf 86871083401350)) (node (lf 106114751766673) (lf 981890280339488832) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 7305604288900155785236) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522875) (lf 7969930296323065118788) (lf 3522875) (lf 3522875))) (node (node (lf 10134659209) (lf 14227914836) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 134702523744288) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 7305766419586253045782) (lf 57731139018789) (lf 57731139018789)) (lf 3506547)) (node (node (lf 103914386137229) (lf 100061329932340) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161633475) (lf 7231871349203642138632) (lf 14161633475) (lf 14161633475)) (node (lf 2007269) (lf 8560226086891635212320) (lf 2007269) (lf 2007269)) (lf 16644104312))) (node (node (node (lf 13221798021) (lf 774704903586414620) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7822284280641524072506) (lf 1400875) (lf 1400875)) (node (lf 1712272) (lf 7674584201973245181964) (lf 1712272) (lf 1712272)) (node (lf 3162395) (lf 8560262124484747264048) (lf 3162395) (lf 3162395))) (node (node (lf 10805715081) (lf 12214255668) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 1026940568519524424) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610379350171) (lf 8191120062033862934548) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424585) (lf 8560262142076933308496) (lf 3424585) (lf 3424585))) (node (node (lf 14563942537) (lf 1032294) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244527) (lf 1103490773510832196) (lf 35738356244527) (lf 35738356244527)) (node (lf 13208400238713586335814) (lf 7674566195271317061658) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3506557)) (node (node (lf 4228112407) (lf 981890277923356724) (lf 4228112407) (lf 4228112407)) (node (lf 43435608825923) (lf 972878683709308936) (lf 43435608825923) (lf 43435608825923)) (node (lf 1693419988264583272) (lf 8560145024297365651492) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 5771788299))) (node (node (node (lf 1138699) (lf 8412535038512355262492) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623764) (lf 8560081960708442816524) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3309861) (lf 936857586492899398) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 119858981978166) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1026937271729553492) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376087631) (lf 7969930269934786052116) (lf 6376087631) (lf 6376087631)) (lf 3359063)) (node (node (lf 85232590957989897410068490) (lf 7084387488397454164012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 7969624018563054534664) (lf 105565935583390) (lf 105565935583390)) (node (lf 7315693613) (lf 8560226083593100328986) (lf 7315693613) (lf 7315693613)) (lf 819740897712504843)) (node (node (lf 4362346513) (lf 116556688949300) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 7969885227341442498568) (lf 40136939708425) (lf 40136939708425)) (node (lf 958573) (lf 891813892429758502) (lf 958573) (lf 958573)) (lf 102260353220619))))) (node (node (node (node (node (lf 155653) (lf 954868679756480523) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 8456421428) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 8191291192222633558024) (lf 48933166964745) (lf 48933166964745)) (node (lf 16376365244) (lf 1044936279760633894) (lf 16376365244) (lf 16376365244))) (node (node (lf 1155211) (lf 7822257242551085383708) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 1116994970223034426) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530437) (lf 936849886958714892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309863) (lf 972888582535184458) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 125352782102614) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 7010456384819777716246) (lf 69825364451415) (lf 69825364451415)) (lf 3359067)) (node (node (lf 120409073885339) (lf 837764097147093036) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 7305577260705321746440) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638077617) (lf 7969741125347505913888) (lf 15638077617) (lf 15638077617)) (lf 85767678558219))) (node (node (node (lf 1204359) (lf 116556688949259) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 837769594705231926) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 7453151215494289850380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3547567) (lf 972878685991010346) (lf 3547567) (lf 3547567))) (node (node (lf 647185) (lf 85770363273244) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 954868679890862144) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 7969930265536739541004) (lf 47834326425623) (lf 47834326425623)) (node (lf 3506485) (lf 8191291221909447508030) (lf 3506485) (lf 3506485))) (node (node (lf 1237015) (lf 12885934144) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 666609718516678668) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 7969741119849947774998) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 1279039888305586188) (lf 1026915279752052780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 869298094524989600) (lf 7305631303900850290696) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2023635) (lf 8560145022098342395936) (lf 2023635) (lf 2023635)) (lf 14228217940))) (node (node (node (lf 2483200005) (lf 102265050841116) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199971) (lf 1026920777310191670) (lf 30239724199971) (lf 30239724199971)) (node (lf 1495254455284170764) (lf 7231817308207136849932) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 3293455) (lf 8560145030894435418160) (lf 3293455) (lf 3293455))) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1116998269160849472) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495457864) (lf 7305631310497920057364) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3440961) (lf 7674755370644922777670) (lf 3440961) (lf 3440961))) (node (node (lf 14563942551) (lf 835670) (lf 14563942551) (lf 14563942551)) (node (lf 846779546229620890) (lf 891802894427799588) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 7969876227838769135638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 100064014286900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6778593349) (lf 7305676339897124077576) (lf 6778593349) (lf 6778593349)) (node (lf 8121147479) (lf 828755800930730020) (lf 8121147479) (lf 8121147479)) (lf 837764092583575563))) (node (node (node (lf 581639) (lf 85766739230748) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 864793391492759610) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151171) (lf 8191102043237306908684) (lf 5839151171) (lf 5839151171)) (node (lf 3375389) (lf 936853188446388286) (lf 3375389) (lf 3375389))) (node (node (lf 14027202705) (lf 704564) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461588500) (lf 125352782102600) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867210) (lf 891813891221798932) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260747)) (node (node (lf 972878685320429716) (lf 981879282806980652) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823350956063) (lf 972886379418288198) (lf 69823350956063) (lf 69823350956063)) (node (lf 66527500755017) (lf 855785094605422618) (lf 66527500755017) (lf 66527500755017)) (lf 3441023)) (node (node (lf 12819112095) (lf 5771952180) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 7674701293364533772296) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905775325369) (lf 8191291207615796346916) (lf 136905775325369) (lf 136905775325369)) (lf 9329164340)))) (node (node (node (node (lf 286731) (lf 1116998268757737483) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 119855223881780) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 8560289124092278980616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1720444884831944766) (lf 7674728331454972461094) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 981886981804605498) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237829) (lf 7305766414088694906892) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260715) (lf 999917876880851032) (lf 3260715) (lf 3260715))) (node (node (lf 29139004465157) (lf 119859250413626) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 1026940570264436826) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967062686) (lf 7674566193072293806102) (lf 14967062686) (lf 14967062686)) (lf 3490139)) (node (node (lf 8043492070650799079562) (lf 864785693300752428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 7305586267904576503816) (lf 106115691421881) (lf 106115691421881)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931)) (lf 1116978477548142603))) (node (node (node (lf 1335435) (lf 136347495612427) (lf 1335435) (lf 1335435)) (node (lf 55528894275619) (lf 8412580088802280210486) (lf 55528894275619) (lf 55528894275619)) (node (lf 7315529803) (lf 8559955859918876213260) (lf 7315529803) (lf 7315529803)) (node (lf 3227913) (lf 7674737340853250474026) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 981870486714236956) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 981890277923536960) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 8560262104693537964044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3424567) (lf 8560289153779092930622) (lf 3424567) (lf 3424567))) (node (node (lf 10256777031044682629126) (lf 15301640264) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104749883086422042) (lf 1103490769752735756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789635) (lf 7305703369191469744150) (lf 15369789635) (lf 15369789635)) (lf 3228009)) (node (node (lf 103914386186389) (lf 981879283612598316) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 8560009900915381501960) (lf 13356277955) (lf 13356277955)) (node (lf 1728691) (lf 8191237162221244547104) (lf 1728691) (lf 1728691)) (lf 15301640199))) (node (node (node (lf 11074084997) (lf 10469687324) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 8412697182392592056374) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 7969687071156861091852) (lf 5302214727) (lf 5302214727)) (node (lf 3227925) (lf 7674737344151785357360) (lf 3227925) (lf 3227925))) (node (node (lf 3288604689) (lf 116559775957036) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1117009263874179144) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 7305649324896429572116) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162439) (lf 8560226107782356140102) (lf 3162439) (lf 3162439))) (node (node (lf 10805747849) (lf 14630568026) (lf 10805747849) (lf 10805747849)) (node (lf 12685107357) (lf 134702523793446) (lf 12685107357) (lf 12685107357)) (node (lf 125909316706469) (lf 7969930271034297679894) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 2214846491) (lf 1026922976333217844) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 7305703361494888349704) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800631) (lf 7969786163542802956324) (lf 8523800631) (lf 8523800631)) (lf 1116987273641295883))) (node (node (node (lf 1630343) (lf 1026906483658752028) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 1026922976333332538) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698569923) (lf 7453250294686092181516) (lf 14698569923) (lf 14698569923)) (node (lf 3490077) (lf 891820490707484740) (lf 3490077) (lf 3490077))) (node (node (lf 1812111379) (lf 16643981364) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1026937269984608340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 7453367392674450538516) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490125)) (node (node (lf 1269787) (lf 6863008545114027376684) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 5460866824533992112136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16644907236) (lf 972878684917268506) (lf 16644907236) (lf 16644907236)) (lf 105562176487435)) (node (node (lf 14966579355) (lf 136347495497780) (lf 14966579355) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 7305793433487435923464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1121531563521802424) (lf 828755801064947750) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 100061329932299)))) (node (node (node (node (lf 548899) (lf 119852807815179) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 136347898544180) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 6051198665889813790732) (lf 57730333810761) (lf 57730333810761)) (node (lf 3227907) (lf 8560226090190170095654) (lf 3227907) (lf 3227907))) (node (node (lf 95118293082253) (lf 8412580074508629049372) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1116994970625966138) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 7305793435686459179020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178801) (lf 7674728344649111994430) (lf 3178801) (lf 3178801))) (node (node (lf 10182981046450943836164) (lf 12483280954) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 136347898544230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376005665) (lf 6493992586751244533782) (lf 6376005665) (lf 6376005665)) (lf 3408225)) (node (node (lf 1286173) (lf 981879282807144492) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 5903651732698609958920) (lf 106115691389089) (lf 106115691389089)) (node (lf 1007667) (lf 891813892027105312) (lf 1007667) (lf 1007667)) (lf 12214255627))) (node (node (node (lf 1597603) (lf 1117012562409111563) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1026920777310076982) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315480589) (lf 828744804203675660) (lf 7315480589) (lf 7315480589)) (node (lf 3178765) (lf 882806693846089776) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 8412697168098940895260) (lf 1302673) (lf 1302673)) (node (lf 1369121227842879504) (lf 105561572687936) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526426882133) (lf 7969669061156398088212) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440955) (lf 8560181070686570725444) (lf 3440955) (lf 3440955))) (node (node (lf 12282224791) (lf 14227783764) (lf 12282224791) (lf 12282224791)) (node (lf 103916399583387) (lf 1103489670912180246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 8560081966206000955414) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 88521223348365) (lf 94566456541228) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8191093033839028895752) (lf 13624729795) (lf 13624729795)) (node (lf 958549) (lf 8560181050895361425440) (lf 958549) (lf 958549)) (lf 1106022))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 100066766635142) (lf 100064014680118) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465225) (lf 7674566187574735667212) (lf 5436465225) (lf 5436465225)) (node (lf 3227927) (lf 7969930285327948841008) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 11543560236) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 6845808712) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844702937114) (lf 7674593213570546450452) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293511) (lf 8191291228506517274698) (lf 3293511) (lf 3293511))) (node (node (lf 14563844233) (lf 136354743648356) (lf 14563844233) (lf 14563844233)) (node (lf 864795044787617948) (lf 134703463465030) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1099004218327990436) (lf 828750302701420570) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3416479)) (node (node (lf 2080595991) (lf 105557948629044) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 891813890416492552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16645021878) (lf 909828290805055524) (lf 16645021878) (lf 16645021878)) (lf 105557411659787))) (node (node (node (lf 1188989884648439812) (lf 7084369465202851627036) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 8043735281518988918842) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 7674638245168773726220) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 999906881764573252) (lf 3277089) (lf 3277089))) (node (node (lf 10134659219) (lf 12214403126) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9150566961834990714964) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510666338460) (lf 7969885233938512265236) (lf 121510666338460) (lf 121510666338460)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 8412535047308448284716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 7231754255613330292744) (lf 105015911309471) (lf 105015911309471)) (node (lf 15235375275) (lf 7674737332057157451802) (lf 15235375275) (lf 15235375275)) (lf 774704906874748956)) (node (node (lf 8191210140627843104918) (lf 1026937269984591924) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 8560172030501967134728) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007707) (lf 7969786164642314584102) (lf 1007707) (lf 1007707)) (lf 864793387331960843)))) (node (node (node (node (lf 1204357) (lf 116554004594699) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 8043618185729653817398) (lf 15235063971) (lf 15235063971)) (node (lf 99135754527527676485877828) (lf 828743704692031500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 3293443) (lf 7305703380186586021930) (lf 3293443) (lf 3293443))) (node (node (lf 774698310208405636) (lf 85767678918684) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123788) (lf 1026926274868215872) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775721031) (lf 7674737324360576057356) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375413) (lf 8191246185913173721150) (lf 3375413) (lf 3375413))) (node (node (lf 14295474325) (lf 119859653066816) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 1103489669972656136) (lf 16711622839) (lf 16711622839)) (node (lf 193520355377184) (lf 7969732112650693017622) (lf 193520355377184) (lf 193520355377184)) (lf 3539297)) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194305118384) (lf 7674539163777948139528) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 111830139851395718072385586) (lf 1044936279357980704) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105992))) (node (node (node (lf 1409359877) (lf 136347898544139) (lf 1409359877) (lf 1409359877)) (node (lf 125355399856260) (lf 8412670160794827784246) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315431437) (lf 7969669056758351577100) (lf 7315431437) (lf 7315431437)) (node (lf 3162383) (lf 999900284157935664) (lf 3162383) (lf 3162383))) (node (node (lf 1187857) (lf 1026906485403975708) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 1026926275002662976) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 7674539170375017906196) (lf 5973385289) (lf 5973385289)) (node (lf 3309887) (lf 8191291225207982391364) (lf 3309887) (lf 3309887))) (node (node (lf 12416376981) (lf 136353669906516) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 936836691275677728) (lf 102816351084699) (lf 102816351084699)) (node (lf 59930162274341) (lf 7969849206241004863510) (lf 59930162274341) (lf 59930162274341)) (lf 3252619)) (node (node (lf 121506572181645) (lf 981884780365135924) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 7305658325498614562824) (lf 15235375299) (lf 15235375299)) (node (lf 2007253) (lf 8191327234213792120864) (lf 2007253) (lf 2007253)) (lf 16643981323))) (node (node (node (lf 1105927) (lf 8043555121041219354652) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 864793388808405050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 6272640659568023879692) (lf 1728595) (lf 1728595)) (node (lf 3195163) (lf 8560289146082511536176) (lf 3195163) (lf 3195163))) (node (node (lf 11879456905) (lf 12482723892) (lf 11879456905) (lf 11879456905)) (node (lf 29140480991253) (lf 1117012562409111624) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 7674638249566820237332) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457353) (lf 8560289163674697580624) (lf 3457353) (lf 3457353))) (node (node (lf 14564139169) (lf 16644030584) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956091) (lf 1103496271069052996) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400238713586106406) (lf 7969714100451206758426) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3539325)) (node (node (lf 6375596055) (lf 1026926274868150324) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 999900281473581064) (lf 47833655337027) (lf 47833655337027)) (node (lf 1693419988264583256) (lf 7674737337554715590692) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 119852807651339))) (node (node (node (lf 106507) (lf 819740900933943324) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 954865384040333370) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974708232082422267924) (lf 855785093665898508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162407) (lf 972886383511928902) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 116556689096788) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604059) (lf 8191291198819703324692) (lf 8523604059) (lf 8523604059)) (lf 3424599)) (node (node (lf 102815008792731) (lf 837764093523214380) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935550622) (lf 5682263782215928414216) (lf 105565935550622) (lf 105565935550622)) (node (lf 892973) (lf 7674584212968361459744) (lf 892973) (lf 892973)) (lf 837755296490422283)) (node (node (lf 10625612834976808796176) (lf 119852807929908) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 8191246156226359771144) (lf 48933703852103) (lf 48933703852103)) (node (lf 208915397509228) (lf 909828290939273254) (lf 208915397509228) (lf 208915397509228)) (lf 981886979388424203))))) (node (node (node (node (node (lf 286725) (lf 105558888153099) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 1026940568519524404) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259986953) (lf 8560226073697495678984) (lf 57729259986953) (lf 57729259986953)) (node (lf 1720444884832141406) (lf 7969849215037097885734) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1269899) (lf 837755298369716252) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 102263037804602) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 972878683977744396) (lf 121510330785989) (lf 121510330785989)) (node (lf 3162411) (lf 972891881070067792) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 12482838586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 136347495743574) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364418639) (lf 7674539171474529533974) (lf 69825364418639) (lf 69825364418639)) (lf 3391835)) (node (node (lf 120409073901723) (lf 864785691287486508) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 7674512142180183867400) (lf 175926223028256) (lf 175926223028256)) (node (lf 15570960560) (lf 8191102054232423186464) (lf 15570960560) (lf 15570960560)) (lf 981870486713761803))) (node (node (node (lf 1335431) (lf 119852807929867) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 864791188845625398) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 7674512144379207122956) (lf 14698504387) (lf 14698504387)) (node (lf 3383707) (lf 999900283755282474) (lf 3383707) (lf 3383707))) (node (node (lf 253963) (lf 954848888681562140) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 954868680964603968) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 8191291194421656813580) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 8560226103384309628990) (lf 3522869) (lf 3522869))) (node (node (lf 47832446984211) (lf 14227767368) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104751532957909034) (lf 1103463281961631756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913024067) (lf 6494019608349008805910) (lf 6913024067) (lf 6913024067)) (lf 3539301)) (node (node (lf 88521223397517) (lf 1116987273641639980) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 7674566185375712411656) (lf 1597507) (lf 1597507)) (node (lf 2023603) (lf 7305793446681575456800) (lf 2023603) (lf 2023603)) (lf 1106006))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 100062403936310) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 7305604284502109274124) (lf 5436465227) (lf 5436465227)) (node (lf 3326223) (lf 7305793455477668479024) (lf 3326223) (lf 3326223))) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 116554004594760) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 7674566191972782178324) (lf 16711885013) (lf 16711885013)) (node (lf 3506497) (lf 8191264204709729747014) (lf 3506497) (lf 3506497))) (node (node (lf 12416376969) (lf 16643981398) (lf 12416376969) (lf 12416376969)) (node (lf 855786745484361882) (lf 936838890701586468) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076773038304034852) (lf 7674737329858134196246) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473785)) (node (node (lf 8117414155484147122316) (lf 102259413696564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 7674611221371986198536) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121147447) (lf 828759099465662500) (lf 8121147447) (lf 8121147447)) (lf 954857684640038923))) (node (node (node (lf 1122439) (lf 954848888547082268) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 954865381221662778) (lf 11611234467) (lf 11611234467)) (node (lf 14698586323) (lf 828755799320117260) (lf 14698586323) (lf 14698586323)) (node (lf 3391773) (lf 972881985465417790) (lf 3391773) (lf 3391773))) (node (node (lf 7674638256168252833928) (lf 14630469684) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 8456552520) (lf 1499191) (lf 1499191)) (node (lf 999920078253867162) (lf 936849887495585812) (lf 999920078253867162) (lf 999920078253867162)) (lf 3342667)) (node (node (lf 972878684649324680) (lf 1026915279751774252) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576148527) (lf 1103509465343000646) (lf 34638576148527) (lf 34638576148527)) (node (lf 66527500738633) (lf 891813891624452122) (lf 66527500738633) (lf 66527500738633)) (lf 3506559)) (node (node (lf 14966595743) (lf 119852807815220) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 7969849198544423469064) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835801273) (lf 8560226089090658467876) (lf 136904835801273) (lf 136904835801273)) (lf 837769590141796363)))) (node (node (node (node (lf 548875) (lf 105561572507659) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 125351171489844) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 5534689831825006821388) (lf 57730333745221) (lf 57730333745221)) (node (lf 3162371) (lf 7674737338654227218470) (lf 3162371) (lf 3162371))) (node (node (lf 3020136461) (lf 837755301054070812) (lf 3020136461) (lf 3020136461)) (node (lf 95119232770189) (lf 1026922978078392378) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 7453340366678639755276) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391789) (lf 1044953873154637912) (lf 3391789) (lf 3391789))) (node (node (lf 46732801187861) (lf 125356808634426) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1117012562409209946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826974) (lf 7969714098252183502870) (lf 1826974) (lf 1826974)) (lf 3539291)) (node (node (lf 8043618172539944263818) (lf 9150449846254446313516) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421873) (lf 7674521149379438624776) (lf 106115691421873) (lf 106115691421873)) (node (lf 974899) (lf 8560081971703559094304) (lf 974899) (lf 974899)) (lf 85770362912779))) (node (node (node (lf 1597579) (lf 8456421387) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 864791190858891318) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436432397) (lf 6051207673089068548108) (lf 5436432397) (lf 5436432397)) (node (lf 3260681) (lf 8560226092389193351210) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1026906483659030556) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1026926274868330560) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 8560289126291302236172) (lf 1777753) (lf 1777753)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871))) (node (node (lf 10256777044239291965446) (lf 835656) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105016045559979) (lf 1103500665357533196) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789603) (lf 7674638250666331865110) (lf 15369789603) (lf 15369789603)) (lf 3342697)) (node (node (lf 121506572230805) (lf 981879285223211052) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624713411) (lf 828752500516749320) (lf 13624713411) (lf 13624713411)) (node (lf 1108019663920054450) (lf 7674737335355692335136) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 15301640203))) (node (node (node (lf 13221568645) (lf 119857237147676) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 9150566945342316298294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 828750301761896460) (lf 6375989323) (lf 6375989323)) (node (lf 3293461) (lf 7969885249331675054128) (lf 3293461) (lf 3293461))) (node (node (lf 5436088337) (lf 11543429164) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 116556688949320) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 7674584206371291693076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 8191327255104513048646) (lf 3211591) (lf 3211591))) (node (node (lf 12416458901) (lf 136354072559706) (lf 12416458901) (lf 12416458901)) (node (lf 12953559213) (lf 101166210834470) (lf 12953559213) (lf 12953559213)) (node (lf 128108474179749) (lf 8560226081394077073430) (lf 128108474179749) (lf 128108474179749)) (lf 3219847)) (node (node (lf 2214846487) (lf 102261426962484) (lf 2214846487) (lf 2214846487)) (node (lf 125358554259650) (lf 7674638242969750470664) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986798679) (lf 855785095276511268) (lf 7986798679) (lf 7986798679)) (lf 94566456066059))) (node (node (node (lf 1188959098322862084) (lf 1116978477548339228) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 1116994970222919738) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8191120057635816423436) (lf 14698569875) (lf 14698569875)) (node (lf 3522845) (lf 909834889216999492) (lf 3522845) (lf 3522845))) (node (node (lf 5570207763) (lf 1032244) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 1117009263874195540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 7674728321559367811092) (lf 14832853205) (lf 14832853205)) (lf 3375445)) (node (node (lf 32437673631771) (lf 7084369473998944649260) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405495) (lf 5682227753418909384712) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859787) (lf 999900282681540634) (lf 1859787) (lf 1859787)) (lf 9060401163)) (node (node (lf 12819095703) (lf 8456306740) (lf 12819095703) (lf 12819095703)) (node (lf 13356253318) (lf 7674728314962298044424) (lf 13356253318) (lf 13356253318)) (node (lf 9187586568371679461560) (lf 8191120071929467584550) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 981884780365135883)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 837769591081353270) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 6124985642184786214924) (lf 48933703852041) (lf 48933703852041)) (node (lf 3252619) (lf 8191327237512327004198) (lf 3252619) (lf 3252619))) (node (node (lf 95118293049477) (lf 9150449837458353291292) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 954868679756546112) (lf 103915728511117) (lf 103915728511117)) (node (lf 9002984002601856041108) (lf 7674728317161321299980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211569) (lf 7969876249829001691198) (lf 3211569) (lf 3211569))) (node (node (lf 14295408787) (lf 12885491776) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 134700510175258) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973352481) (lf 828752501456273430) (lf 5973352481) (lf 5973352481)) (lf 3440993)) (node (node (lf 18143888236565) (lf 94564845682732) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 828747002958528520) (lf 106115691323553) (lf 106115691323553)) (node (lf 811091) (lf 936849888300892192) (lf 811091) (lf 811091)) (lf 12482723851))) (node (node (node (lf 7158066364012550996100) (lf 119855223881739) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 1116992771199664182) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315529797) (lf 7305586270103599759372) (lf 7315529797) (lf 7315529797)) (node (lf 3195149) (lf 891813893100847152) (lf 3195149) (lf 3195149))) (node (node (lf 1302667) (lf 981870487519576092) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401673) (lf 828747003763834900) (lf 5973401673) (lf 5973401673)) (node (lf 3473723) (lf 7674755369545411149892) (lf 3473723) (lf 3473723))) (node (node (lf 819742003734659206) (lf 119860995244116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911276715) (lf 1103475377529241626) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139264549) (lf 882806692101259286) (lf 57731139264549) (lf 57731139264549)) (lf 3391859)) (node (node (lf 103914654638221) (lf 1116987274044571692) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 8560027915313891016712) (lf 14161600707) (lf 14161600707)) (node (lf 958517) (lf 7969930276531855818784) (lf 958517) (lf 958517)) (lf 835595))) (node (node (node (lf 11074183301) (lf 10470015004) (lf 11074183301) (lf 11074183301)) (node (lf 12215181446) (lf 1116992771602710582) (lf 12215181446) (lf 12215181446)) (node (lf 5436465225) (lf 7969714092754625363980) (lf 5436465225) (lf 5436465225)) (node (lf 3277079) (lf 8560226095687728234544) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 136350985551916) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 136347495612488) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 7969741118750436147220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3342663) (lf 8560262138778398425162) (lf 3342663) (lf 3342663))) (node (node (lf 14564139157) (lf 15301853284) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 134704134553680) (lf 1564735) (lf 1564735)) (node (lf 1099005867796758692) (lf 7231844337501482516506) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3441021)) (node (node (lf 4228112411) (lf 954868679756480564) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 909828288926007304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2039929) (lf 936849888569327652) (lf 2039929) (lf 2039929)) (lf 4832264203))) (node (node (node (lf 1188989885118226438) (lf 819740898920677404) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 59926403964965) (lf 8412670162993851039802) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933972254741) (lf 7969786150348663422988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195173) (lf 1044942878038360132) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 981901275455766612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8560181044298291658772) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 85232590831888008332066826) (lf 9150404810258172526636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327646) (lf 7305541231908302716936) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15168258218) (lf 8560181047596826542106) (lf 15168258218) (lf 15168258218)) (lf 774704900767711243)) (node (node (lf 1318945) (lf 116555078336564) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 7453376393276635529224) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675)) (lf 102259413696523)))) (node (node (node (node (lf 1335429) (lf 981901273039798283) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 8412553067204515938358) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7010429357724455305228) (lf 1663051) (lf 1663051)) (node (lf 3318163) (lf 8560081977201117233194) (lf 3318163) (lf 3318163))) (node (node (lf 774704907479523466) (lf 981870486714122268) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 846771849111306380) (lf 105559961960512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232775720983) (lf 7969885229540465754124) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391797) (lf 8560181067388035842110) (lf 3391797) (lf 3391797))) (node (node (lf 14295408773) (lf 125357211287616) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1103490769484300296) (lf 16711688377) (lf 16711688377)) (node (lf 193519952724000) (lf 828753600967917590) (lf 193519952724000) (lf 193519952724000)) (lf 3391845)) (node (node (lf 1279039888305635348) (lf 9150539918246993887276) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194305118368) (lf 8559982879317617229832) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023669) (lf 7674701306558673305632) (lf 2023669) (lf 2023669)) (lf 1138760))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 954863183406465078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254455284219972) (lf 6125012663782550487052) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 3211535) (lf 1044936280431722544) (lf 3211535) (lf 3211535))) (node (node (lf 1140957193) (lf 85770363519004) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 1026926276613275712) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 7969687075554907602964) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 8560226106682844512324) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 14228111444) (lf 14563860629) (lf 14563860629)) (node (lf 855787295844221098) (lf 1103500666699710496) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 107598678076773038304280644) (lf 8191210135125922136086) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375481)) (node (node (lf 6936696433977169445004) (lf 1026920777309929524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7674593206973476683784) (lf 1613893) (lf 1613893)) (node (lf 2023543) (lf 8560262115688654241824) (lf 2023543) (lf 2023543)) (lf 1032203))) (node (node (node (lf 73735) (lf 8412490002516081475612) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 8412580091001303466042) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 828753600296828940) (lf 5839167571) (lf 5839167571)) (node (lf 3244315) (lf 882809992917844030) (lf 3244315) (lf 3244315))) (node (node (lf 14026940553) (lf 12885426228) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703204) (lf 119855223881800) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 7969786154746709934100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490121) (lf 8560289168072744091736) (lf 3490121) (lf 3490121))) (node (node (lf 14564139145) (lf 819749693805723692) (lf 14564139145) (lf 14564139145)) (node (lf 35738356211743) (lf 1103500669115629636) (lf 35738356211743) (lf 35738356211743)) (node (lf 1908841) (lf 8191075029336124031002) (lf 1908841) (lf 1908841)) (lf 3359103)) (node (node (lf 6375858207) (lf 105559961894964) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 1044936277747367944) (lf 56629748359235) (lf 56629748359235)) (node (lf 1693419988130267224) (lf 7969885242734605287460) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 125351036878859))) (node (node (node (lf 221195) (lf 819740902544556060) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 981886979388653626) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 882806691430170636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211559) (lf 999907981276201030) (lf 3211559) (lf 3211559))) (node (node (lf 12013723795) (lf 12214648886) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1117009264277127252) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054863) (lf 8560226080294565445652) (lf 6376054863) (lf 6376054863)) (lf 3490135)) (node (node (lf 120407194837147) (lf 837764094462738476) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844192414) (lf 5903624711100845686792) (lf 105015844192414) (lf 105015844192414)) (node (lf 1908945) (lf 828753601639006240) (lf 1908945) (lf 1908945)) (lf 864776894657298443)) (node (node (lf 10805829789) (lf 125351037157428) (lf 10805829789) (lf 10805829789)) (node (lf 57729796874311) (lf 8560181037701221892104) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007261) (lf 936849888703545382) (lf 2007261) (lf 2007261)) (lf 1026922976333217803))))))
set_option maxRecDepth 524288 in
private def p28742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a321c68904c502be32180ae90e7039405d465590e60d844404641840a0e92128c05f015e017c320873d0caa09440955031870607f2817c6cd0c513c9e02f8f26a05b01ac1f9424d849a02ba7cbc2a91f2d40ae07290288dc31d3c3705029811202ea813c2bf0175409602d83d29f6f02bc7db812ca04701ac05d413183ae01fc098501b80be406a810c2eb1f4104c607882eb0261407e316868a8c2f032422686169e4f3c9c7cb501d819211442ac861680e702bc320862d00e5406e00480708c8f191c057501980be04b280bc381058540561ac81fc84a30b9c1284617880e017c30b463d8c7a02ba120c24104953c9e79382b88e6f1d5439b859ca0270d74478501189f2292a807c05f007e01ba806c2bd0741402e3168698a013031c1528fa09f87017c020841300e13ece1c182b89f43017c7d987110d0a092400880071f413ece02f86310cb23f0a126cfb304993e9600b80af1f4a184a36bc6bf0dad401e029828f200b086411c463f8c7e02ba7d3c325015e3e9c0ba5003807a017c063819700e2192c08950019fda0e2a7ffc0d705853f4e7e981fc9ffb0af414e4faf842e3eba7ebc0571fad3fee31686389ff303c40954ff788c613e42694f8f80d63e3a12ec08104b93f962d88fe49feb0d741c24ff38ec61ace3aa86b29fe3017c06381cf03fa04ac7dc86728d1b1cc43464fef81ae0a541614fc5810a035c14a8fc49fdb1d0c3624feb8e2218727f4c5db1fcf17f43a087550ea5188e31186f69e733ce428d4fe58b82176a7f1c7630e0f1d543834f699f721a2a358cf690d611d0e3a287428c8b19140574fe18dfe1c6c3b346f18eaa1bc27efc5b705920b82305c5cb0a02182a7eec2c905bd3f6e0f5837e9fb3158477d4761859e0da4194475f8ec21d7c7bd464b8c961d3c315461f81a6187a7ebc21704713f462db82c91fa13f5612f8689815e3e9434446878e9a1a1a340c73d0d013f4e339862d8e7a18b27e6c0631f9904c603080af1f6e04c27e8c2df1eae0ca27dfc7610d610276042809c8c6f3efc31b4fcf8d123efe7df82b49f9b00f40374f958e9e18da77fcf9505691cd62ce85fd1dfe1cd27e5c6270c153f1602980989f6b1d3c3444fb39f6a1a0233ec0631f89187e04280490131184633e86850c22187c31486d51f651b4632080ae8c2f02bc31e86410c22185c31486d11f673ecc0394fc98e7a1b427e3c69b05693f16109824a9f8701bc002812a9f8301347854fbf8e9e1a5a7dec08b01753eee7db80ae8c37186c0574fb98e7a19527dbc6551f6b1cf4320461b8c36190a34dc61f0d353ece00483ea8ca31d343284fb180c200fc0638f9380de02bc7c986289f5f01ac17b82508caf1cc4330461b8c36195c0954fad810a026a7cecf9d0cf93eae0ea812a9f531d3433e465d8e9e1972366c74d0d993e9e32e8fa58e9e18fa372c6610e621b920c7c087031d3e8e05a82c28d07195c39886829f4304ac0378f9f8ca23e763a686289f371d3c3254f998c3e1a12120c685015e187c322423b8476007c1204193810e064a7cbc2130491064e07e819285670acc7cac0af0d2a3e4e3a6863c9f2302d41bf4f8f842e09427c6c5c513513e2e2e086091f133bd42ec4f8780423e1601a82389f07013c7834f818c12189e3af86270ea31d442fe4ef7810e064a357c5c11ded189631286ae9eaf3d5c35842238442088c2d74f7f898e16e418f85ec8c47188c3a44f7d8b8615942ec4f7b8b823d6a7a6cf4d0d613de63a0869f8eaa1a7a310c7430c421b141c24f77855e0e12105c0e304153dd62e783e509553dce2dc831d0bd93dc60f9837a9ebf17f428e8f5f0ea53dbe2e985b9063617b27b0cf610a353db678980369ed717343054f698c4e1b041c34f67870e0bbc7b2c6c10d531d843544f638a323d863788f5f8eaa1c527aec1f9070d3d6e2f9860a8d431a841c386210d893d663af8f578ec21a727aac2e11e2b17f478a86a08bbb16c42ee4f5388b2146239cc7390b391bce3a286f28e0b1c143b086649ea31bbc7a7c7610e093d363b0873e9e9703841614f498c421ab41774f478b3a1c243a287389e8b12ac37786fb8ec21bea7a1c6691e831d143504f3f858202ea79ec5d91e77146479cc7430e8a1c5a2a8c5bb0aa13cde2e6836105d93cd62da84b308be11e2799c01d00660f42798c21b04320d12797c219051a09b2796c3b508513cae7958c0307fe2fea795cf1f180e100c5fc4f29856a3c9e33e874d0d293c961a583449e4702d42854f21869e181278fc41507fa2ffa000c009000a000422483fd09420fa40968f1d8da63c6e39886569e3316cc2a38f178bfa1c8478ac7450ead3c4e10d821d0b5d0fbe03683ee9e23079c2854f0f89fa1472786c0b30172082a2f8c5b90be101e603380dd00f13c2e03380788853022c2144f0981160ebc21443f180da0eb41f84f0780ce037c03c4f058bfa0e143a987550d853c0e1a986049e0317f43828eff8ec21d4277ec21f04d93bee2d885db0a821d0438fc7550e3d3be62fe86910e661d6277bc5db0c123bd639f8ef38ec21d7a082c10503193bc62d885c70bb93bbe234846b006d3bb62d885dd0b1e0b7a775c5f7059e0d641934259843e0962774c5f509f2118c2684ee1896e11647704ee78972130c54c4ee58972130c5194ee3956612dc55045d98b621762770c3e50839) (ReplayFast.packedGroup 6 0x3fdc86fd0db0e1143760fb839ea1b71d0c2ee50d988c2135a7edc33b1fb5435e375866a8dab018c36a8fc91f324356368800d0495434e04280d5017535c600e82389a1301547d64d059a0a07548694d059a1234140ee8d709a13076c0eb81df1a11434e0ec81d71a7d434602180610182433c3a786510c69433e0ce80908d7b16ec11e436d854e0e0c32286bd06d9433602083fb21970fac864d02f00e1431e0f480fd0315431606e90c3809e3c2a860c5af1e2600dc296823ea17f0e0c0e88fd2a03b032415482132039410e02a809c9dab14cc8214ec78996142a762cec7089611447624ec79daa112476350bd852e181285dc4f30c090ee61dc83b70b5d3e9e04082ab1f4d190e04082ab064a190a85cc4070ab201d47cecf9d049542de1758ff90d06092285ac1b91f590e6e1cd8604a1673da413150b1841e403c7ce8248a15f06640fe50ad87321812855c52b0aa1428e1bd837d069a428a819c0692065429e00c8fac80230c94155865b0d0e429c0088262a15301447d6509d81ae014c84e50a7864a075c0ba50a586fa428e1688344a1430d4c14f509f86e202ea84ec295013919e6108825f0cf208ca84dc3a907d1426607a8136a12f016c1e8509587660f52849c309060616ba848c52b0aed423e7cd8114a11b196c0bb508b807601ba844c2c9064d421e39d86eb088542161738376a107326c2ac8ca2a1030f4c01a823ca0ff0b7c34f86c3070941f603481ef017518660968f1b0c3141ee05a837aa0f30eb41e85077806a0f4a83ac5b90c0941ce23b8114a0e33cc411c506f80da02ea836c1f30a1541ae0f980baa0d3009c11c501d84e600ec80e506780a63eb2832c0491f593ece1398fb2a0c706dc04c50619e2e151282fc0d5013941761098fb385463eca82dc1bd0c0941662a783d4a0af036422d505580a6414e06c8faca0a3024431c904f8c5a01ba81ec0d9013940de1d683d4a03b097c80f806ea03317f4804c6c9070d0ece1d983b10b5d400e0378f9f1f553f460db81b90c093f3e354869c9f970a8c13882111f673f3c12f46798cf21a2a7d8c7571f171c6428c4f6b81c6116a795c43f0c6f1bb43ab431588c20f0c23c41b58c6e024204dc051036a026a186c30d0b4e0c52128c06b04a109060318240849b018c1264f278be63f2a30bc0830c2d3c7e152901c9dc70a94793461180ca18423b0c1cf1f611d76155903c8eb70a9c7d94131855a04c23acc0ed20051abe2f986ae8eab157c79547539dce3b8a3a7c1cf206d1d360e790188e8b073c804473d8bee3f4239cc5f70ec11cce02b82388e6317cc7c5472f8be63daa396c4171e3d01be02f806e80eb017c03a407180be01c203bc05f00ed13562fa84d489a317d426845438b66150a2a2c5b30a8905d603f81748493018c124425f8102097a0bbc07f02ed05ee03f817a87d701941f5409180fa02421f4c06507d10fb603283ec82f301fc0bc424f80c6093a125c063049504b6030812c825f0184097412b80c204aa171c5b705c50b862db82e085cb16dc172447d8b6a11f2240c5b5090111fe2da847e88f716d423d42df8b6e0b7a131c08104c5109604184248bb716c42ed46078be6181a193c5f7064d135e2fa84d689a717d4269432d8bee0cb2195c5f706550ca62fb83288bbf16c42ef44798b6a11e2304c5f30c1118362f9860c84c3020413045478b66151a29fc5b30a7d15062d985408e531d1439c46fd8e8a1bf236dc7450db51ab63a286ac8e431d14390471b8eaa1d4a374c7550dd11a3e3aa868e8ccf1d5433346158e7a1852365c73d0e5919e639e86788c9b1cf4326463d8e9a18f2307c74d0c1d1b2636586c88d771b2c35d46a78d961a9a349c6cb0d2519be365866e8e331c6c38c470d8e361c3237fc71b0dfd1bde38d86f68ddb1c6c37646df8e361b7a336c71b0cd91c8e39987288dd71ccc37546dd8e661b72388c7330e451afe35f872e8cf71c4433d47038e621c0a33ac7310ce9184e3a786128cef1d3c33b45fd8eba17f23abc75b0bf91d4e3a985fc8e771d642fe461d8eae17f22cec73b0b39005e30e80168c33186400b46158c2a005a309c613002d183e30780169fa7031c02f8fd2a09b017c0e680c9007a065c7e94f9780c63e5a7d5c0f100c23eaa822c1cd20893f762db8fdc9fef17d47fb460b8be6182a797c0891e5d028604280a08aa716ec2a9425580d60952129c06b04a5095e035825684db02241364efd81123bf22f4c5b90bd112562de8494826f01a409b4099810a026204fc085013d155e2dd85568aab16ec2aa449b8b7a126a24bc5bd092d124e2de8492893316f424c45eb8b7217aa2f7c5b90bdd17b62dc85ec820b021c082418d810e06320c5c08703150646043819087e701b41f9504b876a0fba824c04d00f1411e06f8fc084b301ac12c4fd39fa601ba822c07f01da065c0ba50438a6200da348c7330d213f360648fcc83830d3c14c41bf8382180c0df42b7854e033415b503d8102075c192903d02e9410602480d31e153fe60eb806305d63fe215bc383056d026e04280d5013540fe2a783d2a07b1984131503b83ce143a346c34b0685198634686608d7b1c4435e50398c060e727f5c50113451b9e35f86e68cb71d3432d4685802e3fac342503781d604aa439c08703da21ca81ac0f7006d40ce0f180ba910300d41eb46898266)) (q (ReplayFast.packedGroup 6 0x492c0a88459016649343d0882aa49f1014740524b80d2019c9258168a49b116c743524b8f421324247806d08b2484c924ce7b248f0fec73850598052006482c5215852608e2853c11508e613226acc54f2429314e05990a6988f311c6ac819b18a5311e0ce8197188d4916328812aa4871704303524185d60ab47dd482b898612dc415523f8f4213228e5c35d1ef5464e0ea9192972b1d045bec69f05bd2dc68e585de96df2dbc5bf8b6d03322df25b7cb6f16e2066c5ca4b6f833a065c5b7523d845e15ec2a3476f8ede3eda91dd23317a9432e00a800721951e863d084590f3948e60fb8160a4470d34911523788be3dd291ac34f057a0e925c1c06d170610042068cea970701b40338b8507ea2e0a919c401081a39b2918c5d3063617aa606c40107fe3032917d00f0c52091c31e522d88be11e2866c3a9219948ae036806b00ce0ff420b8bbc8f4348ac3d0507fa38a0b7a3d0c7a100da41fc76787a70f3a0f943da507f8f4e12dc3ce42e985d241fa915c0b90a1d1e8625784c70f4148a61b0872f244f0e14912c6c90ed1488e2788185038548867a08716a43f0f943d3521d850e0b0a90dc349074148662788604a42f46e47ef47a18f4e1e743d0845f0a321c5c37e8f750f69485600c802704791c4e22f8f750a321bec38952138166116a908c4dd0851406e31786d30802406c1f446118c22092a7b3c1d503ae3d9a907c34b068148361d483f707d1482e25c88aea41313cc2495207804200a401780351dde125a0bdc4cf02f54816040807f178e0cec5ce5203877a16ba900c101026d45861e680570aa933460d69148999b0d248b04cb1999a33442508cb0a3ff01ac129802d017547f63a0871f0a7d1c1638281a0a3f70d2430251f98afa10fa8fac57923e947de2cc82e2a37b16342c791bca3eb0f142b3853ea3e7079481451f18b82176223ac59708ea1512797cf2f212147be2b185230af214fc21f91ed8dda1c9289ec5530aa2016c89e51eb8afa023c222c73b0dd611128f4c4fd09a1479e1b08386a3cb01540504f158b6e3c528f1c61d1e820b7a8f0c4c70bd93e767ce80709c5316c426190e6991738a464582731c7d477e2158df8a3bb09ec63351db8a4616cc39a51d98a1e13b28bad1750a35475e04580890b4615da8eac75123a73bcc303459d8b3a474637b8478a39f0d448e6c5bd217533060458089212132de6608cb7033230728e5c7410d3e3f7a8e4c6a70e9617728e3c08500360224016823d053d471638886a29f4b0b1c1704423810a021c279811d038d108621084231f4945068a085fca3870dfc1d04f159e2a3f728e0c7410d3e3f728dfc46108f53ff6045808709de3ff28dec47b23770b848dcc6a70df13ff623384ea8d7b3ff435e51b7810a022414f46bd869e021400d8089005a3c8435e829ea36b1cec388853e9ffb180c04280891ff946ce2fb871a8c4b171c3124f499e921d928d2c6a72349189617785dd0c4a1d2a8d8c2c91ea946be27e84d29f9f171c16782e11f9e0bba8d6c205073d46ae2e382cf06b23d9a625c19d032e312a8d4c7290ec9442e885861ca34f44cc23c51a58e96176a8d1c19b18ad468610f8252a33f24e41e28926a33b162c2cb84aa844f16dc34f871b05020b92112c225044e16ba8cdc21704a5466681e83531f59465e0d8829101414656031820f0c1d464e0788fb6a323020c227863ca31f0ab40ef86d09b5b463c28885171b59463e76085151b5546360f5833b0315462e2e48608a31303848c3c1e501754616070918383ce02ea8c0c287043209b23afc75f0e7d45fe81480bb010e0d128bec42f08563082864d0c907d145ee7f184d2a2f3038c06a8c26a2ef075407881749ff709cc7e68ffb012145d638c8756a0e7011c839464b882211dc3258070a2e703ac0788c108c97192c08a501f8c2618aa7dbc0611f6d097680f825ca2e3084c12e516f85460844138825ea2db007c785516b83d203f409b4fbb839e3eec097516983d60cec1bb5167867609b286bc08f088a435c0d1516581ae02728b1cf410d8945861b782d1067d457e1b48ef122bb3bd47ad515b83de0dfa86ec35721b945660fb851aa2af148c2a0515588be12c423d514d88be45328a9c5010c16454628d914f8e321d9a8a6c4b10c1611ec3798764a297174c2b585eaa29303dc0c5514786ae182a8a2c6670e2944a62bc9128a287119c24951418cde068a1ecc5b91e050f3e1e7802107b144fe02a913d875e0f4289dc5e90b46154a89cc56b21e144de37c9135858e1a9c16f51338dee1d5a898c52b0ad61542897c4fd0a3544b62778467092944ae378871f0a7e165c23c51298792110a893c467093144961ae832aa24716ec30251218986177288fc5010972146a88ec2c706c20bba88dc5a90aa6154402d83b107a144661348f24a21b12d4886847aa22f0d3430245a18b42181288ac3570681443e278910ea2271bc428091118e2a1462887c18509cd135627e84d4a21b1bdc3a485dca2171bcc23d51098b360cb2883c5c10bb94416297852d006d440e1a58604a2033fb41c350ff823a125287ec10f034543ee25a90e6a1f30d5c1c350f79f7e199287ac6690cde1d0c879c5fd0b121772878c52b0aa543be3a882c91f7e0cb2876cfe70bb143ae134833ea1d30b2419650e79fce1772872c07f00fa438e0fc81a0a1c3) (ReplayFast.packedGroup 6 0x129c0964d1984ba0fec200857f1ce1327e8fd818a992b1234302425d80da097490984591cf5097612e928d016601b46ee9021192a393c20b845b1c9932568108c9504ba0fb4946803d1a3203ac64f8cf724563f3485ac62b1f362cb6059802900323eb41e881951659327e0368c9f242649426efd2831e11327e01e806d0afe48ac7e6862b0cee35646ef90b5193a105c64f50b5841e00a400c827b24d93466064803d00da01a46a484170836351c0378d4b0c621a6c67b8c3700d201b40358d21054a00a400c83d30a9e0ad413d8d1899ef49840598019216a33da847c27b012140860ae825c992b0974946806d2426057464a4fd3878e12cc7584e419c8210342098ecc9c833abc20c8eb49bbb01b4059858102ba116c9284c95992a105c2088eae992b3ac42068ec898a7104c5ad425d84ba02cc036845b08b236ba3bac1db24b10976909825d0eea4a341f6806d00d601a422c8e0f1a8e39340758fcd054a18a4328874d096e3b243b58770965b11cc08a477588b20974909928d07da01a40368d4701d6031c01e80290032160476684131d5e01bc1e8862b08e6423a3b8c1cf01d6031c01e805d0c5218ac328863d1f361d3408a847309fe48fa12ed213251a0fb406380b9016601b40358069004a00640ca819d032e1dc47078d47193a35d40e78099031609bc19187751f8a0a2c6ee8e2d201e083c154825c8eeb009405c818b064601a40368d4700d6383c72687751f9a40843148e990d0e46348b88e2c8ee30fb40ca928d081a105c0ce877100da314c64a8b2d193e387693f86048eeb01b401282a5055a0aa4720918d1c391dc69098ffb0eea4a341f68459018e00f405c806d00d601a47078d471aea073c0cb8fd30ee2400c1c0834d05ce0bac1bb8e988eeb01b4933877508b232727fdc3ed021201a403381608eeb0fb40ce928d017201b401284591ff6062c1a583350eea4a447164ffb80d601b470780b3004e0d341a9835104da38b47fd82c31c993fee0ce80c7007a3fea933c0b90166009400c81b124ce0262948c27304ea180c300806d20d24a3c6e45069803241a2947c0b3215a0b0a946c06700da484c22c8bf8a51702cc00c828f01314a2604082130c254a0e89683d096ff010c0cd81148c9b0454326865e905702e401281a90662062a1f6c0b308b620ac1f6806d00ce2dfc5ea8bd307ea2f625bfc3ed10562dfa925c06d00ce2e8e5d18ba707ea2e92672c06d00ce33945f68bf908162ffa672cb8317ea0fd46034b7f99ca2dfa917c3f5177d2dd65bc83f516e942f65e583f5179d375e034806717162e261fa8b8e97070ffc9254b7f80ce2e0c5c3482ba4262dfc206882b171201b473d815719e533ae175874496ff20ac1f68b8900da39b40ab8cea90572e241f683fb08022dfc0ab83fb07da20ac034927b1a6d2dfe9098cee87db2e24014801907a2123c6eb83ed105602cc033815d08b642f45bf8515170d42f6034840124f632ca82cc0b3215a42f41614dd787da2e24415806d2426375c679851502ba33120d3c1a71f59375e1f68ce582ae2e225c0c6a705c90fb69098b8900da019c1f6848f170233942008ce687db019c5c4882b00d601a402e928308a24a246738bd91a7237fc20381dd094e3a2c82c81511bae365c01f80c700de18a43668651025e1d340058013245e0fb2944c82b2506019c5c484011702054428a8ba0a5072e24415806d19ca39ec0a885151b2949fe014801924fb12341e852738b8a17725c4c82b242649a45c4927d24fe053c939527fa506019c1fe814f24fd4a0e036806717f214445fd527da4d201b4034927d2512105c9418d46a51301b4764814f0a2a36c293ec06924f94a1e2ed8f7905c14a1606482a50c7a3edc314800500dd4a0e24f87a6a503100c2078bec971301b45c4928119ea105c6795281880a100467d4b8980da019c5c48b84a4ff144c5d3527d880a10046a6927b894e1e9a934c06d24d249ec20284011d0d49ee73e9279882e39ea93bd2771d62106c75a52778822104c768527587f6101c2028ec2a4e31014938527380ce2ea428a8c02a4e310042038edaa4df084c120526d846614d41e945478af608bc17291c50a8d19f6154867ca4d71d7c7f2526980da019c5ea8bdb07fa2f62933c34b0315499613d8efea4c72ffc1fb8bf4a4c300a400c85bd0b760f5292fc18524bb0b441a051c9a3923f7a6d4cd97080236526d3cda7080236a292bc58f05c1494e3a0869f1f4948ae036806b1c2248ac7074ddf9bbe105c6ee5251a4a2105c20c8ed0a4a33b2420d8ecca3331d04378848099ef46643024b8997120ff45c346238c461762415c0b300ce116467b882b08b62e1a7e4c6d31f923c6c368800b0259492e1fc8bee905702cc67b845b08b21e84033924b1056300a925c06708b2055c5ec4cf799ee49440ab924aa4a3494c2af845924ae1014928525b8a4614fa92cc2ad20411eee3d087baa4af1e84415925308b201b42bf8ec8a4a733dc9258459016601b492992570836055c22d8ec8a4af1e84415806d02ae3b42929c405080e33dc92584590166055c22d8eda99ef1164059925319ee101c22d8cfea4ab1a7c1724cf7a4a61e840368cf70f6a15943dd525388b202cc036925308b633ca929c459080a157c928c7a10f763cec2ef524d839e303a925c4590166492c22d8ce6a497))) (q (q (ReplayFast.packedGroup 6 0x351626b84630fb534be2d285e89a4700c400e823c9a3b0bcc12a4d1b88524242683c03d217d33de84c816a99cb036404f42b784e20ada308d0cb0c21329e02b8122965b2cb48d18d5c962b173c2e285cb1629316e2008e408eab316c3aa472d98b6301c3968c0a993f27a4564810f1141316e938925096f300ec5bc4c4d8d0604ba61dc20f055a0922600c0d320c92f1e23384e6976717047c4860697330dfc1be834906892de605f9050966b13842864b19907e214411788408f7700f4064806e8f4f07bc1be478b84d20a621f6c22304a50f7e02a8098852f15e429f425d8b86148c8fe85da80d70b1c39a405d852e017412e83ed00d201ac1ef84051a4a101c6a883fb1a8a356468e820f080235342c28d31054a3f343dd862887bf01a40338b91096e1e9a14bc29700ba09743c583fb166a0f7a3c5c06700ba01a458c829704ba0f7e9098e1d0f150a5e14b806900ce017412e83ed01660f7c22c845b171d0f7e0ae86030c0201a401e8401080e484c3c58d4f1ab2346c68680c7201e18a43158f9507be34bc82c928f187609bc86743df9f5201a40358d23041e0a9412583df16ea30ec9338d0700fe03b48ca4b75833a423a59ac06924c22cd25aec2a51f251eee7d4921f04951e2e0348dd707f610046a1477187ea30123b7c46108f11db637887150a3d1d3e3a0846118990a363038ef50bb9044e31085de80bb0fb412e82970f76044c146876d08b20172122cf99049501760ae80eb00d6019c02e802900321dbc03e8043242630045df8ba7089a0eac0e7819d01820f4423984c7022a2d7432486510c1e09143a7476fa42605740338ba716f21dbc5e7927f24c241623b7c06718021134041806b177e03ac1528613094e301493f92610172142c3d084c9090a13ac93386048edb0a3408987bb052e05741f680eb04ba0424059806b00ce00a400c921307a210a4239848d08b22efc5d381cf0ee22f3c3b682a5019a2de404e8fad06a6070c2708c0508a2129c3b7477180320a3401487bb07a21164246921324c2044c14b80670ee241645bc477180320a3401487bb07a211cc214921302260a5c0ae825d07da019c22c876d8086132c0758ba7039e067408a86490ca2196c8108177180a13845ce428985120b0a327c4e10319184e0e780cd1f6d0ba611c8554851b484c089825d00ce1db4146807d00fe2dd49338b9d07ea2e62146c76d04ba044c17480670c9e42f415287bb052e057492580cd039e0fb4075805d0ee211645f7828d0752011c944428d80ce01745f78bc70752011c309820f17660a34834476d84ba044c17480670c9e42f415287bb052e057492580cd039e0fb4075805d08b22fbc1d4804718b61db43c5877103fa4a243098195033a2f1c1078b7525162eca3b6c067010201fc3b68bc7173a0c647ed83a098b70ba415280cd0172019c1c0838317ca316c902837a98b7019c5f780470752073c17480eb00ba1dc47cd9289178e316c1e181148ee3194c3b8863e992f0b9c8b44c5b80ce00940ca8197231a2e725aec0eb0c7a1924853478b8ce619c47dc863d0ee30f84096464f8226484c2c08ce485d301ac033922f1775044e909825d07da00f43dd829702ba1e2c32780c702260ba4037840107f601ac62d8e0c85d3031c1fd840116ba01743b882e9192e316c82c8e48992f403c82c8dca98b700f407590b485d301743b883fb08022d7420382e91cae0a549474771839e031c0758fcd054a18a431686511f521d341f283e121a90ba60e780c707f610045ae80eb00ba356482c8e491f9a0a94314862d0ed61b4432883e10e99044e1fd8401080e0ba40898c971ab232a2089c40708020fec03581131c2a356470641138456031c01e811300dd0ba60638407080200f4075806b00ba1dc41748e15193e379a3b8c0c7080202e462d900f0c521944810850f194d0ba62f380c7007a03ac0ce806f0c563e6c8534113833a01f40e780c7007a03ac02e86290c5618bc3b886511f3619d415282ad0e9e044c17481fc993f01f464f464f87f61004203803d01d601b4035805d1b4e360c6dd864f18aa01f405f8d591afa327e1078c9f201e0f7480f464f8c9e35646be464f80d6360c01e820f0c9d327e107807d017e403c31486511f52465409683df0152092a3c5c25d052e1eec1fd815d00da00a400c878b24fa369a3c5c7bb24fe1e2a626c6f108f11e2e3dd829704ba0fec20084071d7e179c3c584f309911e2e3dd829704ba0fec20084071d7e179c0358e0d039e12bc1f680b300ba00647d68c9700fa06743c585df0e921c6428c8451094e4a142c08e4896bb49845ae4b7f88e216ba596c19d032e31323ddc25d24f61eec1f68b2d04ba101c2008405021201a403385df02c61d240fb87190a3d2cb6596825d09421e9a596c067242611646014297852e019c909845917b10a5e12e80b30802101c64f8b7f018e032405f825d08020fec14b8e391c6a31cc67b8d8a852f16145bf80c7017e097420080b300da0064934924916ae32146d4927f0c0a0a5c831464f816600a400c83d3013a2cb429a826f0c9e346633d823296ff0fb401e806f04ba101c20080b316fe327e22d8e8a96ff18ac68c8ffb24260fb412e840100d234e4075926924c23e6c01e80b90052009400c83d1165a11cc2468c85022a2dfc0ca8f0d193e35aa810c1dd1bbb) (ReplayFast.packedGroup 6 0x4dbe1638f54a6db0b1c177536b897a0f0c22c8479087e1bac37a4f3b9e7617729b4c46109a5417e0e1905f038d4d9e00f803507a143ce87986a705be16542c790e6a35f11848d7536592761594493536389862b3a9afc4bd146d429e16385c705d91d563aa89ed097a27e23aad0a70ea9008e043802326a92b5e56b925326bd4d869a9833ea6bf2bbc25b8acca6bb17042e385c314a90ba601a80210a5a0ba29adc4b913c9487e90f8716a6b34d6450684f914094d6628084fd13f94d5e2d88fe6a6ab0d041a1808926a53a9604380890685368e9aa8ea50a2e368a9aac5130a22367a6d0cda11d461454754535385ae0b6401b4f558b6e3d52879c74b21e518de31b91f8a6a312e42618ad8a22313e48888ee8a69f0d34891529d88ba166c94e4aad8a022ab29a6c5a5090a17a2913d2270c114d2e94b8361244d4a7694e8498a6933c4c11c52af88c64aba97fc5f525fd4d1e361838aa68b07e499e81a4a58b12c4962534384f60b929a0cfe516fb3bec3a0859916f941fe2c7907ea67f3af476583fb1809494608484af24a2177a99ec5b70cd219bc7a085fd0b2a0b8298ac57b2629495692a8762a677118c268533986c2182a8fbcf4123ed4cde5278ab906c22c4298ac22f26294cd611788d6a66716c48735331845e2342997c5c30b8a2c22876c5b121d94cb620a840f08063aba995cd2321494ca62d5833ea64f3ce42ee531b9e821c84171931b0a894c962778467092644b4991c3af264301641e9531f82123e92871c08f21c54c762808ab2a6370efc0848498a63307e48f3531789de119c02d8057093144560b69114a62b16dc89a53138b720b442e985aea62316dc38d46218c42176a987c2d1068d4c362318aeea61715ec38d51d1a3a21c92984c45f16054c1e11788c8a60b1a9c97e53038af20f248d35301897a0f1c23c52ff88c2469a97ec58f05bd49ee0fc927aa5f715e438d50a5831a42941a152f98b6e478a8ddd1bb09014bde2808606a5eb1c8c2ad50f983ee43e2979c57b045e3f6629185c31fb14bc61ab8f76a58f17cc2e092c68eab12e44f846ff8e321bfc37b85cb0ea94bbe2808f268eab117c2808754a3df47bc8aa52ed863a452a8d3c5b5234d4bae1178b95972a3bc28f6c44323da1512966c5c325994ba602980a0a5cf08bc972c2c705bd480e1dd920297032e042fe52e3869241d21dec03500420ef2970c08f088544d689a85fca5bf0d24168836f06814b7677c8282a10f023c84343bd877a0ebc17452db87a2155296cc4bf2513043c94452d783f2406296ac36120314b4e1578298a51346f4944527b86c249ea1c4c66f0d9207e41a58f25067e05b41ab90e307120234157829ca5a3043c8de92b2a59f11bc0c484e6a0b3116482c52cd8ac2176a965c6a50d4e1bdc2fe859308fd4b262bc825ca17f42fc23f52c78b6e439a962c5011ec24552899d13309014b0e1e4922ca58314048ba5009a0121da2852c18d21494afe1688375067d4af6792833f03d6063295dcf170a812e561638b94a5733f7c17082c7143d4ade2b28952a56b05c445052b3a4a21772958c08b1dde124c24a83af023200da957c50509a14ab62e585051e4d4aae8a78518a553045c34450358116124c24a83af2069436e2e090daa3470d648d152a780ba206240bc05d102d4a960fc92a386c2468a847c5c5211d4a860f5837aa2231c1c888529f80623bda94ec10905c14a6e157838aa00340042ee52998b360b7a94bc5cd06c2182294ac1ff01754a4e0b681c6a523162c2ec4f579eae42228d8c5f70b6e46c2947c35d1fca3d348444f799fbe3de47f24f019e024362925c3bd075e154286fc5c1097e437c925518fa31e1d92946cf590c114a2e0f480fd03194a262ee847b8e821a7c378847aa4ff08ac1df8554a4fb2e542ef527b8d423e928a2c5f32289495e38d861d0e823d0492b85daa4ef05b4907527583f20692938d13308fd49b62f38ba0a4d338e46c585151c79499e100831f073d498627e850115d5494e25c84c3158d494692a8740a49711848f4475588f212ac1fa85188e5b1d54396524988c243647a88478a21b117c886523f804208f22cfc59f0c0933de67b8168a45f43a47ab8fdc8ebf1d7c2ee522b8a02146a90fc6fd0955484e08791548edb12c408781f90eda4552886c10f0b8a4432902d2531de147be37c86a71f49468e8808ef0a32b08dc2aa518f8e863f928b8c5b10b6a27e28afc1e10175451638d87411fc93eee0308fbaa2830d7439e50f58be61c6c3a091f0a1df1d042ec50d7890246e417250d5897a12c454c50cf897a12c44f250cb83f2147c8a2819e95af12f425f84b115ad11ee23d90bf8b360b8285ec5f721dd42de2da810f228142d62f985c121cd3f9e7f385dea14f12f425f89eca11f12e487350698b9a457a832c5b121e940fe02d903ea0c707c409b4fa783ae3e9a321c1d70c8509762b0825c96eb03345ba501b8196406a82cc3c523dd4146031918ea03f15f486b4ffb855a42da771c0c91dc5316e2298c5a9707101c5c14fcda4ea49da0bdc1d902f53e2602190ce8eb703343ad46af8b621aba6a8c4ef1aa134761108d1c966b07b459a464f83da193a786c3610e5d395e0f9837c9c3b139c2d683449baf01fc04090e89b97119c08e84989afb17cc39d4d5d8be617d441b4d59845e0a0a6a8c185178d)) (q (ReplayFast.packedGroup 6 0x96c02a904307a202d42798605232e13cc28784e926ca4d647f9918f134e12dc4cc53659fd626bc27c89a89fe74d64146898f130625ac1648ff2a6b3266c4d489b508b24f2216ac2d5006d4a1622d85869e43251c4858f211235466669a84a71ca5433e1b0836912091e7602e879c952317049c1460d8c0e18342e48a9106ba2b02146c5c1051942f603192848883140453484590881404622c851e960714045814eed89fa14049ac8b03251e29fa70cc5b10bbe1d2438c8519085a116453890bd13dd27e61a985bb2432275a4fbcf830b0d275e2dd835327b2099c12d87a70a5627e483a91390ad613cc1159181051e154488d8587077e3ccc22d80b501c63bdc0df810927ce0b6c2d785bf1c3227dc4eb8eed05c927de50e87630eca1a7c37886fd05ca27dc86789f1096e278a4fbc48113e2278c4fb89f308c614147ba4e199c322492776c69d1de62ab43034a1d8c1228743034e19a79e0b9434e86a51f7e1bdc9ee93ef1dd640449f64bb389fa23ea4fcc5bb06a642ec4fc4a7589e63bbc01b8119092927e69ec857304ce1e9c295826f14ea15442a9828f04a6132456b805b07a20eb48c0822b1e660efc12d8e191dda161c22d80b501c63bdc0df810917663df48cc89f9141627b49fc937ea3333d5c86b8a7a976717045d94e85990e3a142178e869ddb25749b28ed70ede254276bc6f90dee1a9c3a48eed11dd386670c8cad1cb63b4476b8063054a01f4061844d085e3b6c22d80b501c60dec6df8eff03a23aaa5d9c5dd23324d9253ad3d90ae6096c3d383530a5616ec2af857f0b0218142649409054208ac2a793fb15ae3ae453a918b27b63d5c9e94a75a3e21cc43a0869f14ea0d747ee89d694eb2ecc9fe938914e94fee9f1940b281a4fec9b1c4bf26c5503675c92bf280d502e16493cea813022404a8097051e41040de81b925b600a405d816b064204d40b153dba81229ea8c5ca0b09fa4f6a50ed29706ba13f450e4b0f8c1a462c27e8b0ea8130f0c537540795d20f0c57f540595460f0c55552bfa4fa4afca01c3c313dd5006164927ca7ff16b418753fd94d61414534535f8b6e42f250dc35d06c2286a520d35f14814fee57484bd15fd4f765288eeb15193df655c93dc8e9f2b145618aa315562aec3a78f7ca7f3282c2828a02a7ef399c71d83831b314fd61ae8326a7e70a9485853f185b60eca514ca5b06d228a27f9c35d064e3fcc3064ab989fa2ae253aca730a0a29d29f7ca71150e3cd453e4a4f949e29049bf8a36a7db28e4521937f14a14fae8c793dca76b1ab43b240fb8ede2a2a07cc0f901f616ba94ac5c12769080e1019294a7d307b428753cfa79e28329f3c5d326ed4f9627884e49eaf3f741ae8f56a7c729c44ed8a7c944b4b9451253d986a614ac2dd857727b215441d7921908514f868e08fe4a7234e4494b53df8d423f729ecc35327b2160414c53d9846a14ac2bb808b0f4e0d4c2dd856b0b02181414e84f109e606cc0dc81bd012a4104214802900660eec05d93d920fa4f0a9ecc50927b14f7655c8aa926fe2a829edd3db231e27b44fc937f14154f6e4f78a0d26fe27ea9ecc1f5026a14ac2dd82db27af17542d753d589fa2bd44ed8adca7a72a844ed8aa8a7930f947654e3d9cd239fc7448e031ade389c71e806508920344321c2130c85276e22c93c893af27544ed89d727a313f49bf53cf93de27ec9ac937ea79b11bc27353cb8bb645fe7f2932ea1f7170c5844f2186ba1aba70ec5b121f51e9e1a982691e421e9c0c284f11c3a0d0c0f990a28f4f3c8429582690aee0d4c2dd8429075e15448bf856b0b020c84881829d036606e40de904106861e9c0b053c9878612f475d53a986c24ea28c7d18f24854afe93e89faa2ff00a4134835305a24afc8bf8581012a0a729e3c1ef27854f161b08730a78713240b14f218b763c84134852b0aee022c214802904d20d4c9e0909f068605f405d4f2189e23c829e0c353012a0aec14e42dd85ba11fa6a0c46127012e2e6a18b8b080235029a0c22f26812c1e2e48b06a77f02d41be53bd845e23329ddc765252d4ee63539298a7034e043a853b78b9612b430353b58b96173452453b3a44a1822986c36120124a5a8f1c4612619423e2d8908ea0ff16cc8f14fe1a0fe1502256cfe109594ec62cd84d2a75b15ec9d653a78b664e9a9d7c6f11f351d7e2e0875ea1b7182c86d8764a75b16cc117861d27571c847a082e505be04242cc93970931438625c90e08e530b1c2e68728a75313f48d78fe30e5d4e9e11790f2a6d33d3c9b453a5a37211fa9d1c35722f7172c231850522f63d6a9d0c22f11b14e7e279939e8dbf1b7c3925151a2a23d6a9cfcf7f0b4a4e3a9cec31f23594e6e1628340a73316342695397877e15129cad0090c153fae27e8feaa7273c349c8cf5925c94e3e08e84c709294e3628a8e64955b13f455646938d261c9a8b1d16305c14e2e257851aa3c708bc8f143b987720fba9c4c3c31d733aec75c842f19314e1e2a8805b04714e164db914d134d4e0e2ee8ef50c1143862e290e0a16b16c485a4f9b8ec64bda367cf9b0d9d4e067a784d2a22712f48898f34a6ff0f0c22c84bd1ec73d8c3b752f78b964bda9bed05f26f701540e345ef863a17ba9bcc5530aa23e1602d8f8507a14dde18e85eaa6eb0bdc19f537386fa0d02311c5c50c463cd29b8c3c31e69) (ReplayFast.packedGroup 6 0x6fc08d92da9c9b13249ee90f51efa2c0c72650f5a20e0a343a092610de21dbc23c845f12813fce1d88320995713c47f983711956401275cc9b715fe4d945884cab8a56016c2c0855087630d442dd90bb06a216ec1d88604944b06c472c4a1d8b56086c9c343b1840a0ec40148a1d22e20d4415e829d07420d5c91a84f104560c647ed837f037e02d40f98157250a116c2af854f0ae62b5c75c8a25280e4f5487a8caa944b4d7435785d9144a1d02984c52b1cb2160489e526983d63bda8b8c4f1076245c408d918ba00a0dc28b8c4f1143a0ec401481bf1ae23bdc05a8fc103d24f0a6b8c0311ae128763d38a1ca27f32ac76090f588723b6250ec52b09e20ec41a8802906e2401402d80570aa206fc19d8a1c87630d442dd83b10c09416e1d78036876308141d8504d8b6243d281ec3af0aa90ec61a883b1074a3fce2958ee38b02154a1d8c02906a203ec27883b11d8b06c471ec52b270636a600f803525b50ec6014835101f614ac2a98319076228762c083a0888303ac09643b189e20dc42958555005216ec19d8337037e016422092da86e314ac2bb81b1877a10a207dc2bd054100a607d8029036216ec8fd81b325be0d440dc837109e614ac2aa8055227e0f442bb83b1066e4f5a234c44f1d8911062ea83b286e30d041d085ab057a035c821855481f700a40d885bb23f606cc96f81b9037a13cc1a89041200e0d141a1837127860b6409b402983620d442dd90bb03620d442dd846913f213c40dc8ce9077e015489f83d11e6600d4014852d0762154c2af9383012a0af414c83a104b60d5c814837315ae0b6c2d785bf01f6110435986f1143a42247f940fb8d5e18248c587630d661bc484480fb14f511a60d883510b76416c0d88351208227e427881b908d20af41d0923506324f1c1bf44418e821102512c69f0de228747ee8ff3280627ea50eca7d151a0c54538446980a608e4297846893f30d4489143bb877610a2234d00700a608e401a82e9885215da0d8d03d036107fe1a681b6836306c417481b789e6448a0d8c2e909e607fc82081b1037606dc1a98499093611742d285a90b5a119c23484af0aaa15441f7822b00a608e4803855f042e3cbc20f857f0b0227e41ab8a1d12ba2c3c3b1869f0e0e23b47ee91e9151528762ef87311dc527e628484af13f238f41878a1d16062ba4562904d1b5128762ef87410d3e289450e8aac944b23bc7ee8a2493f327e4190507b898628da527cf7d266e0d8427e8a4e8d431a8416f42e985d240f60ff87a70b760d34295855500a608e479881b30c09385e0298ce98a561552266c6b30e6e13341944b078b6e45c252dcb15160d27e60a58316888317644ae42e985d233a40ff85bb0a5615542a88e5915ae014c04e919b20f6035c06a80b5207a107c2af822b09e2410404690070c0a06c40dd850f09ce117426489f906420b9c76b92691c2e276c220910727a511063a087470d3e1ba436e84411fba296c1e18a58a4d313247268f218a023c8276bc4c927c63b5c4db8aff15d215f49b54ed78bbe3b5c3a0869f1fba27ec4f783c322c944762e6911ca327129c8c94b0389fa2c0a174c2e919d207fc29585550852396292ac35d070d3d667ac8fdc9dc71d0434f88ef1fba245272cc52b0aee08649c142e999d207fc1744e17981238c472c8ee31c2d39366de8ea90706396250ec5c11fca3bd450e474fa80a1d3a5e7cbcf1c920fec726504da4d20e0c9c64da99b522e82674c52b19d135b61fc8bfa95eb478c9848af499d307fc2aa828f27b1276e28089f113b627924fccce91ada2f6c71d8d9927ee41320ffc5bb13f20d3485d81fe94eb29d408c834d0302041c0a281c2946f28c425f8a369dbb3b7446541ff93f216ec1a692550a5644fc2bb91a100aa4104803937f0b02181404e81bd037206cc1e88f33016a02f49ac81ff26e60b9c2648ad71c022f6c6ec93f31c754f7646c893f12a24d962be92fea6b30c8416884c907660c040b152558f4e27e20ffc4c924a907d60be837503fe04d40fa525585a20c8409b81689fff11644984ab9862e0d5c0f281630212495430449f993f209bc9ac8ab91ffe161a867c35d142d3bb62808a8488833bb47ee8440a027240c48a835912493fce4fd876f14192ae64fc85bb157244fc784846704de410c05a93649ddb27544ec89df9dc2277a560d0cf202623ca55ccff313f209bc82180b50a1e4f942af83bf27ba424412d895d1dda2ae45598aa11582183477086db0ec93bb64ae8eed0c1a1d9436d894712623b844ac53dd9fe627e41379043016a143c9f2855f077e4f2c3a386dd27da1d4c848825b27ba3bb48c753eda7da3fca9f2c46727c94fb64fc826f208602d4279850f27da42442af85bb04b6181414681b109d23bb455653ed8abe4f2c3a386dd077e4f764a489331dc2256a9c4caa906ba29ea8b2c9fb13de3cd45024ff393f209bc02a83d1006a09b484849f980aa27e48b28ff29dbb4e2446b4ed39da6303476e53cf87fe10645ea53c9899205aa7f9c9f926b23fcc2c353898aca23529c1c26d0aed4dfe2958577200a154a7f9c9f90b763fcc89f8f09208602d4233936589e6143c27381b10c0947c64be89811dc225fa8aec35d1b410b562e091f106ae4572169c2d305a94d6602a903ca32f07c40b44ff38a92157c4fc85bb0aee15fc1f8826d006a)))) (q (q (q (ReplayFast.packedGroup 6 0x227e01983d28dab00d401993f08c2b229427e889e87d7368c6d040158daa0fac0078015048111967dc861508ca11025becb7d0b163f825becb7d0bb546a627c851a847f016c11f50db8972436a8c5d1a91eb545c610083730745459621384e4a28b16c48a2500d869e40328b1c05b1dad3d262e68f490e5d45760f0818a80e7017c0395143807a03b40cb80c702ee2904038513f83ba127c220513388a24832880c0df00ce41aa87fc44d07560fa287dc0ed039a05da325c03d0c9543d61c88604a1d7037c22d4bc789de2f1a36cc6f10db1439e2789074a1933f7c8dc9154a18317148e447a18b963d24305405d80ba1e82851d22524a941ee27990fea0b705c47fb503d821e3e9240cc2c9065112ae22f84aa90270d4490c405d80ba204c2808818a03712fc9935009a52e4ed479b4ff3859e0d641764fe78e821bc49164fd7869643aa7e4c1f31cae47ec1bf4b7580862dd2234c4f708d13e26279938e8f170d2c3c54f8581823e220c1c4f103052ae62f98ab89efb13bc8a1406b8b6e01aa210c08308413db603192408c37018430d4f67839a3d9a1b6c1d106d93d5e0308fc89e87103402080709e43406c2008f1b0e9a004c00290c89dc701347b64edf9dbe089e2fc827f044e4d1a76fc71b0c3a1b0c7a0934307153b762d9930a9d8b14648a78f5a9d7316d48994e59821e3f7a726cf431fbd38f688085da9c63458c92a4e2583f2146a70dc4fd0e5d35b67e68bf11ada302a70ccedf1d9e101c6044da985f616ba58ac3590709008e1a68087011202dc8518022955b034c04e4a758a5a0f2c2a84a5b8aae154c29683d09483197431549db8b82296a31bd3530c6d275e83d8a40931b119c2358ef68c6f13cc7778a75006d06a629782350aa5006600c83530352448a21fc52f1b510ec601b818126a90dc658a90fa83530ec427889d7003100a62808fb0804f0d749468fdc8033009c0148019095e0474896402995ae0062013cf21004e14ac5128554804f3c8400c80291d7214ac1b880891e122ab49c183cd004e00c40d4811d1c9906a625781ad03523bdc05a81e91e16058a0d8c2c9036105fe1388384803305fc295801913b6155200cc63702fe00641df83cd269e26344ae88d908ce3ff429592a70b7610fc2af8553045635c450e90c10b7e16c42be90f321ce17dc4e9443f88ce10fc20f909127ca13ac12d84f702da386221fc5df0e821ba42d8857d1fce10fc2fb845914e1263600c817f0c6e4d3c1e683bf0a56462c2a9855f157225742d885df0e86372c4c64ab98bea17dc546498d8e8e1b744da899b1dc226a2360c57d0e3518de295817f00322ae44c683b100324d3c49186372122096c36088d68c6f0efc20f88d70be623b42db893108b215f431b46c18be6244c1ae8e1b1c4a1b0c36086b31de642243058a029c4b23b41c285b7211209f435d85fc9c373d5c47649db80323ae41a689da931b0ec400c817f131a441c3a185b10be6372e2be861c931b14ac4c68ab98aaa4d3c4edcdcb1449263688387470dba3b741df898d22460d3488387470dba276c5484a4f84b642224edc35d23e126364c3898d1dc22622306c08701120d120bfc52b26f205fc306895c902f386c8ee8dc48e9f4a7c136460d82fe0ec400c80290b761d3c79088170212293c1158f851cb2015c7eb918b200a08e410d857f0c0a38c426489db09ee18343b1869f05ca23b24edc10909ce169452d8e3d1c4a0c8409e8153062e44fc8518ab913b538f64c1899f131e0d749c24a4f8a563b8c71e48179e4200643a7817f102e0ec401485bb149e396404586050afe15cc7268e319f0a08ac0b68b3503524a842648f7d1c623b149ed915d27a53b167258273193138c67188ec51dd938967128e3b04e6321a7bec98322ba263a762d22f11d9293e79080190e9e14ac0bf8817005216ec71e8555149e022c02786051d8a2ab2790c019269d3b8e2aa8059149d3b5e045905a868307cc1a04a4fa07a4b6a4b6c36106ba25b20d8c35d065105fe2959379003205fc01a8021077a08e4891834d1c7905fe00c85bb02fe18141a68f2f1c7905fe2af85df0e821bc452780190b76107c771817f04563e14302834d0afe06c495f927d22c906c62cd8ed682ff4a9c0d8808b0a56006401485bb0aaa4b6c02780590c0a15fc0bf81bf254e080a771c3b10abe3ae41a68f2105193b162bf817f1c9b080c0df417f82fe06a47264eb98032448a5d9c56512b5060e0c193cc961f143c2744a4f80321d3e2dd86050a560d349848ee2803313cc56b874f003206ac1d884f309e2180c0fb8eb9155a3df4587835724ba293a587d009161d1d3e27984f10e9e2ab65128ec48e9f14ac00c81ab09e613c430183b1036207d42af85df0e961b240fb874f176608ac556838711de0d5c9cd927c976715541df93dd155b463c9e2873106ae0d041688bb28e9f1d3c55693ea9d73501c75c4e85816a116a00cc01909e22894279801909e23b1200cc4f315ae13c40d881f509e615fc00c802909923a126eccdd9190e09ec71d41f58a5607d2655ce3318fa09ec6e740198a5613c40d8801903eb154c9bf811b80b6154200cc57f195613c47f984f3005214240fa801915ae046a00cc3710112462c00c804d1c9b039c05d411b9fe60b4465584f106e214241d8852b09e600a42dd8555077e393417d833b0766) (ReplayFast.packedGroup 6 0xa2418b926706a2093c5648ad3193e455218bca99153a4b0c54b42898b92181c144876281232b2c04883c915c10a262e486070ece3e2c37885c90be6093c5648ad3146a16d49168361086e3c9a127c5b325f508569f48587098e143c05a81f316ee08543019267079e43c490e9090842b14242638b770b0e0a2483a409195aa2b9c565845f275e11e202ed0c50b0d00462c38457218a161c1f9801107aa131c1f98011012201741ff84070b0e0f5410a85e517b108561f98011074e143c0f9809100ba101c1ff8be50b0e0f5422b81ed173a22045df855905d60c5c1ee84a9094a03c403f83bf095e019427b937714aa28fc15686070ec61a7c37889c1042a11f40888685049d0c5e5238b092462174c18b8ab105a20d745414091874e0fcc0088091080e0ffc5c74091874e0fcc008809108022e4a1d3c1f10a1d01761f980110122100402e8beb02eb07cc287405d87e60044048840108ae161c1ea805d05d62f0c5d88bde80bb0fcc008809108022f7c2c383f300220f5402e8457074e46140488401175a073c067844917622f0c0ba93e9173d05d6156807f02620f94126409180ba161c22b83a7230a301c6dd80c7170602ec83581cb03e207b47538d4f1af618e47d58f1b0c5e0244654805517363fbc8078de6812303c4063803b033205d4048826f202e3fc231cc2e705d6095c70a417581e218e431a863b1f72196c33a8fab202a05d25c1c0b50a1d115e1f9801108ae2e0c5e28ebf07f6301a5e2c40107ea2fd222bc58707e600441ea815f08ae3a2c1fa8e7688af0fe41ff8e7087ab1cb406e8f0b009e0f5420183f907fe3aea1eac3d51d7e0fdc76d43d587ea0ff476140118022143a1d3c01b005e33047fe83d48023004476683a717fe390439681f103e607b46a58d771d022ec422b8e12976316e444084850445115e06581cb1d3e03c403f82ad05d6115c30d4b9ba01a02721d3c0111d9a161c06e83a721863ad21d3c4091da2057c74040118b0e00448628b9b02be0e9a5cdd32d1d622e162058ec8874f39b42058e7a80231ee4396801117f2102c5f685090b0e01748c28ba509960e9c5de919b11022ec4239848f0a1e2e140e581f103da01145c68b9b01e2065c326c64d02ed2dde2b786e4874f161c5fc805d230a2e941d3907527d22e6c144856f0ae62f1410986e5091e143c5c281f301da065c3ae8be28dcb44f41e7428989d6143c2d285a9016a17ac2bb831f05110e9e246811517ee111c28484cb09e2136c1e78b9b21e242440e6805b1f8a46041e88b7706460e9c0cc84250dca05e2008c05d0b0e1ee48c285b91c8210646d780c70022181424688811c1e3274286906d039607c474c92591a8d327608a80c7099613c426d83cf1aea43c484881cd1f8a460464e8323007606640bc904f0cbd045626c8f08802301742c387b9230a10646d78e410c063474239848f090a143c2848cf303e207cc0f6803d1a8e3a642758d7501d615cc0cb8e2d022a00443244d1d879e43c402d93670b0e48548784881a33643c468e8255003e220268ec5b90ba617ac1298d1d003e42529edcc05080e3b2a9ead14f1e1d4f4e3648ff49c3b171470e4f4d811602240438343068e180c2d684ea997f3bc47a68eea965b2cb465f50a1810a02248504c5198a23c32587c0b70116021c5874ccb84ea09cc665460d86921832718c2c91c613ff605b8ffd0a151ee666087b89977022404382d11e49311e6238cbaa79b02c400d8f0a8a77305429d8c20a78f0da47935397811602242bb468d8112021c34647b98f721ec42b1879e8b2f11742cb939724b909961a5935504ca4d829aac03703124d529e2c03304d20b648488f25031210a28cac3cd23294ece134834b0f164e6e14f939981ae3eb29c7c35d27664952349c57b050a1a4c2a2538d821e210a188c14506213c462708f10a70f08f49c2c2670539402e80582b8842b083c10a82dea34b171c8d292e496fb15e45be537f8b320b7a9b5c19d16314d962dd804d047a086411d86012082412414e47018d9a1c029acc5b90b7a2b5a817d02f21fd44ae2bd912aa69f083c9a4c2a504954d1e0ed8440a687148c8da534181963d0a81bc04f206d4b4e1ac8eeb070a096c9695337812a0a8299ac5f71e094c9e2de90bb86a642ea895c22f16f943be89590eea0ef007c83b473d82e21cf21a0c1ed068134460ea81cd03b23442984c05f26114c2e06480cd01a22e9a984c06100ca2e32954c46705a2062495452bf8b8215ec9a052a78b7a13bc302524389fa490a79ec5c509f23cf2256c5cb095a3d6a060c19d008603042be8090a53f180c14e4aad80922ab2946c059092549069168f4588be3d12912c369059e0c9a6aad2251aaa4902794c27b01863ca2930c699056949762798498a44b06749204ac39cc215646fb4a618b4a4ffa517cac314c20da451751e7817e01c26abc4fd1de63d3c9cc8606998b0f1414b4c51a44a479a622cc450336065c6284c45988a06746ab4cbb9976308a661c3ef00423c2a65fcc29197e06646644cb9997206646614cbb998a066465d5241989e065c6214d5583363552906c955266a23b28f8c04d2691088e12b825305fe088a8eec03b01214726078812ca373132c0c64225844a09b21c7c38f0c093f862ac8610913f007444f4da3859e0ca26d0c08100fe310211fc54d047d)) (q (ReplayFast.packedGroup 6 0x30aa052c075184e112405c8c17039604c460980cf014a129c61581f303da307c6089173055a0bac82840a580ea309c0988c130892033c7908b6d014a32da098c075184e112405c8c1719f207840f381e516da30446158c1f0196129c09840a580ea309c22480b9182e12840528c1319f207840f28b6d1822307c0658130814b01d428b8c2680eb0294616807516da02d47c18f0b1f82308429d80210aae24b41fc81ef87de308a052c07516da33e460980b9182e161460d82a5019a02e460b8c3b18562f0c052807f001630440f481eb181e307c0f782eb056d30ee61d81f1181d30ee0f68c1103e6307c05c8c1705d63fe415bc683183e02e460b807516da411c61d8c14814b01d45b680b9182e018c0e580af1e362e6c60780a5185607cc0f68c1f1ff23042052c07516da33e460980b9182e07bc8b981eb183e02947b641ef80ea2db40e5812d014b127c65b4075993a02e460b80a5018e304c0f181e103ca303c6088c1f05d60adc7fd8f1b000e18bc03a40a5814a02e460b81cb1bba308c2ac8407002a0ab460f81ef1f3e01da6eed04b184a377461590151f860fc461050158172305c03181cb0c5246441529032814b02946ee8c2b178711442278bc29bbb02e460b81cb03e207cc6079259183d352e2b98c24993f03340648b29982633e45b641ef839607bc0f581f3181e45cc6ee8c2a80eb01d4209840718422c961f88c22856f078c0f08d4b181d02e605c82b716da35dc83542b7844202e40f18c13018e017c0f88c2b03de307c0e5806f0c6218b434d8b2504aa096410b8c19182a0adc7c58c1b0896160c6134b259aee02e2110c03f2336305205cc221181e405405c4221993e422a05cc2531826079460f81e1182202e405b8b251652088410b821f182a30641a38325040608044228905034a19bc33685fd0d8e09dc463929b0535422e8168cf902ca30a46078c131846128484585131855422e83582f305ee46840f68c11183e30641a38325121541ae12a80b522d9414603f861aa02b40541738256a02b2db406381cb2336305401f900300de304431481ed0ca230ac09784a72029413e12c8081183140ce2c18c1a80e7032c039502b993e2db2223c2a3088e306a80bc1ef026d403e12c8c189af703848194305839e07446078305183d1d861518d7a888f03946138447017a03745b680e5184e03846098761182e403c80ad02d1845403e0708c1301ba2db40728c27017a02d479084a71ffb143c61547618102073c15490b10ec24964173844b183a307c6158ff18726395a7d7cc1d1f5e30527f7c58118593f2e03380dd017500266158009093a3e746144fc9864606540c5400998562e7c3668303017a0fa40078009183a01c417e82f90c5a305c8288c1e9f8b0744153863c9f17020415586d086070c0c7ce8f8b0287050c60e4f9d82963072181c14906053c9615282a9183640ac60c4303964e05042238c271e4a307c1818309077230cc61144478892111c5e1cbc318453e2e593816b06020bd417c8c1f1e4a309c2248f8a9e4b304c6148f2501ca037c60d816b07060c6418e87529e4b04d40348b27173605ac18082f51e4a3e2e1dc8c229e4b11347de8c249d4f30bc1244e77983a0bf460b4e4185460a9460c8e2da342305a70ac149185130ce2288c331855384e06580709bcf10041fe8b6d02b630a26bdc271056935de17e8c1c9aeb0bdc60e4d55a096308a6a5cfab18213476040926e9a2b30648b48c1099f3056460e4cb79852327e0af8c1c993b15fc6164c33889a11246128c2701164402006c003001a3e72617cfa917ef18a403b4bc3a09630925cecb9d18392ec68d08c18973f30740a3814b16da10146144b9d8286304c0e6916b18212e6e0a38c1c865f0cbc1a9826c97270d4c04a81c8971f125483d914896c32d845f884011d752d861fa83fb180528be6aa8cb6944324fc1ae8908932328bc549835914a925ee5298abf06b22a3a4bcc979145a0da452f497986c20d7450f496f945e0d841ae8a2092db25b44b7897b06d226424b6c96d12f20d644c24b159de2294a587c0c703f912a61a584a895cf2b9c13a827118652b9e61782731a292aa65548897021e2782570d17d19dd2b5656a8cf90866309a56ac43908563092558c0cd1f952aae0258f0a950703ac30d4a4b80b2048a440c4bf124d1a160ea8f1b0cae04b427c81768c7712d45694639879e2d82303c0bf211514367db8f570027004c1f444a99e4a07ac19f44a5943a08ea23ec5ab0ae22e6222bc50d161e02ea1eec361219d0f565218a7d06b22aaa1ccca8714960d6455a431791be4c1c48f401181220042144c57d050508562db91ea81233a1428740118b0e02442f485f10b4a004414482150c06142428780b503da13ac99290f105260b0a144c399042b4a9c2844011812217c418f85b9062e181404885e90ba616fc2d185a70022161c15784f70a12143c26c83410aee0a248c090f104290c5e2c380910bd217c42e985bf0b46169c2d28011055e13dc2dc860307323f24284850f03da13ac2b9913d068e0a2410ac2150d861d8c3038a3915462c5453842898be617dc53842158de20a2410a8acf15ca16d497d42158c0e08549e9876885132a5c86a8316842b285c9148a5881230854855801109ee143c0f984c7095e24cc9f380910b92181c3b186f10be6) (ReplayFast.packedGroup 6 0xc0c173806d182e00342ac8fee801b005405e800f16da0ab40708c1303a203946138401001901b601280751aee04da034cf9d004a01d409b8015001e2c9c034917900d901a60128075026e00540078b2700d2306c070806d82d60c0417a83b880d3003c2298015055e050c0734015802a309c0348131184500560348c2300da0052034c06901560222034c24d182e01a461380e9001e2db40e582a5193e029464e40e98ab23272044c069184e072c1268c17054a003c5b68c9f193a15642038617184a15cc60c8c2f0cf901a60e5824d182e0a940078b6d193e01d4200844901d2306404480bb00d2303c0b9876b04a905ce0ed81ab183d03a61268c17001e2db40e582a5089210041098251183e0adc0d58c0f20fa021c0458c11184a0eac074868b0dc6098c0b984248357009403a8b2703aa07740e78c111856304c04380bb105618140d584db03190ade1268c17010211240078b6d0802072c1528c9f04ab017c12a4251849a305c10980810892003c5b6840103960a9464f805f04a2095631e8bf684a3003c5b684010396093460b82a5193e3a9c0ed8250802b005464e41cb8396306a128c2e7173a303a0e5c1cb1fdd0906107803f1c2608cc33d86308397003c5b687b90396090460b41cb83961ee403a855920de308a0e5c7b5002902962038610802b1ee40e5400f87e6308c0078c2d19f2304c0528c170ab2094405e80dd01be306c61382a508920ffc12a924d002909460078c2d0f72019c0e5c0750175029667c8c1304ae4684129919b060a306400f8c151e1602041f98c2300ca02f406e80df1836309c151827108923bfa007c2b7001e072c611400f85e6306c7208b9b181e0adc6138cf91826029465b8449039e0ff42508251001e1432128c3fd04a10bce9e680751f950aee06f8cc2856f157c64e425599f2304c28b8e1484a3073c25082b6849b01d48ff424180ea408c12b80e5184e040660e82fd05ee0bfc1798c0f075a307a074cc9f0c5a01da015c1d3232100960198ddd18460934608802508a211343218c2a804b09346088101181e0aec0748025005601d42b88c2b048211f405d8251184e45e44398c130c26306a128c25504a2304a12acf1b1bba308c67c8de716da095436b863300ed09566ee8c231bce15c46158241049a304401990ff0c85094623e8f1b0482040460782bb01d2073c7db42419e3604046078571185609040e7903b1825090623e8101181e09541738309183e377461184a11852018415d86d10c5a191c1288c17049a30440808c0f00c20aec0188d1d04823064107833b22ce45a460a918104de0e041598c1a8c8f0f9403b902a84ab040460782bb01d20952184c101181e094460b82bb01d20bac12ac47d0c35094678d8101181e0aec074803104a22db467c8c13039e11f412a82e70c3509460808c0f1e360aec07480310c8e09440ed8c1f00620c22323c5711856093460880330106190e612863f89c210a22b8c101181e07746ee8c23094e0aec0748f1b1f6e11f604080831a963062126c24d1c5a305c0808c0f03aa01fc6ee8c23057603a4012802b00ea3c6c05d80e5184e112460e91930c3630ac17382eb1fe2307a126c101181e38b460b824d05d6307c173816d00660074012802b00ea11f40808c0f183609341738e2d182e0bac60f81751856327c0ea82bb00fe01842b8863f0cba03a403a837f0ae60c8c5e145718202303c7168c17049a0bac60f82e702da37746118033003a00940158075089a30942b9847d86fe4d4c5cc424d983638b460b8ddd184604046078025005601d423e8c1f049a112461980bb22f22db43a28c12849b306c64f824c88fb327c7168c17049a37746118101181e00940158075089202ec61380df22f22db46758c12861335d412a424d8202303c03f81d501d20aec30d41ef86763062006c00d049905ee1758248820300ac0128075017602f43218c1f1876305c03180fd182201fc08080ff057600cc5938647184a05ec0f785af0ae211f460c82e704263e5c33f86811f6a1b84368826302e62ca20bdcb2700ea03f407f81010c86307c3238c250056009405d80bd18220aec074830906fe0df419183811e7e306c15c86970cba05ec33146478ade15cc32385ae85f30be460e464786122e62321cf1b01fa304461d8c17006607bc32386431849191e0198f5707de308c78d80fd182201fc15d81d71876305c03181ef0c8e1b9c1d580751d8e10927abcf1b01fa304403f82bb03ae30ec60b8063006607bc32386e718563d5c61284cf16513d5e608864380c615cc3218c1883df3c94615845103dd3c9603a850e9e3700940158075017a02ea61dcd7718750aee15d8e2d8062094a6eec03307dd30ee0188254978705ec61242bb982e0ab460f82bb0cc705d461542bb982e0aa460c8573184a0ab460f82bb0676304419180ad01d200cc267817b0cc61b9c594c425075607ba15dcc17054a306c03a802b055a307c01280bb05523064018826d05760dea29dc0751e490fa60ed862d00c202947c58c190c52002c31e82ad1c590eb60ed8061014a08841d6862d205a308c2248f8b17610eb60528b271e8630841d98071080207ba15bcf5707d1029606580cf165101d60528c2300ea072e613813187de412c1d6917d184902e61fa909a814b01d461380a5181e078c60981f10a2a))) (q (q (ReplayFast.packedGroup 6 0x4a542e88a5697872c0c588411f822e047c01b4bb181c6461a37fc4b30dfd2e7e0e6914282f70ab40bd472987fe2f1203bc0c900ed08fe2f987288173112405c421d843a08fa0e0c2bd03812e7601d91e6973712748994b93832e43ea017c31922e1006e017801a86e3175c1b841e980fa36820c9c1e903252db606c8d08899b17dc2664b618be64b52033c0671dc516762da859c87630d341d84b5d8b6e43ca594c5b525952c9e2bc91ec8e5316dc3944b258af63562011c4f32561006e00d802286e317041b840fb869e03ea56fc567256d2b46568850115bd2c3e11d823d04324a7a573c0d51a1128ae2d885b71415069e06a81a693c707548e449ab84020e8a439c27323b9191603081db0c8920ae02a83af07a51ed606192648e9f0cec05a92690e9e03dc5c941b5818606d2034c06916c210141fe83f717dd01a603487b5082210245fc47b59d5e105c5f6406980d23ac23b5d23b1cf51d861e484bf21dd1d162d8861d21da1c842c591f489a3130c7a987150e2e1c7c3a1929123e9092e3ab92ff0e1a092c268430386060a82373c3bf1dc11b7e36f8ee08dc7140476246e1898e34bc7c446d78d5a0bb234bc5010c9519fe8a78e248cf714049e346719e7249ca331d0ed0bb216448fe46618a463312128c35104a1192e0fc8c508c8f480484c84948c8705c49c0431589820c5230bc5b30ac6148c2bc8f171989184e7f6925480d301a4764406d869e01b2308c10f090115c6087819e850309e41408dc4850b023c77c82848abb0d34278818520bd15061a690e68a7f02047ea42b7856e2b9c618453b9ae2329a286c26b0451136e2b5855285c70b2417143ed87da0c4a055c523015511f6231842d086e13447a8922c889f16d488544479eca0bb2218c5c7084b16c47f443e98bee0b3c39b42dd8de216dc16e8736875b16dc39d85fd0e221a9c9bf85408727162c304437ba382441a1b6c7691eb50d062619106865f12e4939432986ba182a184cae909722b62182cf3f00090c0e9c3823a85fb3b542bb42f988923c8217bcf7b05eb1d8c359870727620ca2179c18b032207b427242b7811a2b9c689827b1a4d0a7e4f483c913c50a1e8cf8287078624b2143c3c9233d095606a809e84a30c648d6424d86b20da4551424b885610c47d8422181da192a0e1c1c500a2070a0e3c05700a6071a10fc05f16b907be30e85910a7d072e1a58269278a1e9c95e41ab869e4a9a0b9c05120a5050e50d8a2a826315f42bc89aa82033c242bb40e984d20d2c14f40b38b6e3c12056c2bd0b0d02ae1e482968153164477d40a786a6070a052c08b230502261a4839e80eb0f942ae406d857a0e72034cb61081a2fea020c3510692062a01fc10f242e120201cc57d210d00962be808f25b900361a6800c802b0bbc24f872e801f489439c825f0cc205da006d10f0682143a005c2690aed00261a691cc800f17d42da8d40800b0d441d04003800a0b9c0058c170012303c00180151f1e3054223900e800b00140058c170006002460780150082307c0038c19088e3eba003c041183e002c60b8009181e003c5b68007002a02f40128075043e00346089003007200fc60a82870471010600a80e5184e002c60b8009181e003c5b68003015a02a405e822100de18a41f49244801b0cec8c691671dee13c45c9400b800e304c00a8003016614ec61380750a2a3ff2003c01501c2001660d8e410007000c0028c25000e3552002c44f0009001e22880059e4a30aa001c005011218c434d8009181e0754608800d000e305c0018041183600948cd8c150016306410f918d22ce0cbc150400b802a02f43b04005801a001c60b80030012303c00a80bd001e2db402f8f93000a00fc30d8c1505ce3e3a001c009181e005405e800f16da009403a8b270102020c03f80a70006002c60c8c25182201bc10f833b231a18a48b38ef70ca213740958b9321ea4212003c015017a01a460d806d0702402c00a80bd001e2db403780890006001a036c00d0012303c03a806d000e07540ee8c11185602243148fa91cae0b9c1bd8f9703dd022600a8009181e073c6099179017a003c5b68f4300ee30846f38b24800f01a460d8009181e005405e800f16da017c31e86d11f2642f43148681000e01dc12583e507e6308a036c009181e005405e800f16da020403f80a71832304464b8fa080d300340048c0f002a02f40078b6d01c2304c0e78fa1183a0b9c1c98041010201fc68a40418012303c00a80e11826073c0728c27017a003c5b6805f0c7a3e4c314804100ee30842008b24801b005405e800f16da00246078c1f03b6003492c8c16801b00340078b6d00d200fc7c78c1480d300246078c1f03b6003c5b6805f002a02f47c9800d0012303c60f8069182e0bac3ca4069a09e003660f800d182e01a40408bb080d30b9c0048c0f03b6005405e800f16da017c31e86d10ce23ee40348009181e076c00a80bd001e2db402f802500ea309c8bc80e51826306c7d5838306da30447e48b0e80d3003c0808b6c801b00246078c1f03b6005405e800f24b22db2004c02500ea04dc73b80691846009403a8137002a02f40078b6d001a03a4613840100ee18a42878008801b003460d82a5001e2db40348c23004a01d409b8303002a02f45cf8610801b009403a8137001a0be460f400d80d2308c0128075026e) (ReplayFast.packedGroup 6 0x171c2d886ab0e820bbc17692cd064e1aec44cc5790bf9220649988f511020c2447a89331132441c3a0869f14ce40f44e34899910622061b48a908cb30c241268e1d142e24cc4408aa31dce228432c81f9059e171c1c3889918a246ac22386c30ac2127c51a4659859e171c51b90db0a2649ac7ad8f490ac21d8c32c8764914322840fc8a269103441c3af88810e821cfc3a586b31ece1b246d1861502e22fe454d4a3798a246ac24f889c944f1ac47cf889a942f28e450b8877144e3b940fc86128c7718ec5644a358d660c9a519c5b113cf1c6c3b1929691032964952888286130c248e788808a6f0da488387410d66279c1bd92eb211208ac29b8994910322045198933146a441c39f8ef317da24a251ac309146624cc2e38a6d146a28dc1ab8aa2946f40347bd4a3594ce07dc80d850114d128ce1848e51147228d451b91070e823ebc1ab8edd12e240340fb85c11462406c2808a328a6f096c0e04309849a3ed470e83091de22a6416785c70b6239445698c33095e047483d912d08ba4d6c7de853724d53ef627e8ad095a7436c5694ef1849a3ed470e83091547436c534430994e22b94551830909e63bc48d1874103ee1acc6d1811d02da029c4cd92eb13dd38767da824d1c3a3ef454cd0db15313ef67de90db158d3ef625f8c329c3b2b9456785791c3a2b627dac24d1f5f3ebc51c4e1d9ca238727d7d0db14653d9e1b48ef31f7e1cbc27b8f671b453e8627e8f269f3f31443588f9d89ee3d9e0b68bc69a5313f46284537a31614dc9c9473982e21ce260cc10f250d1ce63a88fbf0e71226e95a8ada87bb3d9c44d424d87ba289c1ee824d14b10f7660c835907ba28e268bc5b323691c1638284d6986b3a9c24a4275986a345c13a8d289f173e2c4704f938daa0f4a7c5c22f11953dee50b897d25d6271a7b3c8a3096a2272681c0d7013d1e763ce8d0299f31e7467c4ccb8f3a332a688c79d1a21325e3ce8c96823f1e7408f4c298f3a30a25d8c79d17610bf63ce82fc814b1e7405243058f3a0c127b2c79d1f793d5e3ce91629e871e748c342658f3a099279fc79d26a93ce63ce910488af1e7422b4f258f3a4d821d8c79d0761080e3ce82028c6f1e7431b4ed78f3a3b5a790c79d213d0b4e3ce82d29e371e749a94f178f3a40d2011c79d00453bee3ce91f29df31e748c24ef58f3a40a2777c79d23113b8e3ce90269dab1e748694eaf8f3a3cfa05dc79d017500de3ce80369d4f1e7477748758af608bc43a4761a34e1634999429787921d842c5858d23a20a5a73bc561125d395e8488335254d16861a585a09cab09a4994800a9ca317cc4994e17879a458424c4ae38142479470b4acd959a0f245714e4d8f3a332c8b280369c831e7476a4e3187922a5a19dc4b914d1063e19d818e9c1b0fec7064e2d88be113a70ac5791a7d384e115837a871b0e343024de7821e47ba6eec3fb1b5d373627791269b8f0d3492f4dc5899610a20bfc35902fe3baa6e0c353053134fe2fa861c9a27344c69f4671897219c23b0c5790ec136b62bc93429a7b344c69e4da984d60d126d0c05926f516862d091189b37119c0824d778b5e0cf41124c5b926225542b1895897ff08942bb472998b61ca45ff4d759b8e179c6e64b2996520b842ca859b24e135be279849a9abf036c0ad90c3093535662b584c72275355629782170aa5354e164869f1fba1cdc11585210aa5352e6a5819b0332331a6a5c003032e31526a0c17126bd340e043915e853f0a7c1e189f4990b36ec65490d119fd31ce6818c8501a231ca681c0c3018a38e2657cd531b8232bc8688d029a7736b475e4b8587f22e12697cec31da20fd476d4c49839e076c6cf44df80fa020c62443bb89be0eea693cd9b191206646b74d1d86960cfa68ac4a1093e3942689cd13094e127c74d4d139d3a12847544d11823e125a67cc5af199711bc2368036998b04940e78d1103ba357a661c04d0479329e6538a4b0aa932de18e85d323c1327e029823c993b17cc2fb8a94984f0f946234a41972629046134c4d86962e06134829c90eb16dc0878b8082f7076c1758c4d02f5195632a8875111d325e3019039074a08248c34c6b89fa13e456c4c3ba3821762619cef11dea4a5a617d3a111dd30b602783d69857332c0014c2985a636a2613c03d018e01ba368c08105461b42612c08100fa31aa4d8c49d093e34ea36cc5790afa26c220ec4b31e6a1b6420e46618ac61982611c35310a930862e484fd1eb5111e22383868ae305c42b88e590a264da434e453f842214fa358c3590d62303a60fc1631e16037406f8e54983b15e443d4c1b8b62495a60cc3dd14e1305e06d8fc08e8b159c2bc8744982b157ca004c1386ba226217bc4fd05ed196635986ad064e0bb2096c5c706b20b3c7e782e10d3a1a7c3548fbf0d86429c6d18387070a0a947b380f1019a04b47e3865891330e1c7f68fe490ff00cc01081228ae305c4087857085ef05c417b46558caa21d643f8875113130467998a4a90eb0da443a4c0f86b2368a43fc35d06b221fa5fcc1f924a92fde0fc917493c716d42db88e290db21b40fc89dc8c27184c883467f8cfe3c322b8ce4d0ae11a0e087868292f70ab41558dec92f3065c92a468383f238c233ec97912f514760d2843b0a390c9e6d1832713c61a0c33e42f385e613aa0c8c10303212fb61b4860a978b)) (q (ReplayFast.packedGroup 6 0x2be24cec57d13390f561ea8a2906ba0d8450c4dbb8b524e5c7534c939c5639141398c929b6b16cc95d4d6d9dae4e0a019c03309de109c1794ced8a1e139a5e1c5f7151d2c0e5818bc309f22c2a17bc9071262212449582f712652fd669c8e6505d637fa17ac90711ea212449982f512552fc62288f3e97df36ec2008db4882b2fd45f8841b081e10545f74c079ada3f349408e8a95c310342008e4695ab2b545708cec97eb2fc45fa84110812301a5facbf5082e3afa5f8cbf11c1a102c2068c0a9c1b300c2098eda9c1724c48a2893297bf2f7c7474bb1976248d25f9c50112652e2e5f98bb897132e2c7d78b89171931ae46b88cf051a23625f9cdfb080237fa3b8cbf30ee22ff25f8cec31d7610645f84bb18d7a2ec25ddce0b17752efe7bd839e977b413449f4bbb97762efa568cc6b15a12eee5dd83f51779382e706840d0802382a706ce0d1c1d2f3601e803b00052f2e5e583f517993ebe20683fb1a8d3a2e7e6926297bf493c5ef4d119a223a2a3b5c76b1f5e491c5ec4fb59f6a2f641fe8bd49f6b101493c4e8b97be3a2c2008e809f5f48cc1fa8bd2883b0f0c20e4ba9975a49b45d4497989e2448a0d8c1b112f23f7a7cfc57922893cf6260928883df176c3a087430e3e07ba60cc2c7183138c61e28e30896b4284771933701750d7e57d84b516090bbe82090c5054104a61af812905dd19de2be83c308f108ce33b8232876f0fbc1db8492802b175c00a4297897e0a5a62dcac718b52f162e28bc489a3159c2684873817e21ca054c5890151395625c8f3c85f3031c17c418f83d6063a26fc34b1ca9119603f84de81e703cc2324edf8b6e3b7a794c2a51e5107be2d981ee9e9b17cc8c5421f8192087a342c0f10d093cfe2038fe0815317e40544b8f819a3f124c6c98d171d3c967a68f3e9e2b17dc78a42658d1a0992752cea51e490f5e02c83d68f6b01f43da4f8189761304578464388c614143214f7b82d203d480b4f3b897e12e451d4f1782da0682783c1091b99398e2e285c7148903d60b580f502d131f67328e63085e31f2778c36111b53b9e25f89f493233f749728a1e861f0d3c18781c092df25bc4c84305923e15844904207816a081c1bf83049dcb0c3c14c4eaf821e46ea73bc0d5053935466a8928495372a6c8964e1d8ea23bcc78683610a2640626bdc40317c5354606c829c9a234f3c5ec84071cf5327e73e840717b51d861b0893288f311e43b04bb3811e043c0014adf92062e5447744798b2611e256dcac10c11189e31392f694b7332c2724a1d897e494a4fbc57d11b12536087843e90b32b1c2b2c55f21e1155e2af90aa8a9b15f44b1413586320dcc09a830c891707e4808443f8afa2162189c57d12c1019e2eb8ac700322b7c03383ed0b8217741898749122e1c644248bb312510fb626184b912510c4e2e0856508b225142808f3a84173a14105430fa0ce0a72033c5d7158e00643dc855f06320c4c4a6813300ce0fb4187843f1c3a05ac1048d7b250910fe2eb8ac700320c4c4a6813300ce0fb418c830f0a9a04d42dd848b027227da187c55f14ea1ee42a885a90a5e3442033c1330abe446c18c8c9f087e3e1c29d8a1d00ce425c2a84067863216ec3dc855f0b4614bc033830e887f0c642ab855314b610fc60885ab0b46013c187c30f02d608241cb9284929b0c642dd855f129a39dc2a885531aa22b6c248830d21ea0e3c55185869cef16ac73b494d8abe0c6464f894d0aae296c608804f02cd253629d8d508627157c5638319193e175c2dd84c9062604cc09a814507da2534242854d13ef424c3dc8eaf074525362eb855f158e0c6464f84c9062604cc1f68a1d028a022409f84af15be00642a88dcd0b4614bc1878357129a3ef43af494d8aca244442982f712990fb63dc855f0aae154c1e68f3886270c642dd83ed143a0c4c2d18551091a123c56d830d21ea0e3c4fb816087db16ec2ab8553090a16ac2d183ec861f094c1874e778b460c4a70ecf831b4741242c34d5182ce305c0b24c9fa46a1ee42af8bb1815a2ec4036431395b60c4a5d9c5011c492b7e5d9893295b73554129489b8212226c6e344ad88be1404256914d22a20424092923895a712fc49c4ac992ae15844ad4ac795be39dc56f892c954705940b4804b1e0d12660b090c309312a6e23384ef05e603dc2754a998a02250a536d33111cd29ae2de84670b5d28de30888e4946b0dd405d4a2793ca3c5a50bc1f9110527a614c8c9f0539279694684949143170427e8f3a913743e491148818bee3b72142c57d050902261b780888e7312e44a146ab8be63e0232cd08f12850a3628084b9051918ee0fc86158a0219c229bc4fd1aa2265219dc10924b90bd61b48e1b09fa05c417a4327802a24c2184c461274a3f7a00ac3090b62394432c88f51266005419384af0a6e0cec31d861503563d9c896869d02123e943a8857b12c118ee1b484af05ee2b6c4f48f67225a1a7498f4615925616c472885790e7114de1848848864f441c3a0873f0d660c9c30a83691b463d9c0b885371135185688387490e321cfc77987411ca229b476e897d035629ac70d912f06ae07dc8064327a20e1cfc44190691ece185200ac93311ea0c2444083dd120e18ec16783690b8e16c419388a10d561d8c00a8ac6914315e48d943279ca212d4193869f207a2792193c2cf06d2) (ReplayFast.packedGroup 6 0x35b402781352792244610480ba85b743c42c080ff10fa40e41b782da85e3006417842db8bae006467483bf0aca0b6a17dc34f05422b9c1d242f18a5633a42dd80fb15ce015491a900d25b60bc417d83b290fb0c6407f42db8bbe0b6c3a086f1146d19365b88fdd21d2422402280ed03ae193243bc35312f1184627889f885ef242c4888906859f0b3c19640ff81fe0a362eb801881ff159414682f701fe11ee8a2893e81ff0a3417b80ff19d20e347b843dd821e46f423d85d885ef0f7414682f701fe159467483bf18220e348f28611098221dc5d989708c2318443a085d90b1e170c757887c8c231bc4308884287bb0bdc07f8ce9071a26e44af84c10afa42d44e242f78aca171c1ee85db0e821bc417b80ff19d20efc1c683131e6a15324b4c57d12d10f7617b85c70aca0f742608625a28a27ba1eec5d90e821bc482689ef26e228121c6c34f057a253407d8d0915ce02d48e142f7851a0bdc2b285c70bb21d0434f903d0de221349b8884885ef175c26083dd0aca171c60c42f58b763254674428d851a03fc2b282bd03560bd426182f711f6116472a88f885ef03fc14680fb208206ac15e8a8d05ee0bd63c582f485ef15949ae85db0e821a7c7d28109058e1d2438c85bb202207dc806923506ae0e34312812505ee058a546c28d01fe159447084590356239c72a88e4893316c42ed87410986394424c42f7891a33a2146c56526ba0bdc1469145084a17d42ca928702122a348968950951b33a472885f70aca4d742ed87470dba03fc2dd83bf091a47ec48589119dc22442146c56526ba16c42ed87410bf227dc146896f8d82233a24cc6c111950bde7bb82f3a28a23ba16dd14526ae0a462fb89148483130c72842299ca22c845b2840116d10646134810081ff03fc50e80ff095e33a4114894d06f209bc878852b0b7614d42eb8e450642095c0c8912d1536412c2ea8a6b01f20b6c1338a510afe09020c8d0f10bae0c8407f8ce90452253472283790afe0fc47328e6107fa0bda07fc5d7045233a44a68379077e15949ae80ff064217643a086f103221324733419187aa48b40a140ff8322175c1148ce9129a43c42958cc1232a0f2c23384ef06420fc42ea8a6b05e6123c14880ff02062f1c6768b8303ce1262148c57f05210bce1bc8e671cfa09360a1824d07ca25ba148c94d06f200dc1338a510522399c73e8bdb1d0e1004126429189de119c179848f19ee0a42528d041218a0a6a148c161218e418c5e3419199d208a44a685d70a5616ec0c893671e660b6c5bf419199d20f2c68d8ce90452175c4a68379032214241908e671d1a050c27c850115762944546419199d20f2c2958229232a330413380371d4e4d742eb894d21e215942dd848f091a176439f87491de61c642bf832107e217542d7819101fe448c1bc82911e122b6c6af8c0d18f92b6e0b08adb03ee25248d4895092db180c150494da766015407442a9855219e2242cd3f12a108a667483bf0aca1214114935d0bae176c3a0869f0de225348a28f811c1525367b88f770982253485f4229890a25b41148ce9079a0f2c2eb852b198215942dd8bff190e4d7455c842484531214114896d895e44b42778ce9079a0f2c2958cc10b7618141aa811f1e363afa114c5d70aca4d742ed87410e961acc3648ce90b76330429583cb079a2ffc8f2832113ee3ddc4b682570a563afc11483791582096c8448e46890b33a41df8565090a4d742ec87410de23b6c23cc47917793dde2be88c2946f3dc49168a3710993dc62be88cc9db712142be88c3119a4a2441f4dcf82d6059c0f18136890b330467483cb079a373c2428f1b1d9b0d549534ec38baa29aa6e7cce9079a0f2c2958cc10b7612145ffc5ad0b4e3c6c2148bfe890b175c67483cd0a5633042dd8485190f3afc4b6cea727ad195686180db02c912162eb8ce9064214ac2dd848506f233a48f28c871cce25b40478654890b12149eb424197a237dc7328dcf1f6a090275fc2570a192dfe2ea8b7e9d7346849ba4d6da6ce35b2431c57d10c53ad62e085f3084a3a2e2bc8e8a9c8f2b047238f7712093a2e2be88d29c8f2b0465588c69c8b050c25d824c9c57099c0804b7b980e15fc03448d78142027c00e8b7a8953215404788d6831b12a40c64e0d94f612c45424dad84b6107c8484ceb879236b2358c1f90d6132e660e8e0d143d324604789a6979f039422d4bcb826e058a570cbcf15c22f2a566c5a509cd286650c8acc98ef16cc8304c5794be07e44454c45988a32e40014b7b816a062a5a3d3b300a203a25a2cc5718ee2dec6318c3d19d6324258dcb451ca22d1c2008b1a96ff0ecc5bf421384263eca6d3c5791b4d139e9508f7109cd383e2c58db49c1b293482d8a449bbb13f43254da78afa26ca588c5f30bea2c42697c5b326852e8e5d18da7081a377219fc33f06fa07ae19f81eb068929461ac8a508733412c1f78035073133de81d915d178e3c22613d19719ed198e2c48662981b19541268143184e25ba50dcccb09cd14c60c284f108da109c27544758e763ae48d3871108e90e6629893828287050c1cc46d78b9a182436b87648287050c1b48a1b14b92e162f991d488334f6c20c8c0d17f92be65c2932d15f23afc1fe8eb4970b2e14697499d8af226725c2cb851d760ffc7584af988120fdc7664a29a7360a6250cc3c50786))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5c359908886d74b6457d81ab161a05c487486b50d721d0c336870d0bbe176c0d0858d0a26134a04dc29b06d6026a0c6c269276625345a3801d0042373414085ab031a4462140c4290015026e8a2857907423f943a487190e821c1c359869f228a00bc19a829b01f6070412d84850632026c95c838d08f2373465c922511162a2454084b9050112160e0825b00da0d5c844890e88f311e496c888b244a307223cca77244a28f2216c5792621026e04d90a91f22403219ac33511dd0f7618c808887430a6c15e878a866b0cd41d083cd8ac223aa1d0cf9f06690dae15e800506ae1aba17ac2bd05e90cd601788e8862702a4707842486173f943a085f31db90c1e14b893e85f7471491e42b7975e0fec6e9429b805e175c62d802f1d6a23644ab912b11dd0a06450912f085a065c26a427589863d4a114cf8302a6126a111d0dd225d00161028004826722f41ee8a10825f021c04584e88227340c6728586820f130431140ff9dae296a017c28d005d01d61ab82af022500be1b8802f0aca175c03a839d01fe4d443a985db0e7e1d2c77986c90972041c08fd2550a26472a083c4c314d103fe01780ff05f6330467483cb079a0dc42b285d90e921c643a386dd0e821acc34f8075073a09bc1df8535020e047c097895f1fba3f7c084804502660a6c51481011a12180c23380b519da05b44bc90e9055619e2099c2d304b6099c8748ea7006e05b4344412f956a2b6424588b2823f15940178ce9077e0bec1e68075073a041c1b885d90e921c643a086b30d3e09bc1f8812f023e0a6c514810114a234243018467231e1abc05a80bd03be141c676816d218e4c240998fdd21d20dac29f41338bb21d1c36e82f6823f159401782fb19d203fc66083cb079a0b4c03a839d06e217643a086b3077e041c3a386dd04b6099c7538037023e1a240b690e905ed04be0978641123504be4438a6909162972083c3710bb21d2c364873f1de61d1c36e82f1020e04bc19489df13a904be4e38ee1139d041e4e489d917f221a203ac3ed05f633a4017856500ea041c1aa92a70451041e1df84731d9a04042be83710bb21d2438c87470dba04cc0978107044504062958100820f0dc42ec87410d66096c874810704ea05c4431410786e217643a487190e8e1b743a086b30d3e041c09782230c9a43a413a90c1032e40444cd4275a51e2322111c97d1dc22602097c3131dc225a2083c3a10a9a26a4947897e80eb03fc17d8223020e0c8c2958cc119d20f2c1e682d306e215942ec8ae321e20b9c11492a914d600dc106850d04d6090c18583070b0204bc03a8dd9056e32ac40b848f03b630ac15580eb04c63da4095412f81fe0b9c13a82b71956205c0ed812f055642ca13ac963258e26a2111c10701fe14ac17d8cc119d20f2c1e685650b76088c114c3710bb21d0c2d8904d090907ae2fa89ae826711e44c4410781fe0bec1b885650bb200bc19a8107198233a41e583cd05a614ac11487490e322b8c2958cc119d20f2c1e682d307e24aa453580370a1a09ac121830b060e15dc987864f026601d414082751902129c64440758e7e3bcc3a3872325ee26d403a899a82670e842be89930916216a083ccc119d20f2c1e682d30a564a9c0f5803108d6045c0998253020e0c348b3810083d70b4c01b826b03d6429219accc105f633a41e580ff079a0b4c29585bb0932088c114cf090aee09ac19a822884470b4c23392a90446143401b4499805e03fc29582fb198233a41e583cd05a60dc42b285d90e921c641df8eb90a1a3a9c01b811f255204cc083816d09321d1c36e87410e0e15f47fb89951dc226b224cc3a10afa11e64d4885b1fd638921d0c57d13110e764a68ce885f7175c56b839d06e2159401785db0e7e3bcc3a386dd05f633a44a683bf074211e424c832915fa3b84567449994f23b8453344798e961b243a086b30d3e126457843a1954a2a9c7708a96873b0dc42b285db0e821bc417d802f0aca33a44a683bf245a0e841ce84790c830d74398449993e2229c0d88a7288f322cc9448a04853743c42c0829a8743221c1ee89c8873b27641ee889285f7175c67483bf0aca2b5c1b885d90e821bc451b847885eb0d4418c86408483333496f91a104810b6e18c806c81f303e46534241a5160c32114c11f006e3a9c344402f845200bc1b88565057a126209ac9511a82215a017c5d7003203fc6748135079633041e68229063212bc01782db06e209042b285bb05f6325c4888ae323f626341d183570d5e109428488631a4e130c56842db88ce13bc16d898d19d908a687885810bae33a409a801901fe27141e683cb0a5633042dd8229069e0a8471582fb15ce36ec614900c845303fc6608229005e2442114cce90a560dc44e28f090aee0fc4114887d04b60efc2b283a306ae1cc42ec85650e821d1c35986dd05e2422417b4229a1e215fc07f81350aca0d241b782f507420e740ac82290bb21d0439f8ef30b624d5c4fb92f712dd271687885810a5633a409a83cb198203fc1e682d308ce29ac2df82db09de0efc2b28319005e244467683a302da0d5c39885d912f31d043a386b30dba0bc440c8a8712bf29c47708a9285e327bc5098ee1140904d650e813485b70d241b78ccd04d63c9209ac0ff0bae0bc42eb801919d2304443e8f3326ce14ac66080ff0b76175c12982db23f6) (ReplayFast.packedGroup 6 0x25e662f8f3f16e509fe13984a904fe2d446c48513266525be7108fb3190125a67348bd11cc238cc6fb8e6b08a218ca4b3c5af1e26040c7ab46a38d461bac8fc49619ca227b443289610b6200e24b1c92312260d744ae495f926212dc4a348f1a01a0d3c35a48af841e3ca49a447b997ae2f742678b968e570fbc60346d1a23216ac00546cb8ed20ca235fc5b51e4d030e06186d08c6703241528f3e8ad3367420380670a6a1b2c6c585691b3a101c87886bf0c6642745ce8c4e8d9715cc6c490ab21e2016c6ce87b9075e019c1738535054603242b4872b0d963ea434c8f97056a35fc1378d551ae200da009c6510d9a129c22880132041229e68a8d33093a34b2449c9b11a25222e560901290fb480c21446638b66198a436ce8503164762431c84d203e233a42fcea7092d1d165b787450802311a42dc5d30bd9216602f806517a9205e1f78e7c856f0adc6e847719bf61144701474f80ce1aba373c6e719d11d166a58d5b1a96312c65e4731988a2cb41fb8c468dc71b8c99f4397869e0e5c35a423389fa08ca371c7710802103475946df990a353a297c52f046a155235ace771dc91ac625b91508d130d74446467b891e05a2179c10f05e63d448df4679896e15f422c80288833106476942d38dfe1d9a019c46709de14ac53580331c2e0b4a338c5b711d1198e2da85b713e919861348fd707120d5c3b4860a8cab043c49e464f933e043c430447b8af611ea326c5f30bee2612320c35321cd18ee25884bd125118962e485cb1289188e28085cb0be64b0486e8f2688eb16cc23a42918be60a42171c5f32581069631182e304560a8414c808d04b6069487b90888c471a743528fbf0cda42240d2825b011a0a72310c4f30242368492e4615878e14322ecc5b319d5164e1e286df0cc10c462bd859281130b441b78311011100a62f980288b3b0b447eb4593845e36d22c4c45f0b9e1672286c4bd0b920f94280924088eb11d42c8859323a21512269c459222512b61e48afe89332784245886e88f717cc11785b308f50e36133838c82cf19540b3438d89e2060c1c6447b8c3a47dc6da4307860e2d8a223c035247d0b5616a83b0840f14d40998351079a471c15e85d7040e10c62b69284840f081c13493c0879b14d41acc23b00090a6e27e829b09a50bce0b891ae85ab09ac752429b832e44ba099c535026508ce28088ac83f717d44a8413383f604cc2b38579013608ac2d888f5159217cc89a41fb879a04ce2bc809b04560c4a086ced70015026e017809b000a0434119829b00ce07ec2e284250bea451409988bd05e62c320fdc02f013604340fd82328537019c55784b9209a2afa119c09b005e0b54119829b0be617d4586429b821a423a119c29b05aa00bc04d847b021a423c2f98233221a2bec179c5f3013600bc0868447031a07e425c89b30ce241947ce90e2846700bc04d810d046611ea14dc02f0136043414d85f314210b56017809b08f604342d888af148a07e45b08b0483f7019c8a28b04821b04342be809b000a00bc0fd82d5157e0b44033809b005e369c0c6878b1fae2b4c03a42d5805e001404d806705a20b547f2874b0d9207bc04d802f095a18ec4d242d5955e262c7eb84b90a020b520fdc02f01360434002806703f60bcc45e83590b8a176c3a4871903f212e48088ae486b3026c0178b0485e73f9439f8ef305e60d641af8c570c2a2a021acc9cd06ba0d62179c8af0652222a0fdcaaf0b8a12e42ec87490e322afc2808275153905be20f825b0aed043623d857d013600bc179810d031a12b40b78966821b0014017809b1cc607ec21885dd093214342c4832f021916261978a448a1b0cbc4ff44318e961b24218449989722a021acd0db13fd07ee731920b10f622bc445832f234632fc1ac873f0e9607ec35486c91fe641741c244318cfa3d721afc7410e961a7c35986c903610bce002802f013611ec7318ad305e6177439f8ef306be4a24218848595da4ce457d435f90f622bc99c88bc82672bec1af813288f70014017809b123d111e2f98bc2846716c443d88bd090a42d20b7cda712ea07e493d864b2546042427e84af225a04c2096c2d103dd0436096810d03f20b1c2e383590d6246ac22386a102de110410782330ca510c696c8a3c85e726fc4368ee7254628420f7cfd725e21e2a0f5c2af0c41026e218809b00ce0bcc286843100ce15e40c681ef077e12640848dcd225645140f5858885e711ec218409b85e6026c218439386ba0e4a04dc57900ce45140f78499077e042423d8dcd1572026a23dc57900ce07bc1e4847a85e710c42bc806705e5162689591451f1a109229fc3c911c510c600285790862159c48b88f5126617cc51944318af245140f783c514723944218450d8af207bc1e2862483df16c40f7858b0b1246d2283c4c30af21d141e28662895b15f442f4499983616242ca92868067119c01944858be6387223cc5cb09590e862e5867a81e70184079430f857a0c3a1c6c12f1c990dae2e586e2866b1d3c0c7430787f62d7a14dd08f13fd04d616382c911e1001642c800481374cbc212400581360a6c1a78005026a473418341358136001419a829b057a07043c5825b06d606ac2bc813512290dae42b92d9127d001604d8335053600bc15e81c101f61e2c12d808d151e0dac45e91cf15f612fc2ef80050e82)) (q (ReplayFast.packedGroup 6 0x15cc6f682a310e609cc0ca819904c2358419180f5031503066fe80c107e637ea060c02b1c0218a436680b521fe017e24e850f1c0500ae06f8bb901c635fc06c8c5f01ca37cc22980bd095e193c0158cd30bbe017c6fe83f1086637e202fc0bd08a603946f980d918be038c6bf80df177212bc327802b19a6412c2ef402b8c5e19d43158f950c52017c5a58b4f033a3e1406081fd10e60ac46f685731f6200ac6fe464f83a60744701860d82ea37da2efcdfb0c5e19d406f8bb900be038c6bf80d918be03946f980bd0bbe11343b88dfd02ea2cd46fb8d61070642ba2efc62900fa2e3c6fb81751c06004c09f8d1e850b0a147ee4569830a16822a6c06724d50e361a982a10532025c1c64503896648da27fce590d3a3d3c7df90d91b5a43a226cc5b70bee17f435d8f15045602cc84482af04b63702254c5b51651129615e834f015a3c8406c8b80893317341b48fa0887f13f45c244258b6e46ca20cc54f079d0f763b088f4873b224c69e436f8a024aac97b43559b8a05da1a3c4cb0a110c6e327896a84a308243ce424186de0944168860d25be09040c3831b017509061b7831904810b0618c834922460b4430692df06de40e41cf82c103c202ea18dc20907b90c36115802e860343dc87e42ff898e249a17ec1f31de90bde2fe930508490bc622384288113174c18d80891edd0bb63d3839c8573173417693b50e5d0aae4948293a1460ca2142c22b000906d60da806c84ff15ac13cc31f176109961ab859c80a70d2413482bd038231344f48d23088e014c798921105f9098e22382808493019c95f423986ae07ac4f4419f8802067a10cc0db218506c636486a70d7606c210bcae915420d74537421393b6009a0efc34b04d242920dac321041240320c4c34b04d2160414e403ba49610a401d8587031214ac89e419f979a01c20c4c1b5213a08ac0c484dd09c62cd40b682af249600ec045841f0b764c5c0ef8f1b259e443c13291fb1e7200dc2a885af043243141df83ef1e96085c1098109027a04fc2f8872d033e2582109c41f092a052c26385d51a2208e42db821304c607e46ca85691741085e2df83bf221e085c24a84af0492106413c84c704fe34442ee83210e8e019c36e82f1216a14042a6427f898e12bc4b589e110de126450a81f90e2a17cc22c8b3d0d8109e625785bf0b6e34442f2832104fe0a1413c81f910c222c433c88c084f30b9c13c428585ce0a1413cc06716ba14547178ca904f21b7a13fc27f050a019c5f78bac850b4c74562427f8b6e40041c586c30d8e1a7c38c82df0b2a1c6c2be848b10c1092625785bf047216dc109826303f2092480084c71331098e728843f114a189c44e421384262242124c38b0d8616dc72886c08473131c4b04217877e0424247872d033e25844ea886513de4c4c0fc930d1371067e72885b705ca1a94353866d0bfa10fc0cf81f904273944142898683bf06d40c484dd09c616ec0ef856f0aa241241098813215a0e6c863867b02c1084e14983551f1200620efc18909ba448a0dac56f0aa506262958189178e44f20c4c3bb09b243c42dd91230ade0a4c8cd850f03e20624856830d094a16bc00885d483131364878912305263e8c28740f79e360d1a020ce0717ce3a6c7548eab1e3e390a01dd0ab21e23c24048852b0b761b947b5845b08ce2f1c06f89670076085c7ab80f701fa3e3c17f8160807743c404890ab1e1214ac37280410b76119c5e389670ba60ebc00c83ef0b7e05b422d80e501be036405e8f6b1d0a08ac1df8453007615cc0ef84af091e084c7ab80fd03120c3418c81b500ce177c3a386dd05ee30ec10fc8df108223bc0fc8c1284270b9c2e985bf0062083411a818b064609fc1808c6b0426019c4a388ed12ba15f42db80288427324c10f8c7b1b1e394c8cc807d08a2084a10fc2a7043e18a434a875b175a2f34037421f8d0e3ea413182491be1077e2e985bf178e05b42778467144e44b410682350212218c10f830112d2077c740849d1d1d084e70f8d3505563eea01dc573007506d6476895d12464504489403b808216ec29590ab21e23c24372846701222f1c4b385d30032016c1d782e707de16fc2d3845b01ca037c06c80bd1ed608ac1df845309fe123c109803b04de3f5c80690c7195e019c476895d1246009c489403b895208e47048c651bde361c5e082a70076067413981b484730b9c15c820d047112a672e8c7900ce12a215cc2a504921a047d486990c520ae43dd8be907062eaa109ccdb000633841098cd889ff2f1c0b684ef08ce08ac20f8a27225a08d4084886309fe258446586a305c913fe70c84bb12bd010685583af0b7614ac8788f090dca119c0488bc712ce0fbc0b6845b01ca037c06c80bd09de3dac74283bf08a6175483a857309fe131c513912d006208d408481ad0082218c3ba8503122e24cc32588488eeb23d4281c4b71c3113fe1df84c7178e45ac0b684ef08ce289c8968235021206b410fc86310b2309427f8503043e229c727450397f6127c5c644ff9c22127c690421f843e32343ba8c36843f00ec28184ff043d216624e84a7168a34ac6928b91203a34c213fc85912d225ec0ef8e811b3a322c7488e3f08a2074c3c88efe83bf25ec0ef8bdd1c0639fc644803b2171077e4bd81df04fe2f2471b8bf11be509fe42c896f08a225e403e827f1dfd) (ReplayFast.packedGroup 6 0x1b3432d80b90b9e2cd46b0807f01da07340cb875902ee4114307933b08c60b242948f46814701246bf80fd1bfe1454701407780de37e41fa827280933dac6ff8273009201dc02480bf00de37e40518bb9268218a4328802b2042029470140bf81ae334c07580768147056c024406f80de023662f80fd002501be02a802b1f5a410c1d7932707a1012606b80bf18be01bc02480d9014602346fc40a381c2065406c83b5027235840518e0303b2035c66980ed1c0241cc324865b06a9038605f8c5f00de01240158fac81b302fc62f806f009200ac7d680a31c0638046fd806f01ae334c09c8d6101da065412f82f880df028c70180bf18be380420f8b4d177201bc0aa80c9018e37fc6f98d7f209642746fd84051fa2127406b8cd316da026c6fc847702762e6a051c0d719a604e46b080ed017e317c700802b022a37e406c809f013a2ab40ca8021177241cc11084290c92028c265908c81b3035c66981151bf204e46b080bf18be380401580d9004201242148bb9099610445cf80a51afd036605f8c5f00563eb406c8d7f03720d4c0704115817e317c0158b4d208604547818d088133007416c9119013105565dc80cb00dd04e659a8e031c020c8c0f08138817f02fc6bf819f1c06036670082a303e20c8a05fce010116035c6698325177202fc8258dfb080a2e7406c8d61033608840aa82b11bf10366192841f01b23c447014325a096035c17c8e010282347c21c8dfb01ae334c0fb8b4b169e0c9421e8f5e864b44fc78e8b9a833f144c70040d9977202fc037ce011bfa01bc2888dfe80df380406b8cd3177200f403786290d9a03646fc8b9b04e5036606b8f09225a15fc5bb40c5a05e01c2046c3af25063cb2009cdff01b237fc327904b002638046ff80c501ae02346fd842f1bfa022c1d785171afe0c9408a863f07763c246b0849509960d6c5dc8155033d0d6e1d7804f07a10c966ff8e010a22380a009cdff01b2004c0ebc02b2185004e6ff80d719a62ee421c8df903ae2e74314842f0cb637f4045904b1bf6004c7018b351e1235842658b9302aa35fa009c515002601dc6bf41d79bfe18d45c5415581ae334c0cd80ed0c5218ac32d8f9502ee035c669819b0056075c6fb8efb1dde055217cc2f91bf10c8e0158f6485f30ebc0278dde8563132c78442a383ee035c257816484e7412c6fd4261819a40c212fcb9b0d9e41ca0fec5872092154a0eec2b11bfd05e62158dfe82ab37b44398df282a30754328865b0c7a3eac8bb836705ce0c8c1bb8df681c32d3430240d78056116c070802b01ae42a46fc85df1bfd038607080d71bf205446ff81550bbd0546070815102ab06ec0de907482a3035c6fc8c5f005610cc7428f651bf9038607081790991038601580e1155640ec8cb850e81c3380c70080d71bf2038409cc5131afd03860a681391772347c208849f1251035e015805903ba37ec0a88e0101ae380c24e80e081af05440bc8e0115ae07746fd81551bfe0ff449480d70942347c09c885b184d0556287903b03e22a8a0a8c155177205e40a88d7f027e347c26481dd1bf60f3c07e8dff05f2129c701856b00210386494840501c107760bc805920f105e60ee8dfb07e205e20eec1dd1c0203f46ff83fd125212742508e03074e347a0eec48f02f337e407e8dff0056047485485de82771c0426240fd8056116a070cf0b1771030e20280c1a05e2e72039cbb900fe2d3487a839b1bee37cc153807280ef051468f402b805637fc0608c5f00ee380406a85171afd0306061802b1bfe10bc6fe84391bf20ebc31f8d611e120eec08a80b101c235fc77c8df302762ee406085731bda0a8c139817901fa09820bccb4d06460c946fb90f509cd04ee06d8d7f01c301dc700802b0a2e37fa06bc4a10276347a03bc02b1bfe01dc62f80d701b310e46fc40d781ae036c6bf80dd1be601dc62f807d005637fc06c8dfb0892019406180bd009e10bc6fe83af1e1218fc1e884cb1ac2123c0e68cd31726195c33d80ae81af030c03b80d91bf6035c81d8d7e81af317c5dc802b018207dc34080e70cbe19cc1578b9d0c5201f40158dff0892019405e8b4b1e46132c217843b1bfa13846b08199039a07f40bc863d06b64cd203bc0c101a6035c5dc8df300ee030c06a8d7f01ae37cc318869b0eb6183206cc02b1bfe0fc46fc842b01b1030e0618dfb016a00ac6ff8e030a2a35fc76a863518bd030e05a802b1bfe380c28a8d7f1daa317c07080c31bf903860158dff0a2a35fc05a8ed5085e317a061c0e11be6036c5dc802b1bfe112c06084390ae637e46f680c301fb18b434540c384e60a8c032825f22de08346e18f570c5a030c0ec81dd1ac203f468f4681818218b63168b9c8cf70a8c07a464f885e37f231ac42f01b3412c6fe40c1805637fc06c8e0108120ff406040d981b218d41f88df88c6b00ac6ff840d1772034c2efc43918bd0ac62158dfc81b300ac6ff8b8b1bf60fd41ff8df91c0a03746f9802b1bfe036c6bf80d318be036431a8687009e00ac6ff842f1bfa0ebc2b983d31bda153c8b78dc281b3013c2178dfd075e03641e8848f19a503661e98b750a9e370a015c0d901be317c5dc860701be00ac5dc83f31bf6101c2bf8e04818337e41f88dfa805700ac06040f58ae637b2015c02b0c563e54314868701be2ee40718d7f01b2317c0728df3016a))) (q (q (ReplayFast.packedGroup 6 0x7ae2fb8d5283cf130433b41e38b9a4e3a0eec5f50c8507662f986268253057c11440ff825e03fa093c3530969029e13d827d2689004e4998929004a004c09484c7023a24bc2e788e1225a24ac9cf891709e6049c48385b706ba3e84155917b0afa07dc0b680a7119504a64948e51124e117c31d8129260624b2094c9270c7624a422f88e1024e241c16485b7004a004c728893317e6172c094891706521d8c09d8d528253172c22f8351063e08141cf83a506ae3d3423c852101ba43147e08554824f24cc49481d903ba182c3b286ad0ec61c1c34f88e111ea0b1c5f985cb004a1e6c0f18917272648a46288fa50252447479b8045019a07dc0848127054a083c911892b08c610848f441e3926624a40ec81dd0c161d8c3788bf30b960094009939f124e18ec35f922d086e3b120eec025069a004c1ab83dd273a245a0ecc8e1126624a45f985cb0b6e00940ee892b1b8e0d5c793857d03b2232a0eec013063a174c49480251ca2118c004914b0bda249c49684af2605076601285790f4e24b2012c0250b6e2382012c92917e6004c0ec88f50ba6009448b88491ca207745fb84af1ee5077600981d911ea0774976892c83bb076447a8025122e21240fc893312520a4c48382d10af6198446541d9925221244998025122e2fcc325412da07a043634e8ef3252d00964948933109223840128927021e172c5f9915523a61bba012c025002611cc17f4025802624bc18f85f10ad624b4291855f125224cc7b788f50b9a23842db8e5117e615e47938db506ae01b47c540139262004c115802f125a3e2c4988013045600bc49685791266026c01289170b6204340eb873f0e961d0c77986c9025a241c8e58ff51a7e13dc157838d125504b64988013045624cc012810d03ae1d2c364812d122d04364988013045600bc49985c1004a245c1ee83270f16316c0f5401391c224c43cf8e510026469447a8b7d125a00bc086857d119605a40ec890682d30b4405c81ca802724c403388f525ca2e5434e869f0d521b0c62d855f1262019c01289170aca0f74257893111ea171c0128321122e4db48538387024a090c0fb801302d24efc7e0402592622384002822b004a241c7ee869d1de6077403388f50b8e24cc1b4860883bb23840ecd3e1126504362d882f6804b07644968931000a08ac2d88e5103ba155c29583bf00b6078c4248025119608d49e2810c83c7076400c892c83bb24c44708005045609048d288f483b324c447080050456081c033893327c2090448340139cd6155c49783f10025075e0338fe483ab014c97141cd8a56002c9e28f5682df153c68480fa815b02b435e8e851ed64034252837e80733e3c12c81c0804b00940b78038837302e417641a79efa49446e6419f9a02396c6058cad1d5636fc0ce8d068337339c2f38cfa83330d3c15e8d510159059e7bf84c7063e059c2d2849682f332444584177849e1d020b8c6d526410556120820682a306c42fe413b8ad6006209ccea11c862f9c74d8e07089a18ca09ac467223504ae08784a882370f0c49441158b464de2082cb7b02ba1daa020c39d008203d449440fd914629bc4f6873d15b903d607a841b080a3a7a07acd7b17d503b608d90f081c305c427f40d9930626dc1ae898e81af25644a383e51261033e46d88c5045e23f2065cc2f12ad031e58c81f9062d031656281f91181030e2e585010b6a2e12060c4e3020902fe1699338817314ac0058235046e4f142138036814b0efc2ab40a39f0607f2046c95d12464e3c48940779e1600740258073a02e0592038c35d0e9d01be278856880bf0d849134049a2ae1c9c35382df0b2a0eb2023c1cd033205da01ecfe7065d00ae09a82e080272b0c73540018092011c6fe91df07e2004c6bf80010282004c6bf8bb9005637ec202806f1c0100ae015805f008e37f46fd80131afe2d340608fd118bd00ae02f80011bf6004c6bf80471bfa035c669802b1bfe05045dc8b8b007a032c062402b80be004c6bf8001008e37f46fd80d719a600ac0a08bb9028a3804061840518be43fc5b686d31bf21c0c23b84c520ce026a02fc0131afe00040f18dfb00e2017c7004071802635fc037c1450003347c000804981fa37fa000c0d719a603ac0238dfd1bf60eac03280131afe020c015842f0856317c6fc805515ce410c0d38195037235840ea8049019603445dc8df302b60a2c14a8e011bda370c250800104221862024c1d501ae334c07580131afe011c6fe80490ca619740bb84cf1c06079c76a404983aa114c06b8cd301d6011c6fe8dfb089a01940098d7f0106110481084a11c0638040f3815b17722e2c01e807100e605443144013802603f428a8dfe8027012403780fd002601dc5c540858eb62e3c34a4077a082317a037c02b08b6035c6698e0300de2ee401e80c700e218a432d8651008e37f40248dfb089a0194041801318be021468f80eb039e04ac31e807703da07cc6b08df706ce4112042ce030026317c0f88077810a00ac05d406f83ae00ac22d8df9008e0772024c0471bfa00ac1f88df908b605e2023c08d04e6011c5dc8aad1802065407e8dff0892019405180491afe033c06b8cd3166a358405380ed09e2142c0f98df71f4e03d2023c0fd1bfe11240378df90752019403b80a309ee01246bf80cf01ae334c023841f16962d3c9a090cd0c52) (ReplayFast.packedGroup 6 0x2861a48073095e4a9c05085b70226209418f881d1022188c33c85790f8e06e4410411380e612bc03f807d021e43f433486f30902455408d40a18fc61f643ed82210fad027e2dc881304ba02849188113013e1edc1cc825703161edc03e808104da067c2b98c5c822748c42dc881300e601fc03e80810bca095c3db83990226062c136819f187e3174271822484db1edc0c5807d010209562b98c70833f15642b98c248317020c03e908318c1028612e85b900e6179c2f0881300fe01f4050809f03160894621846f1fb645742c083a2831701f40408c66813f0954681819f013d0286409807f00fa02040508c6711ae358a050c8131dfa02841b98a610449028603f807d044a09b4237801f03160284621425d80e606ac13c85e7246a01b40f2837f022a1ea20d1c1a30f1a0974193c18509e201fc041808123f62cdc2b98b3884bb097441c87e1010601f404088011bae1adc34886eb164a1f340d59129104509760d186110f19068e3f0883d0be601fc03e85b7064e1f341ad85fd0eae42dc33786ed1046068c12e8f0686b715f43e64327907a17cc19381ab10450c9e03f807d21fa42dc3328fbf1bae20042bc81b9107109761df808303e10056099825d0b7a13cc781830b04ba00541938970802b081c00a84d1130e266c1b089970ac249aa00ac4f7026614d419380150a6e266a12ec25d052e159c009425d84ba0c9e2b3850684bb09741938aca84bb081c1ad85791c620974553435b840e15e4718829704ba159c54f4355a1c23ba40b6841f0da10c9e2bc8133061616c496692c91fb21d043a58743079208ac35986c9064e2684521835325a629f40378d3f15ed0c9e2b091448627140413a430b86160c4c193813300ce44ac438432786160c9c1aa835b0e8222040048a9286b70cbc5844355a5e60c2c193857b0b621f9496687410e8622044e983551a7e2832185c30b00ce15841ad85f30af64c548478a4686b70c2c2b085f30af6423c5004355869a119c2988185001a188478d425984b23732193c57b064e4d8c9d3832726c628144fd832f0e821bc496143278af6175c193875521690c9e2f9857b04924c5479d90b486270c4c115819501350c4e0ca813300ce15ec189419f9f220e8a09cd0e50ef103d607a8139033d0c9608b816286470af435a923486230d841f54267806a14cc13382e885ff248c0fc885485f7248c42a895d0be64b5a179cb310c09098624d804f1869084694a8bc51615075628082f2834b173c2e888fe82cf0bec973414187de0fc490341258e5a0fc420a4073863e01ca03bc2a1009a2c3a039c07311ca17c42b58073024a004c10888e880e717c42b58073125a17b42db8f6f23ae06944ab89430cf2234a039c5ed0be201dc09280730b7e3dbc8eb816702810696036923503aa07941bf416780260bfc2b5855f08f60984467884d02ce0d3c15e923506d207dc0d242ff842225220a0c55f0282231423d890282d7016c840414191f205044814167919e075448541258be215ac09280730be23dbc0b3826f047605ac52a8b1301960b1c2bd8b431ea905ae2af847b12a5059e2f685bf12b623544a281418a0248d4036801303ee0d5c35841258be204942b58a0e824b280409284b713d504965008f6f1382284c2bc85b30c460e841a489ce80e701cc475812500e6059c03b814082cf049418880731275050645f810f15f901ce17f8073126a0496084814080e704240a082ff127e0494039839f03ee140497b87670e32146c04cc4b7002501ce09282ff02120c8c3d28167032a3dbc192816502d60e94039916b01ba026451743258f4a082479041679ede3e447a18f6f22b60592092c16705fe04242f888e3058e0d244848369064a0e440b281250f410c962c087a5074626ac488432380ee0bfc084814110950bfe191810f05fe01dc42b432391de0bfe2f8855f05fe0c442b5892913fe0f1c4ff85f30af234ba188c10f05fe213403bcf6f06a208149ce8bbf074a037403b42ff8962117c084850125ee4edc3b381250e3245640b2416782120bfc0a0c5f10ad617b42d28497113e12543018f6f02ce373c0a0807285ff17c42b58f6f05fe28f45188a3f042228ea17fcf6f11f20bfc7b7822111e90bfe7b7890280e73dbc039839e85f316cc33842f789762c12179c4f911750b4e05a90c285631a9c9bf42ab9032065c7ef4029896e00a2151c52306210a562c7828b80ce176a13dc57105e502ce2db80b31e2a17f4157822b0d76293c14c427384ca0e1a093c22b024d09861088012822b174c7b980bf27ce004c2af811504c224fc4ad845f2602173c29183e525ea1bd2130c0bf12ae04560098115002608840098211127504564a98939050e143205fc56b27ce131c05f856b215644e41df84af0456240c49f88ef226e48b205fc56b27ce131c2b58115017e16dc2e585010be612bc7cd86f104c209cc22f922d077e154429085a30a5a1cdc2f583ef058e057c00988ff0e26102c394427391ee0d8448c4261895e15ac2e585011eb63b143b384530b0e0abc13086ff002509869138918817f236c46f84c711c602fc00941158ad60c7c26385eb1762045212fc6f90dee1bc433787570e2a147212cc34d09e606142d0937c848748847ee41b9998206e2114c1d104c108861e184d28423158c2c941fd89b600620f8c57d25c1)) (q (ReplayFast.packedGroup 6 0x14003418b83160b040f481b90e821c1c0f88007005e08ac0f641f180fe020c6a287dc83db1c1c34f807f01064b943f7929909ad07a629580070bae00642dd91fb00fe01f40408ae303d20ef40f682e909ba31020f6c57303d3001c2eb801915c642442328fdb03ea1604128921a836701fc03e877b21fa1faa0c5c5bb0e821c1c333807f010601f40d987d303d20d3c40184d50ffa204c953818a83d3001c01787c50d1e01f4040822b051106ce2dd81a1800e1d043598dd70bee1c1c33387430b6201fc041807d01021f8c26a87dd10261de40d0832b03ee0d5c8068dcb0f81062e0c587f8834743643fe418180fe020c0c041938d6601fc04081930fa20b3c3e941938d66375c34f80070fce0c34972418ba1fa1df20c0c7d921b21f7204fc00702aa1f146eb87c0800f001c04f8798800f0604003879081432c943c940078316439400387950cd23d04050822b25ca1e4a050c6691e82001c3ca818b01421e4c81e92e70f4635643d7400781424bb40038793045e1eba003c7930302064c11d80a103160604003808300fa32dc18e8b431baa3164825882b0c3e0adc40888751259064e97680a08317001c3b9418183020284003809f00fe020c04081a30efe1e3c3c384d509fa064c387877b0d76062c16882691fae41b40f441a3813e060403f808300fa068c41b880f03f21c14231882e8347060403f80831aba027c0d990e50cca3d3c26a87dd0cda1b1c0d186691e8219bc0fc81ed103e043c93d82730fdd07b60c08d5d0b6e17f4003807b031a15e4115883125ca05a43f741b38302028404f807f01061f5440485b709aa1c3c38686bb0eae375c3fa82690af2202c0809130830306043f181810366200c1a5809f101e07b487292a70cd22094379810f22aa20ba0f6c00703021e3a0d9c181000e1e3c0c081b321ca19947df82228367027c4074181813e001c0d9877f03da01fc03e92a7100a06043fa87d50602375a0c0c1b3013e07b49538805000e1dfc2f9807f00fa06e44058579030106ce0f685f300fe02040f890e50cca19bc7798fbf224a08940d982210ffd06ce0f881b9036508962d98898844317cc95387b70b92088416886630bfa4a5c2bc87f084433f5c1ab860883e307c400381b90f12020c3db90590f0107c600381f083db001c1a581ed036607c63be818b0f0a1aec36541b38142027c03f808121ca19943378ef31f7e1c7489287fb0a02182c99c8e25036612c465b87f883db0284003809f00fe01f43bf87d50fea201c6eb86b90d7619b43b490fd0c162fb44028cb70365062e003809f00fe02043be91250efd060685b87d48143027c40680070f1a01fc87286651e9e02840c088348143001c3c6809f101a43940c588390cca3efc05088010cd61bac34880070f1a020c03e8081037214ac3e6857d050649fc0f8418b800e1e3404f880d21ca19b42d985790eae17cc41e41819fee20b2003c7bd013e062c3cc826303021eac6ae81ed00fe020c004800703261f3c3f188250b6e15f4780419386c201fc04184d51fc6386a003c07f0fe61f0c3f584fd0afa001a0c0c26303da16e42e982d104da08940c08193240609e20c9c08300fa064c18e8c82832707b4110834d0325088603f8083044206042dc81ed05a2174c901822504c609b413cc57508e24c4a0c0c1ed04da01fc0418181063a15cc6b44225844a07b2136c1ed04c60c7416885d30b72020c040887d1c45098e2a081ec844b0d34279907484430c746b441ed8f321efc0f687630f2e0ca43d441ed80fe020435991250f2d07a618e8e2683671fa41ae87e6832706cc83a418b831601f404181e9044a11949508c8f0c82064c61c81ed1942088425383f3193507a60f682250c82062c2b981e900fa02049508c69010201f40f48193186231bc7968c25094e08820f6c18b00fe01f4040826303da11942b98c4084c719042854225831601f40418225010209a4636425d89e60f62112c641031603a43d3856f04c50886403882f06ba1fea0cfd0d91041062e0c58353264e439c11082250f4e09742bc880b22320b440cf425d84ba16cc041807d04da207c1e484430dd635f2136c07f010601f426a84fd0e161c34375876708860f244028f0d22320b443f5425d80fe20c441084fd000d08966ae807f010620dc41285b521b23d3c3a885790f4e20ea110c35321ce4c9c03f80830442200c41b882521b21c3c35d82239bae1f8a110c35321ce357499381a30442207c2da87510af220c49ec828f2271088603f808309aa1c3c35d82210fea375c3ea422180fe020c26a870f0d76020489287f927a21fda0d1c07f01023efc0d18809106e44943fe41a39f7e3d3c03f80830102135426b91091005067e03f87f110424ea4418418b83660f62089cc0f0fa102866eb87e0813f027c3de80a100e6131c40f8815104e088441b40a180e6131c257807f0106044c050881d02364922050c31f00e6131c050870f0d76375c0c583490e0e1c54257807f033e2094111917a833f13e42318073098e028438786bb1bae062c1a4866f0e121bf4257807f00fa43f43db8f750f02206c9d1939c8227028438486fd0fb61f5c08987d88317028438486fd0ff21fec3fb811389f2140c3db40a180fe020c86c8ee91039027e0d1809f0b720284971881302261e3c3c282210f01044e27884ef0f05) (ReplayFast.packedGroup 6 0x1af407e81ff201903f61ab88f50ad604ec2af8039010a14ac1348f9102de155411580fd0d5e46944f74039810a0af41a7838104de070414e9041007206642af856b0276153c83388f1072e415405e8f2306ae4244825801315c22eec5d186e3054a018c58181d3013a1abc27d8950810b21dc2dd834f04021af404281c103320c8c1878237046a152c05a8ccb037242441bf84271851021604285bb069e181415e86bd192d021618c8201072a21dc0d5827f043a03ec0f990410b5211bc2aa90170109087635e8237046a332c0f9c2011fb607cc2b984ec83e707cc0dc837e840301b418c900d0d7a09fc0ffc1b5040202ea0fdc52b04d244f484841f1869a0b520f6cead0a2636920f4c30d1fb902860e882a7045219d405041d7817e23920e5c2c3250906ce05a8fa32509035e009893d128e3ffc06b841c8347131c2f4419f988e2dbc5968193880a004a0c8c1810e82019c2d8871b228a07ea0c0c06722fe0a2a07cc5bb01f1021652593c2800f001c0424169800e18620aac0071505010600380408233001c32240f3800e03ca089c0071ed90356003861a8173001c7dd40af800e3eda050c007015d005e0038016813f001c77f409d800e0aca04bc0b12185020e263807280ef410403b40819e1242aa03fc3fd002501f61fb801280f74e14661405f8caa23b2019c5d30bdd00967eb826906ae0e241b6402387c60f9c4944007800e008c3a081550f2a008c3b18025252e1efa011c07d000e055403d822b006601fc074878b010601f4003809b012e027c2ee84af004a0e040378267055e0d2c134833f0b56002c01187eb00be209203fc6b3004a01fc040809d02261f4a040c07d0d66001c14585c50fb6375c3fd407b80fa001c03d80330d3e020405087d1034202e2050c69f0142020408c803300fa001c2e392e50bb6157c06a81330fbe14ac0dc813994ea0a0208cc7d925ca1faa040c07d0d3e001c0eb828b25fa1f8a03dc07b0d661a7c012807f0102303c6eb87d080f701ec14540a180fa001c3db85c3097e1772041c08300fe1c1c86c80330dd21acc0d1816880671a3c019819f014100ce01987a30456001c017808300fe1c1c86c822b0dd21acc00385b10136068c3e581ed106215f41a684f1030a1c6c58b8604814301f434f80070f824b9416f82950f8502063e992e50fcd01ee359869f00fe02042c7832d05be1f4a019c07d0d66199c003807b00fe020406a80a1061604e408c8193051616342df858f039600cc19687fc8233199c06a807d000e02841858139005e08ac34f868f02321edc2e192e50516088a09cc02521ca1e2206ac0d500fa001c09c832f105104e600392cd0f6d035614680068173001c00a81f081430094872877680fb0354050807d0172199c08cc7c1004a001c185813903fe1f7a06ac0a100fa1c1c3338025000e04e403787db06aa1f72050c07d030102763598dd70f2d01f63598dd70f2e02e4383869f0d1e064404e807d04560b9416f81090b3637340cf807f0106135c3e4407d813a064400380b90e861c1c34f868f0b6201f4040802f013613cc94e80a103662c9470a87c881430d3403d8dcd030a14c409081191e3636a401b409d8322001c05c83bf013a00bc05092c90f6d0286374808300fa1f2c2be8442813b0efc34f868f00f608ac10e805b05ca4b94084822103d20f2c11180a1013a4ba406a84f3069a15749be82d5066a0ba2050c00700ce153c0504223833e1f0a110c0070d3e0b7c2cc92e50d1e1c7c03e8081164a150c03387c283d3067c3e541cb8e0e01fc04184d6832302e41a592a7004a001c05c874b0d921a7c0e5822b03de026c2d682c50b560b840c8833a83971a7c0d087430e0e0b7c972859b0366001c2d88b7d0af2019c69f87ee836701fc04184d710610686176822b05be0b140c5c1b903950606359802500fe020411040b98e961b2400385b10316068405c8181005e1f2c2be871b0be620ea0c0c08300fe1c1c86c86b30d3e1a3c333802500fa08ac0cf87c90f824b946eb90fd05ca1f0c3e2889b0eed02e6041807f0e0e068486c86b302d208ac05c4169800e00bc04d883100de07b205cc6b30d3e199c0b480b925ca375c0d987f10f4e1f9a05cc7070d66009403d80810fbe1f440c08eeb01721f4a0b4c1e90d66009403d807f01021f7c0b482218fa644943f141e98342020c03f870721b21acc333807d1bae43f40f4883103da01bc3c441e9800e175c03d816900321df20d0c6b30d3e1a3c003807b104200bc115819f0f8e1f649728dd70fd605a43fc419f80fa0204144418b8dd2068c3d14025804a001c03f87ab21c21ea204fc0070b8e17143f64025813e001c012815583ae1efa012c799013e05542dd8813000e00943ca85c7224105560038799040e1eba050c08300fa020412a8ca2813f1e643a0818b033e1acc0aa85bd035613bc04f91fb03d9027e359868f00fa0204050809e82ab1acc33381a102aa07a43fc8dd70fb107a637481a3810601f4894415582aa001a0d0c07f00fa1f7c0f6882121fa0c9c3c4419f8e821c1c003807f010606840d18241040e067c41841a18b7a1d0438381e904561a7c03f8083044209040d087fd09aa200a110c007040e07c63f892e50fbd07b63ef8dd70ffd068e38386b300fe020c0c081ed1bae068a0f6c7070d661fe46eb818083d3)))) (q (q (q (ReplayFast.packedGroup 6 0x21742ce9147115906260c0874b0d921d2438c81f91eba0d5c2ce911f16020c2c4d1417f834606043a48719111207e453f84b9245625420b7c11f12a205bc44481f90026130c1a087490e3248ac53f416f92a2239c515801306821d043a4869f0e320684261848b10ba19e4456411f823e21ac50581f912a2304c0f180671379047e0b7822b1fba1a7c361817f1fba1a7c361869d1de6254408f837a82ff22e45fc895082df026c4a7415b8af206420a5c15b02fe052c4a781810e8225442f9816f0a0200e41278b0082df056c0bf814b129e25442a6835705b5056e0bf814b129e09040ad8a250135056e0a5894f02b623440bf814b129e06043a487190e821acc4a8806704922a2445a8b0103220b247bc93e1097248ac0cb82770659056e4b2830b140d052e0418013031e020c49b817f011201cc2578013029625441e3816f007e24320a5c17f011206240a581992192043c0ad4199804e2a220bfc19902fe068e099894a833306640bfc17f129d06660cc817f1456254404d822b0072068c1f68b94834721e40528972833305fc5058133140e28ac01c896512a221ac052c3ed002617cc2be845923d60294826417f8026020c0bf818f93fa27cc0138a0714120f1c286895082ff009c0bf8189160229346f388b48313020c0138af282ff020c49b8951002601cc25783c702de3abc16388fa82df22b428688b682b7009c45a414b804e2c020a0c1030c0904be1738133013608ac09789dd060a4692097c12f05ce04cc04d822b14222b248d2412f86c22b1c35741078b6e23b2081c17f025e12bc0a086010296041c0a98103208217fc0ac81c902fe0a842dd85b9013648320a5c013025e041c0a58b5702b62d541fb8f8316a5056e083814b05762d5a0a5c013025e0ff42048b5502962d4a097c107025e037c8238107020617fc2dd860120823c2c150804b02b6057c0ac816f16922cbc0c48b3e82b7040c30082a1020e17fc2dd8b5916820bcc595815b167606260e4936a82df041c0af816e82ff4d94083416f82a62cca0a5c1070b7616f481b41398812004a083c5bb0b7a041c009813907e60f3c1838411080a2d6a0a0d359169104e62dc85bd0991041e09783f30b7616f400983cf020e15fc59141358802004a097c103025e161a082c4170025040e08285bb0b720fcc2b68b670b06040a097c5bb0b7215b2083c10718a62c7a083c3f9080e2c72082c5bb0b72316a081c0130b7616f45b583f50c7103fe1e4847481fb06c41124033898e00ca012c2d10049025604a8a350b3903ee88a8fa080a7014c8fd40d1810a06a417681cd2155027e068809e81eb0b5c6d440d78a52149c68c8016817f3fcc0bf82a9197d028e2fa9380807b28742af80a3182a22144438883078600f2051c86510ce21a41e1810680c70064480885512ba018c3254087a7aa3082020c1d5046622ca013c56b004e4f9c02090910a5600ec0438073013b4efc0e54087898e44f2020c57303e9009e2958085035200e42dd855101da01040138603013a028c04380bf01fe332c08184e519f22b3401d40bf817e154a051c09d010a154c01385510c06010407681a9014602fe7848f2e814704bc50d409d810a0042013c0a3013a009c02080850aa2154c09a913d1e6621b42c391812121028e04e802709ea41d204ec085013a167c0d1409d810a154424680270aa601040518491028206a412985e90ba6021401c837900764a9c0809181051e161c105888b01ea004a020c0850b76440c05684ef0271009e3d380850aa2035c9f390e7004e02140d4825300720de428480ed0aa2154c0518f3320f24f648c085871d0a3bdc09b8d0511160102013c039010a4f9c2a880d70aa608ac07685bb07a21b542df80bf013a25240eb80271215035e9a68f88815b02140fd409d817e246a042c085007202743d381b903124f1483380b503bd02762b58039010a153c115813b015a256406b809d14de298c4468a9501f61c5438b869f0dfa0b7c2cd8a851dda12dc7ba40fb83f211642458f0f095e12f45458f7d14f502767ee86a50e3202745508ac50ea64c747a9409d9fba1a9438c809d11822ba424584b71615035e09d856b015a00e443789e113a228540fc8293140502b601c813b010a08ac2af80ad043e2372056d3cb0e921c643a0869f1fba02b452c8a5d06262992056c0ad125229c450b911e815b130c13a848b110e1404447409d8b92009a042c56b0abe00bc042856b005e25642af8039013a23045628ae9161612dc07e848a813b00e42b5802f01f6041404e80d703f202b41c34105807215ac017814b020a0bb410b414b805e15ac01c8ab306ba0bb454241058ad600bc4ac855f096e14047a980fd8e2e1b6c37340fb805e228c44b88b108b212dc1b58ce9129a1a2206bcac50ea62acc22c836a815b251c3638719096e404204ecaa111462ba449481f92729023617f808c810b0d4c0db80d680c714044a34039857a00e435e834f0b76181418c8c96807302b401c854f027615ac0b781b5129a3e4201cc199027602141a786bd0b7614bc01c815f02a6410407d82370c0a217c27a4039833203f401c85730afe468409d808507e60af41c0826f17762dec570810500c6052c98582a5201a2e240c7906d198a1b8c234809c833300e42b9813b010a01b491a818f03ca1b441bf40fd8ad6) (ReplayFast.packedGroup 6 0x20fa01dc4f1030a026a006c5f30b62004c26191070e8600ec038800d1b962332006c013002a02942d8803d08ce0b44006883f0cf2213201dc4c3220e1d2438c84fd1ea500562e085f3000a16c400a802f0456004c01e84c303021d043a4869f0e0e02fc38c92d925660b7c7b8859b00760a6c038403b800a00bc115803d014a019c7c384ef08ce069c060903f254e06cc67683310076395a05fc6c1118500562e085f31c52004a002c01512ae17cc0028e8b0cb1001600a80050f62014c0524005802a255c2e0800510a2029448f812f03f223f403391451c7a09947454005802a255c05f80a5069a005488387490e3203dc03884f1030a2a643af851b02660d5c0fb891f068607148038004826703dc03880bf220e1cfc77980a5002a1d7c78683571b8e23f207bc0bf220e1cfc7799242817f005439c40a581ee005405f8957014a243c49c84bf06f608ac88382c9000a05bc48f40bf802a03dc48785f7017e19649938e8a817f005407b8133030202fa099c01501ee2144052890f12ae1d041af869f050a247a07bc0a5007a06043a0869f03d22454052828d007a06043a0869f03d221143a4871900260fb42d885f30d82122c4638039120902962eb80f70032237442080f70b6223bc09980a5118504ce420803911be07e400984c30c2503de00a88e881530f942ad409b869a071c8384015802a019c0c08741013608ac054824e8137056c099809b06a603da08fc11f00e10736272807082ef2f1c03841338266005418581810c9a05da099c5b1039a04cc03381810e82026c11580a925f507360db84f100e20054265815a839712cc00941c9814e3b7c9a241c188b2004a053c22724ea19a43368f410d8e0b94053838a836b488c03841a98b6e1d420b8c461049501a603480128207040c7c9415d820605c2098c1031e05047e08188128203040c1dc40f782064862076c1031fa1030608191fa813b040c1d94075820616ba026ca1505922a52020c2d1031500f60d485d70082004c261802f007a016c20c83d126ba3e1c1158019007207ec03a403d8206175c0d480410baa132401790ab010a3e1c1f7801925d214ec1158cc100262dec0268c171e1647c480280b50b5a42440608731173203dc01e40418352175c009811f00320274295802f1f0e0fbc02091610e66401410d8ec305d1010608192e90a9e3e1c2958dcd05d22894802804d0afe01a43b5832102ba47ec2ea850909061b8c6bb8745008102760d4811f005e040c29590ab03ea03b401d9005020213bc04e838f23f63e44942409d83ea027401d411f8352175c01c9327010a0c8485590f101a24d7411583f100ea06a400984af0262047a0d8d319107d06ae7fa827127e9005e12280168353005405fc1ab017e2abc0d580bf145a171c00984c30bba1cfc37d812f035204740d8807104b2297c7b38abe8363130c27c84631eea2af205fc1ab0352004c0da812f0382284417b810309e6171c0d88b95240a1d0439f874b008a1acc35486c9017e445c54741c1836a1ce461941b58026294c0da8a44836f040c88b41b5897649cc3a48719062506a60d58013035204bc43d89bf1e7a28f20d4c1b512322afc26081a90cfa2a420d4c4c103621d0437881a903ce262a0dac1b5137e28444fa836109822a420dac1b5098606c43a086f1036e28f40f38974836f1bc46198afb03ce26ca0dac353036a19f426181b10e821cfc3a5869f0d663bcc3648991070a08ac157829904b6422450f9297151d06d626181b10e821cfc77981a9090a28f20d4c6f100de06a20d8d107162906ae1ac81b5002606c4261809b0456081c0d58b9514a506ae04d822b040e441c3a0869f036e4b449728a3d08b206ac4508070836f026c1158b9510f506c610389570026130c883873f1de606c20dac20711d106c608183512486486403841a9862a01c2098c02f1f82037c6d1411f97be327c201841b17a901d6445808d15222b7a038c075123a01c403984af023e0d44009813101064e74575835708b20dac4a8413180260f0c2398071023e0d44102831f074a04c41e782bd0476252c5368dd0822b1dac009407591ce254408a81a30af201d20d1c5f30b6e279a08ac071022a23ea0c8c09501d105fe1ae80b28263009c038407582fe01c64a8811f00e200644a54071929e005408f8071129e06043a085f30b620064098871a80e3040c03890bb023d01c60c8894f00ce068c0d480710322253c0c087410be601d40d8842d139506c6133811f06a6253c03385c104d208e42ce4075823e0d4c4a7806715e62a2413384bf04d2167403a89e880e306444a78071129e019c0d181a9956e0a5c48c41a38352253c0d1820705ea047a0d4c94f079a068e0c8894f06b2068c544883300a7040c02941a3940e253c1ac894f12a2047c9938af3000a12fc70941a18af217cc63b82b10449066697c859918ee065e1e280128323006408f418f8af641fa0c4c3c7002505be3a586c90e821acc92a8ff515624fd20a5c1032205047e0b7811f137a25440a5886b0d2e27f208fc11f004e05bc5038951196e27cc50489fd0c2a004a0b7c11f02de05fe013894a82df047c0b78115996e04544a0416f8af2213c0a589510be616dc2fe86c912a24c6447d414b8296247208fc14b123a253c08f816f02fe25440d181810e7e3bcc0c488b50616)) (q (ReplayFast.packedGroup 6 0x7520c8ce5f058239820c2c1e1237105c65c38cff057633ca090c2671e3103fe42b80ff10f60c4444a40ff90860bdc42340fb917a21ec914889481eb0c5c06580cf018e34a205bc10517a9022e0e08fb080e3022c14685f509e62c1c03880b70c7605c205bc4f3160e01c401e81b9123207541ae89db1e4d022e2bc8019000901c6174828c807b006400d40378bea16dc2fe93b90145006e0458127069a001400d803d006e099c2bd81210b6617d430e87210b2e0ba409084f30bea1d5c38c80a302da070c6d081f7271635ba01bc127007a17d404580050af6094c0c885f50af616cc2cc8071006d02c61e48004806f15ec0d3822f04ed006e13680b1011600142bd85b3069a006c01e85f50eae1c3401b80b7010211840fd85c923b646bc16280fa806f00c401a8533006d02de002808b016200f42fa801b016e3a9c27993ac816f0014045803d0bea3b743b1827f034d02c6002808b015208bc120857b0012084401e8081044e02c44eb80fe816317d42bd82c723b609b201bc03704d637142bb408b824e31aa038c58b087d00f60c2828d007a022c05880b708ae01c201ec28d052a0d3407a820303860ec478d8037068a00f45c182fc852b0a5414d829c82fb0d3421184f3030a00ec14e80f50c420a6c31b412785ce0d340be816d0f4e00142bc81270be602a46ab81a8824f049c173c185069a05f603582690685049e3d38005069a17d4134857900d63f5c1a182c502fa049c13b408d811a3a0a038c185051a01c210ac45f08fd041e0d3810f0265017e02f821a8143111c6e2408d9d12133c6b540418106082a01cc28b039900ce01981fb0066010462d808d00720292046cc5b003217cc22983bf18d602a410a821a80c702641b7404180c60e04019826d0b9217cc22983bf18b6028400c8107043647ac63580410119018e173803300c6316a17bc84105eb15e40d1403380660bce2af82f300ce25144ad80990a02020c490867f0dc2214a179c0271286255c04c82f30106247a179c9430a0219fc3708850806700cc01382ec8067157c01942f180760a2c24a42ed91fe019c47e42e989fa13e40ef42e18a020264712401387c2004a16dc3db00250b5e1e0801285ab0fd400942d187fe004a167c45500250b061fd8012857b103400942bb880e004a15bc41100250ace20180128563104c00942a9881e004a038c4e900e10a762758070830f061c038429b884e01c214bc4dd00e106160c28070852b11b4038428d89e201c2145c4ef00e10a26013907682d301840b44285804e0062141c61700250a061418281040e069c2bc800501a20a140fc82010526087a142c209003202fa141c053050315f4060427fa5ee087a13cc10f258909ce10b81f903e509664a288cf12860a8c472425187ca004a125c91b12920d8447c424992ae4bbc4a141d78026050c12683d51fa619f20e2cd950bce36c20c8c26718ed062e57c8012824b049400940ad85920b1c0e24095832e0012035c0ad19760dd40358ee3189901ae035834b254e01ac13480ad197602540c682d103160d2c1ba8053265502b60358053277e05d4056800920ce0632056c06b00a609a41a580e9067e16ac19c8577178e0344178406b815a0bb4002857900d601be2f981fa80d7014c1ab819100de01aa0c8cb0704e501ae134826d015a0bb40028523069646dc1ab805303220cfc1288b07058a0b4412481d7042201ac0d340ad86ae02b4029822b049600142bc8258849717cc2ca824b034e079c350806f0189096613680050a4608ac13c825918ed09e6583826d0b921aaa13bd2f9034d09260388249044e08447a6427592324b5c03d42098af20012029c05300720c642b68bb080a70af401c80530ada161a029c2090d7a00e40298e8506fd08268068209057a00e421840298052004a127c329049e1d8a0f5c5c9184207ac3b141c983f20722002c00512a90136002804c820f00140834063800a018a046c0050119017e002805e842300141084273800a0bea0bcc00502f1036600280d884e3001418d40c5800a0312136c00512b1099e002920c84cb00144b14263800a3ffa12cc005095909560028e0c84a7001450c4251800a2bd2125c005162109260028b02848b001464e4239800a1b6211bc005184508d60028aa8846700149c44227800a478a112c00515dd088e0028a4884430014542421f800a280a10ec00514c5086e0028854842f00144304207800a2782100c00513a107fe00289c283f700144ae41f5800a267a0f9c005131d07a600289b683cf001456241e3800a2a520efc0051615075e0028a5683ab001457f41c7800a260a0e2c005144506e60028a7a834f001450a4183800a25da0c0c005112d05be002888c82b700144894133800a2302097c005134d03de0028946818300144b540bf800a21ba054c00511d90296002892281430014480409b800a22c2040c005127901ee00288aa80cf158c009403d830601c201dc46700e100be280891a802b0334050400da082412403d400b8e56004a002c00b11de004c2618005007a019c0c0802f0e8e08ac4a4872324fa256c1b885990151002e00280a5001a06e4002800d014a01c427e852b0016463c2af8080801b003425f91070e821bc400a80710ede437c21588a0802b003425f91070e86001401780150be602942d8803b1b96) (ReplayFast.packedGroup 6 0x1a44b685850015006e01380048033121c7428068800b00f40fd80a900d60014042828521e208ac136801b0032026c0b781c106ba01c200dc053007a07ec0358753005e08740e082430a31006601e80a900d60064052822103f24f7a00cc1fb0152094400c869f05be14042cd808a803307ec38a82e0800b07ec00d80190be6027c00285b30af2065c014806b0ea2076463b8ef30726088200dc03d000a15e400d8037000a027c2d980a903b213641104019800a006429c85b303b203da01bc04d00de00dc00d8028809b01bc01b801b015900de0378209000a014c12280d900f600dc117804d04ed01be029806b04c900de04f80a5041202c4002401980a601bc0358265012a02a400c82e90bea00dc00282090352345c77986fb0b163d6c0ef8099233901be11c80190bea024a00cc00500320a2c01d806f00d6006c11c819701663c640408029800a065c11c85b3038200a2059c0530472001400c85f30b2216540a881a7018a020498d809903821c5c28f406f80de08e41228093800a065c090406f80a6024c054815b04ca01ba049c24502b602a41a980050af2027c0bf81fa80bf15e402f406f848a027c00285b3012604cc2bc806e8127091404f800501fa024c11b8579016502960ef835d0441022e2e58099243e0b8201bc03701164c9c00c408b800a00dc00d808b014a078c110857b016316cc0ec40a58152022c002822f0af63c5204fc0530149022e02980370036091400281f3038e04bc12781e8806f00dc029806b048a00142d980a9013e06040f3821d0af20b24029801912363d540ee8109051600ec24a84af0a02022a04fc037015201ac1228005013e04cc11b816f0af205fa04fc0370152027c0358245000a03f40fd409f806e01ac0ad406f8bfa1aec30e8f410556406201bc0b10472014c00280ad006e07cc1b1836500a616cc2f985fd0d9207cc060806f032e027c139838a813f01942d9809f088a3cac22687b4813f0194224809e80df17cc0cc4037815a17cc0588239000a16cc00c80c301361cec30e87510d223d047a780bf045e01bc16f80e9255e141416682cb086600dc3ae8b2481d308bc0d040c3800a065c05685f3047200142d9873b23d61c44168925b04d902b6058823900a6001400c81e7026607a4040808f012a09b42918b2718ee1514349841f0bea1c941c1828b007602b2058c09303f502060f48081000902b63368f170539024e049823901ee17cc00285b300324ab4145803b275a02a2049c5f30472014c00285b303e64b5c10b4081845e069a03dc053034e081c1ae820080e302641b540298be600a40bc844480df0a2c01d93aa80bf065c697405380a600f60548c6b03f603dc13185b70afa00a201cc03b0071006602f8071023e01bc02f803d00f601c418c80ad048a2c1c02980190c3a3d0416f822b04ce07f4290809280df01c403d806f063207fa037c05f007a080403881a7160e006424c811e80bf01c403d805f06320064058806f010102c60a880e9043d01be258806f1c5901ee04080f708be01c40fd85f3160e006456b844f0c460d4402f40718152029403880b100f62c1c00c85f70ea23efc21286c305923c5406181d5035607d2061c0191e2a2c1c2fb87570dee1d447df84250d860b2406184b12459030e0ef81ab025d01c600c812700e2041c06181b8824f01ec00c80810256070a058c0190162049c03580c38186078a093c019014a01ac122812706a6099405941278162061c05240b180d609140528b07003207540dc8233016209d203dc0a500f60202058c1d506ba006426c407b80f60efc058813b2155041e1a681828187030c110407b80f6020405481e1020e01bc0e4821a820f006408385f3024d07860f4827104e64b140974127824e070e04d80c3026505462f981de80f72c1c00c806b015209140e181d50372054403d4187803202a48d8806b048a02a400c8186838701ac12280a90032056c8d88187820e043c1ae82370165060e891801a8033006411c857d03d207d42fc85fb05020a1410b8271030e04bc8f791550a02060c12f824104e5061e00c857d04720a04142827103ea071c864812e8033014c0358019038603840c341c383c20824115820303d60654029806b010a42ac14083bf05920b7c352869f0dee1b0c0e1821117f20752108c10f0429080e0f5819500a6246414082352192246a0f5c053003207ac070818083d707ac0f0c1e1041107ae11581eb0266084c14041eb8032038614681308033014c03580190af2001404290ab077e078c27e81b904aa088423e8f62803300640ea8579000a0a0404280e1215643c411b8133077e08ac03893d90612096c1478109252648ba00cc01900d608cc2bc800505020214878826d04563d64610401980320a020f0c08521e10066104827b03c20d7400c818083c311842fd808503d609b20c3c16f00d608840f1821d037207e40c341c38442026c11281df0d06246a0c3c2790501049e08781c881d34dbc11140d1832636ba05dcba9174e01fc5d2408d811a1ee409a8e7f1ace133c73c40a189f22512049c211044e1cd2035c06b01a2049c1a5826909be0d0c07480930142061a049c68d01763b8c0498c4c81d309a41a5829901d20afc0a082971f5a00846e2409384d2347416c834b0686137c05a809323720a6c78d4107820e))) (q (q (ReplayFast.packedGroup 6 0x2b601b867c815700dc18b40a9806e0f52053c037277d02962f8800481470c7400240a18bd2001204fc5e5000902762f180048137174c0024095806e23ca049c037123d023e01b8918811700dc1bc4089806e0dda042c03706f9020e01b88de810300dc161407b806e248203bc5e7000901ce2f68004804700dc4644003800a009c0398cff0bce066c03b807b19e6064c5c382192186331c05a800305e23b1c2898cfc80070014013807319fe066c03d8cf303262e1c03b81471966086466381cf2082000c18e90c519ba019412b8cd5054a106466788af00461ed203dc3f100ef0014677807319fe066c15b8b87208201f4679904b15a901ce03b807280f3018c1e740738abe009c6798171056601ca03bc02707e233bc15882a9170e01ce0af8cfa80e30094425406f806e246a02bc0371de2237a013c005004e015a036c50100b9015e002806d098e015a036c3f31d0e39ec0c98bd92082001401b8e8703262f6403e8e71218a38e463980270bda227c86182190ba602d46cb93bf04ae143c09b8e651d1234e45fa82a708a2127c05c406b9bd62edc0c98de280c7131c002405d80ba017e49f806310ae017c2fa817d0521017e002806310ae017449f804100763e22020c00500ba24fc263894909f20d1c02088d911de0264746831d12060b1c0c7805e80c70014020805d127e2524263800d00c604241788495068e13e42d285ad004e032c11d810100a1018e01b892511de010446c81f9014e4cf404792748083001401b892500ba24fc4a4806310ae07e4263800d11de02640e0851f0e2a1a7c02082f10212432c7ef816d0b422452020c00501320d1c27c8dbd00823b62031c00500ba097449f405d800a23bc031802700ba255a031c94910ae018c22f84b1003601ac0db829080d74c0c4ab4063800a018c42b828d0bea11844a484b12606017a031c03700c623bc49281f9129212c47b0921280c7252401b892511de13e4146885703821db202fc02712ad01762bc83c90255015600683f1076d014e47788e50382018a008c0110009009649f88e3009600dc48c82f511ee00dc00289351232278c013893f0b9602640fc82e3052614044ce80251211012e0028027127100fe01b8357123228842ce88f6806f001418f8005006e25242f98945004e0a0c4a14037800a00dc029803f127624fc2f98027009624e44668067054500fe0028055007e009c02e403f800a00fc2e8805500a601cc25786ef0df21bec353903d10ae214c2808251095500fe002803f00aa014c03984af006e017c47b890311fe210c0d2850104a23d14909405f800a009c002806b01120154029805f00ba1bbc03688571cb22452036cef325ed017e00292310abe014c0448291006e017a035c0052462157c02a805301120a4401b86a50dee006c02e805f927624fc49c804b0546233202ec00500a601cc257805c807f001401b805500a601cc257884d126a23e4044890b023600fa02ed22d24260624428405b84b2250c033894480b3152407c4057879e0a1c7384055800a0d4410283a5004e047c2c18037079e0d1c1438d931ce2145473a4053800a009c0028053006e01cc25788e511c623a491686f50e2223ac03380aa80a700dc29f829e8097001403984af246a01b40fb835722a500de041800480533adc2678d72803b001401382f305d9006600c801d17c60adc74d401d80fa0b045f340199d2e2f840c98e92801b001400685e90b4a00dc00e8029004e17c4279807307e641dc00c823d024a082c0254037800a00342f485d30b4e0a2c279860300e600dc1f981b300324dcc092916b2372082c1924037800a00342f485d300e60de4013823b051613cc07a83470b7e0fcc02880a11d160be44458ddb00ce092200cd0eb00ba062a006c0050c0632dc0298027001a17b42d2801d00520f4c248889f088e0bbc6e7400d800a32dc01380530abe13cc2f1800d003a00a4081816b031900360028cb709e601cc2d684870912040400680690032082c02a400d800a121c1458347004e32dc279860300e643ac0ac800d00ee0abc02b891b006e28144dd8ddd10d1015e27c80991a763b3c16a8ed8806f00141a3802700e600dc0288d3b00ae03ec0fc8db905aa36ca02bc5b70a7a16b422e85f51e0a028c1ab927711150156900816280a7157c002828b068e13cc0398cb7004e0fcc11d803701ea01466f08de9032601fc5da90eb1bc900de27e8036809700140138029003a32dc0258b6d2732161c4a685e30205012e0028cb7003a00a43018a2905160d1c013849100e60a8402585e305de16141f883d30206027419b833d033e03fa025c0050c060a8465b80270052124444f90c502c6049474281368053124c24b9209003a00a400d81730c062f3c181403d90a2247c47e895724f623a2014c493092e4824025803d000a17b42e985a705160d1c03980291f82053405a93bf022e46e41f9920f000a01cc1f58143049a026473e403d807a125a026c1530249012e2498603003a012c2d18555005201e403b404b800a125c2f6803d82a600a61f98068803b2794010801d092e012c1f78028803b00144f284f3003a124402a805b009e25b401e80411d0a16142f485d3179500f602d89e500aa25b40278581024900de2fa80a109f2017c582402f9d963b640c98c048053008402c805700a2) (ReplayFast.packedGroup 6 0x2842d28495000200640508055001a1694249808b012200cc01880b3017e0264768403183da3aaa00cc00d0116006405c8031068e0fac02b804702c63a14323405780ae0062018c00d01160bc41f88043000a02440a081771d0a334200cc031001a022c249849b0b5a00ec0218347003202cc04c84f918123b0416081011d9d0066080801880b30d1c27c8be91d52064c74e40578062006c0ae404f91d601ec46a857b034501360c4852303961622000c04d0001011e09480008087054c000403d82b2000201ac09f000100c604e8000805f01dc000402d829e0002015cdc900fe02c2013c1e501090086054803c803f028c000400f8a460d8416385cd046208bc11685b704562c6400792291e1a0ae47a48f4d18a21d8c12381cf019a1a7c7d280f324c1003e2918361003e003c1c2401f858e17342db85f30d861b1439b86ad223a128c426400f86c20b1c2e685b7055e1e2c42292970dae4e3c3b1824703a61a7c35983e9099a003c0778fa4802b0004031800d092a11ac24d82f1014645ac0c28d9b05a6058a000c001018615fc010400789fa22ca000c01f002a0004003916b028a04fc0a481b5011602e45e88d6519c629046c84015800e0d1c000916b028a04fc0a483f3003606fc82b811510560232000c027003e006c17c805d0be600040158e8b005a0054143871b1ba21d8c06780ab2672016a00ac009011602e41f98014805b006c03c80068057006c0ca826f264e04c41e7828717a600ac0de802c80572f4c0ca8b7902c203b463f4001803e009c00d82570002065411d844704de4c9c0989025050e0a345e98d3700564274016cb7918fd00ae5e98e35054a032415a869b00563a141f78dc5010a00547368e6f089a0462015c3ef0229009e87580218382009a00fc00700c6006c00f8007095e01c402e80370312120437c86c90d4e00848dd90d700563e94162822b019e07bc04a402191ca015c8a6401f800e12bc038801f0042043c47280830d2e0172010c84d10a621442e88251031201b4920401fa71a236a00ac19117a1004e0068494800f004c00390eb004e007c8618b83009e01cc2d2801b079e41dc44f8015001a3b5c0e6401f80fe04e41f98e6c802b0d1c003801321d6009c03f83f10a2239fa009c0a5002615fc0134007814a01cc04d80151c7615fc1f980271cfa1124009806505aa39cc8618219014e36640038e66802b02942c28027002603748628f0b1ce6008416a88168027005400983f1016e39f200ac015027204145e940159ce60af45ed401380fe04d45ed400b800a00bc27c80b2800b002c002810500fe2f8a005cbe51d32064c751400597ce04d474d4003841a00d405e80470016037c06e80d30036161c1f78089014e095c00a8153028e007c61680590006001428b8012803f002c00a8153001a031c24d4015803601cc2d28015001a41dc24940158016037c0238031016a022409b8165014e00d41f7801b185a0314018801f0246029c01a802d003e07c2009c013196a30f46a480ad1a61004e03080131bea335c63180691c21004e0e882ad05d6004c67a82cf02a9004e17582ad03a20b5422480bb0232044c0aa84191f320944658934f19bd001600980051b1a33246878d8508920a9c0ed80eb05d60352009c07f0132342c0bd8d808007002c06980df008e02f41068003002636dc6868d8318aa36bc04c8c4901d60ab402180af05b605a2009c00b01a6037406f8013194a31d41c1863b011d004e00580df0006007c023819d00fa02647648c1f0026019400a407d808606740e8800b01ba037c106936700fa4d1c07581691f720b5c33982291c9101f66a68d4700fa350a062c0c500b102ee75d8cf11d62392c6d58c99015b0194034c449033a005202cc0591d363a8c16a8e9680b3016474c807d1d29016609c807f1d25002e02c826b003e00b40188e41015a002c01a83ef008e006c2bb857f00d220ac07340ad806a0fbc07280c700d1002e00d803520ee002a02cc0590113026c051807280b302d4044803507de031c02c40a98abe02ec08281350009016605c8018808f00d41f7801b008d00be017805917fa01fc6044059820a04d4767404781c6036c83b8068804b0094454403d974e03446db40298006009c0ab8153007a011c092809d005221fc02c83d6808f00f4001802702ae06544f1814f027a054c0548b69180636dc6a680e9028206ec0d68ca51af2181c07886290c5e194432d86850e9a02b402340e9804e055c0a78db7027a35345b48195037a06bc1468ca51af2181c07886290c5e1944342874d015b3ec421a9110815300f431d8099126900f600d80270006054c0ab80ad0006047401380a3029e055c006803702a604942af8053077e151c01e8f4100560b947d2814b019d00f602e800d0d8a1d9401e814b118a06c4011403d80ba189402a80b9011600f46cf85131eb500a6013800302a601a4051801b00aa02a4143904b005221fc1f740ad80aa01a2014c34d02820a340d78347005102a604580ad1d763a5431d80a8815b022c0568ea3056e2f92056c0a9031202b201ec08b1d9202fc751402980523af201bc0370079036601b80f4800b071400240cb806e092a063c2890009031601b81d6817702ec00240c3a7ce0012060c037018d02fe01b824c817300dc44540b3806e050a058cd750009)) (q (ReplayFast.packedGroup 4 0x172400d809311a6007c47e800726964e4413e86aa801b0004025800b8002002c047800d0b92014c2db8579001e4ef435581a3007d003e03385790091003602f800b80ba17cc0058535003e0bb42ec400b8a4614d402980670312059c005805d00de233c004939108c20014070810f001d002e02982c7009a17cc02e4009847e4eea003c09306c223f2002c10d1f49000e10780168003001400080630086004a000c0070006000400d80090022002c0a5800c8023018c02a400d803e018c00e80d9047601aa005c0630019001e003803902ee0a2c00580050022018c249401180364c8a005c0050002125401a8141066615bc03a400780060042002c0030b4a018c0504003805e003400280430006025c24d4005805e003400d855f0002052c02a823b0012001c084802d001600ec249801502ea02445c18021000a00a404080c100562c6c1c18109003e00dc0298023054601ea00ad3230071002e11d802f003e0d1c06c805109fa0172003c001001200bc006801b029608ec02a801f05e2126c00a834701b2014427c800b02c6191c05a83df033e001a005c02f003e009c2bf801f01960012001c063001a010c130849b0006430a000c01f017200040fb808b00c600f401682f10bea0d1c02a800b00b2114c4a2808700810006031800d0032) (q (ReplayFast.packedGroup 2 0x4a5c9c89009009e044408582a50ec6038400184610a4a0b72005c009003e002a000c0011275002e0008007004a014c02e8853025a23fa004c07b000f001c0058053001a017400d8009003e23f2004c01b0f5a024c137929727221d8c34f903d1f4a2144022810b01c2035c2308008800f017400580530b6e) (ReplayFast.packedGroup 1 0xd8007000201740038953001600240c485f3003e014c00388ff0f660b1c00285cd2696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28742 : (runProg 6 (evenMask 217) (s28742,get4 s28742 0) p28742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h48 h64 h76 h84 h90 h100 h102 h107 h117 h119 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z790 76),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1825,Z6869,Z1825,Z1825⟩,⟨(R u126 Z3206 126),(R Z7593 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4966,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R Z5553 u107 107),Z1095,Z1095⟩,⟨(R Z2162 u46 46),(R Z6994 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3501,(R Z7752 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5100 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5790 u107 107),Z1377,Z1377⟩,⟨(R u48 Z2407 48),Z7168,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3725⟩,⟨⟨Z631,(R Z5230 u115 115),Z631,Z631⟩,⟨Z1606,(R Z6738 u28 28),Z1606,Z1606⟩,⟨(R u120 (R u119 Z2911 119) 120),Z7416,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4567,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5426 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1873 38),Z6893,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3333,(R Z7645 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z298 u102 102),(R Z4996 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1128 u118 118),(R Z5596 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2198,Z7024,Z2198,Z2198⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩,⟨⟨Z484,(R (R (R Z5122 u20 20) u84 84) u115 115),Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),Z6015,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,Z7220,Z2507,Z2507⟩,Z3778⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5276 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1656 u128 128),(R Z6783 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2953 121),Z7457,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5471,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u38 Z1946 38) u46 46),Z6920,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z336 7),(R Z5056 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1228 120),(R Z5645 u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,(R Z7072 u28 28),Z2256,Z2256⟩,⟨Z3614,Z7812,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1496 u125 125),(R Z6362 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2582,Z7265,Z2582,Z2582⟩,Z3859⟩,⟨⟨Z700,(R (R Z5322 u90 90) u115 115),Z700,Z700⟩,⟨(R u38 Z1713 38),Z6815,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u57 Z3019 57),Z7486,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4935,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5516 u115 115),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2089 57),Z6965,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3446,(R Z7734 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5693 u100 100) u115 115),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z7125,Z2336,Z2336⟩,Z3663⟩,⟨⟨(R u76 Z593 76),(R (R Z5196 u90 90) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1560,Z6622,Z1560,Z1560⟩,⟨Z2668,(R Z7322 u28 28),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u71 Z733 71),(R Z5350 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1770,Z6848,Z1770,Z1770⟩,⟨Z3105,Z7549,Z3105,Z3105⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4439,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z801 76),(R (R Z5392 u90 90) u115 115),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1829,Z6878,Z1829,Z1829⟩,⟨(R (R Z3233 u55 55) u64 64),Z7602,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4971,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,Z5560,Z1104,Z1104⟩,⟨Z2169,(R Z6998 u28 28),Z2169,Z2169⟩,⟨Z3519,(R Z7760 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z440,(R (R Z5105 u20 20) u84 84),Z440,Z440⟩,⟨Z1386,(R (R (R Z5810 u107 107) u115 115) u127 127),Z1386,Z1386⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7185,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3737⟩,⟨⟨Z644,(R Z5238 u107 107),Z644,Z644⟩,⟨(R (R Z1630 u30 30) u64 64),Z6744,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2938 57),(R Z7424 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4599 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,Z5433,Z859,Z859⟩,⟨(R (R Z1919 u102 102) u103 103),Z6897,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3351,(R Z7650 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),(R Z5016 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5615,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2209,Z7029,Z2209,Z2209⟩,⟨Z3572,Z7791,Z3572,Z3572⟩⟩,⟨⟨Z512,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z512,Z512⟩,⟨(R Z1470 u30 30),Z6031,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2522 57),(R Z7228 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3789⟩,⟨⟨Z681,(R (R Z5284 u107 107) u127 127),Z681,Z681⟩,⟨(R u1 Z1663 1),Z6789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2961 121),Z7463,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z5479 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),Z6926,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3412,Z7707,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5060 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5666 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7078,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3619,Z7823,Z3619,Z3619⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1530 126),Z6386,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2589,Z7274,Z2589,Z2589⟩,Z3863⟩,⟨⟨Z704,(R (R Z5331 u90 90) u107 107),Z704,Z704⟩,⟨(R u38 Z1729 38),(R Z6829 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z3029 57),Z7515,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4943 u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),(R (R Z5523 u100 100) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2117 121),Z6973,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3454,(R Z7738 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z387,(R (R (R Z5082 u20 20) u84 84) u90 90),Z387,Z387⟩,⟨Z1355,(R (R Z5707 u100 100) u127 127),Z1355,Z1355⟩,⟨(R Z2345 u125 125),(R Z7133 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3672⟩,⟨⟨(R u76 Z597 76),(R (R Z5203 u90 90) u115 115),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1566,Z6675,Z1566,Z1566⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7356 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3886⟩,⟨⟨(R u71 Z742 71),(R (R Z5357 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z6853,Z1787,Z1787⟩,⟨(R Z3118 u128 128),Z7561,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4475 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R (R Z5407 u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6885,Z1833,Z1833⟩,⟨Z3318,Z7614,Z3318,Z3318⟩⟩,⟨⟨Z268,(R Z4979 u100 100),Z268,Z268⟩,⟨Z1110,(R Z5579 u115 115),Z1110,Z1110⟩,⟨Z2180,Z7005,Z2180,Z2180⟩,⟨Z3531,(R Z7766 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z460,(R (R (R Z5110 u20 20) u84 84) u115 115),Z460,Z460⟩,⟨Z1390,(R Z5837 u127 127),Z1390,Z1390⟩,⟨(R u48 Z2459 48),Z7199,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3756⟩,⟨⟨Z650,(R Z5246 u127 127),Z650,Z650⟩,⟨Z1635,Z6760,Z1635,Z1635⟩,⟨(R u57 Z2942 57),(R Z7444 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R Z5444 u100 100),Z884,Z884⟩,⟨(R u38 Z1930 38),Z6905,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3357,Z7682,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),(R Z5027 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R (R Z5620 u107 107) u115 115),Z1184,Z1184⟩,⟨(R u48 Z2243 48),Z7039,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3589,Z7799,Z3589,Z3589⟩⟩,⟨⟨Z519,(R (R (R Z5136 u20 20) u84 84) u100 100),Z519,Z519⟩,⟨Z1476,(R Z6130 u28 28),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7244,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3823⟩,⟨⟨Z686,Z5301,Z686,Z686⟩,⟨(R u65 Z1694 65),Z6799,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7470,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4915 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5487 u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z6938,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3422,Z7715,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5065 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5672 u100 100) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2316 u46 46),Z7091,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3645,Z7828,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1542 126),(R Z6455 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2607 u118 118),Z7288,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3873⟩,⟨⟨(R u7 Z713 7),(R Z5338 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6839 u28 28),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z3034 57),(R Z7523 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4951 u90 90) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R (R Z5531 u100 100) u127 127),Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z6980,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3469,(R Z7743 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5088 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R (R Z5760 u107 107) u127 127),Z1368,Z1368⟩,⟨(R u126 Z2384 126),Z7148,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3708⟩,⟨⟨Z609,(R Z5210 u100 100),Z609,Z609⟩,⟨Z1582,Z6716,Z1582,Z1582⟩,⟨(R u119 (R u117 Z2758 117) 119),Z7367,(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u71 Z749 71),(R (R Z5373 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z6859,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R Z3123 u128 128),Z7576,(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4510 u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5421,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,Z6889,Z1837,Z1837⟩,⟨Z3323,Z7628,Z3323,Z3323⟩⟩,⟨⟨Z294,(R Z4990 u127 127),Z294,Z294⟩,⟨(R Z1124 u118 118),(R (R Z5589 u100 100) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2187,Z7012,Z2187,Z2187⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩,⟨⟨Z473,(R (R Z5117 u20 20) u84 84),Z473,Z473⟩,⟨(R u76 Z1426 76),Z5962,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z7208,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,Z3762⟩,⟨⟨Z654,(R Z5256 u100 100),Z654,Z654⟩,⟨Z1643,Z6771,Z1643,Z1643⟩,⟨(R u57 Z2946 57),(R Z7449 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z4687,Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5453 u100 100) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1937 38),Z6911,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3375,(R Z7692 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z327 71),Z5034,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5630,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u48 Z2248 48),Z7060,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3595,Z7804,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5151 u20 20) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1485,Z6270,Z1485,Z1485⟩,⟨Z2573,(R Z7252 u28 28),Z2573,Z2573⟩,Z3837⟩,⟨⟨Z693,(R (R Z5315 u90 90) u100 100),Z693,Z693⟩,⟨(R u65 Z1701 65),(R Z6808 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7480,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4172 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4925 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5509 u100 100),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u48 (R u38 Z2041 38) 48),(R Z6949 u28 28),(R u48 (R u38 Z2041 38) 48),(R u48 (R u38 Z2041 38) 48)⟩,⟨Z3428,Z7727,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z7104,Z2323,Z2323⟩,⟨Z3653,Z7843,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1554,(R Z6554 u28 28),Z1554,Z1554⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z3877⟩,⟨⟨(R u7 Z720 7),(R (R Z5343 u90 90) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6843 u28 28),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R Z3092 u64 64),(R Z7527 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4958,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1086,(R Z5546 u115 115),Z1086,Z1086⟩,⟨(R Z2157 u46 46),Z6989,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3491,(R Z7748 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5777,Z1373,Z1373⟩,⟨(R u48 Z2402 48),Z7158,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3715⟩,⟨⟨Z623,(R Z5221 u127 127),Z623,Z623⟩,⟨(R (R Z1601 u87 87) u127 127),Z6726,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7388,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u48 Z774 48),(R Z5380 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1821,Z6864,Z1821,Z1821⟩,⟨(R u62 Z3181 62),(R Z7589 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4419 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z795 76),(R (R Z5388 u90 90) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1826,Z6874,Z1826,Z1826⟩,⟨(R u126 Z3209 126),(R Z7594 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4967 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5554 u107 107) u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2163,(R Z6995 u28 28),Z2163,Z2163⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5794 u107 107),Z1379,Z1379⟩,⟨(R u48 Z2408 48),Z7170,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3729⟩,⟨⟨Z632,Z5233,Z632,Z632⟩,⟨Z1614,Z6740,Z1614,Z1614⟩,⟨(R u120 (R u119 Z2914 119) 120),Z7418,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4583,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z5429,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1876 38),Z6894,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨Z3337,(R Z7646 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R Z5000 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2202,Z7025,Z2202,Z2202⟩,⟨Z3568,Z7787,Z3568,Z3568⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5125 u20 20) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z7222,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5277 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),Z6785,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2955 121),Z7458,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4906 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5472 u127 127),Z917,Z917⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6922 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z3386,Z7701,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5646 u115 115) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u48 Z2259 48),Z7074,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3615,Z7813,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1497 u125 125),(R Z6363 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2584,Z7267,Z2584,Z2584⟩,Z3860⟩,⟨⟨Z701,(R Z5325 u90 90),Z701,Z701⟩,⟨(R u38 Z1723 38),Z6816,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4936 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),Z5519,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2095 57),Z6967,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3449,(R Z7735 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1312 u28 28),(R Z5696 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,(R Z7128 u28 28),Z2339,Z2339⟩,Z3665⟩,⟨⟨(R u76 Z594 76),(R (R Z5199 u90 90) u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1562,Z6638,Z1562,Z1562⟩,⟨Z2669,(R Z7333 u28 28),Z2669,Z2669⟩,Z3882⟩,⟨⟨(R u71 Z736 71),(R (R Z5353 u90 90) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1771,Z6849,Z1771,Z1771⟩,⟨Z3106,Z7550,Z3106,Z3106⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u112 112),(R Z5395 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1830,Z6879,Z1830,Z1830⟩,⟨(R Z3234 u64 64),Z7605,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4973,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5564,Z1105,Z1105⟩,⟨Z2171,(R Z6999 u28 28),Z2171,Z2171⟩,⟨Z3521,(R Z7761 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z450,(R (R (R Z5106 u20 20) u84 84) u107 107),Z450,Z450⟩,⟨Z1387,(R (R Z5816 u107 107) u127 127),Z1387,Z1387⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z7195,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3738⟩,⟨⟨Z646,Z5241,Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6756,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),(R Z7434 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4614 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R Z5434 u107 107),Z864,Z864⟩,⟨(R u38 Z1925 38),Z6898,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3352,Z7658,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),Z5019,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5616 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z7031,Z2210,Z2210⟩,⟨Z3574,Z7792,Z3574,Z3574⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5130 u20 20) u84 84) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1471 u30 30),(R Z6062 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7234,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3793⟩,⟨⟨Z682,Z5286,Z682,Z682⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2962 121),Z7464,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4911 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z5480 u107 107) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),Z6927,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3413,Z7708,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R (R Z5667 u100 100) u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z7084,Z2295,Z2295⟩,⟨Z3620,Z7824,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5166 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),(R Z6409 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2590,Z7276,Z2590,Z2590⟩,Z3864⟩,⟨⟨Z705,(R Z5332 u90 90),Z705,Z705⟩,⟨Z1746,Z6831,Z1746,Z1746⟩,⟨(R u57 Z3030 57),Z7517,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4944 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5524 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3455,(R Z7739 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5083 u20 20) u84 84) u90 90) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R Z5753 u107 107),Z1358,Z1358⟩,⟨(R Z2346 u125 125),Z7145,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3675⟩,⟨⟨(R u76 Z598 76),(R Z5206 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1568,Z6682,Z1568,Z1568⟩,⟨(R u120 Z2703 120),(R Z7357 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5358 u90 90) u100 100) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z6854,Z1788,Z1788⟩,⟨(R Z3119 u128 128),Z7562,(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4478 u100 100) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5411 u90 90) u115 115) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6886,Z1834,Z1834⟩,⟨Z3319,Z7616,Z3319,Z3319⟩⟩,⟨⟨Z285,(R Z4982 u107 107),Z285,Z285⟩,⟨Z1113,(R (R Z5580 u115 115) u127 127),Z1113,Z1113⟩,⟨Z2183,Z7007,Z2183,Z2183⟩,⟨Z3534,Z7769,Z3534,Z3534⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5113 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,(R (R Z5856 u115 115) u127 127),Z1391,Z1391⟩,⟨(R u48 Z2461 48),Z7203,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3758⟩,⟨⟨Z651,(R (R Z5249 u100 100) u107 107),Z651,Z651⟩,⟨Z1637,Z6762,Z1637,Z1637⟩,⟨(R u57 Z2943 57),(R Z7445 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R Z5445 u100 100) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1931 38),Z6906,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3359,(R Z7688 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5028 u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),(R Z5623 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2244,Z7048,Z2244,Z2244⟩,⟨Z3591,Z7800,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1479,Z6154,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7245,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3830⟩,⟨⟨Z687,(R Z5302 u127 127),Z687,Z687⟩,⟨(R u65 Z1695 65),Z6801,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7471,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4169 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4916 u20 20) u84 84) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R Z5498 u127 127),(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨Z2030,Z6939,Z2030,Z2030⟩,⟨Z3424,Z7716,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5067 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5674 u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u46 46),(R Z7097 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3647,Z7830,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),(R Z6538 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2608 u118 118),Z7290,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3874⟩,⟨⟨(R u7 Z714 7),(R (R Z5339 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6840 u28 28),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z3048 121),(R Z7524 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4952,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R Z5542 u107 107),Z1079,Z1079⟩,⟨Z2136,(R Z6982 u28 28),Z2136,Z2136⟩,⟨Z3471,(R Z7744 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5089 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,Z5762,Z1369,Z1369⟩,⟨(R u126 Z2393 126),Z7153,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨Z615,Z5214,Z615,Z615⟩,⟨Z1585,(R Z6721 u28 28),Z1585,Z1585⟩,⟨(R u119 (R u117 Z2761 117) 119),Z7372,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5374 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),Z6860,(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4511 u100 100) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5422 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1838,Z6890,Z1838,Z1838⟩,⟨Z3324,(R Z7633 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R Z295 u102 102),(R Z4992 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1125 u118 118),(R Z5590 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2188,Z7016,Z2188,Z2188⟩,⟨Z3550,Z7778,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,Z5975,Z1427,Z1427⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7210,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3763⟩,⟨⟨Z657,(R (R Z5257 u100 100) u127 127),Z657,Z657⟩,⟨Z1646,Z6772,Z1646,Z1646⟩,⟨(R u57 Z2947 57),(R Z7450 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4141 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4691 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5464 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),Z6912,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3376,(R Z7693 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z5035 u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1222,(R Z5631 u127 127),Z1222,Z1222⟩,⟨Z2250,Z7061,Z2250,Z2250⟩,⟨Z3596,Z7808,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5152 u20 20) u84 84) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,(R Z6310 u28 28),Z1487,Z1487⟩,⟨Z2576,Z7258,Z2576,Z2576⟩,Z3840⟩,⟨⟨Z695,(R (R Z5318 u90 90) u107 107),Z695,Z695⟩,⟨(R u65 Z1703 65),Z6810,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7481,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4928 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5511,Z1023,Z1023⟩,⟨(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),Z6954,(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112)⟩,⟨Z3441,Z7728,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),(R Z5681 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2325,Z7115,Z2325,Z2325⟩,⟨Z3654,Z7844,Z3654,Z3654⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R (R Z5186 u20 20) u84 84) u115 115) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1555,Z6602,Z1555,Z1555⟩,⟨(R Z2634 u55 55),Z7302,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3878⟩,⟨⟨(R u7 Z722 7),(R Z5344 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1766,(R Z6844 u28 28),Z1766,Z1766⟩,⟨(R (R Z3093 u28 28) u64 64),Z7537,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z194,Z4960,Z194,Z194⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨(R Z2159 u46 46),Z6990,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3495,(R Z7749 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5094 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,(R Z5778 u127 127),Z1374,Z1374⟩,⟨(R u48 Z2403 48),Z7163,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3716⟩,⟨⟨Z625,Z5222,Z625,Z625⟩,⟨(R (R Z1603 u87 87) u127 127),Z6727,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u62 Z2790 62),Z7390,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4063⟩,⟨⟨(R u48 Z778 48),(R (R Z5381 u90 90) u127 127),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1822,Z6865,Z1822,Z1822⟩,⟨(R u62 Z3188 62),(R Z7590 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩,(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4431,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z796 76),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1827,Z6875,Z1827,Z1827⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7595 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4969,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5557 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2164,(R Z6996 u28 28),Z2164,Z2164⟩,⟨Z3505,(R Z7755 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5102 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5806 u107 107) u127 127),Z1384,Z1384⟩,⟨Z2413,Z7179,Z2413,Z2413⟩,Z3733⟩,⟨⟨Z635,(R Z5234 u127 127),Z635,Z635⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6741,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 Z2923 120),Z7419,(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4587 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5430 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z6895,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3339,(R Z7648 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5001 u100 100) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5608 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z7027,Z2204,Z2204⟩,⟨Z3569,Z7788,Z3569,Z3569⟩⟩,⟨⟨Z493,(R (R (R Z5126 u20 20) u84 84) u127 127),Z493,Z493⟩,⟨Z1461,Z6029,Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z7223,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5279 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1658 u128 128),Z6786,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2956 121),Z7459,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4907 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,(R Z5475 u107 107),Z928,Z928⟩,⟨(R (R u38 Z1950 38) u46 46),Z6924,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z3388,Z7703,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5058 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5652 u127 127),Z1235,Z1235⟩,⟨(R Z2266 u12 12),Z7075,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3616,Z7818,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5160 u20 20) u84 84) u107 107) u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1498 u125 125),Z6375,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,Z7268,Z2585,Z2585⟩,Z3861⟩,⟨⟨Z702,(R (R Z5326 u90 90) u127 127),Z702,Z702⟩,⟨(R u38 Z1724 38),Z6822,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z3021 57),(R Z7502 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4940 u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5520 u127 127),Z1054,Z1054⟩,⟨(R u57 Z2097 57),Z6968,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3451,(R Z7736 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5697 u100 100) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z7130 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3666⟩,⟨⟨(R u76 Z595 76),(R Z5200 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1563,Z6639,Z1563,Z1563⟩,⟨Z2674,(R Z7353 u28 28),Z2674,Z2674⟩,Z3883⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z6851,Z1773,Z1773⟩,⟨Z3107,Z7558,Z3107,Z3107⟩,(R (R Z4312 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4463,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z5396 u90 90) u127 127),Z811,Z811⟩,⟨Z1831,Z6881,Z1831,Z1831⟩,⟨(R (R Z3235 u55 55) u64 64),Z7607,(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z247,Z4977,Z247,Z247⟩,⟨Z1107,(R Z5565 u127 127),Z1107,Z1107⟩,⟨Z2173,Z7002,Z2173,Z2173⟩,⟨Z3522,(R Z7763 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z457,(R (R Z5107 u20 20) u84 84),Z457,Z457⟩,⟨Z1388,(R Z5827 u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7197,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z647,(R Z5242 u115 115),Z647,Z647⟩,⟨Z1633,Z6757,Z1633,Z1633⟩,⟨(R u57 Z2940 57),Z7440,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4615 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z873,Z5437,Z873,Z873⟩,⟨(R u38 Z1927 38),Z6899,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3353,Z7668,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),(R Z5021 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z5617 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z7032,Z2212,Z2212⟩,⟨Z3575,Z7794,Z3575,Z3575⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5132 u20 20) u84 84) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1472 u30 30),Z6074,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2541 121),Z7241,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3795⟩,⟨⟨Z684,(R Z5287 u115 115),Z684,Z684⟩,⟨(R u65 Z1689 65),Z6791,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2963 121),Z7465,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z5482,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z6928,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3415,Z7713,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5063 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5670 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,Z7088,Z2308,Z2308⟩,⟨Z3642,Z7825,Z3642,Z3642⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5167 u20 20) u84 84) u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1536 126),(R Z6410 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2596,Z7283,Z2596,Z2596⟩,Z3866⟩,⟨⟨(R u7 Z707 7),(R Z5334 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z6832,Z1758,Z1758⟩,⟨(R u57 Z3031 57),Z7518,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4946 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u87 87),(R Z5526 u100 100),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u121 Z2126 121),Z6976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3456,(R Z7741 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5755 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z7146,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3677⟩,⟨⟨Z599,Z5208,Z599,Z599⟩,⟨Z1574,Z6713,Z1574,Z1574⟩,⟨(R (R (R Z2716 u84 84) u100 100) u115 115),(R Z7358 u28 28),(R (R (R Z2716 u84 84) u100 100) u115 115),(R (R (R Z2716 u84 84) u100 100) u115 115)⟩,Z3923⟩,⟨⟨(R u71 Z746 71),(R (R Z5361 u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1791,Z6856,Z1791,Z1791⟩,⟨(R Z3120 u128 128),(R Z7568 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4483 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R (R Z5417 u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,Z6887,Z1835,Z1835⟩,⟨Z3321,Z7625,Z3321,Z3321⟩⟩,⟨⟨Z287,Z4985,Z287,Z287⟩,⟨Z1114,(R Z5586 u127 127),Z1114,Z1114⟩,⟨Z2185,Z7009,Z2185,Z2185⟩,⟨Z3545,Z7771,Z3545,Z3545⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5114 u20 20) u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1392,(R (R Z5868 u115 115) u127 127),Z1392,Z1392⟩,⟨(R u48 Z2463 48),Z7204,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3759⟩,⟨⟨Z652,(R Z5250 u100 100),Z652,Z652⟩,⟨Z1638,Z6764,Z1638,Z1638⟩,⟨(R u57 Z2944 57),(R Z7446 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4643,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z5448 u100 100),Z897,Z897⟩,⟨(R u38 Z1934 38),(R Z6907 u28 28),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3372,(R Z7689 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),Z5030,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5624 u107 107) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2245,Z7049,Z2245,Z2245⟩,⟨Z3593,Z7801,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1481,Z6202,Z1481,Z1481⟩,⟨Z2560,Z7246,Z2560,Z2560⟩,Z3833⟩,⟨⟨Z689,(R (R Z5306 u115 115) u127 127),Z689,Z689⟩,⟨(R u65 Z1698 65),Z6803,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7472,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4170 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4919 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5502 u115 115) u127 127),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u38 Z2031 38),Z6941,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3425,Z7723,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5068 u20 20) u84 84) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5675 u100 100) u107 107) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u46 46),Z7102,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3649,Z7834,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5181 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1547 u90 90),(R Z6542 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2611 u118 118),(R Z7297 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5340 u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z6841 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),(R Z7525 u28 28),(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4953,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1082,Z5543,Z1082,Z1082⟩,⟨Z2145,Z6987,Z2145,Z2145⟩,⟨Z3472,(R Z7745 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5766,Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u112 112),Z7154,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3712⟩,⟨⟨Z620,Z5216,Z620,Z620⟩,⟨Z1591,Z6723,Z1591,Z1591⟩,⟨(R u117 Z2764 117),Z7378,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4054⟩,⟨⟨Z754,(R Z5376 u90 90),Z754,Z754⟩,⟨Z1819,Z6861,Z1819,Z1819⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7584,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4555 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5423,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1839,(R Z6891 u28 28),Z1839,Z1839⟩,⟨Z3325,Z7636,Z3325,Z3325⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4993 u100 100) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1126 u118 118),(R Z5592 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2194,Z7017,Z2194,Z2194⟩,⟨Z3563,Z7779,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5119 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5998,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z7211,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,Z3764⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨(R Z1654 u128 128),Z6774,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2948 57),(R Z7451 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4731 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5467,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1943 38),Z6913,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3382,(R Z7694 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z334,(R Z5046 u127 127),Z334,Z334⟩,⟨(R u120 Z1223 120),(R Z5638 u115 115),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2253 48),Z7063,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3611,Z7809,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5155 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,Z6329,Z1490,Z1490⟩,⟨Z2579,Z7261,Z2579,Z2579⟩,Z3854⟩,⟨⟨Z696,(R Z5319 u90 90),Z696,Z696⟩,⟨(R u65 Z1704 65),Z6811,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7483,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z4929,Z88,Z88⟩,⟨Z1044,(R Z5512 u107 107),Z1044,Z1044⟩,⟨Z2083,Z6959,Z2083,Z2083⟩,⟨Z3443,Z7730,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1296,(R Z5685 u100 100),Z1296,Z1296⟩,⟨Z2330,Z7123,Z2330,Z2330⟩,⟨Z3656,Z7846,Z3656,Z3656⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1557,Z6610,Z1557,Z1557⟩,⟨(R Z2638 u55 55),Z7303,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3879⟩,⟨⟨(R u7 Z723 7),(R Z5346 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z6845 u28 28),Z1767,Z1767⟩,⟨(R (R Z3094 u28 28) u64 64),Z7547,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4961 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z5550 u127 127),Z1089,Z1089⟩,⟨Z2160,(R Z6992 u28 28),Z2160,Z2160⟩,⟨Z3498,(R Z7750 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5096 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5782 u115 115) u127 127),Z1375,Z1375⟩,⟨(R u48 Z2404 48),Z7164,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3719⟩,⟨⟨Z628,(R Z5223 u100 100),Z628,Z628⟩,⟨(R (R Z1604 u87 87) u127 127),Z6732,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7406,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z4067⟩,⟨⟨(R Z779 u12 12),(R (R Z5382 u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1823,Z6866,Z1823,Z1823⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7591 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4435 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R Z5391 u90 90),Z798,Z798⟩,⟨Z1828,Z6876,Z1828,Z1828⟩,⟨(R (R Z3232 u55 55) u64 64),Z7601,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4970 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R Z5558 u107 107) u127 127),Z1103,Z1103⟩,⟨Z2167,(R Z6997 u28 28),Z2167,Z2167⟩,⟨Z3517,(R Z7759 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R (R Z5103 u20 20) u84 84) u100 100),Z436,Z436⟩,⟨Z1385,(R (R Z5809 u107 107) u115 115),Z1385,Z1385⟩,⟨Z2418,Z7183,Z2418,Z2418⟩,Z3735⟩,⟨⟨Z641,(R Z5235 u100 100),Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6743,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7420,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4591 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z5431 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),Z6896,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3341,(R Z7649 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z308 7),(R Z5012 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5612 u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z7028,Z2207,Z2207⟩,⟨Z3570,Z7789,Z3570,Z3570⟩⟩,⟨⟨Z509,(R (R (R Z5128 u20 20) u84 84) u100 100),Z509,Z509⟩,⟨(R Z1469 u30 30),Z6030,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2521 57),Z7227,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3783⟩,⟨⟨Z680,(R Z5283 u107 107),Z680,Z680⟩,⟨Z1659,Z6788,Z1659,Z1659⟩,⟨(R u121 Z2957 121),Z7461,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4908 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R (R Z5476 u107 107) u115 115),Z935,Z935⟩,⟨(R u7 Z1981 7),Z6925,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3390,Z7705,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5059 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R Z5663 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z7077,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3618,Z7820,Z3618,Z3618⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1499 u125 125),Z6383,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2586,Z7273,Z2586,Z2586⟩,Z3862⟩,⟨⟨Z703,(R (R Z5328 u90 90) u100 100),Z703,Z703⟩,⟨Z1726,Z6824,Z1726,Z1726⟩,⟨(R u57 Z3022 57),(R Z7512 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4942 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5522 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2115 121),(R Z6972 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3452,(R Z7737 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z386,(R (R (R Z5080 u20 20) u84 84) u90 90),Z386,Z386⟩,⟨Z1341,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1341,Z1341⟩,⟨(R Z2344 u125 125),(R Z7132 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3670⟩,⟨⟨(R u76 Z596 76),(R Z5202 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1564,Z6646,Z1564,Z1564⟩,⟨Z2680,(R Z7355 u28 28),Z2680,Z2680⟩,Z3885⟩,⟨⟨(R u71 Z740 71),(R (R Z5355 u90 90) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,Z6852,Z1782,Z1782⟩,⟨Z3117,Z7559,Z3117,Z3117⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4467 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5403 u90 90) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6884,Z1832,Z1832⟩,⟨Z3317,Z7613,Z3317,Z3317⟩⟩,⟨⟨(R u38 Z267 38),(R Z4978 u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1108,(R Z5576 u127 127),Z1108,Z1108⟩,⟨Z2177,Z7003,Z2177,Z2177⟩,⟨Z3528,(R Z7764 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z459,(R (R Z5109 u20 20) u84 84),Z459,Z459⟩,⟨Z1389,(R Z5830 u115 115),Z1389,Z1389⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7198,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3741⟩,⟨⟨Z649,Z5245,Z649,Z649⟩,⟨Z1634,Z6759,Z1634,Z1634⟩,⟨(R u57 Z2941 57),Z7442,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4619 u107 107) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z5438 u115 115),Z882,Z882⟩,⟨(R u38 Z1928 38),Z6903,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3355,Z7680,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R Z5023 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5619 u107 107),Z1182,Z1182⟩,⟨Z2242,Z7034,Z2242,Z2242⟩,⟨Z3579,Z7798,Z3579,Z3579⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R (R Z5133 u20 20) u84 84) u100 100) u115 115),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1475,Z6086,Z1475,Z1475⟩,⟨(R u121 Z2542 121),Z7243,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3800⟩,⟨⟨Z685,(R Z5291 u127 127),Z685,Z685⟩,⟨(R u65 Z1692 65),(R Z6796 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7469,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4913 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,Z5486,Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z6936 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3418,Z7714,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5671 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z7090,Z2310,Z2310⟩,⟨Z3644,Z7827,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5170 u20 20) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),(R Z6411 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2602,Z7285,Z2602,Z2602⟩,Z3868⟩,⟨⟨(R u7 Z710 7),(R (R Z5335 u90 90) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6834,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z3032 57),(R Z7522 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4950 u90 90),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,(R Z5530 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z6979,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3458,(R Z7742 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5759 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),Z7147,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3707⟩,⟨⟨Z602,Z5209,Z602,Z602⟩,⟨Z1580,Z6715,Z1580,Z1580⟩,⟨(R u119 (R u117 Z2757 117) 119),(R Z7359 u28 28),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6858,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3121,Z7575,Z3121,Z3121⟩,Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4506 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z5419 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,Z6888,Z1836,Z1836⟩,⟨Z3322,Z7627,Z3322,Z3322⟩⟩,⟨⟨Z290,Z4989,Z290,Z290⟩,⟨Z1116,(R Z5588 u100 100),Z1116,Z1116⟩,⟨Z2186,Z7011,Z2186,Z2186⟩,⟨Z3546,Z7772,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1393,Z5891,Z1393,Z1393⟩,⟨(R u48 Z2472 48),(R Z7205 u28 28),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3760⟩,⟨⟨Z653,(R (R Z5253 u100 100) u115 115),Z653,Z653⟩,⟨Z1640,(R Z6769 u28 28),Z1640,Z1640⟩,⟨(R u57 Z2945 57),(R Z7448 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4647 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R Z5452 u100 100),Z909,Z909⟩,⟨(R u38 Z1936 38),Z6910,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3373,(R Z7690 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z324 71),(R Z5031 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5626,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2247 48),(R Z7058 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3594,Z7803,Z3594,Z3594⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5149 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1484,Z6246,Z1484,Z1484⟩,⟨Z2564,(R Z7249 u28 28),Z2564,Z2564⟩,Z3835⟩,⟨⟨Z692,(R Z5312 u127 127),Z692,Z692⟩,⟨(R u65 Z1700 65),Z6804,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7479,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4171 u20 20) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R Z5508 u127 127),(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨(R u48 Z2035 48),Z6942,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5071 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5678 u100 100) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2320 u46 46),Z7103,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3651,Z7838,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R Z6550 u28 28),Z1553,Z1553⟩,⟨(R Z2612 u118 118),Z7299,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3876⟩,⟨⟨(R u7 Z719 7),(R Z5342 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z6842 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z3071,(R Z7526 u28 28),Z3071,Z3071⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4954 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1083,Z5545,Z1083,Z1083⟩,⟨Z2151,Z6988,Z2151,Z2151⟩,⟨Z3489,(R Z7746 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5092 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z5767 u127 127),Z1372,Z1372⟩,⟨Z2401,Z7156,Z2401,Z2401⟩,Z3713⟩,⟨⟨Z621,Z5220,Z621,Z621⟩,⟨(R Z1600 u87 87),Z6724,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7381,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z4055⟩,⟨⟨Z758,(R (R Z5377 u90 90) u115 115),Z758,Z758⟩,⟨Z1820,Z6863,Z1820,Z1820⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z5425,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6892,Z1871,Z1871⟩,⟨Z3326,Z7641,Z3326,Z3326⟩⟩,⟨⟨(R Z297 u102 102),(R Z4994 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1127 u118 118),(R (R Z5593 u100 100) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2196,Z7018,Z2196,Z2196⟩,⟨Z3564,Z7780,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5121 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z6002,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z7217 u28 28),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,Z3776⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5275,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1655 u128 128),Z6777,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2949 121),Z7456,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4904 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R Z5468 u115 115),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u38 Z1945 38) u46 46),Z6919,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z3384,(R Z7695 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5050 u115 115) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),(R Z5642 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 Z2254 48),Z7064,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3613,Z7810,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1495 u125 125),Z6334,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2581,Z7262,Z2581,Z2581⟩,Z3858⟩,⟨⟨Z699,(R Z5321 u90 90),Z699,Z699⟩,⟨Z1712,Z6813,Z1712,Z1712⟩,⟨Z3018,Z7484,Z3018,Z3018⟩,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),Z5515,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),(R Z6961 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3445,(R Z7733 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5686 u100 100) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z7124,Z2332,Z2332⟩,⟨Z3658,Z7849,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z592 76),(R Z5193 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1559,Z6614,Z1559,Z1559⟩,⟨Z2666,Z7304,Z2666,Z2666⟩,Z3880⟩,⟨⟨(R u7 Z725 7),(R (R Z5347 u90 90) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,(R Z6846 u28 28),Z1768,Z1768⟩,⟨(R (R Z3097 u28 28) u64 64),Z7548,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4965 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z5551 u107 107),Z1092,Z1092⟩,⟨(R Z2161 u46 46),(R Z6993 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3500,(R Z7751 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5788 u127 127),Z1376,Z1376⟩,⟨(R u48 Z2406 48),Z7165,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3722⟩,⟨⟨Z629,(R Z5226 u107 107),Z629,Z629⟩,⟨(R (R Z1605 u87 87) u127 127),Z6733,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u120 (R u119 Z2910 119) 120),(R Z7413 u28 28),(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,Z4071⟩,⟨⟨(R u76 Z785 76),(R (R Z5384 u90 90) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1824,Z6867,Z1824,Z1824⟩,⟨(R u126 Z3205 126),(R Z7592 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28742 ok28742)
