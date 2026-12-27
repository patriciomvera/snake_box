import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1116994970222805032) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1103475376321282056) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282196222757368004680) (lf 909808493555908628) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 900799099506311300) (lf 1105972) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 954857685445673004) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 1103486373450989606) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 891813892429758502) (lf 958517) (lf 958517))) (node (node (lf 1187977) (lf 94564442800152) (lf 1187977) (lf 1187977)) (node (lf 1387172460461703204) (lf 918836585679126586) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287348809) (lf 7674476113383164837896) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 972891874627551300) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776339) (lf 7822194192156302082076) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575613) (lf 112157300359244) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457348696) (lf 6272559594774731063308) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162431))) (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 14227767336) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668971721) (lf 1103472078054785036) (lf 128107668971721) (lf 128107668971721)) (node (lf 109412288176133265261609034) (lf 909828289865531414) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000834017446539126980612) (lf 13422362631) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 954865381221548084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1103486374122078256) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058410180968664) (lf 7969786166841337839658) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14161207443) (lf 918844280247222296) (lf 14161207443) (lf 14161207443)) (node (lf 104465551376534) (lf 136351925076026) (lf 104465551376534) (lf 104465551376534)) (node (lf 103971162662587912732344344) (lf 6493992579054663139336) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326231)) (node (node (lf 12684861595) (lf 8043618171436002656284) (lf 12684861595) (lf 12684861595)) (node (lf 5033746499) (lf 119860995244116) (lf 5033746499) (lf 5033746499)) (node (lf 1035953273856082082) (lf 693631312992616460) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227975))) (node (node (node (lf 2483134469) (lf 6442647563) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 15435874344) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416455883) (lf 1103500665894404116) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076833871) (lf 936849887898239002) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 139271) (lf 14228217940) (lf 139271) (lf 139271)) (node (lf 12819243183) (lf 112156629106740) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1103490773108179006) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 936845484885573680) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 14227767320) (lf 85771907383428) (lf 85771907383428)) (node (lf 846779546229620890) (lf 136352327729216) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 792708305771692040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211559)) (node (node (lf 1826975) (lf 954848890023739420) (lf 1826975) (lf 1826975)) (node (lf 97926681079912863791333380) (lf 136347495694422) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 828759097855049740) (lf 61029942616135) (lf 61029942616135)) (lf 3539285))) (node (node (node (lf 1237127) (lf 116557292929064) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 7379562415175108132908) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 792723702625468452) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007699) (lf 8560081973902582349860) (lf 1007699) (lf 1007699))) (node (node (lf 1695879) (lf 868363) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 14630469684) (lf 106114751783085) (lf 106114751783085)) (node (lf 134154915848402) (lf 1103509465611436106) (lf 134154915848402) (lf 134154915848402)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 16643981336) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 125357748158536) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 1044909887320522760) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 2617548835) (lf 837764092583575592) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 15435874400) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407143297191) (lf 7674584206371291693076) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 13422362664) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 134699301765128) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 8560226080294565445652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 106507) (lf 864793387331960843) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 11543429164) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 1103500667102363686) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1712273) (lf 116553870114840) (lf 1712273) (lf 1712273)) (node (lf 12819308723) (lf 954865382698156090) (lf 12819308723) (lf 12819308723)) (node (lf 48934106505241) (lf 6493920521460625080328) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293455) (lf 1044957166320730180) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 774704904928591900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575601) (lf 125358016593996) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 666609715228344332) (lf 1859683) (lf 1859683)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 125355869642884) (lf 125351037157416) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766045382) (lf 134702523580428) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1941613) (lf 936831191234412566) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 954875280517398604) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 102261695397940) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1103500667773452336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445854496202495295672) (lf 972870983906525226) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1220629) (lf 1026930672914726936) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 112163071557696) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 7674584199774221926408) (lf 136354006204616) (lf 136354006204616)) (lf 3195163)) (node (node (lf 10537312397) (lf 7527136358968959959068) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 14227865684) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 6125057699778824273932) (lf 59930162274341) (lf 59930162274341)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1138712) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 864785690750517292) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982156300426) (lf 1103472078725873686) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648378493627121710) (lf 7969885237237047148570) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 647215) (lf 119853210615819) (lf 647215) (lf 647215)) (node (lf 16040452267) (lf 116554675683380) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 134703462531140) (lf 14698586323) (lf 14698586323)) (node (lf 17248805055) (lf 8560181059691454447664) (lf 17248805055) (lf 17248805055))) (node (node (lf 954848892909928580) (lf 704536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107357) (lf 954873077937373256) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 8560081958509419560968) (lf 122610245066907) (lf 122610245066907)) (lf 3326247)) (node (node (lf 12819095703) (lf 85769021210652) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 868438) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 909828289194442764) (lf 61029808136231) (lf 61029808136231)) (lf 3277145))) (node (node (node (lf 22541666164741) (lf 954857688062918700) (lf 22541666164741) (lf 22541666164741)) (node (lf 837765199746654346) (lf 8412580083304722071596) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756332400842) (lf 1103490771363348516) (lf 129756332400842) (lf 129756332400842)) (node (lf 679987) (lf 7969885242734605287460) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 774704900767711256) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 1117018059967332404) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 1103503968992739416) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853246472) (lf 918820090991149084) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12819325103) (lf 136352864600136) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 7674755336560062316552) (lf 6241755165) (lf 6241755165)) (lf 3326257)) (node (node (lf 3422871587) (lf 94564442800168) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071984270166769830) (lf 7674593213570546450452) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3424613)))) (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 112156629106728) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 972852294557827080) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 828753600967917590) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155211) (lf 102260353220615) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 11543511084) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1103512761730449446) (lf 13893198023) (lf 13893198023)) (node (lf 13872496543863466164312) (lf 7969885243834116915238) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812111379) (lf 7113965592) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 981886979791339578) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332377) (lf 6493929528659879837704) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 8781623065464292442182) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 954848888547082268) (lf 1286173) (lf 1286173)) (node (lf 12953526449) (lf 136353133035596) (lf 12953526449) (lf 12953526449)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 136347495612456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874766045320) (lf 1103512759985618956) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7315693645) (lf 8560262110191096102934) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835717) (lf 13690830859) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 1026926274868150324) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199944) (lf 16443179076) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007725) (lf 7969930282029413957674) (lf 1007725) (lf 1007725))) (node (node (lf 29138736029701) (lf 112156629106712) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104749883086422042) (lf 105559559422016) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644776136) (lf 828753600028393480) (lf 16644776136) (lf 16644776136)) (lf 3326235)) (node (node (lf 4228112411) (lf 7822338307344378200092) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 126458065109076) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307497681061) (lf 828753600296828940) (lf 130307497681061) (lf 130307497681061)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1035922479140732972) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 134700241289238) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407076245678) (lf 7674593222366639472676) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 1106016) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 14227767348) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 134705073340484) (lf 14698569875) (lf 14698569875)) (node (lf 17181687998) (lf 8560262124484747264048) (lf 17181687998) (lf 17181687998))) (node (node (lf 10256524826167014998022) (lf 1117012562409111576) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564735) (lf 9150539933640156676168) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 936849886690279432) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 12953297041) (lf 1026906483659112476) (lf 12953297041) (lf 12953297041)) (node (lf 98530627489893313900199942) (lf 14630518874) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 7674737324360576057356) (lf 128108608643271) (lf 128108608643271)) (lf 3440987))) (node (node (node (lf 40134926082057) (lf 1116987274648551468) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 109962706092076) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756332400780) (lf 1103503965503078436) (lf 129756332400780) (lf 129756332400780)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 94560953106456) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 136347495776308) (lf 3959857203) (lf 3959857203)) (node (lf 65426780905495) (lf 1103509466953613406) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260681) (lf 1071984267011932264) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 85768349745180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 954875278302806092) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 8560226073697495678984) (lf 53332690001951) (lf 53332690001951)) (lf 3473717)) (node (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 136354877866086) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 7969759133148945661972) (lf 57731273498697) (lf 57731273498697)) (lf 3408231)))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 981901273039798312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 666609718516678668) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093896) (lf 828759098526138390) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 12482723851) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 9150611975841031946284) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 1103503965905731626) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 8560226090190170095654) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013707411) (lf 1035930175722176536) (lf 12013707411) (lf 12013707411)) (node (lf 104465954128038) (lf 1026922976736215098) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769417) (lf 7674539163777948139528) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 8560289168072744091736) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 85769020932124) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595545776) (lf 1117009263874195540) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 675616914483101708) (lf 15369789635) (lf 15369789635)) (lf 3260741))) (node (node (node (lf 1409359877) (lf 85763786211339) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 786472) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 1103478675661520916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 981901273039798283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 109957605818420) (lf 7449468967) (lf 7449468967)) (node (lf 114912791167120) (lf 118759604838488) (lf 114912791167120) (lf 114912791167120)) (node (lf 2105589) (lf 936849889374634032) (lf 2105589) (lf 2105589))) (node (node (lf 83418980732527781374738436) (lf 116554004594712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 125357211287616) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 8560036922513145774088) (lf 52232909905947) (lf 52232909905947)) (lf 3490077)) (node (node (lf 6375858207) (lf 918820093004709916) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 14630469718) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867797004452) (lf 828755799320117260) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342673))) (node (node (node (lf 188423) (lf 981870486713761803) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 7822257251347178405932) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710733) (lf 1103509462121775126) (lf 59928551710733) (lf 59928551710733)) (node (lf 974947) (lf 8560054952304818077732) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 15301959780) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 704564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 1103500669249847366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018049) (lf 127555697705028) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256777031044682629126) (lf 1117018059967332376) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1432179870104141854) (lf 119860189937736) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 6241869909) (lf 909801896486141960) (lf 6241869909) (lf 6241869909)) (lf 3326251)) (node (node (lf 105563720745104) (lf 126454307012636) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768159698950) (lf 14630600794) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 7674521155976508391444) (lf 128108608413863) (lf 128108608413863)) (lf 3342687))) (node (node (node (lf 79791760605869319544422404) (lf 116553870114827) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 8412634126500250615852) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 1103478676869480486) (lf 6376005711) (lf 6376005711)) (node (lf 134155586912434) (lf 7969786164642314584102) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 9731940489) (lf 94561490010136) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 53332287348821) (lf 6124949611188743929864) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 972886377069330500) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 774704901304713244) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 981896876067078220) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 5534689831825006821388) (lf 14967070879) (lf 14967070879)) (lf 3391803)) (node (node (lf 15235080355) (lf 102260353220648) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1103464381204840456) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 8560081965106489327636) (lf 66527500738633) (lf 66527500738633)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 1026926274868150312) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729796874309) (lf 1103478674856214536) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 936830091722784788) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 109960357789828) (lf 425995) (lf 109960357789828) (lf 109960357789828)) (node (lf 97318390292645) (lf 954857686116761644) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 134701315031078) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 909828290939273254) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 11543085080) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703188) (lf 112162668904506) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526963769431) (lf 8559919828922833928200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 999913472794427460) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 774704903586414620) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 13690994764) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348688) (lf 6493920523659648335884) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277119))) (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 1117009263874179112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013001) (lf 1103473177566429196) (lf 119311039013001) (lf 119311039013001)) (node (lf 109412288176133265261609002) (lf 936849887629803542) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017453136196747268) (lf 13422362635) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 102260353220660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 134701986119728) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153058410180968632) (lf 8560081977201117233194) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013756563) (lf 954873077803057176) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 109964048269376) (lf 16711688377) (lf 16711688377)) (node (lf 103972048106303450790821912) (lf 828752500516749320) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3424537)) (node (node (lf 86322065875085) (lf 837755299040804892) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 9150566961834990714964) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 868392) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 972858891627593748) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833839) (lf 972878684917268506) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253969) (lf 1117009264881107028) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 112157300195380) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 1103496270666399806) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 972874282441408560) (lf 1941693) (lf 1941693))) (node (node (lf 954848892909928580) (lf 1117009263874179096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 7822338331533634011208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 7305703361494888349704) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227943)) (node (node (lf 10671579287) (lf 116558702215196) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 15301640278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616103) (lf 7969786150348663422988) (lf 61029942616103) (lf 61029942616103)) (lf 3359063))) (node (node (node (lf 1368199) (lf 9329000488) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 7527136367765052981292) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 134702523777060) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 936849888569327652) (lf 1007667) (lf 1007667))) (node (node (lf 1433759) (lf 136348502524010) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 786484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 1103500669920936016) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346057) (lf 774704900767809564) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 9150611991234194735176) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 7674737322161552801800) (lf 6510321693) (lf 6510321693)) (lf 3211569)) (node (node (lf 2885984291) (lf 864785690750451752) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 868448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166999238) (lf 7969732111551181389844) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 954875276826345512) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1103490769484300296) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608659657) (lf 8560262109091584475156) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 221195) (lf 918836583665713163) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 972868787232243750) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 1044936279760633894) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027202705) (lf 5771788312) (lf 14027202705) (lf 14027202705)) (node (lf 12416606375) (lf 116560715481146) (lf 12416606375) (lf 12416606375)) (node (lf 66526426882073) (lf 7674512142180183867400) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326223) (lf 7969930297422576746566) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248559295) (lf 126457528238156) (lf 17248559295) (lf 17248559295)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 56627600613411) (lf 126450683002920) (lf 56627600613411) (lf 56627600613411)) (node (lf 972891882211819656) (lf 1103486371706159116) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315742821) (lf 7969885235038023893014) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552868493) (lf 981896878281670732) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 12482723892) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 972874284790382640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007723) (lf 7969885246033140170794) (lf 1007723) (lf 1007723))) (node (node (lf 29139004465171) (lf 13422362648) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909034) (lf 954868679890862144) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564360392) (lf 7969732104954111623176) (lf 14564360392) (lf 14564360392)) (lf 3244315)) (node (node (lf 846763051944411276) (lf 7822284264148849655836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 1117009263874277460) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 7969732107153134878732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 136348502523928) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 918828887084269612) (lf 26940786647049) (lf 26940786647049)) (node (lf 981896882577490058) (lf 1103473178237517846) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1648378493358686254) (lf 8560226083593100328986) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 81605370723245044590002182) (lf 119856096346202) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1026937269984591924) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 134703730999364) (lf 14295916739) (lf 14295916739)) (node (lf 16040845503) (lf 7969930285327948841008) (lf 16040845503) (lf 16040845503))) (node (node (lf 116558702747780) (lf 136347495612440) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953559213) (lf 954873078608461896) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 101164197117960) (lf 122610245001371) (lf 122610245001371)) (lf 3375401)) (node (node (lf 14966579351) (lf 10469687324) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 16643981398) (lf 47833655337027) (lf 47833655337027)) (node (lf 108203214782563847118798886) (lf 936849886958714892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681))) (node (node (node (lf 40133852209157) (lf 94567328907308) (lf 40133852209157) (lf 40133852209157)) (node (lf 837764100167843978) (lf 864785693569187884) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114362968260748) (lf 1103492970386636836) (lf 114362968260748) (lf 114362968260748)) (node (lf 111830139851395718072385586) (lf 7969930278730879074340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187857) (lf 1026906483658555416) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 126450951569460) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 1103509466550960216) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 999913478834339920) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 954848888546983964) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 8043735291414593568844) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 8560199052099731406856) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 6644097059) (lf 1026915279751708712) (lf 6644097059) (lf 6644097059)) (node (lf 1646665) (lf 15301689444) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 7969741118750436147220) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3457381)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 55528357404677) (lf 13690830888) (lf 55528357404677) (lf 55528357404677)) (node (lf 57730333745161) (lf 1103503963624030216) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093924) (lf 7674593214670058078230) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1269899) (lf 102260353220619) (lf 1269899) (lf 1269899)) (node (lf 130304007577765) (lf 1116987273641721900) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1103478677137915946) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 7674755353052736733222) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 426008) (lf 1812127763) (lf 1812127763)) (node (lf 12819259559) (lf 981886980462428218) (lf 12819259559) (lf 12819259559)) (node (lf 66526426865737) (lf 828744803935240200) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 8560226109981379395658) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 85767678754844) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695665) (lf 116554675699796) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913024067) (lf 8191020978444014092300) (lf 6913024067) (lf 6913024067)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 119853210615848) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1663051) (lf 1103464382010146836) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 828753601236353050) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 1117004866834595916) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 12885426228) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 134703463465030) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007709) (lf 101166881472560) (lf 1007709) (lf 1007709))) (node (node (lf 46732801155093) (lf 1026932871938015256) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 12885606464) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354006204616) (lf 7453232278088559411208) (lf 136354006204616) (lf 136354006204616)) (lf 3375389)) (node (node (lf 6375596059) (lf 8043699236229295472668) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 14227947604) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132901) (lf 7453232280287582666764) (lf 130307766132901) (lf 130307766132901)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 918820090991050763) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 94565113954348) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 59928820162635) (lf 1103490770423824406) (lf 59928820162635) (lf 59928820162635)) (node (lf 958563) (lf 7969741127546529169444) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 786443) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 1117009263874179124) (lf 35737416605737) (lf 35737416605737)) (node (lf 981901281160872082) (lf 134705744511044) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 15973728446) (lf 108863999754308) (lf 15973728446) (lf 15973728446))) (node (node (lf 84023517438318590189256710) (lf 125351037239320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244511) (lf 109957605933128) (lf 35738356244511) (lf 35738356244511)) (node (lf 122060489179290) (lf 1044936277747367944) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 105563720745104) (lf 85769021292572) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217785703672605851654) (lf 1117012562409160794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 8781559983183671934988) (lf 128108608643239) (lf 128108608643239)) (lf 3473755))) (node (node (node (lf 79790579942186610048679940) (lf 102258474123275) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1103509463061299236) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7674611237864660615206) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 3489988632) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 16643981364) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 1103512766159634536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 7969885257028256448574) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1026906483658653724) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564847) (lf 116561923440716) (lf 1564847) (lf 1564847)) (node (lf 52232909938719) (lf 8781587002582412951560) (lf 52232909938719) (lf 52232909938719)) (lf 3506485)) (node (node (lf 15235063971) (lf 105557411659816) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 16643981418) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498665) (lf 828759098391920660) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 116554675683368) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 1103463281961631756) (lf 128107668906183) (lf 128107668906183)) (node (lf 136355080077512) (lf 7674638250666331865110) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 42334217805837) (lf 12483387450) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 11543593004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 1103509463463952426) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 8560262118987189125158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161191059) (lf 102261695397912) (lf 14161191059) (lf 14161191059)) (node (lf 104465954128022) (lf 125356808634426) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287234073) (lf 8559982879317617229832) (lf 53332287234073) (lf 53332287234073)) (lf 3227927)) (node (node (lf 1279072873654419468) (lf 10469408796) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1597507) (lf 981901273442500692) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 9060122648) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 136347495694376) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 134702523645972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 7674611231267590848538) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 1026937272333533268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 13422362676) (lf 7449600047) (lf 7449600047)) (node (lf 114912656949392) (lf 134705745166440) (lf 114912656949392) (lf 114912656949392)) (node (lf 2105581) (lf 1044936280431722544) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840614172431630340) (lf 116554675683352) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855787295844221098) (lf 126456722931776) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 828755799051681800) (lf 52232909840411) (lf 52232909840411)) (lf 3522845)) (node (node (lf 1302683) (lf 112160655638556) (lf 1302683) (lf 1302683)) (node (lf 55531042086981) (lf 126450683084886) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 7453250294686092181516) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391829))) (node (node (node (lf 319495) (lf 85768349646859) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 837764095804915756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 1103473179177041956) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 828759099465662500) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 1117018060974129252) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 136347495612468) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 1103503967784779846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162371) (lf 936857586492899398) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 15435874328) (lf 10671546515) (lf 10671546515)) (node (lf 1432179320012783646) (lf 13422559304) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6241869901) (lf 936823494653018120) (lf 6241869901) (lf 6241869901)) (lf 3391789)) (node (node (lf 12886196368) (lf 10469851164) (lf 12886196368) (lf 12886196368)) (node (lf 127007083520195) (lf 136354072559706) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 6125057704176870785044) (lf 131407143526599) (lf 131407143526599)) (lf 3408225))) (node (node (node (lf 79791760605869320014209030) (lf 5771788299) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068262641749675245580) (lf 918828889097732140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 101166210785318) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 8560081975002093977638) (lf 991349) (lf 991349))) (node (node (lf 1187981) (lf 864785690750451736) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 7822338323837052616762) (lf 1466515) (lf 1466515)) (node (lf 48934106603593) (lf 6493884492663606050824) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 1044943972181000260) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 6862963500321660567580) (lf 102814874558611) (lf 102814874558611)) (node (lf 21475369022) (lf 119860458373196) (lf 21475369022) (lf 21475369022)) (node (lf 122610177917086) (lf 5682263784414951669772) (lf 122610177917086) (lf 122610177917086)) (lf 3440955)) (node (node (lf 12013887651) (lf 102261024309288) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745223) (lf 1103466580228128776) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738601) (lf 909828289731313684) (lf 66527500738601) (lf 66527500738601)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 12885426216) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120437257) (lf 134702523547656) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 7674755343157132083220) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960827576454) (lf 1138740) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103490771497566246) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 936849888703545382) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 1116987273641295896) (lf 14026940553) (lf 14026940553)) (node (lf 11363716796102272647188) (lf 954865381355978810) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348761) (lf 6051198663690790535176) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244303) (lf 1044949469739221060) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 8412490002516081475612) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575609) (lf 1117004865827766348) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457315920) (lf 828743704692031500) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309887))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 119852807929896) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035209) (lf 1103478675124649996) (lf 128107132035209) (lf 128107132035209)) (node (lf 109412288176133265261412394) (lf 1071957876451164182) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112709673787525) (lf 13422911560) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 102261024309300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1103490772168654896) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058410180837560) (lf 936849888971980842) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161240211) (lf 109956934729752) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 7822338327135587500096) (lf 16644571321) (lf 16644571321)) (node (lf 103972048137830297449857048) (lf 738665110243147784) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3490073)) (node (node (lf 103914386186389) (lf 837755299711893532) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 1026937269984690260) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 7453178237092054122508) (lf 59930430971941) (lf 59930430971941)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 196615) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 136347495776296) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1103503964429336596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1648378493627318318) (lf 936833390257668122) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 647185) (lf 1106006) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 13690830900) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 1103500668712976446) (lf 6107586627) (lf 6107586627)) (node (lf 140753864851644) (lf 7674737344151785357360) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 116558702747794) (lf 6443155480) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953559227) (lf 918844281589432392) (lf 12953559227) (lf 12953559227)) (node (lf 104576584816600607743361050) (lf 7674638242969750470664) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260711)) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943859833552900) (lf 1117018059967332438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 57731273252903) (lf 8560081960708442816524) (lf 57731273252903) (lf 57731273252903)) (lf 3424599))) (node (node (node (lf 1630343) (lf 327691) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 7822284272944942678060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 1103486373316771876) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 1044936279626416164) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 16643981323) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 136347495694388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497172) (lf 1103509466014089296) (lf 134154714497172) (lf 134154714497172)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 85765396955164) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575599) (lf 126457259802696) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 7969885227341442498568) (lf 6241820749) (lf 6241820749)) (lf 3244337)) (node (node (lf 3422855203) (lf 954857684640038952) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 136347495776352) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071984270166999206) (lf 6494001592850987663380) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375461)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 29139809902597) (lf 112155958018088) (lf 29139809902597) (lf 29139809902597)) (node (lf 57730333810761) (lf 1103496267042521096) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 828752501456273430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 352267) (lf 918836587893719098) (lf 352267) (lf 352267)) (node (lf 130303739125925) (lf 981879283209945132) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 1103503965637296166) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 1071957877524906022) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 6442876952) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 9150539925943575281722) (lf 12819308711) (lf 12819308711)) (node (lf 53332287332425) (lf 7969660047360073564168) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178773) (lf 8560226107782356140102) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 837755296490618908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559225) (lf 13691076684) (lf 12953559225) (lf 12953559225)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (lf 3506497))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 7114244136) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1044949476249747592) (lf 1103490769752735756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742797) (lf 7674755344256643710998) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 112159514951756) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 1116994970222805044) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 1103509463866605616) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007707) (lf 7969903260431649685546) (lf 1007707) (lf 1007707))) (node (node (lf 29139004497941) (lf 1117002666804314136) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 954868680561950784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16644776148) (lf 8560027915313891016712) (lf 16644776148) (lf 16644776148)) (lf 3277083)) (node (node (lf 1302559) (lf 900805693824106524) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 8560027917512914272268) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244363))) (node (node (node (lf 10000343173) (lf 85765396856843) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 954857684640104492) (lf 57727649128485) (lf 57727649128485)) (node (lf 981897982089117834) (lf 1103478675795738646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 6494001601647080685604) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 1035944469373550644) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 134704133701700) (lf 14295916691) (lf 14295916691)) (node (lf 17181819102) (lf 8191291214212866113584) (lf 17181819102) (lf 17181819102))) (node (node (lf 1237015) (lf 119853881704472) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 8412670170690432434248) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907)) (lf 3457321)) (node (node (lf 14966841503) (lf 981870487116922908) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1026940568519573594) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 1044936278015803404) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359067))) (node (node (node (lf 22541666230281) (lf 94567328989228) (lf 22541666230281) (lf 22541666230281)) (node (lf 837765199679471754) (lf 105564659515436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027697804) (lf 1103496268921569316) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007267) (lf 8560226089090658467876) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 85769020735512) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 15435874356) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 1044953869060997208) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 1044949475108126800) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 85767678656540) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564859) (lf 954875277631717452) (lf 1564859) (lf 1564859)) (node (lf 53332690034775) (lf 7969930263337716285448) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 11208532131) (lf 94565113888808) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 136354743648356) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 8560036929110215540756) (lf 1908841) (lf 1908841)) (lf 3506533)))) (node (node (node (node (lf 548899) (lf 3375481) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 1117004865827602472) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013063) (lf 1103509461182251016) (lf 119311039013063) (lf 119311039013063)) (node (lf 128108541542600) (lf 7969741119849947774998) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1400971) (lf 981886979388424203) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 1026915280154820652) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 134701583466538) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 7969930279830390702118) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 136347495333912) (lf 10134659219) (lf 10134659219)) (node (lf 12819259543) (lf 119859250413626) (lf 12819259543) (lf 12819259543)) (node (lf 48933972287513) (lf 828747002958528520) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326229) (lf 8560262142076933308496) (lf 3326229) (lf 3326229))) (node (node (lf 1279072873654468628) (lf 85768349843484) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 17248559289) (lf 1035944469373567060) (lf 17248559289) (lf 17248559289)) (node (lf 6913024035) (lf 8559955859918876213260) (lf 6913024035) (lf 6913024035)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 119853881704488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 1103472078591655956) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 828755800259641370) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1116998268757737524) (lf 7449468971) (lf 7449468971)) (node (lf 941365585509941392) (lf 134704134553680) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 893021) (lf 891813893100847152) (lf 893021) (lf 893021))) (node (node (lf 46732801187861) (lf 13690830872) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 7674593206973476683784) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 4228112407) (lf 918820092333621276) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 136353669906516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099008067021611234) (lf 7674593209172499939340) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 954848888546885643) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 11543150636) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 1103496267982045206) (lf 44535388921869) (lf 44535388921869)) (node (lf 958547) (lf 8560036937906308562980) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 1138784) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 119852807929908) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 134706147213380) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 111063023042628) (lf 2105593) (lf 2105593))) (node (node (lf 10256777027746147745798) (lf 786456) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11732417495893935505438) (lf 13422477384) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 1071957875511640072) (lf 120410617757850) (lf 120410617757850)) (lf 3260715)) (node (node (lf 10604478608) (lf 10469769244) (lf 10604478608) (lf 10604478608)) (node (lf 98531217821732469624815622) (lf 125358956118106) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 8560262104693537964044) (lf 131407277777095) (lf 131407277777095)) (lf 3539291))) (node (node (node (lf 79791760533807327459983364) (lf 105557411659787) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 8043699245025388494892) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1103512761596231716) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 327704) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 105565599039546) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326217) (lf 8560226103384309628990) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 85769020833820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564831) (lf 13690912844) (lf 1564831) (lf 1564831)) (node (lf 105784551419033653416149022) (lf 8560262102494514708488) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522869)) (node (node (lf 11476983971) (lf 426024) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1103458883646619656) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755017) (lf 7674638249566820237332) (lf 66527500755017) (lf 66527500755017)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1026937269984591912) (lf 125905692565637) (lf 125905692565637)) (node (lf 119310502125705) (lf 666609718919331852) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030211084363) (lf 7969786155846221561878) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 80999653353768227677749252) (lf 1116994971229945914) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1712209) (lf 1103512761998884906) (lf 1712209) (lf 1712209)) (node (lf 141303956054201) (lf 828759099868315690) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10403111059) (lf 12482723864) (lf 10403111059) (lf 10403111059)) (node (lf 101167016493206) (lf 12483117114) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526963769369) (lf 6125057697579801018376) (lf 66526963769369) (lf 66526963769369)) (lf 3277079)) (node (node (lf 10537361557) (lf 1116978477548339228) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 8412697198885266473044) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 102263641554968) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 15301640232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 134700107071508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307430383788) (lf 7969759136447480545306) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980775231620) (lf 14227767303) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 954875276826345524) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 134706147819630) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7674701315354766327856) (lf 2105533) (lf 2105533))) (node (node (lf 117108525670547) (lf 1026937269984591896) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 12885770304) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 7674611221371986198536) (lf 50033349713947) (lf 50033349713947)) (lf 3227941)) (node (node (lf 1302679) (lf 954848889352650780) (lf 1302679) (lf 1302679)) (node (lf 55531042021381) (lf 7114326102) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008067021611172) (lf 7969759128750899150860) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424597))) (node (node (node (lf 581639) (lf 10469212171) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 1103475378200330276) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 15435874315) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 119853210615860) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726246480931749908) (lf 1103509465343000646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3187075) (lf 972886383511928902) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 868376) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575611) (lf 1117002666804510792) (lf 12953575611) (lf 12953575611)) (node (lf 6241869853) (lf 972852292208853000) (lf 6241869853) (lf 6241869853)) (lf 3440941)) (node (node (lf 12886179984) (lf 1116978477548781596) (lf 12886179984) (lf 12886179984)) (node (lf 127007486189767) (lf 15301640288) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526567) (lf 6493992585651732906004) (lf 131407143526567) (lf 131407143526567)) (lf 3440993))) (node (node (node (lf 79174032212100) (lf 119852807651339) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 855785095410728998) (lf 958565) (lf 958565))) (node (node (lf 11879456909) (lf 954857684640038936) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882133) (lf 630578719186059272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293453) (lf 936859778536783940) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 7379472334386467536924) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369008) (lf 1026932871938179148) (lf 21475369008) (lf 21475369008)) (node (lf 53332690018385) (lf 6051198665889813790732) (lf 53332690018385) (lf 53332690018385)) (lf 3473723)) (node (node (lf 15235113123) (lf 102261695397928) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964745) (lf 1103472077786349576) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731139051561) (lf 936849887495585812) (lf 57731139051561) (lf 57731139051561)) (lf 3391851))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 1116998268757737512) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745221) (lf 1103486371437723656) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757367775272) (lf 7969930269934786052116) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1138699) (lf 136348502523956) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 94564443144236) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1103496269055787046) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 972878685722574886) (lf 2007253) (lf 2007253))) (node (node (lf 1450129) (lf 109955995041816) (lf 1450129) (lf 1450129)) (node (lf 1387172460461588500) (lf 954865382027067450) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526426882121) (lf 6124985639985762959368) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 1044953867785797700) (lf 3260687) (lf 3260687))) (node (node (lf 6862900449933387776138) (lf 8486276978811053899804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744825) (lf 1026932872340865100) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401323098192) (lf 7010429357724455305228) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 6443155496) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 792710508485935116) (lf 128107668906121) (lf 128107668906121)) (node (lf 109412288167125515646877738) (lf 909809593067536406) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293082253) (lf 1117002668079775816) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1035930175722176564) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 1103496269726875696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121530463204868280) (lf 1044936280029069354) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7748434236364146507923) (lf 109957605818392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 918839884214009920) (lf 1531963) (lf 1531963)) (node (lf 136903762026697) (lf 7453223270889304653832) (lf 136903762026697) (lf 136903762026697)) (lf 3162395)) (node (node (lf 103914386186381) (lf 102265050841116) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 1035944469373648980) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 7674539165976971395084) (lf 57731139018789) (lf 57731139018789)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 196619) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 16643981352) (lf 57727649128487) (lf 57727649128487)) (node (lf 927853687049044106) (lf 1103509461987557396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 1044919782925172762) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 136348502523990) (lf 647199) (lf 647199)) (node (lf 12819226795) (lf 116554004594740) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 1103509464806129726) (lf 6107586579) (lf 6107586579)) (node (lf 17248936159) (lf 7969885249331675054128) (lf 17248936159) (lf 17248936159))) (node (node (lf 116558232961156) (lf 125351037157400) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107373) (lf 112163608428616) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 7969786148149640167432) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 14966579355) (lf 1035913683047989276) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115943860034904068) (lf 15435874390) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 65428391780423) (lf 101164465553420) (lf 65428391780423) (lf 65428391780423)) (lf 3178841))) (node (node (node (lf 1122313) (lf 1138728) (lf 1122313) (lf 1122313)) (node (lf 783720904639398026) (lf 864785692227010604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 134701180813348) (lf 130306155323533) (lf 130306155323533)) (node (lf 811059) (lf 936838887815807012) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 16644137080) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 15301640244) (lf 105564995961004) (lf 105564995961004)) (node (lf 134154915848340) (lf 1103512764549021776) (lf 134154915848340) (lf 134154915848340)) (node (lf 3350935) (lf 1044946176573243466) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853262868) (lf 837755296490520604) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953575583) (lf 13422641224) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 8560181037701221892104) (lf 6241820701) (lf 6241820701)) (lf 3309873)) (node (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 16643981408) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1044962122311188646) (lf 828753600833699860) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 981896874993221672) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933703852041) (lf 1103500665089097736) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899593) (lf 7674584207470803320854) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 614411) (lf 954865384644313146) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 119858310889516) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1103509463195516966) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 936839987327434790) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 125351036878872) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 12482953274) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769429) (lf 8559955857719852957704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 8560262136579375169606) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 918820090991247388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559217) (lf 1117004865827848268) (lf 12953559217) (lf 12953559217)) (node (lf 6778806339) (lf 7674512144379207122956) (lf 6778806339) (lf 6778806339)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 704552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044953874296258696) (lf 1103509461450686476) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315742765) (lf 8560226081394077073430) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 112159515033676) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 918839882200645684) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 1103512762401538096) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007675) (lf 8560199070791429079082) (lf 1007675) (lf 1007675))) (node (node (lf 46731190542357) (lf 954875276826345496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 116561118134336) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354006204616) (lf 6494001586253917896712) (lf 136354006204616) (lf 136354006204616)) (lf 3293467)) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 1017928978064261315) (lf 9150611997831264501844) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 107598678076771388835266596) (lf 6494001588452941152268) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260747))) (node (node (node (lf 11074084997) (lf 837755296490422283) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 94563771777068) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 134702523662358) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 828753601907441700) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 14630871130) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 116555346772020) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 134704670638148) (lf 14698569923) (lf 14698569923)) (node (lf 17181819070) (lf 8560226095687728234544) (lf 17181819070) (lf 17181819070))) (node (node (lf 47830836387863) (lf 14630469656) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 116561655005256) (lf 12684992669) (lf 12684992669)) (node (lf 122060489244874) (lf 909828288926007304) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 12953313437) (lf 119857237147676) (lf 12953313437) (lf 12953313437)) (node (lf 56630687883331) (lf 119853881753690) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 7453376395475658784780) (lf 131407277777123) (lf 131407277777123)) (lf 3391835))) (node (node (node (lf 40134926016521) (lf 11543085067) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 9150449846254446313516) (lf 1417261) (lf 1417261)) (node (lf 129756131049612) (lf 1103500666968145956) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007251) (lf 8560262117887677497380) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 10469212184) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 868404) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1103512765085892696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 1044953873154637912) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 981870486713860124) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8486457149184428113996) (lf 12819325103) (lf 12819325103)) (node (lf 53332690001999) (lf 8191291192222633558024) (lf 53332690001999) (lf 53332690001999)) (lf 3424565)) (node (node (lf 11476967587) (lf 11543085096) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 15435907174) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755045) (lf 828755799856988180) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 116554004594728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 1103512759717183496) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 828755799991205910) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1663115) (lf 102263910383674) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 125355869110316) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103490771766001706) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988130267224) (lf 8191291208715307974694) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10403094675) (lf 102260353220632) (lf 10403094675) (lf 10403094675)) (node (lf 12819161239) (lf 12483035194) (lf 12819161239) (lf 12819161239)) (node (lf 66526426865689) (lf 693629113969360904) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 8560289163674697580624) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654468620) (lf 1026906483658752028) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17248559281) (lf 14227783764) (lf 17248559281) (lf 17248559281)) (node (lf 15504023779) (lf 8781316788803793485836) (lf 15504023779) (lf 15504023779)) (lf 3227973))) (node (node (node (lf 872488965) (lf 9060024331) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 14630469672) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 765696603612069914) (lf 15906676941) (lf 15906676941))) (node (node (lf 7526974222789667537028) (lf 116554004594699) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 954873077803057204) (lf 4228243495) (lf 4228243495)) (node (lf 114912791199888) (lf 134704671424600) (lf 114912791199888) (lf 114912791199888)) (node (lf 1711434936395595868) (lf 909828291610361904) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 83417800140907063963435012) (lf 1117004865827602456) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911211163) (lf 12885688384) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398212635) (lf 7969741112153366380552) (lf 51133398212635) (lf 51133398212635)) (lf 3440925)) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 119853881704534) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 8560036924712169029644) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244369))) (node (node (node (lf 73735) (lf 85767678558219) (lf 73735) (lf 73735)) (node (lf 58826892337187) (lf 1116987273641361452) (lf 58826892337187) (lf 58826892337187)) (node (lf 42336231399437) (lf 1103500666028621846) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 7969759141945038684196) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 15301640203) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 126450683002932) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48933972254741) (lf 1103496271203270726) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105537) (lf 114361557975108) (lf 2105537) (lf 2105537))) (node (node (lf 10256777031044749778950) (lf 15301640216) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 11732417495893935505438) (lf 1117002666804428872) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321755) (lf 891787497708224520) (lf 6510321755) (lf 6510321755)) (lf 3309867)) (node (node (lf 12886196380) (lf 125354795368476) (lf 12886196380) (lf 12886196380)) (node (lf 98531217821735768226848774) (lf 126458467762266) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 6493929535256949604372) (lf 131407277777063) (lf 131407277777063)) (lf 3318163))) (node (node (node (lf 79791760605864921497911300) (lf 109960491499572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 918828888426643500) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103475378334548006) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7674638259462424887334) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 136347495235608) (lf 5436219409) (lf 5436219409)) (node (lf 1532083) (lf 9150449853951027707962) (lf 1532083) (lf 1532083)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 936857579513495620) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 10469310492) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 981896875395989580) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 8560289124092278980616) (lf 14967070927) (lf 14967070927)) (lf 3359035)) (node (node (lf 12013854883) (lf 136347495333928) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 1103463281693196296) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 7969786154746709934100) (lf 66527500754985) (lf 66527500754985)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 116555346772008) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147913) (lf 1103464381473275916) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076604459) (lf 8560081966206000955414) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 12885426187) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412365) (lf 134702523875376) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835801273) (lf 7674638261661448142890) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 12885426200) (lf 12013723795) (lf 12013723795)) (node (lf 104465954029718) (lf 1116994970223198266) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526426767385) (lf 6272631650169745866760) (lf 66526426767385) (lf 66526426767385)) (lf 3293463)) (node (node (lf 10537361549) (lf 7527109337371195686940) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 981901274113589332) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 116557292929048) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 1117018059967332392) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 1103490770289606676) (lf 113813212455107) (lf 113813212455107)) (node (lf 1957999) (lf 7674638252865355120666) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 14227767307) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 981896874993221684) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 134702925643838) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 891809487940780080) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 116555346771992) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844155546) (lf 1116998268758081600) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961290) (lf 828759097586614280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162407)) (node (node (lf 1564831) (lf 8412670146501176623132) (lf 1564831) (lf 1564831)) (node (lf 97926090784102505085681668) (lf 786518) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 8560054939110678544396) (lf 1892455) (lf 1892455)) (lf 3490133))) (node (node (node (lf 1122439) (lf 94567328481320) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 9150422824656682041388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928820162573) (lf 1103478676735262756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007715) (lf 7969786163542802956324) (lf 1007715) (lf 1007715))) (node (node (lf 1433735) (lf 868359) (lf 1433735) (lf 1433735)) (node (lf 11215908654132547092496) (lf 119853881704500) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307530389) (lf 1103512763877933126) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195139) (lf 1044943977549987910) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 136347495776280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575611) (lf 8486529204579442917448) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 999873890375729160) (lf 6510321749) (lf 6510321749)) (lf 3457325)) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 1117018059967332448) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 828752501322055700) (lf 127008828350631) (lf 127008828350631)) (lf 3490145))) (node (node (node (lf 900799099506311300) (lf 425991) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532857727317475340) (lf 8043735273822407524396) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989323) (lf 101166210834470) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 101166210383910) (lf 958549) (lf 958549))) (node (node (lf 14026940557) (lf 94563771711512) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 918836585008037946) (lf 12550824083) (lf 12550824083)) (node (lf 48934106603545) (lf 7453115184498247565320) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326221) (lf 1044946171204288580) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691421881) (lf 1035940071327137868) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 6124985642184786214924) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)) (node (node (lf 8338730055520019054755) (lf 12482723880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 1103473177297993736) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 1071957876316946452) (lf 66527500509225) (lf 66527500509225)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p30227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bac03b800520a13f960658fe502a5113604b844ca0e7018c15f80e8a0e3101425350158362022c80a506f81aa039c174506d848a0b62111c5a3044541ae01b80a0a0d3035417550678dde1d4a82cc0f308fa4162831c47500ae0e84831506580ae418e1fc83d28e0b1c14065506181f603a2382c7050dde01da385c70b0195417e068905d81c60ba221ec61f0879416e37787b6a0b309441ff87a180ae1e823c1c0cb0e0e20143c1835aa0af13bc80350558e02032a829c32906b541467e2822ea09f072c190480f9056203c335504d882a12e27f8c057007a102c03a4359835a0344071835906ee0baa7e7c0571fe21f5c3a3822d002200147e74ff180ae1bcc38f8ff0a09720143c14fd3802e032c7e986de8eaf1f5c3ab504980c205740e483189fab02547ea5047822a410a822c7b30955410e03081cb02b91e5e4098796a083045481fc061037a05723d3c7870f4d40f63eb872e8e7f1cfc065428b80a60a2c0f7821ea0771c0c065503987220c9281bc93f06f9404602a9010a06b1a3c19250338dde1bea0a8c11302a1096e194825aa063155c261856d0a8140ae071902aa05f023412d502d85a60df23bcc82b0ef140ae06882eaa053017c0268fb69f03017c0268f80a04f0e4418d5025820e0baa811c7b90f0e1bfa800c107057e0baa567c09101fa0a448004999809e3d5249fc8190f1524464768911159e04bc4cc48ed91da04b409989c091db24fc09a88eca0431a4c80fc6b7102e20ac414474d8ee2202c3a6501d81a203747f646e98dd21efa80dc4bb0b011f3e41587ce9033206c40c50198e12032a3ddc82b0f753dde34082f106051d3e3a78f7705ad405e17883009f7b03ec7de470f8e1e209437650158226401a809c48f01d11b9e07c86e6a02307b410f432d8d020bc4196500f90461d3a041c04f010540360f385c904691d0e40987428ddf204c377500b80b20542804c37705b9401e02c80cb1fca0562196c3011f420cb23bbc8350eed401608481da9fdf1a041808fa70d251d463a88fef05b1400e026807e8df3209437c4fc19f820b62799c66b0d6e3ccc406500180a602d2371c0cb0e0a1b8c3a182329fef20943a84fdf80b63fda39fc70110461bda373c091009602d2372c7a701961b9c38546dd8e7e1d1c36e86e50dd61e947ef4fff8e0a032a3d0c0cb0e021c1436e86e30dd61e847efcfdf00ed3ff606583d30e0a3fee40987a09ff31d1c3eb87a49fef079c1174ff5874213bc1ec4ff3948609644ff4ff180e6000c0a84f51809e3d427f7c8250ec53fb6026807c9fd7025c7f4c48901d13f9e7f180ca8e37204c38d4fe58e36204c3824fe38e0e3dac0a84fe185b61d9e37287669fbf001c1e94fbd812206a47de471790461c5a7eec20f14a93efe0658fbf0dd51cb6402872c9fb7032c38286e30e8608b27e5cfcb0e7d3f660d781509faf208c39f4729904a1ca27eac1ef04d91e76411879c9fa72094381418b8126062a7e8c0f900f91c7638e88050e893f3e0a880731f9b1c5c7e5c8230dd53f26412870e845302541144f61812e3d827e3c6e50e8d1ff641587fc9f8b1d1c06586e50e1108a616382688443088400f8228831f024c0c74fc383ce08b20c7c11d031d3f0606587611f7f208c3804fbd80a202d27ddc063059607b411e4fb9804200c410f4827904e1ada7dbc10100f93ed6049818e89c31a1c2704fa19f421dda7d9c1f703f219e27d8c6830a4e183435046e98dd2207a7d7c6870d893eb62b185809f5702a42384fa982da06527d3c8170edb20ac3b64fa58dba1ecc25446a58d061b6419186a49f4707c40194fa1906a1daa3b7c30303e71adc0f9876e8d2b19ec34a47bd90361ef23e6c7cd106a1cca7cfc77302d21c9637487249f3b20d43e647c3906a1f0a7cdc33d067e0bf41334f998e6e3e5e40d876e9f2b00b401785a09f2707f416482669f230b1c1324f8f858a099a3eec63708d1131e26084c7077e005c3c988230db515fe348857f0977206440d87dc896312c406a84ba9f1b1b543514f8b8cfe13ec25f84d89f130cf41a0809503de0b1c133428983de0a241324f87892e3d627c2c35f06793e0e02f8f81820601f2041c05f084e020a7bfc11902813d161d28f449efb025c24883a508993dee08a81409ef30b6439f8f7790461d827bac34706813dce06880d50af51e0641187809ee31b5c1a586c49edf035407281d487c301941f0407f80be040403f4f6d8f463dae402871c9ed3174433c4f6781b603840194f658d6e1fa40f9c81b105907c60f881f30cf13d8e032849107c13d86249844c9ebf017c084842300fd3d7624d80e89eb712347acc1c10af51aa636c86a89eaf04040de81d49eab04047a9c05f00f9077608a814283af077406881d69ea3017c21280809e9f1a0c3524f4d891a12e27a5c05f020602027a4c1071e8f0e441754f45812e12442224f43838207527a0c48b08320f8279fc63b0cde3cf61a786c49e7719bc79cc34d0d893cde2ad86ad086a18b429f8f358d6e1f34799c835104d3cc616482689e5f19ec34985ad1e5b205c3f3c82b0fcd3cae35b875f101620ba794c6ad0ab610d42a24f278cf61a2c28586949e4b04940c44f239e462ea427e8bbe9e47140c2878b969e4319ec2ff85190d2d3c7e26584cd00653c763178a429e37155c356856d098614fa348c67b0d21) (ReplayFast.packedGroup 6 0x3c92880c1b5201543fe08b81bb033a061a87ec0f10086117405050fb809e109c0404295852a06a40eb50f98846021287bc4eb02b143d608582e8a1e700ec03b50f18a6a15ea877c02f0232046c1f485db8bb619e214acfbd0352014414a814b0d0e43a2876c3a9074e19e2875cfcb045d05460a8871d0459439e87390e9872e0e3c36250e785d60bb407380b3096d439624583e2a1c73d540de801d02b93fe67e5822c84633fe411850e1883a020286fc10b05d5432608390c8a1bb01840e480e8a1b700dc202845d21b301d486bd033013d43563dc84aaa1a7155c4064fb780c23eda868c0e303a5433e1c482c12049433615a8ffea1971b5c36750c987120baa863c329036205c27aec1cd1eb943161ce83d0a14f072403090a6a187057401783e0862b0c5433c50c1892e0fa2323c2ab0b86191a7aec2cf1eb942fe24b83e69ff33fe41eb50bd83923fd27d0c49707c10cae80b8fa1065542ee22e809ea173122c1f050b78baa0fa285ac48b096542ce34f861a852f0a6414b86c4870f0e1c36240078f521c2c37587a700ee001c1e84f798556170c7bc822ea16308bc3a087490f2a1e9c3fc83c307aa13f430250af89de0562856c4d702711b2636486c4a14316fc1f4509183e2089a847c6ef00ed41c60278f52a0d71714833c39d07a50a7e167849901d10a6e14f86c30535419620c853ca0b3419c03b50558d6e1e3c1bd505183661ea280ac47b09513d3e36a8f4e8ea30aa413881e30ea20972806c04d1ea53fd608a815c9fdb106c1f3483587d614c2419c1a9214120c6119882f9ff20f4a3a7c2a90e9d1cfe044873e8dc7016c82844c780b61b8a262c4c5098d20ae04790588dcb11f437246dd80ba1b7212dc08d04b520a607a9070887b023c21e4825856e4052411c05d2019206e23f8ff490270194848480b80ca423a404c47720c9201e044906a865b1abc196407780ae01da039c05700e501e602b807880eb015c03a407b80ae01ea312c6ab0c49189e35586268c471aac31146218d5618822a1c6ad0a8514fe356853e8b5f19f42d74171811605c2116c05b0459028604480a081470224051425d811a09720b9c08b02e505d6045817487ab01741ea43d380ba0f4a04ec089013910e6047843887a301741e843d980ba0f621ebc05d07ad08c602d8230846b016c11a422f80b608ba119c05b0465056602c815882a701640a9415580b205520abc05902ad10de04784368877023c21d409f8112027a182c68106090c0e3408302860f1a0418344dd8cfe137226dc67f09b50c06340830084bf023412f46938cf61a4a195c6af0655151635685448a831ab42a043318d5e0cc2197c6af065d1a5e33d869689b319fc26c45ab8cfa16aa2d6c67d0b5920160308fec8f8b206c3e2472390361c8a3f4c81b0fd11fd641588288eb720ac3ad473590561cd200bc813002d1f8640987f48e7b204c39e471190261c423d4c82320a91b6e41186da8f23208c3d4478f8f221e3a3bfc7910efd1dd63c887748e771e4439d47df8fc21f7a3dfc7e10f7d1ce63f087389003202c40047f390161fca3f5c80b0fd51b8641a86e08ff720d43fd47878f0e20223fcc7870ff11f663c387d88f971e1c3e547b98f0e1ee23cdc7870f351f5e3eb88068fef1f5c3fb47c9900a1f2236fc8250dbd1e5641287948d6f20cc35b482d90621ada414c8290d6d204641786b6901b20b435b466b902219aa370c80d0cd5005e37080168dbf1b7c00b46db8db6005a855c32903620acc1aa4fc380b63f0a7ecc11300b23f6280bc681202d40c635690309f2702547c94f8f812a3e3a7c8c0951f213e363418f8c9eff01547bf4289812a0a22354c6830d513d060328f40a15304247a64445812e111205ec091017902e604880b88b6f1a142db4447812e111a225c097089508f6031823c84db02541364265812a0992133c09504cd09a604a826884d7025413546a18d061a821f1c06507c5021602f8084816f024405b40b5812202d205dc09101750576030815c8b6b1a142da45bd8d0a16f22dcc6850b7116ee34285ba89cf1a1c27344e38d0e138a272c68709c9020602f80808d471a0c35146a78d061a9a792c0931e4906260498188830f024c0c3418d812606321f2c06507c90f9e03283e69ec70e947b14f4b809e3d2a7a8c1051ea1429e16790128e9f1d3c12e50a58c6e1b12851c7710ebf202c3af48ed91da2aa2850c0fb03a93f4602580611fa1427e11f82d8a07b18ec23441518362016c0a843e980ca0fa23c2c7d70f091d1e81e8746a13b06d47e747b18f0e1ec2393c8230e4d426e04480ef04ee010404e50998546425e07e82eaa12b024c0e3908c9f6f06f40744f8380c6013c7db4f3383da0892798c04f1f051c1e04a8f308a7b017c02780808a6f14f429b8f3281971c1c06550938096017c7e85091883e0202847c10b091603a2846c10b21171234074407d804a007c03e473f8e7e0282844c0e9004e0572843c2c305d51c4e40287129fc7015c06580571fc53e9604690068e03032c7d28700a0af043482b5085820e41ca841c79d0dd51b9602b808f0dca418a840cf7d0bd51c26065870920ff1f5c403864a8e07032c3d58702887b0e8421e4fc385623f0a83ec10b20f141ee3cf87ab904a1eaa83cc095057a03a2224c097089141de08380e8a0eb015c06587011046)) (q (ReplayFast.packedGroup 6 0xfac07080cf00be12e42988d6ca53b163431585aca4d3165c2db4d39a4d234e294dc61b0c32165c2dd52959f8e08b2941d28325294a663d58740a52f0adc7e75295a52a0ff41f9928107d6038406784b91e014a5692a88c725020fac07080cf00ca12e478552938eda0c1a948c3f31dad4a069488405081e4a041f5925500ca14c477c5291a4aa4a44463c5190a02231a948c0652502017c9418d64a51f18ec0598470a5030fd41f683f907d6017c9408d5ca51b19dc190528b874210da438c871110e084446d5289902e4a1e3b68300a50b083c80b51f3a3e61a5a941c3eb250349542984d4b87da352a6a6ced31a99495606e925524b9444e00a8005222549fe01e807524fb0f0492fc7950dd9495692f927b0d3e4952769c3f9080a3b4a93dc32323fd49e631c86c4a4bf1a9492f5277897e13626e9c39d1ba549d611f82411a8d49ce8f583009a2334440b08d08a4e31e541df526f846a1c740ac526d81ba033c935c1db069a0752934c23f1a91499e3b68302a4cb37e468482491bc9498e031806106da0bdc1905261848a090472d525f81ba497606781daa4b718e42de52598b2e179a92bc0e1019e12e292ac06300c20d8c18f5253826645c2928c4270109493e15586e28dbb1b74117524d84da099c925c2f724930d1c19e524783860572922c39d07de0f42921c1e124830ae4117523f89c2051a91ec3d3019208ba91dc4a7211f423c3db521d8096487291cc47508a248de21b83bf0f2e1eb291acf6707c548ce24c83e2a46317648d6522f81ca03540ed522d8a923ed2915c3490d8948a629d8174a44f06bc0898158a44b0eb433c5223803e0502910c2b10469487e0da8158a43b03e4040521b80aa16ea89dd13b0d2d48660558470a2ef204440086208fa720043e949bf82ba0c82487c34522ed23ae487921911d604cc4df5219825a04d449e490f921e265c0978acaa1130184844521780c608f401480e8a42b205c3f385aaa4271f340cb5211868a1b12904c6312411483e29384e0a41b0ee4905c58d0b55474e32d865d23a5472e1b191caa4130edc2fc85aaa40f06fc8c44e298b2e38a2902c34f0c7602cc15051e98d0247a2901cd311cfe0fcc74052019ce23a0c30f8e8ca3ff1b6435151fd901a3e5c18050eba1d601da8fdcea71b9a09cc75d51f98ace04bc8eb4e298c1616d26cec0970126154a6ccce291b3a11446cc4e2988aa115c71451db8122009c00d8093239e476a8fbc82d0b0147d63df84d8915f18d445751f3902e1db47bb51f1860647be3ba88210d2921b6316886ca3db024404a82a1053618e48df51eb8fd61dc28f4c1f3202d479e40b91e58eda405a8f1c58d0b5922be31788aea3c30244013801b0126476a8efc51123bb130426d51db828e06aa8ecc2590c49473e04b8093239d475e25f84ff09b547562b0880ca3a7136c8e8c3030f831dd43e051cf899215528e6c01b0052087a8e5c6d70da147262e78678a38f0d2c048801b012a00a47b8910d0545471640887eb0b55470e4008622a3830a8406c80cd05d546fe00d8029044946f689b8622a3771abc3fa51b98bf6219a8dbc03700ea40cc40351b58dd2136a8d9c0d9019a0ba28a6d14d1019458e8b184d8a3630b140fa823c9f9b3fc47e6900a83f707ec0fe8678a35f02341549018a35b07b411e42e5820e0e4417251ab84a23a2a8d4c0fd050a02e28d3c107234b06fc07451a3820e46860e080e8a33f12641f3422384de088a8cec1ef04c9466e2fc8b64a33317d42f78b60a32f3cb434945af8b1a16ba8cac45508a236228c9cd9102c635e23e5c7cb0de9464608480fb1b1d1d4630f8750a31f14ec21b518d80aa051a8c5d05b095120b63ef882ca15b011c8565189812a0b1c07451878812135c3878074a30b043c0898d7a8e1f1c3c09c446788ce12da8c1c1231f693f9602c8fe4a303167433c517f8552078c138825ca2fb12142e083d2a2f7039c06a823d003e02028b3c49122cd3e4619b8f9085db03f405c42e785da034c17351799f2e1e2a8bbc35d05ee0cea8bacaf313ea17ec57351738b1616b28b8c4bf09f2136a8b7c6d90d89052e08b8186828b052c00e8144a2db454c270516b899213828b4c0ff096d459e1d283e2a2cb03fc05c51638f7e20b28b0c5570b01457e26484e2a2bb18ac895515b899213928acc0b322af05fc0d551559022200431351538ce616d23bdc77b1f2e3dda8a8c56b0aa1453e0bf8550a29b1ef426d514b878245263ca87b4a28f205c34a5141a2820c0a8a2c13f09c9450e2cd8599006544962b19124a283197434a513f8992153a89ec3470d89447e2ac911ea27724fc1bd4199826a066289cc4fd224d44de4008810a26b0d441bd51338d6e195c34a4331904e0bc43bb8330a263407c348512f85e20cc2896c1ef04cd44ae047808d224144a636886cf06760b2424d8650a24f407c34a5125811602240cb5123a0621f4440c8694a2431634313511f8982151288ec05b0f4a3fec7e38fff001a08ba88dc08f09021ea2830c09120c1446600e821ea22f015411251158df21e7a889c3d32223420c03b510f892e06ec2a4857aa1170704084908a90370164277881b1eda0562886c6850449442e01e80f304a2102c03b4dd3807a0fcc1e9908300e9373e6e985c91b9d442602580b6a20f070c08e8186a20b18ec23751038a92) (ReplayFast.packedGroup 6 0x1fd23f6d20b23ea1fb24f1c211041e278a9c1d3830d213d967b2920aa76b04cc26d53b382664de29d6c77527594ec63f4878aa75f1a249c653ad8cba0c029d5c5590abe2b725bbc5590aca157c5bb53a982664d4a9d3c66d0bc54e962778d92a3fb1a048fe53a38fee1e929d0c3710da1279610789e4a73f47ac18351638cfe458a8bcd179060d4e767c79304a61f4744981520d8bf2483205ec05301794ade1a4930ea44b0eac9124f85a56e1ada53cc62b14f1292e317862d14952a561a282f71f0929ee54a86330c6229ea54aca950c6a2e1a53cc62f0c5a29e29cdc50f137b04d49a949b1a7324e6c4d8856113794e6e2b1856916d94e662b2855f0ace26d2592c053016d26ae592856913554e5e8f58304a72b143c9a9d1d326a53e9e7d38690a7271224223539181320a929c7c20f143d4c961b686d089bb4c9426e538d8d02449a9c5c3a50922111a9c4c62b0fe94e1e355858d0c564e167b285aca2ef1aac2c6862b22ed4e0e40b87cf1e354e0624484b8a6ff0354226537d8a062eda9bdc56d0d5a47da9bcd34b0d294dde78f84e0a6eb15b48fb5373889a12242385371805e11329b7c34b22dd4db633d867d15d14dae36a86d0a6d34a6c2de48878cf61a0444353238d164c8a9b3c2bd04d94b2e965837ca25f05ac8975365805e00840a3536382520c0a9afc4af01d140de81b8694a24318ac890534d875a1132988c36d0da5455635585910d12203c9a647d3897e2ee232ac49505924d7a329d1550ca6195431387d30a89455641391551f3a4c429b0c3ad0b6907f60fe81ef0b6d4d7e136803108992ef628784fd17794d76287935b8a262d6a9acc4fd15b14d5e0e1811d03114d5610085baa6a71a54993c8170eda1eec99353518cd2136a9a7c10909714a269448696a69b205c34941eb8fea203440b8f9703d61a4a997c511265d4d2e9498816a69303dc380493f86fa24fc3495347804208928b7c68322dd4d1607181daa68712ec34b534187723e2a06fc0df00654cfe2578470a67b08742dd533b9f2e0c0a99cc67b0cfe2b4a99bc1bb01d145563559154a66b0af4175533383ea0b1413653318a1a143c27c8b56a65f143427c8924a6574cac4ed532d83760762995c62b13ad4ca63158baca64f136c992c66906050cc63578330a03f407c34b4aa98d5e1aac5544adb8a1e13e456d53238a06449a990cae70c562bba91dc0f524754c7e28e913a8e9f02343a752fd808e4bf297cc101010948e61cf9238903706dc40d50538566414a0a8c2b702a143be24c90ee9ef3091c7bc46e581ea1b9295ec10725f1466624e9198a55b010495e52538abe494a940c3ff25014aae95592aca3bf15648ef5229836648a2906c62b241943de0db90f688cf03fc233519b8bde466a85dc0f12175469e16091a6a2b30d248ac50db81e2436a12dc2b304b510f623e843c90470ad441152e588ea4b92199c1c706654c761618f488b5f18ac2d75247823a491a8b8c55f22e1201e0768806a6370d147c253018dae4c02916c1c724590a261638288a6331b54350486d8c6a21b2881c1c722054c5e36a86cea62b456c22453138b921b72988c6650a894c3e0bf85510cee0d02986c08b011a44ba89bc0d301aa099c01884468ebf23843af8882a257126c16480e88ebf1a0489586ab0c5221bc4088089011a1d7c13f820910c944ae35586290c72235c89b912aa6171ba4793530982520c1a983c6090d460c342f2530585ee0c62981c13323ad4c061b186cea5ff17cc105863322e54bf626b813aa5f700b400e8224a5f30e440ec52f78cea179a97ac67706390f561ce83d4a5e71254889c2c90ca11b7688986dca443079c9104ef19dce3bc430f8ea6a5e34bc45f5863117194bc6316862b17114bbe4ab8935077625028ccc3f925892d8e2cb85e296bf2d8c8cc8b5ea45b049491652ed83c20adc116510981f24422975c4c90aa14ba60e3814a9f5315747d452e78b3e00ca972c39f08a210da919c5d524653e3e0fa8f8ea4a304942a68fb4930b0b9c15e82a292e7040492849658092100c2d383c092c7258c4b28979041e26124b2c2090416265a4b1c96312e608444b252e3857e08f2970c40108ba010c0788477073a4b84922879f1ff61e543db83bf0a22129a970c40108ba010c07884ff0a0a0efc8a484a6a5bf13fc282850b17554b761ce847708ba010c87e873f0df6053c7fd83d0a5b7040c92852d980420f82920c5c924814b5e07080df0ca1085e37d873d042d4b560cf80b6a5a71d0411652d19f8e08ba416c82d0b0d0cce2a5818885130ccc14452cf843e16ea966c6eb1fae08ca965c7df0f194b260db84ef02a54b1e0db900aa13b03cc84e52c5a58a10142058f0ca58b3bdc2088efaa587102c66452c18b6a4afe33984e4a57b09dc05047d9903a1a5a2bac5750fb21c8295dc1e104594ae61a48188a56f1dd418352b58d161a52959c6931f4e0c0a958c3fb080e355a957c39121bd4ab69568ef908263bea956c40908163c3a955c3f307fe0ff478352a98722076a953c1e70dc54a961fc8f009fbf0ac47ef52a387ea0fbc6ad52a19ace0fbc6b0529f98160fbc6044d019ad2115c680528382fe0bdc19e528187ee4a0a8eec55923b947be8f78f76918f231c46841eb8cba0c0a0f4c1eb03d21b82463d255118e4a02941c3f11ab54a0692a92812506))) (q (q (ReplayFast.packedGroup 6 0x50a6a2385549ecf153c2a8844702fa3d9a0bcc1790aa105ee09e817b28515076a558678a8071584a015261a94e348c9308e4ea8175074a0554b58412405aa59c31d15e3048433c4aad955a096457854ab85f252ca8aac67b22a9529ea5594a6a9670bec01954b1891a12caa57c2cd047952b62b084a10b0d52ae125823f1a6152a66a98ebb048a3a2a997c67706310cc63408330972f4cbc5cb54a79cea498469f54a58232046c33c54a385f60c62a1dd43b1cea092469f4e3f865238faa50c69f1dad527e2688550a877091c1288d3096a32b142508aba92730b0c367451f89fa2ee227dcb51287613ea27fcbb512c213fc5e545138a26147c49c4b9988c21b125a8cb99128614245a844fb925a13ec4a5549d8b1a4822a4dc255293552660ae9498a93710cc3135499864a0c7aa4bc61b0bc552562c686208be317c45f854938bf217ec50447d389821f4aa48c01b028e50624f2c21113c9523e54f821115e5523630686a0a81b0d241b8817706794e5e1b7940d0675251e281851d128d4c8e33d93228b5f08449cb85aea80f1aac2ad9406a7b74f6c2d6548b8a162552973c59d25cd52260bf833c91ff147428188fea90f0c1c09484e6a90b05ac8918ad8a90705ac89147d98fb216b2a40c55f143151fe2af8ad0a7970db49e551238a06448aa3ec17f152951ee07b84a8a3c71e4437b47d98fd61f62796c6971e5a478a2a0c1d101d113ce26184f30a8151c618085ed28e14f2e17b93cb260951e6508855b146551de36a86d128d615ea30ac64d0c2951d600b84810f5a10da9a8c511026620343b787bd26a138760af8e1ca7bb4f74317862b152d188e2c68622a8e7157c5424f658d563d925cec55f0aae2e72479c20b11e551c68f591e2a8df0844939d27323c551b635686ab17b1470e408858d238551ae36a931726eb126c36847c58aae4dd2279c7c509e551a6249857aa8cf1254912844ca6bf12b49af54658be245ca53dc63d0d8929e653c8a7aa70f43b41f451d18cfa4e1a3f6c3bb0fd92d4e09991d0928b01440a34927928a2d4c27f8926a8c7183c98c51238d16448a55cc51515714c1e2cb9306a8c3126c2bd545f8212076c07284b6a8bb1224224545b886611a2a2ccfc90f3d515e52a8ab305a627d24a2c4fb0a2a25129adc01f26b52de635686ab16f12e5e5cb8501169d51562b5945386a24daa8efc13323a2477aa01c4a1280551467c7944f861a0ceaa26c597289718dc2da530f82664c3aa24c5610abe2af27cdc35f1f35511e24984469f170ed47c554458aca2e0aa21c56116e51d4e0f180170ea640baa11c51727511b6e36d8793078144e62cb85b8979f1a2c89c4b778ad61b425b5c12917352b0e5bb8b6a8a7f508c29f4a5394a618d43168a8294a72dc43178a729497292c5618a52973706ac07d80b896db1ab43558bce96d72db42b0855716d52db65b6855b1735510634285970cf12d0e5a185611695449e89987750602198c32e9126a87f2ecc3178a84973f1ab43558b9e815f18dc01080af26e550ee288851516b92f4e2af855917a54d6e0168146a6630bf419d52dfa6b64cc4a0e894325be2e629add43f26b650ea5d1c557174550fe5c98bab0a0e2d2aa1ec1091f55427615b815f213950ee5ae84fb178150e60ae831ea59f00c40108599259d50de33d87f4a86b1124a19c493092a4f7a56fc6ad0d562b7aa18c53109c150be29884e6a85b138435d9152a8572b8c485c51d0a06242aa13d42713e950a61a49411037e0cf2a13c5f715d9407e33d901e958718d45614abf8ac2155c55f5425867a0cfc04a82fc951724142828a8aa84715aca0454218126025419f541f89363d62a0ec51d0a061464492541b819a035c0ed42ff86924fac0bd82fea817502c285851f16a5502e493850712890bfe1a493eb281605dc0ae42fd85fa0bfc0195419812602440d554178b3607faa0ac17f06924faa7cdc33f012a3e6a3b7c6810edd504e281851d129150460d580fb03b544ce4109132a6e74dcc237540f857a099a7cdc6d706be3e6c19f940d85921b3aa05c2f706da4f2c1904f9386763e4c33c54098dae0d7c3685407904e3e74794540582524cea9f0d3e10c5a18bc53e54038a3620b2a00cbd90c5e2a3a9ffcbf30c5e2a7a9fec4f709cd4fee25e866926c526fe1ae82f7137d4fe61048300a7ef18bc54853f58bce17949f9c49907c14fc631b8e28a6c74d8c27253ef83e2087a9f6c16b0a894fae17b836d06794fa617b836d06754f9e3fa878906f94f962cb85ed0b714f8e31b85baa73b243c1ae939ca7c32e3431a8a9a8fa3158c2b089b88f8b1f143e853df8daa1b329eecbeb0c662a6a99dd33b0cae198c8f852879e5e205c3339286a7b7197493953d980a202d29ebc12909ee4f569a58696a7a71a0439b873b1f2e1adc3318302a7a3158c0ca53cf8b3e19e29e6c211041e27c256ecac10ab62b729e5cf8f06754f1633993c4a67719ec99d53c98cf6449a9e3ce85048a35429e2c2390bd544c633d9130a787103420383fb1ded4f069e08304832f026c0cb533ba71a203432e933aa78304a427249d195ca158c4ce49b793a215842b189b696fb15a44b849d196fa15a44e84995a7822b042b48994a78315842b1898ea77f13249dec05509c94eee34182f70cf14ee617b8342a32f18ac8cb920aa76f0b441be51f58c66) (ReplayFast.packedGroup 6 0x3d963158f6492b31a0c288813315c9245648a821112b12716341868715a6250c09689c4aa7f28bc3418bcb0d0a17ec5e1553d82662582407c047101d336e27684eb19b554ee8e58d2d26014d869b08446aa730704a044f938672440c7c955378d0e3cf2a9ac3ab0a8e1132a99d4a5006554c6343952f86320c740e494b302b9535e1af8398a5d31554974854ea94308447f45307a9423c02189c679062617aa73dc20f1fd1395631c8fb88b6f18e42db4dc38202075269cc6d5260e4c5a696c49b29ad2bae0e38dc2954f2a9c69c8d2c954f2a9c12282411cc12a9e72a824b1cf529465288aa704b22baa16ec0f304a20b72012c0310052009400f8349266154b60f691168aff1a2c2b6857e95bb012c56e552b80a64592a94c28705cd549e31b85bcaa4b025416494deaa470adc11943af88860eba418c5c5056e20c2989c4852625421e1c89086a4fb00f41cf845724fa547aa90c45714f9547e0768076a6eb4dd4328551d859209b2586c25502d60ca419f8b0caa37122c1f35519aa32399475d823f1d155466a8c824d048639d2a8cce5b048e393a329c6ab0aae194aa88c67f0ace1fd22f7c5ef2a22291aa8bca3f13ee08444f855158412082c57445efaa2a28f42f78a40aa2b17dc2fd8be8aa27013c9f7551197da17cc5f8550f8bfa2fb210bc04104ee085c956550d848a36daa85cfb3047954260898152aa0f52940a0550383e2445a132c1fb04c953ce0fa85d7047953c629a8188a8e30e8423e83d2a8a700dc03a53db838e061a9b1c08d0116367a6e8c47b090a374216ec2a905b94b5e3cd86fea1f3041487c5287809e089410f926d8c7216d24c2c6a10d761af44c282eaa4c704040de81daa4bb06f4a085255809a051a921c10103b5470e00e8080a30f12441d283e8a2c3170c92187490ff2180a86cd11d07a61b8e00780150dc542be46d85b89fd33fa432c93da9fd34a1c3494b778ada4582540c6e92569259623a84a891c7158c8fb48db8ce615442aa83ad288d234646889010a1e23f2468c51d0a2e2a02462c58d0fd62004a7985ac9187118c8b448bba63213dc3fa91f70f1222ce2b5945306f5227633e91c2911f290c3168a128eb306ec04981091fd1192631d82e6801303dc30f82b508ea022c00487870c9100263ac870b00120972443c1a303111c1602b870490bf0254048829b10bd1da607b82d909521ee43b4488188a22592438c1b709d652fa434c4832489218623b84ed2489212e04a82c501d1210e23e83a107a120f6204845721b10e2e01c918687030e2c1c086c4907706dc857480f873a0fbc26b83be8033006446247c19eee1f048b840e186a22dda06ec0f300ed006606e925d2a060374070857b0032495444088d124c6203c031806106c60c8433b883b113a3c9c40b87bb24a621c4447483b91a2498c407806300c20d8c19086710dae2344421883b22d6230a41dc8d10a0a3c9c41f8817025204cc3b6915f24da405c430820f04121b1445d863910d1203e41d884b101e20f200cd50324aa0374070857b003220ec42592630d16541c41e40199102037407095030af6495429684c9003221c6031806124c60d8c44e83211e4e0bbc40b876d26c5006606e80e12a0615ec92a852d09921b5c468930106c6542417886af0d0e221c011801909ca04a40a08f77069a3e5c3628629101a158445992d70c7618dca7888e310e251c446d48438abe2d4a41fc68b23dd203e17886af0d02140c34592b523de205c094876d0f76457c80b883f0402157c25f8bcf24ee203c31485a90b1216ec42155098d16541e27b868f23de14b4a82c12922b5540e06e80cf2396076aa80c6391c5153fe3cb83c0a9fb15843fa54db8a3a536aa7dc3f31e0953e633a831ca9ef1abc17886e0a9eb1db435782f127f61b828dad1b50d2153ce311820104aa0a72a78c06500c601842f38675064153be31c92bf0b7553b62f094aea0a706c4829510581664412a4ac62b2929188e3158622a9d718ec99e520b8c56482a956c0ef2559539636a94e4a99b18e4a66536d8d024db296ec05925b90d6615d83589fcf01647f350e781fe439aa74c405007a01d28fac67d23e90b8617182e101d1539e2ad880c96a74c0c1788b52a9cb1b3416786d0a9c7013404054e18c9e1b3a7c5c5651f15537e08490129f533ea47cccf991eed537617894db825a47c2a6cc4410a9d535e16191a286cf0d9c1b280e8a9ab2fcc3168b90a9a7024404b846ea9a3024c04b8554a94f4aac6ae94a71ae92b7607c80b8957f2afc56e4b458b3216d206fc0d901bd2d0e5a1855f0aca2d120bdc2fd02f54c8e2b09322a99f13242668fb482f705ec01954cd8b36086c2db41fd83fa09b29a2c0d326893a860dd8fb484fb096413e4a8b95162a4a106c20d202d395e26584e49623395c588855b15fd2c0631a862f1601395e2ab856115f92c9e31a862f164d0d0604980950681370e0e6833c9b5736ac7508dc304ea397a6d5cdab04e209dc6de4dab9b5609cc72b54cb8abe161aa4fc17d293d532609493d4a177010c85d54c783de09aaa62c6750b69530e0e28fb4a23300b488c54c18b3216eaa5fc10f02a552f6163826c955b2ab452b54bb87561112824d049063952e62649430a6731a0499c54b7859608f2762c44308d13b066a28ec107e63b12a53c3f11ac93d9e268817d1ece)) (q (ReplayFast.packedGroup 6 0x360c07b93a30b8a35fc166957f07a24e9424a8d8d12ca452444053a58202017c7db80e91af207049d2557f8b4e01241ce879f0f2a2204abf8d8cab13093c1268cf52b0a360aabfc7a70dea1e943fb95812b0e33d481c9585092a360cabf8602ab0f03d403b557f8b82365c2e28d7f059a018c3d386f51ff621b423b805d01ee442cabf8cf5020203a40d681bf1ffe0ab46c353a3a7460f4aac2cd8520720b0c0808f46a07336241ce95811b2e41fc2e0917d1b061e9479887f72aba180434790391b09560e83f89731b2956061f68d88aaff16fc0478d8d011a360483f92f31b2d427e138909ea35f55d46bf80f710063fec3eb848500ba20242df91b1235a360416591af1b0e06d4abecd792a1b0c446c24809aa1a2022abdc5c11b1255741f8917d27474e8c3015535892654d2abcc30d1b0955de7b18d8aa54f02349534f51848e08fc1228d951afa33d4aba8f511b1d55d6ab9899919e955ce07b82b9048a0fe4989556d87e63622832c54b1ef9191606185c3048e3f7c3a487870c8a187c8328d8c8c8b170c1558644a0cb091c0d6956d093a46447bcc49100ca170c12391891b02079c7ef8f791fae09c43758d7d1b12442c8328cf4aadb363c83f8d8b1efa55c4ab68d86aae306e40d88d930a9635eaab6cd8f20fe362c1d280650b86031c0d6886d0556306cab68d7b035e06cc6bc8d930a8e057400e941d04661d2446d87b9089e51eaab7cf23148d55b62a58d93036e35e4a91c30f1b0943ae6c785bf0556000483a847708f611e46c58d971f96364a000c001001a43aa7e5c1c1092e01942ea8d9510da193c07485d51b2a040467a85e11afe091c2df86cb1b0e3624a918fcb22153f3e6bc91931f9d55ae6c383171af1559e4cc8d7ca0ff17041fb82af08ee54341e9907f0f4954361ce8d889ba3511c6c9482f905e36541218f311af920be46c83eb1b12107c2128d8b1ba217241ce882f104552a62e4839d090a0f62952d4a9254a3572a54c3ed07e635b2589c6ab162523f628b851d174923a647488fd130204cc4bc48fd825a04bc52648e991fa23a409a88f896271ab43578b12a8774654701541ba836381422b8d8ea83711742288d8ca80f0ab4382508f81ea423c4b253e789324f9a799c6851e654f9ea7685e100620fa2932c52d196d46de34186870a59336e276809c97bf03b48db414980a20522511c7b50f5610e24b2c45112c9271607a840f138904c63418687144604c427c850315a504c6511868324ca04c2511c6850d06288c09884fd17be083c51d4a238d0a1a0c34384f90a06288a50eca1d147e13f45144c3f98a6336461f8cdb01394b2e24c83e8a4cb13f45725023a04612a28efc683064a3012732c4632715393600983d09b5f348c7328e8b0482354a691cdaf0492090c6914daf9c9e093c6984cfb9c9a36bc67d824719f136be12482511b5d39366e2950d1a0537b6a1d94a89a5f43e45534d2182120e3468ec1c103b5343e9328d1d1a1e09146f64d1daace091c6834aa7954e34bc7268d1d154e34bc7268d2094070414a7149f393e6278c5014d2f954e093412782431a5d34761238d1ca3734b2c2c04b6b87f20fb46b048e788063c2a46cc103010923563169406915347dc2b0855f1151225e35786ab112d232e25f84fd09b5230604b809501260d0c33b8554915b04b499d486d90da557c456486d90da22b68dc88d890db035c06681db10da2214a0d955903aa0d3404880950c720a841cb95371136212446788d523be2302436c86d283622ac47380d7019a07540ed888511aa21241a6801b012614745b5933a9157232c45685571155232e2ad85611195477e17891de915f19ec9f3486d915e21b453e51b9a372239aa0dc0cd2836024c04b8f430aa55246192831aa837035c01391cf019a076c1a6949091cf506c47355698122025435d86bd0545559e12482511bc9506e2f6927b28350d061a28340a2ef19f48bb4f3d8c763cf2ab2c6750bc5558e2b19054a58b17b41ff92c4aac3036c06b91cf0af539361248251049e3932aafc63729a53dd604a809305ee3dd2aaecd7d0b4e3622aadc0cd00363d4aaacc09501260db49dc5557812a024caaac345067d554e175829aaaa3149c27352bfa57e4f8aaa7c6ab0c5a15a43fa554d805e133c2aa93db0a9d552e35a8e7b8bf639ea4d1c5610ad2268a99ec639267954fe2cd821b27c554f619c867882570bcc0958302a1ab158c3fa4c21982a30846724fe18d061a1c579953d176931b6080853c989f10146694c2187f233725fdc5bf0c252ebe2a58f58961b03d40798ca682ab043c0aa4a23975e083c51149c580ea435437a499d8cce0c024acc6850d06186a27dc79d0f8d04c63428687174a286c1078ac8813b2524a9f809d0a2e14743438b92813b05940b086850d061a1c4ce895909f6288c5698baf041e04c44e2809d18122664633409d86ee1a1c3418ad30d0a2ebc511820f0d8230846028bfd070a0e44603809d033e0a2c5fd8b0d1801027660182ad0d0a1a1c3418ad3175e288c1078bfd044209bc0c88bf501de02747f086fc9843424c4cc8c2118e6109420f8c6d25c231a24e2c683064a313c9318c04933b26744e25549a106210aa50c633294126763418517026604bc4ce52d18f4a078415592d0aa8f0784155822eaa8b1e743c95543882e334aaa0c0f529d1) (q (ReplayFast.packedGroup 6 0x3c6bf8249037a06ec0df8d791af6361c06481f702a23dac00286f105c903260078d7f019206f46bc81c11b2606fc6c382311b160394068904d255d08c612485c507fe13bc418801504614b6615b90b09fe33fc46c450b1837e361a843c1fb04d903260078d7f0492567406281c11b26120c6c580c90dd611fc6c6807b22c24aba064cfd70192003c6bf90870b7e08ca843c15708fe3f668c38d8c93c310444f04f5581e63d1e00f8cf485cb567403c41f7837a06ec6bc8fd91af5003ea86801f001d02062ec823c801f003c6cb8d79216233d2007cd7901c6003ca768d8b003e33d46c281bb038206fc6bd91851b26361c040883a801f07b40fa8d8103ee003c06881bb037e35ec1a18d871b0a0ca484382e493c311e438242e59b0235f46c1829b04e22782040c7190e423fdc3d3808103be07b40fa8d7d1b02096c137827105ca360a040c23d29da16fc2eb8d8b1b2a120c1ff90f680df4b64040400faafa038c00f8cf5001e0d640388d971eaa06ec0e081ed235a46146c994ed0b7e362c41d84ef09061c843d383d6801f06b40718cf5001e46b48d88d7d1eaa3604125958b1b2e023415a8d831af201bc86f8d8f2b2e03d40dd91851fcd003e8a48f471b2a175c6cb85d91b16121467a800f02af07046c9406f99ea361412583911b05003e6c584ef1b2e16fc0d681570e421e9c87b83d900de003c0098fe729e70aec4404f4799ea034407182511e8e36129d1cf6d02ad4aee1ea8d889eab35f41278f551b290d661ac92af837a464a7f6c3a709c90d6695d83591b2a015c07181bd037607040df8d791af6364c6c390b11b0a35fc7f680f301ea360c9578d8e9fdb0aec04581ad01ca1c2c412878709de192c6c585bf1fd90d660de919306b2361295dc487249e364c0e5919286b3493c1ac8d7f216253ca927c48508f612046c58d8f1b1a458620a8f6286b3170c1248358a29306f46bc4359857206b40dd81bf1af6361c0458233098e1d14079904b06b2360a858cd8500b2034407190b101e63d1a87bc4ef07ad42c60df8d87057607046c98487037635ec04581ad01961c2c82587870c9616fc8d89073a0a636027bcc42109713d1e7a38d829eab03940718dd18bae1942323c00f1b020f642df91b08c8b0a0c174429f80ca21b40749189054e0b2c1608d811afe360c04681e7053e08bc079924f0e9219143c384110c8e363c30f8f791b1928a615c84730c9526167a98cf492e717849654881aaf2361a03ec475073e10e200fc98500fa362c1fd89731b2a22046c88d89073a36144cc8f552aba007c1888d7909da28a4a57957b1b2d28a689c8a28930b361403e8d8b07f655e44b98d9510da040402f89991afa0934ac48d831b1e0afc843908b0da501f64b98d95020201f46c28999010a35f420e824d1b060e444c2832480fb25cc6ca83fb00be040403e8d93038221b424b90731b06212c858407d9ba20fec03e94ec9ba315ac1fd95790da50fee6bf89731b2a04041fd8d9721ee360c79880851afa0fac1218dd0a1ef25cc6ca8247020202144cc83eb21c735f46e8d55d22c10fee6bf89731b2a37446c1824707f6362c87b90b19b0226646be829b04e227ba1fdc9731b2a091c4408d911b120e741fd85c5055604047a98999006a35f4aae81e1216122064b98d95020243e404289991b1e10746be88811b153746161810127460baa4b9d59f1b1637446cb959b12e63644871848308ee364c6c784252151438e6c490e31afe37446cb92bb22924914ab387a4910322046c4559f883e4be2acec40b1b1143de24c810100be025490382c91b0e03a47db82b7038206ec6bc8d93230a43dc38f95679f8e559c0f0822d047e566e6c2931d1b0543de87b8d91083a01fc01093f2853f21b42e285c31b160a7c6cb4011836a01649378fff200e1d0c0088234a4df002c006926ea44f08d438e9226ab330aa413882d895e3047c578559788ea11dcacacd8d230e362aac9d5791afd040e02f810301d1564604682b31ffd563e23b847508f211ec6c58d8d1b26365c04b91871a5a3f2c6c1507d85560ac46c1907d1b0156361d28f40ab170904ac2cd85062235faac1c03d1b1153ce1888d78a80f35e49d2d2471af54aee15382a905560abc6c08d7f29e6365a94ac23f03c20aac24a8d8d08ee560494a83a1274a0f4c2e28d9493d756046c180f7049600ec03b86eb1fae27ac6bf82ab257527aeac08d8301ee092c01d80770de61d9c375879d08e620242df81f91b2e126c24a8d931b1a023c42184ef1af2491c18b8d7b1b0e06c4a0341f99b06092c07b82af23620b641388d8080fb07b46be807d03f207d46c0820101aa040c6c1829b04e2560c20f8d950b72557412689eaab0700c41f05295a52a1e92871cdd11b2e0b342eb823d003e3d526e8d0e31ba2360a871cd89090a438c4b98d91248a1e947e38f311afa560c15f957eab0735fc15c85c903c208d26e8c1011ea604046c490e3090a00844b980851b220fac21292451b1e3fec07b87b7095212ac227941b0afa3742abfd02527470e446c250e3a1c613b427793a31b22364c96d848d1b06560c6c753a5908625cc6c884ed21c545268a493a321c7438c6bc53a389da13bc6c88d93084e3d648ad852aa293039424d8d9309d213bc6c88d79084e057481cc01d00fd22061ce958108ee21b481c95850b4e) (ReplayFast.packedGroup 6 0x35e402c82b1021a00bc39682c3057e0b0415e8d971afe361c6c081b5011a096c7ff82831b1e0f8420a84171b2a170c9108fc708321c7c67a919322011c7638e92208e5b008c013800b20ed1cae0368d79005a306c0db81af1b2635ec8878123230a08f2133c80b1b2e178411e425b8e864284910422fa2163652111c72f0f0a1d5c395874303ce096c11682d3215501b6017806d1b2e088c3a2826700da365c1668d7f045e0b246c0801d01a60b0c6c183439f8609144c2422f84ce01b46cb82cd1afe016c08e8d7b059e361c1648d8106520b0c6c18f55244e039c04582b1021a00bc3a087430e521ebc7ff422384ce01b46cb82cd1afe0b246c081e70586360c7aa82cf1b0e039c08e8d7b0242047c1588c1b0b7e176c8e48d8b1b2a091c8258747045d01b69138267023a35ec0458121023e0ac460d82231b060af415f8d811afe1cb43a0806d0b7e3f7c4178cf51b0a09246ca83431ed2362a1a1cd7f00b6002c242903b0506363c1c8900480db1cb43a082670446360c15f8d7f00b604746bd82c11b0e0af46c0832903ce047c1a1922701160ac48ca903b1026362c2e49241105e33d403689189027099c073802f07d11cb608e8d7b04ce088c6c182c11b0e0af46c08329057e35fc0f3922701ce0ac4086802f1fee1ca412f81750c3e1cb2111d58504ce034c00e8223048a3d441238cf51b16204c6ca4603ab061c12111cf55056200bc00e802d20ea11ec2428481232a363c6c58d8d0b7e42e4ac6906b07d6362467a8d952216438c37987670fee0b641118602a0eb3d547a39227023a35ec04582b104ce039c01790751b161724263507587d20f842df83eb20e9489e13380e701a604746bd8121023e0ac40178023004e030c06381b30362364c6c38f5d003e469c1658d9719ea360c6bf8245244e362c989957307d612e46c752278016306c14f8d951ed20fa2839cd8d0b7e461a133c2672a46361a825c1b1056204340178329254e1ebe0ba847d0e5b14d42268d8c8207002c12382491b06040c67a4267823a35ec08f872d20960d44016826720e51d169658d8a8e5b1cb43aa811d1af606c4a868d7f00b6022c090811f0562306c065874508ee11d46c58d8d0bb6461a3a2c11f0e5a04746bd81b101160ac4a868d7f00b61d5406580270046002c23980e90f5e364c3a28351005a363c84681051b0633d412286510b7e3f7c91347af88f246423aac023004e002c075828301d2123c6c7472d823a35ec0d88351023e04340118027005a002c6cb875501d60a0c0748d8f091612342448d8b1b26363429d872d0f5e10f4913c2671b011cb61418d8f091a364c2448d8d0a761cb40b981911edd465624284812b291d566cb811d1af606c41a8950d1afe016c045811f05620434017802d04ce36040f383290eaa097c30f8d8d232a032c39681750a6a3d843695195805e008c013800b08e611ec24284471b1e362c9af90b88eab022c158810d0eaa3fdc396903b02ea121424085351b163df46c6426784da492413351858bbe19e28a4c32704d90bf6016823c85630ac417e94f31b2d288e0ac8f6d10850bf615882a7005a0bf41368d810566220217ec027054e008c158802f003a00b460d82fd144608f4859c5dd0cf1288e153802d024a288a858c6cb1b2541f69248f8f0685288e1b6924d27710ac601180271afe0adc1558d871b060ac48d34731805a09b2158cd7f05623604153802d04da0ae46cb84951b1a126c6c980231446363c1588d81056e361c0868327066e35ec29d92290e621ec49728d8894470ae46cb800b091e41f24f0c1b70366501a3dac03107d2461c96583e508e6125c6c68d971b26023c3da8d7f03ea360430f89e10836107c6c88cf51b1246542be839f144620a24f0c1f51b020ad40f68d7d1b260a0c6ca801f19ea093c01d89e1145306dc0dc956a8f6b125c6c9847303be1ed46ca8f470b860ae4124822f0e921e1c51447b587d6106c20f8d9119ea36248ca857d073e00f4414923b0f6a09043d58d7d087207bc30f8d80a0d7105c85c5013857213bc2e49226901711ec24284811b1e362c6c6809710153f6616180e905d6126c8e548319b0e20960da8d7903624e921fdc00b02b90f8e12280dc86b30b0c80942e580164aa46c24157858619420a8d31d1b09032604682711f8101be7e392208017032467a800b07d605446c580e501a201ba064c00b0192363c2028d88801703246c7800b08f2055a007d4e91b11002e0648d8f0506002c0078d7f035a0fec0de81bb037e33d46bc8d7b230a361c04582b720ea3f9c1228d8506b2360c98e8d96850703d47a3400b9e8e16fc0a88d8b0192363c0078d7f00b606b407282e505060f8c8b3839b1b1a36240479195007a002c7ff87050f2e09241e08d851b2a168c85942e5801e4b646bf42838b7e0a0c6c4800ba55e03246c7800f1afe016c0d694e90dd61c5c3d4808b001635ec80581c31af10a0e0a88d8b001e35fc0d6841b1b2a3624124803d0e0a023c7ec415182a24522118c3ed218907de1f584271b2a41ac6c441518192363c23b800f1afe0fec0dd81c1037e33d46bd8d931b0e03d4277882481933d1c85891490192365407280d102a23de4957415183ee003c6bf80e30e3e3f1c0a882452afe360a0a8c00f1afe06b4071929725da3f0c0798d7d1b02360c14190f48193))))) (q (q (q (ReplayFast.packedGroup 6 0x7a46c983430d96365a034c00f1b1601b46bc84ed1b22096c6bf81e91b260164158810d04660d0c6cb822309363ffc81d8fe71ff61bbc3a181030b8a0f341e78d9500d24bb439683831af901a612d8d7f001e362c0368d7900b2043400e822b0dbe01a40fb8cf4820701b46bc82b1021a3f9c02c8fff0e863fec12d8d7f001e362c01384c7046a040c00a81e11b2a0f4c6be80710707020c67a43438466096c6bf81e91b26049c6bd800f1b1601b46bc80590562008c2e484f11ffe131c7fd87431ea208d46c1801503c242541e98d7d1b1e0fe47988cf4846707a46c981271af600bc0738233011e0bf66c6854b089908ce17e8d8301a6096c6bf806d1af20164158801d1ffe1d0c1198d9705920d0c6c04233801e362c15885c91ea208ca17ec25b1afe003c6c5806d1af2016415882c3057a365c6c085c9011a3f1491042c5824e35ec0078d8b0a6a152c21e8d8c84b7096c1628d81011a0ac415f8d831eaa01b46bc80590596361c0da870b0f620b346cb80e703d2364c0938d7b001e362c3238f591b1a14d421e425b8706096c0078d8b00da35e4086801f19ea0fe417e85bf07ae1e8c7b5921f11010e0e12d81e91b26049c6bd800f1b1601b46bc82b1005a1b8c0a7801f19ea191c6c683830dc91b8e7a3806d1af207a46c9822f056204342788fe3036a2202323c493175d13c60f48d93024e35ec005808f1b1a124c2a5857a84b707a46c98023004e422c6c7422f8046009c00580eb050603a42468d8e83d307a46bf822f059601b46bc81b7001e362c27781271af60ac4086825b200e02346c083372665096e016825b070716fc11e422f9b0e003c6c5810d00da35e441d87210f4e1c6c0f48d7f036e13bc02c82b1045e401cac88646845f049c6bd812518363d546c182bf2a1616fc12d41e983d2360c0078d8b045e365c2e4838300da35e40db84ef0562043412d926f200d0e0e0078d8b00da35e408682bd1b021c7441d43558022361c6c28383204908be0f48d8300da35e40db800f1b1613bc158810d05861d548038223824e35ec017802d011a023c6c082231b1907a60f48f4683ef07dc03f41718b923d440b841e99eaa01b46bc81b7001e362c27781271af60ac4017802d048a05c42e48d9703d202340478d811b1a0b24111c49504da061422641e980da35e415881b7001e415c6c54171a23a1b8c1ec412782e2049c6cb8023004e002c161875520ee049c6cb806d1af206bc045800f1b1601641588473092a126c247870b1b1a364c6c787a7074213bcac083d082e3360c0f4800f1b16008c013800b0e8a360c0b88d871eaa049c6cb806d1af206bc045800f1b160ac4086900709de42c20b8c1e91eaa00b4111875702e245246c04223801e362c011802700161d120f4cf55024e365c1178d7f00da35e40d7800f1b160ac4086802f01ce0b3c1648d871b020ca411187af0ead049e0938d831eaa07a2093c12701ce003c6c5822f1afe01b46bc81af021a002c15e82c11b02361c0f383292026208c6c987410e5243c40ba41e9801e362c242806d1af206bc158808b00b21c2c3d390191f8e08bc6bf85c9021a3f9c26382351ea200540f08d8307a635f41f580711e9633d2093c00f1b1612141178d7f0b9201b40b58d79035e022c02c82b1021a008c013800b1832307417d8127097a096c80c870b1fce401c2638fc70f4e13bc2788f51046a364c6c1801503c207a484683d30e96363c03883f704a5096e0078d8b00da35e40868023004e002c075828301d2363c24684891b26206c6c6422f805a08bc12d8f5525c6360a12dc25b06aa0b141658d810eae361a1aac22f05f9096e0078d8b0046009c005848508ee365c6c782cd29bd08beabc806d045e0a0c7aa8d8f1b060afc86f82fb204d08be6c3822f1b2a175c6cb800f1b1612143ab8d8104b605c60368d79011606bc08682b100b240643c2903b0e520d543a381708eaf01b46bc808b035e0434158805920321e1481d8729218e42ac3a3c1910e5f0ddc0eb422f9b0e05ac0078d8b00da008c013800b0bda08bc166872f0e8b11cc23b919101d11cbe036800f02d617b411782cd0eaa35e40d7808b00b20ac480c878520a60d6c6c0825b864e4cca117d5650bc619cc093400f80da35e402c82b1005e003c23984970922122c6c98d8d1b1e06dc04782830e161ee411783e507d625946c4422f801e125c6c9806d1af211cc0db848b1b1e0a0c15884911b1a023c02c90190fae12646cb85bf0c95048e26684e4801f00bc1f0806d02463dac378801f19ea1cbc6bf825b1b063d541338d8f001e464c20d822f1b11003e7aa800e84cf105420b91931fe2365212dc02d0016096c15f82668e5f007c67a81231ed61bc438f8fc707d60ac4395872f1b06031412d472f87d601b4158872d0492365420d84172326003c6c7472d800a01da395c24507c60016002822c824701b46bc872f1b0e1cb406381af04b635ec6c1801f0246049467a872b1afe0914158802f18360fa42df85db0466365c3a487870c951cae165872a8e5b1cbc6c383eb00da35e4158810d005e008c805801f07d233d42df9193082a106c6c28d8f1b2a0a0cac7872d061a35fa397c3eb00da35e4158810d004606d4805801f19ea464c20a841b1b12363c6ca958f007a0a0c12d8d8304a22194382472d84920004263425b80da) (ReplayFast.packedGroup 6 0x18e0318d9305ca000c6bf82ab1eaa007c67a824500da01840938d87000a362c032847b08ea365c6c680971eb9031e00580051b1601940078d970902363423982e5000635fc1558f55003e33d4122806d00c2049c6c391891b0216fc7ef8f631fae1bac133400f80c6364c17280031afe0aac7aa801f19ea09140368061024e361c0028d8b00ca003c7ae406385ca000c6bf82ab1eaa007c67a824500da01840938d87000a362c032800b08f2121c23f8d8f1b2e36341678fea80c311cc0028d8b00c2364c23c904d1b1d01869278d97000a362c1728d8900c2363c20a8fcb233d018600f8cf5018e00146c582e5000635fc23a84051b1a05448c34005800e002c00280c700c100160028d8f003e33d41728f55000635fc155824500c6040a030c15d00c1018e2e485c500f6365a030c0051b1e0b940018d7f0556007c67a82451eaa361403085bf00c6365c03d82831056120c6c68d93000a363c3238d2103563d0a031c01f19ea0b940018d7f1af200146c782ab048a3d54989848502e20fac2778f4d1b25018617280031afe0aac00f8cf5048a3d540308d970b92121446e84c680c300146c782e5000635fc155801f19ea091403d85c5105636349798d811fbe3f5c3758062800b0f2417280031afe0aac00f8cf5048a3d54005957304460fe423b8d9703ee360404a82c901d201846bc81f9106e015c7ff87050e8600120fcc1b505ba361a0fbc0031afe007c67a82e5048a55cc6cb83c90446001c0fb8d87059e07e416e8d7921ba024c6bd81b3045d0b760db90b083f3000c6bf81e7011a11dc00f8cf505ca0aac1228f5500ae3f6a0fbc0031afe079c0468477003e33d417282ab048a3d5402b88251fb5000e00182cd0596002c86581da83d31d9cacc40c98dde018e8858d888007018c1728f55003e33d402b800b0006363c7f58d8d011e07a46c580c908fa0e84128824b00f635f46c28d97235a0c3418882af0b7e361c6bc81b51ffe3fecab683d283d3000c6c780630016122c074802b10da36542ec841721c903260018d8f00c6002c0648d93091a212c0748d8110da01ec17e40c98006363c172801f19ea03241ff807b1b2e28a41578f55003e33d402b911b0ec2002c15790092009032623e808f0006363c03182e51eaa007c67a80c900f6365c1578a290f421c142df803b235a35f2064c2e5003e33d4005886d01d2123c6cb85c1055e2784415400380c60b94168801f19ea002c0648d9510da094420880e903d207dc6c5907f1b2e126c24a8d931b1a28a4abe84ef1446210c00187a70dea0b120f4c01f19ea365420882e504a207a46c583dd141107a62df801f19ea0b941288f55001641fc6cb84951b1a418c3d2876703b60ddc16e82df1b0209bc7c740c985ca007c67a81e91b1611dc06485bf0bae365c15781f90686092c6be91af0c950d0e00f8cf52b060b120fcc01f19ea1bac3ce8808819307a46c582e505a2007c67a800b235a35f401d824b058a1bcc3b381f9047a032490b41e98bb207a217ecd970c3e218a158c03d05610b961728d82858b0fe4ac342b1880a423a141c3ff0db9096e15e8644846b175c8d84233883e17648bd83e6845f410c6c9422b88ee0fb483342239b1635fc1158d7d0446365cab98f4684570aac02e828308e60354aba8d97092a126c6c68d93011e0e84ac089e121b240643d48fff0b8a3f1c3758ffb1b2a0f442748d910e5a43ec67a422385a24a544f58cf48193365c24d8d9300ba0a0c23981ed03ea35f46c082a9145203220fbcd831eaa12642488d971b1a08f40f681f51afa3604126875083d31ed4040415985561bbc3a1872a82a312741228f5521d5049e6bc81b51f9d040eab686dc80f705446c18d95091e002c00f810919ea01ec1228d7f059a175c90b407b82b236447aa848f020601ec6c086eb024e35fc1668dd082b304242478f7880f7007c67a8007001613dc0ac807b02ba464a0acc4091b11049e7eb8fc28207007c67a8109091e002c04a82c92a4a3edc03288c71af2362c0938d91232613b403d90830205049e21092568207210c6c692f30b7e4aea036c00707f501a67da8d7a80470ffc8be401182160d62007c0070052006c015809710da36346ca847d1b16175420b9234800f00bc0078d8b024e35ec0038473090611f417e8d92800f008c013800b03d2364c00881031b2e126c0749191001e362cac081031b2e07a46c98159003e33d40368d79056201640348011045e088c00381b50d96361a0acc1031b2e096c6bf81e91b26008c013801f1a5a33d41228d82820700440f48d930206360c034806d1af2096c6bf822f0562003c6c585c906a9040e0078d8b04b635fc0f48d930022008c013801f211633d4ab98d8e802301a412d8d7f001e362c0368d79056205640818d970b9200446c382c1058e360c6c08f511fbe1d243d394a91b110566034825b1afe003c6c5806d1af204340618f551b060b0c15e81591b2e360438f85c900dd040e034806d1af20ac408682cf0592361c6c081b51f4901a612d8d7f03d2364c0078d8b001601a47aa822f1b06039c16182bd0af6365c6c085c924424a641624069801e362c0368d7904b635fc0f48d93024e35ec011802700d206d46c3801f0d9633d46cb81032116363cab98d8323460e24917410381a6039c7ac836502fa4cb2034c0691b0e)) (q (ReplayFast.packedGroup 6 0x15e49d0498585f24f3a49dc56727350296052933e8aeb15d4a5f492781f64b52492c0551f4524660d79508918f07148c4489d859244b2384c1b90e11033e06792a507fa4a8a067c0cf113a10242008d62913b3bdc2078d56819f033c77c48879a9a3b6a16fc67505bd220609f813d25cd219628e93431f591fa633d880d22621fa432c920890c70bfc31d922a8db719dca048549263516562c585950db5212e2d18612831b1b5c0c6483b883648ca41bd01b256920c60f7951c8cbf44c4348865f242920be30691fe9057149c8b54825a5fe4ec48164823847207fa40dc15d022a048427148138c7654da408c59727c5202e09791b490131a1493c400f891e003a401c567025e4c2c46547b586e61b3a067c0cf1e151ece304927a8b5b1f9c3dd85ad0d6a475a182c5ad23d60c123d8c48f09710a0604d85691e560a023d7c20904162b9a3d0c34902fe2e6a3c3c67d0cfe2d323b0c59f04d91d5e3ab85138a0e144a3abc7570a16145c5a44757924613f44924755972e249c5a5893b0a122e4a3a5c10703b50c1617883048e8f0c6c18e82cb2a1506360c686d08e8b19ec810472d86be0634a04472b841e1b7238ec6d7068a535a385c47709511c1602183bf25ae027a36ec68110221adc3f587750db91b8e31982110fce1db436ec99d0b591b262af868126a119ae03185e48c8b140c95a460389f201ca2f8c4bf0d1646d22e4c1f90b423e5491144f18b161a3433544d98c9a1b320c6c6d7073234b43674187830e06340e3854e898f356c22a8d58896b3664713443d806e01040218d24887743b41f043fb81a643421ebc0fb01750f0e12785a700f2497c1e1438b82220e2a1c1c3f307050f3e23f918e879b015402981aa8707444442142b9857241b21acc80d0cbe16aa1aac5b50b324dca1a1c1170376062217ec0fb05cb014405b42dfa1da0f92002c00505be17e42fa8be885bf17c45f642dd806209aa16cc50f22610a7e69f8eb9080a3aca146c6af27910a268a185b885070eb422542758c562272133c35f28d5097e32f8f2e845f165c30585b882cf1a5c0b38725103d08b67c7832084474ee495c833a83f300bc010814083ef07dc0978133133507de4e1812d15a107d604b84932341001e0038dc51b5a09c46df41e793be04b457941718d761b0c1cc416f9c4637f40af8d5082b32dec3188bd482a306ec6e1412785ee460a081c6770635033e95284051ac90326923831a818f428c180407b8c7216ea039c4bf0776159426c406d8c760bfa034cbd317462eaa032c0ff0169018e33a831880c3491c9dc401f88f206e43d4400f859e4692006c117110d002e02690e0800f001c75182751cc1001e13b82731cb100165af919b16d1000600081071b0600141568d870556564a002c00500160004067958e800b001c6bf95790009001e003800d1afa07847fc801f19ea001c000800f232100360038001003e33d48c8800d0dd6003a006c005003e33d40368d79000e0004075805718363f5c00687a9035e06dc1168fc31af6364c0ef8d811f220a2414686c8801b003411640078002007c67a824500c100166c380051afe3624000800700c3041c6c14007800e022c6bd808f1b1a02346c0800123220004075801f19ea1014032879d00c21bcc37a87670f72018c6ca825109520b64227826f226d018e0fa800101a646c4040806280c30004069801f19ea0184885824b1b2a46c46be923100c5019600f8cf5080a000406a8c1b0dd61ecc8858d95236236142e9830b0cf251ec2a6844f2975001e0368d79036a000407580d3003e33d402b87a91ffe1bac7fd800b000e360c6c480612216092c6ca8d7d246246b4031cd8b0b7e08aa005d1910001001e0838000800b01b46bc8d87036a0004075801f19ea46440838d83048a362401e8061080a1c14375800d1fae08b2001c5030a1e2caa000c0051b160004001849713c2364a001c0051b16007c67a82e5000635fc122800100da35e40da8d87001601948c48d8105563d5400386eb0de63f5c3b38fdf05b2427c2df826f1afa3ee41f44007800e363c00f8cf505ca000c6bf8245001f01846c44001800e363c00780051b160b940018d7f0556007c67a82451eaa362401e84050e0a0004047907280c300f42029586800f003c0028d8b00ca0b940018d7f0556007c67a8f5500ae002c245800700f621b407482c91b02023403080c91ffd018600380051b160194245800b00f621b407482cf1061001e03180051b16040c0308d8d1b2e00146c5848b0016019403180c700e646246c0861f000635fc0f3800f05ca0aac00f8cf5048a001c7ef87411fee1eac12f8327096a113c21d853502de01a2063c0611b1a023c06380051b16018c081c5bf2a35031e00782e5000635fc155801f19ea09147aa84c680e7361c0dc90a91b25018e6cb80051b16003c17280031afe0aac00f8cf507d6105c0ac8d951006170c3254061800a362c8c38003000a362c1728d9700c2361c0078d7f0556007c67a82451eaa16fc03183eb0002180cab88f7c80c70014abb4061800a362c1d2848b001e007c67a82e5000635fc122800b053e41ac6ca400f800a362c03282e5000635fc155801f19ea09147aa800b08e601b403081272326361c8c48d8100c6363c00780c71b2e12046c48d8d007a459c03984170dd636547eb85c31fbd) (ReplayFast.packedGroup 6 0x64007418d80320632144c019051107d600c81f4a03700649734011803200427ecc0191fb1150600c8540a0270064a0e500b8032450a804c0192a75401e00c93769ffb006499842e180320b821b3c01906cd1d6600c87589a5b0064696417b803205ea7aec01929553d4600c935e9e930064a124f2f8032481a78fc01920f13c4600c91a29e1f00648c44eff8032469a724c01920c126b600c908a81d300640744033803200ca3c3c0191e3d180e5a78787135a3bfc36a86831c921e1c254886316862d847798603168d3c263958a0892430eec49048378ada20da77fcb5516c23c247238efe9e13157c5ad4effa5be2da434584a9271a2aea779c631168d3b763198a709c932d3c3c38e49135b26b45b08b5b135e12a455d813516aa12fc27c8e47229926b62b3855f1359392676e8af91c921b543418f3d16c22d6c53886330abe12a47978aba9dbb2be476e8b4e8c072d6c40687bd0c062d5276ecb470aca2d544958b53157539267248b689d2318ec7b84e69803202cc94791050eb206aa724cc1b1f862d3c5b08b5b0abe4d7425491311c8f18ac5b34e2b8952407a163c63b26dd09b6136951d058e1b3a6b2c34f016644140d5843327d9252e31d80b3054524b67848eff0a76391a483c05109c9231e1a491568dfb24b44a544a98d562d9a167c1330a22241c18142b980324adc8a782630bbd0ade0d482358282051408d84e080b711e487e845d01e21bfc3dc805b07da12a202dd0fd0dfe1ee437e87670dee03c422e8089056e3a4415c805b1e923b1a02dc2b71d22016c11a8e2b21fa1bdc07880890556007c779830f1db90ae600c805b08f2034c07382a71ea2007c7248ef3118e0b041678eab1d8e3c4415c8be91aca0fac84f853d1cd10ade11a8e2b06223b7211ad0fd0dfe1ee437b80f108ba11e40448059036e3d743d482b71d223c3c7fe8ec7055e0aa478882351d553ff607890fd1eba1bdc0db808908f201643d482a71e933d2476e4f0f88f23c3c20184a8856f0a9c15b82ab1de643247634f5d89de3d7267ec10726692bc6578815c898f131c67e4ff9873a0efa7f8c13323dd379611f8bfe9bbb1ab43a24d099bca34241208ddc9c3b38746fb4dd782ca058c6eb4feb86924a0a7f3c6392a6d3f8e35694e69a6f140c41b4a81869e02cc31d82a48187030c03a459589fa2a042b38d368b27164c2ca4d3789fa49da4dfc24b1a6d070e883811d038626fa19cc67906720992396c34506be50843964d6786ce06325b5cb6b1ae253ec7864b6ba3322dac6b34fdba3624c127e7c63725813f2e3078527285a1a827e3c169049e0c1a7e2c093266d1d4607b87509f873f0ca498b610bfe28f27e1cb692a1e291a473c3f111cd3e9e7838f0f07da3c527d2c45d00860fb41ce822b2a8a0f0260cc1b709de4e8c60c41278a96049a6d2c089011e3692111c547092652ea093c12704463ed2325c47b055e192a7d1c347067501f630f807c9f370b4c54f4f99811a02240478dba9ecb3c7c2724e2d873a366e02e84851ff9366633c85df89a2133c01944b59b3212d47168d9a8467013c7a980d3235a07b411985d70bba4a1a119cf650466177a7b2c04f1ea6034c8d681ed1ec938b622e8e2c9ecb3d9411245df809e3d4c06991ad03da177c9434f9189fa143c5134f7993b618b44dd44ab88f612aa085d0df01ce042a7b6c05304492df62b08b7c9ecf3c8c27f4d7f9afe26ec2b18b829ecb182c5b14f5d8462445487e4f55812a44aa7a8c08b20a13d3606880e509713d2e8f386909e8f410c190405f80be0134a994f2f842247a26c3c1f711de04d448946178c2e361a795c47b26913c2e3678d2d0da12f06a20823c96bb3db448c4b5785ce3ae2085c10b097124b6a058b5d0a0a24b23a6cbaf20f6210a129c74d04a5252ea05894b16ae146c5e04ea3816618ec9b94e618402405a55cc37329c12ade21d85ea921b13340a0490989c219cc9f149078eda0382286c50d156e2ae4564450d920e24342868908956f146c2888ab69c4f19f47b2418b838e062a6e8cfa71eed07ae33d81ea9b8b0df481b87890cba499a3f4c6d10fbe15ac7d645f98bf218c43f44dbf8d1217dc3494d978c1649a26cacbb30c5a2dca070c7db0f1203841bd4d938b2e01ea070c0e10b0136160788d849b2308ec1904d8f847a46c415f829a9b1b18b45624d8b841e47926c4cb1d0c5a2c0a6c3c0051ddd361622a84750e7d360e1f580769b0315740b6812d1f3206523c5c37b0f121e2c3b6881922812bfe57f8563133d079e0f389609aff15842b489d49afb19d43a34b4985e2083c5a44d7b9616269c09a8aaa9af32ce43158b3c9a9b255c315895c9a4b0adc1598e709a430c943a349bd93ae2b9c5d689bd17d933d60b59150983b19c433b908698371a2c5aa400f8212003a60cc48321ed2dae1fb8b6a8887110caa6427d8c5e09f25f4c47b28f5288e0168a2297a718dc23841998ace06625e7c24523552ebe23e928a80fb114403e42df8cda0b7a118c47704612eae0de9004974703b4a294b97806e547a461c489118521c60b0887090d313a443442fd83520bf2501c42314050d0e0ce8342972702249b1418f8386063a5afc67f179d2d361f692dc96970beca594b498c5649ca3f6c62b0fd92cae3409126945319ec8994a23803a3d9a4f5c62f28dd27861a28f9a933b))) (q (q (ReplayFast.packedGroup 6 0x140c5964a278a1e13f45dd85f7144d018e2cd823d00c52cb65d385f71435285e5ca85f7142d2c1e5828503160d000e0018b3109fa2cb234ad18708d50a367ca94a4832f157c2b08b6e82eb147434a88210f1e207c3ef88170e6a206433d85631f5a161c81b837b08f203dc0dc82ad1f821c0481d86350136065c394828d1fc6066c08881749b9344d47f5495392a6143c49e4dc78c6253f26c5d1b1235a0a72451c6af1145040e081950a9acf4bac2498d548b931724a834d5589924ba26a7c55f0aca2842116c2f706ba0bfc116423b9ff65642116ca95121e4d5c116415b86320c6c11d815b211134ee34384c90cf134560b688d49a2710c402684e6846708cc2164d01942e140c50d4cff86e603a21b4c36906d603a218ec319063a0da486e4b4781624dca471c2f711c52c6626584e094f70bdc98288e3819241f2462c29d1eda0a82457c92509c922b61ee85e88e47122c21d45a58d1e16942f745fba396126c98045458aae15122d2c7230bf61a3c45788a7147228bc47a85630d1645d409688ad0b4a4de2457c7230bf625dc51787230bf628e447a85030d161a3c4368f27103e1f7c5bb8a37115e288434384c922b604a444091750cf20bbc8f848af8e4617ec51c88f50d1e140c39b9174914f504ca458bbe850318d4140466b85820b0c33547238e462f72450d247064120de11c85e68a83126c2a0472395ce1c8c5e1868b0a0622843228b1b103e47bc3ef812912ae20dc5d6915b16ee2f52450c34927d605ac0bf912317a91cde2af93a88c9f193c32680e88e472f7451e89d70ac6228457388a7206a2a540b589570a3a04b40ca87371f2e1c8c7e348a791420bdc0eb835d01922a52450cbdd13ae2c6c57382f117861a2c45048a38d562c62450d4db12ad202e28b880a90ef18ac46248378a2e3fc2416c78f209509ae0fd826a8ff70bdc0e581c720fa0c823f2d35706411da633e91c48ca70d7c1a291cb26023e4c48746038d0e3ce22a2c503106d0c16909854484eb0964311400584ea194c00288a516c226bc4958abb0c0604b4191836324f61cb40c685ed15f20d2c5388211060a16345b347518ac62d6a301c2751dba0d2c301470fa6ea1b3a30ac7e50ff6188a301c2750dae180c3148fae84eb185413a80050c0612a432986d5263217b45b08b5b135e1c3c2b18f091575194e0028b61135e2da45ad892b0a3a391c3294615800a12a457c8b6116b624ac4d78abb0ac60bc40968e470edd09d6591860304ea2d8429886d50e1e19f427b84a90c2a238c5ad470f8c523b7437ec3471f5d194e5ad856316d23f0c7154615800a26ba13ac4f7000a09d45b08b23135e1b5457c8b5b157628242b18d8b01c109d627b8fc32099099e343946708d1074e06a80e503a5001613a80050c06099c8b581cf1ec9099e13a800506be14c4133931726d6131e0e881cf1eb23d540bf955480130bc44f540058c2a001413a860300120d340e881cf1066131c854956108d650cc37e46158c0609d400281cf0c2a1324329461589ca180a004c00504ea1a9430a8275000a180c36b8009039e07441a686870d8a137cab0870f0e9f0d8c0c6429985321d3c22a84511b8d1d3e76a845d1b911c3e17e83850722540c98b8f55053618f230ac275000a131e1b1936a8713131c680845108ba33fa14ccdcb1dc6115c76b40098c0609d4002834d09ca1334264805b243a132c25894190dae1a1c362837709aa07440e7903f1d4251dc1c2838906ce50cc495816f0c2a1b2c31e826f05320a3c387874f0012057c6ef824b1be51d3e70c8e0d0496344a387c19104de02b414c828f0066077c3a8870f0013355468a8d4f1a7634fc0d780088e1f03d43878dfb1bde37cc6ff861f0e9d1d467108e191c4a38343a88e168c2b3e3430a93de8e1f043c01c807702be1c3a37ec3231acd194e1b19476800b09d40028653105a472ca9a90a908d5194e3018275000a50bc34386179d223ef202dcea10355001630182750ca6180ca5c86030ed204a413784b104ea0d3434386d70d8a18a441686730996137c37e82fd00b61b5c0e880050c231b44a0f86ce800b1b5c1c28367000a125c36594970c2d001636693f30c9a001202dc8a710ee22ac99d4005800a18447838f151baa016c78c482da862180a3b4d42f0c05194e1a686870dae29ea13ac2751645128e1a482f706da5034a44947684eb2d6c301868720a209d436a886316c2414c495449f8d023cd213ad05105fe2c8c1379051069212a45b08b69125619f455d8b5b0a3a127c227836d27d64fa47f5816b04aa2d647238b670aae39ec3298275115e415441691f708fe0aec3b4449f8cfa228445184a91de62d1c73d8561115e415441691f7055a128c24f81b91f81415e17b836d27d6491ca48505196462d8482886d50c061a1c57c8abb12562d6c8298f3d14e2084480b876d0f1240b450450538cfa1b542548ef3168e2d542b085050fea03822bfc5570afd41467e186fd209b14c430184e702522be45b491f31575412e9db8a809e5b3cb4577494b869e252a813d09905394086923925c956f19cc33b8ab69ecb0d7c36b940928c21b3a374d2530dd21912471c8e328aa558a00cc0191ec93d5600c8f549f8b00647e24d678032359a6ccc0191b31177e00c85de8e5b0064396492580322492785c0191e15220600c8880801f) (ReplayFast.packedGroup 6 0x156c2b489cc95fb557c31b8e5726e6014c00c953f016a035407f844d0fb926864c0856914e5267e4cf85690ab626824cfcafd0aba267a7fec7fd28b65252221c2f708863d727f9d1812036404a7f8ca8112960af48434481a242188c1cf8481246d3c863458503226112ee28c94ad09763c827f5c58926a93f3e8c384689acb3594a7743598d26205c40c87e706b13f1e04a809123813f0695f953f1acb087400c4bcd825235925cec58d1d524a724e9c62f203d1d4e4e98b9d0ab22f3215ad15d292a448415a87529f2b15844e64cf58c5e2952552cfad19ea4f42550caa10abe2a927c9d1870855391e3558e469f231aac33d93889e9318dc79ad29b2a4d3cae264942925d53c9e0968307049605a278ec20102524afa78cc8d3224a2172544c2d3151133f65408cfd12953c26210861a9de70a8c9b382a49dbb18bc76a413d827e04f48054ed58ac6407a524c6ab203d278e4f189f304162922758c62f14d9361e3168a6283ef361c0fb89409d570fcc6a943fb87f63922754c2010b1d395625f91549c8f18bc86a49b582d64f424d9c9b5136538c61f283a709c120f6076883c8303009c0c0466b857e19aa3fdc36b0ff538ae34094f68573367415c44ab81ee12aa12fc65704bd15fe281857e9a3b042468e4a23805e288a712c599289536960458da49c431a04a7a4e19866e3e4a70bc6ab2379032619180c886b319f41ac43c380760f0a16cc55f05b1313e1578f2a907b010c41e4b4d81e22d321c1c03d07050d5631b835489e319f4278425f8d62097a1c5c16507152c1e2088c4e922f1abc8f447ed8aca1fb22d5d4211ff9163e4a5949b22090ec61d8858f0b55145e58384fd0a2e245a6b3cf6308d12b0e0108b468297355422380e50296359a497cb131586407a405c80b203d17a6a8e85e887730ee41db892e915722ac80f4ba582be38c24e9cb9d17490dc61b88aeb0da1202e0cb86af0cae198435589a51612202c48d47d1832e407a2cec7d113a615a45c044cf8b2e51742248b7f092a17a21d7c59d07b6133c1d74e0d8d761af414e42ed91c2457446b429185220bb26ffc5bd0fe937ee9948bb29be718dc8b649b58aae26d24c8cdf3132215944c74df38ace15a455e4def947237562818a2e928f251c5ee4dbd9b7a270c2b18ba89b7b157c2b389d4977b2ef45d94d5795c6143c5684b7d80aa139a596c141003106061a3802f003a3ff47a48261030203a2564c6af0d5627f2508c673165a402a4a9d38b085d23f647e8952935751245648565158126a64d585670aca26a24b4cb7d1422158c4b4470981a60752243c4870e11274e3e889d296df05ac46a4b318c763eba50bca171376156c4e74a178ad217fe2ae8b7a8beb4b149408d570806358a2dec6af0d562c722d2c20914110e1e5b3862f14e1065e0cb85a50d1e21b42f685f5070e18e471485bd0b6a531410e8673201617fc1b18b6e8bff19cc2728063022a0c942d8c6d71bbd0e1e2d281970d1e36f42ff85b106c60dcc1ba91ad22323ee4192815d25ea0e1a2d8cdbd0d0a44647dc8a170d7616c46f98677070d285e6de9119166117fe34785a5032e17d46de8e290d8644642ff8dd506c60dd41b68677064a533c8248239043e0f340eb45ff9c524fc46de886d0bda446450b8dd5277e19dc2ff4dbd8bda44e46f785b906c619cc5b7c32500c613922fac5a51b7a18e45b785f49b7b16946de81970bea17b42cb868f1f724fd4808942e9b7b16949f285f494b71abc3558a5a94ff15942ad8a7e9b1b0d3c4044d7b8d161a2456b4d01a596430436646e9a36234022ffc5970d761b44367864d0af603440e584b706424f9c5bf446d9af60c1a1bcc0ab08d9065e37485a50bda065c2ff836d0402165c2da944b0c5219ec791837915521cdc3fa8bef902e4ad456c45ff8bfe1ba2515cf47239517fe2d28597032e1a3c43685ed1e4614b42ff8a170b6928a6090831a942f1aec31c86d122323ee410f8f5d04723d1a2ffc5a50b2e16fc43685ed0042014c10e804f0b6a512c35d86c30da21b3ca70864d225a4fa42ff89ad086117fe2d285a309620f842ff8ea91b7a3ac47d28eaa915f363457745f78d162b1a1bccf230e6e2caa0cbcdfb06c6169445785ed284e549c1a885f717de285c0cb8b2b14521e3c1bc824d1442290c35593af16be28aa6fdc8af0bda37bc2d24df38e1e377c0718af09bdf549c2dc85bd0cea1aec38786d11bbe038c0739247215e15ea6efc70f0d9e0b3419045f7940a17dc59d4bef971617dc4474b8b97de18b45c54289827a04fc1444dd58b2e17b489c85b51caa0e1a6a7c5ed0c6e3f3ca93813d16611d1e4ae862f12051cde39b944317511cde2af94448bff1cdc2ff8b6715f2096453847379fe627ba374ca170e6e1ba20e4d44b1f9e018e33a86730d0a1d1c08a815d01c6072403146e9947227d447a8a210dd228ba513c02f00423ee431c8a269a0308f415f829c97c3041c174495b857e43d239bc5f712b62bb45d8873717c12eee51c855f14412d9678e89ee8beb17d450485f716c917d62ff85f514812e9e7c88d0096ff08cc2dc48afa7ca16921c3c68510da22ba1bfc37f070d2dbe2cb85ed0b692cc62f68b450d0a21b42da8673115d2cb609e84e4944f21b42f6900b0b69065e51381970abe15842fb8a0a944f2cb46a785650bee2dfa50bca27142e)) (q (ReplayFast.packedGroup 6 0x24fc79381748bff3de46c494dd1269138e5bc867b0d2e407c2ff881680c713dc003868f0c5216ec33984e3064a018a3b1c6ab20e51cf63168b67295a2f8a310c8db248e1882312cb271b0e29aa2ffc5ff1365188619282de83870d1c1b68fdb27d101060cb81c31362365402086ab176514ce35786ab1611070e0cb8f232732070c29986210d562d7a310caef20f2276a299ca490a6516e63448bc68a672bbc83c89c887ef12fc71541c38d6a070a0ffc1450d56244462140418e8a1a2c3448ad7138e41dc5ca4007800e08bc02083f720fa0d8c1fb93e10082065c34282ff0dae4c048e585fb19fe3c04387863f0af6036416684c9203645ac8ad813d03fe13dc09490ff05de1a5c2aa881708661db43fe830315de1894310859114a104f6339813d09c90fde1b18041032e1b5c8e585fb0ad607042bd8a232086377c17787370d1e3d9c34b881f0fbe16044aa8ba9177e4c3c57143d79e464f8417f892e80830d8c02042df8ce635f205dc6d7239617ec67f857a8083001c020822f0dae4c048e585fb19fe1c3c164890f029615ea020cf231362001c02085970c16365c2db862901762a2a020d3010bf641743284007a81601042cb807b000d070e6ca88af20f2508c4774007800e46cc8044041800e1b5c1b1930105864dd2003c0070b2e01ec020800705be0bfc3478597032e1a1414481c304d614c4273813f200d0a269f0828885bf001c9f080410d1e19ec98091cb0bf60d940e8856b0a660bfc0e78f551c9203a46d58897115221aa020c0070b2e01ec00385970d0a0d8c98091cb008205c493485d7063e2d2c8214041817617ec020814b17c90a268e788971155010605d83770d1e1b5c780853307ae0102135c2f91045070e7c782690e0e09ac0738ab681770bdc1ae890f152a3e3c0e18320800f1a3c00382df0dae0d8c38780d90c3216e4339828909c9001e3479089032e1a3c30c86d706c64c0438780d3059a0b2405d8085000e2a9c4f7414b8296456a16fc68f05be186492d42df832e1a3c29984b127c2186467685b905be0fdc5a1901e8433528c821831e808305140cb85a31b5623a40008de31be237dc02081e3055203bc16d87650ec61cf47fb821923e640ba844c63926d141fe17f8aa914962b8ca7e8ac4a0fb18e483e46038dae180a83ed5372ad22a4251ac6ab146929de53b85610aae29d283dca390ac2284a548c07b027a53ba52dc2ff14b64f8433d8a9123aa29f253bca8d1fc629da83cc13523a64c9c3485077826a07aa83ac50f1da941ce6bf901e9ee318e43428f7093272b540b68992829707e40a5506d9ede54e4724502795a247745704f9590323f8c40b86ab2a9e3e543fa45ff96f217fc3fa4237a36208dc81347e58fca492257fd1b1289d16e630c85b88aeb06dc2ba49a393462bfa580cb0114b9419e8e485db20a717d405cc42d0009016e5cd805b00a602e25a0d4731521035e5a08a468123035c04a80cd01b2036c90b8f530121397e7a8847090bf397c521409190da024442f41ff83fe19e27cdc0950122033406c955290bf001c553885e99ff038c1ba870e9517065c40541ff83fe1e1a285c50b151532ae1ba8cfe9917414c0024a3ba1263cc41504a319bde23dc5188505147525f64bf89831f1625f2608ccab182209146454b419f362d02456c64d1159185630a929c97370f345cd429180a60a42507ca0f28f12bf657e8a3c83f707ec13643658dae0d94a705063825224023f6c4bf09f21fb2760c63116e52bf63188a129203456c57e48ff93de18d4509450b91fe24042858a86941f155c2b08a0e9ac3240c31a893497cb1b5c1c28f590da127764ee856317c92dae7608d6116d52a4e5f9862b17d9262e4c5856315253e9e912846e9f270b449c84f15a9ca1942783c31b20861b4258fc6af0d562c7a780c70704521b3a0bcc57902f13bee5ee863117053be62e2892a9deb4dcc0288065016a11a406a934c858b00ec1624d4b885e352c0024ee18cb2382a6cec58b0b95341e7c9846894db2c5c2af8b0a924729b43198b388bd34ccc2f444b59a0e0e240af84b49243248c49089288cbf195c32f48e7a70211ba2efcd9d0bbe154205cc05b017203447da43f787ee4f0c7708f0507ea3bea1fbcfa711ce3c041fb8ef89dc310041f78f0c9cf324d431889569c1719f49c24e01920618cc4ab4d759d9e3a6411f8e6c974b382c5d28d749a57090474a440f8a7635aa206c40f1a56104c203840d1ab5352ea5392ab2562352a6b0c40507f23afa683d41b28763802682cd05047e341a207cd2b081e10242008d70881f35842078f049cbf18ac51e4e2f9ca635c477a8ecf1c1238bc84e8e989ca728e42508a129c3b165c0314d2b9a56387420184051ae938766b6840b1e2917162e289549abb0b1c30d45c5894224d22e1ce8702c638422e0c5c10b86171477045c19d0217047464d2b9e0e3c042088d5c937f26fc93a8d2b048a397a4dfce79137e394a70ace15048a387270acdeb02be3852830d0ed20d53ad675a8eb307e634fa82ec0d301c60752829c3e1019d35ce82e81d496d735041f68d428beb17d45b54d3d9ae635a430f8d3c9a974aac9504887910e352c9488d50a0a318dc7d7504d8962033a825d0bf233e4f7a6a5ced31a9540ee7318d5104823a1280dc13f22b52846aaf8a1095fb2bf495f49cd8ac2) (q (ReplayFast.packedGroup 6 0xbe4783470986c633fc384870e81930bdc1ae80c9152926860fc8e568bf717ec2bd91ca932b15e48e549938282456a4c8cbe70ac22e4248dc6af0d56246a4c7c6730cee54ba4c6c2f7068e4e5c1b6870e80cb014c032497f95ca2b6c569418186d20602479c21111e525e617c802d1f660f0a4b8cae315562b643578f2092db0db453d49698b46278a49fd5451ff124f690e853d12670414238402584c60092497c6711e792436270890d09cd24a635e9410924303b438248e3899223562bb94d891534dc47da45418dae0d341af940d272e50242a086ce89b315dc26c486ba6ca4dca411c421251d1d8e7378e9b047e3b4232fd3ab15a1196e01893468cb307bc13645f9844202422fbc99b0ace2b422dccfbd08d516a64c6825912f115a69958be312762eca297c20f12e9137626e85570aba275226ecbd10ac6273a12fc65304bd0d6611b8359136e065c2dc8ae713ae07ac096895686b313741ac85b90ad239ec4b48e7b032e07ac094915b16f214ba2b4c359158914be0cb87450d16283226ec359032e26c429784dd0d5618ac713901f1cf607ac26b8a0a89bb13744dc452f931e2af45778ac10d5618ac83a44dd96e224ec5c043bb826a0c1c2d484dc86b318c41ac85610ad2265473d897086b30d642fb836d05ee18c40cb83bb1cf607ac094915b0a5e17e4924816b0cb24c8c8918a348cb318c40cb81eb0252456c32c86ad0d562eda32cc631032e07ac094915b1cf619ec3a288270cb63e745168f29144917e63188197294239ec411452f8c62065ca508e7b06da0bdc33d8b6d0a5e1d14924865b0d162f445b78a2c8a5f2a1c546868b1bb90eee318819715de1aac3a2868b15b10d664d8852f032e18c473d83590776287c35585f88a5f264431881970a5e0d622fbc1970bee196432f89a3139a45ac27b950523e5197e32c85f70c62065c33d8e7b03d604a48ad8b130e8a196c3458a2d13f225b468a8a248cb326c42fb81970c6239ec1ac83bb0a6622a22fbc19715de2aa42fb89950c62065c33d8745203e196c34584f722d62a8c56a899311a917de31889911c4e1d141dd85f68bf3065c45445198a6a3d121acc67b06b2196432b91c4876f146431885f9076e197a329c86b15cd18f6499893d076a24a21dcc3b9124115964d085650ace25fa0f5c1eb0cae198c95944cf869e39a2135c59f04d5099e69d8266898f182c267415b85f6056a243c49b098d0c162ae830487af0aec24343c386c628aa171c65315290ade02882b68173102c1e14091832e1d8c0e78237032e1d8c980809101720f5c171834d239618f42fd857a8c7b15e48ed8fd887af4c0416191cb032e1a3c174863d1ee6180c98086d71e72238c2968f670bae33aa05cd301012217ec0ab4091846e065c3b185fb23964c041a681d1039e3d5404883651c9203a414d863d0c064782048c237032e1d8c0e891cb2602073c7aa85fb0d1e184c04880e9059a0f5c14d80ad033e06a48498aa71eb24c041b181d10bf6073c07482cd096e472c5118a2b208619dc7ae8e2f0aaa0e9405c43d7832e18f430183d711c70d8c36b8a231e7219c4515409180360242454cba7203d1d8e11b876311522bf44b488df15921d143458a2e91bf17ec8e5930106c60d2c36b8f75121e0bdc54a87fb04c2440c170906d26ea0a9435f88aba166052a454c23711524bc473d91cb0ad62b8c4cd8865122522a63b18237136e22a445588df0cae251c80f48df91461d12455cefb239615ac4eb88651cf122a62fd91cb26020d8c1a586d71eea243c17b8a950ff60b841308f55220641b49ba8101054a1afc8e490b3154d22862c68e2090d718c45624763846e1d8c53c886b1cf6225ea5089ee90d726544fa8a7914aa082c12f482393d2279c4f686ab1e411d8e11b8763147a08dc53c89b715ce2c6c48b8209152d1d8e8e593010d1e0d144878a951c321a1c47e814511d614b462046e98b1a18ac3ec4621a53a2e322dcc23725e1097e12f8ee10e8914be1dd8ad0846f01046c98041045e502c020852f032e1a5c40b876d1032165c3478007064a16e49f08237008214bc117868f297116e617b836d11c654c2297c041045e1d5c3478007064a4f840cb852f19721cdc80f43199ca62822151c349279505d653f8a730ab229d203dc34927d101060208175069e18e4003868f0b7201ec03186750b360c9418c8373297a0a8c14e80a705d516e60ba80070d1e167619281c282eb229c0ba42898412396a0bac17527c2010417f819705121a5c09e881710321db411b8697102e1db433d915b1a7604a4177830320fd05d67918041032e1a5c40c82ff02ea4f8452d8737203e2cac1048ac8846f2c4c11b44e39ee63d5211bc67b203e2c4455f8a77296a283a0bac9ab14962aa480f414b85ee228419e4063846e1ba2020c041029613dc8b5814b09c6018c0cb8d7f02e9138e35686ab26fa2db20bac7450d1616e20a5c0630082065c34b84e3029605d2271c1970d2e018c02080070d1e16740bac17509c5167617b86850c4234ea0bac67b02ea1d8c577859d0e7b50148ad45ff8b7a407a0bac8191f2a3f8c5ec40638082018c35a86290082001c0cb8697102e1cd49f088af17161a242dd867502ea17fc1b6924929de05ac09481951ef105d634b881f0fbe1c9440b876d0c5a1cf47bc8be3167a237c470895d07d6) (ReplayFast.packedGroup 6 0x4247428e491b6204046988479106203ac811880693f7042444e8e84858b34c493082c51c9d276e0838e74939b2f3c5cb49b981f636c24dbc26f04ee09cc727912d1ce1227622e8e7e90630424742883107d6035473f83e1080a008403f8d30906304247428e8107da39fa3a9c89d1ce11cde7fa8de68cbf38cc9238e108abf311c362432b8d061b5443140c79f7244642694069937236f4034826f05fe031a108cf4726d5031e5368bbb0abe031c0348bc7136d031e39b8bbb0422031c418954b137108460978dbc818f26e406389db1b7a1a141a686d9214a1cda063c8311b7a0d34063916f13b5031e4ed8069042209bc6de82ff14da0bc42af8259018e0d4419540c7818e0b441918170818f0bc40348211018e09f22afcbb30abe2f8a034ca8113f601a44e6873716822aec32f875293f72d0439b89cd1b7a51f498089fb0722208a4fdc34d23c21d3a4e6c9cd0e6d27560d58255225d273654089fb13aa27324fdc9cd13f62d0232fc6b50cbd27ee591855f0d6a2b4473d8bba939b2a045f38b41139a27ec4db49cd964636f435a94150cbf197c73d89cc93f72d0459186b515f22a8473d89fa95f32a045a08b231b7a2be435a8ae31cf655bc416c2f10d2e4a244168820964736f4267883095f3065c4ed4a8195022d02564c69f1d8d2a066de8a350e6d239e59381da90632eb42af8bdc90472a044189204899f2aec9179105099e11349478abb2abe3474a4f8ac8899f2aec88280b30c7200bc0108e2507564a3ca1e88e703b6208c071923f099d2b265c08cfc95771a147484a998f1e1cec1be8f93033520b6100882c95233d449474a718d021aac70b86670edd295e34091ba9417033c00249e39d2a3b2c1228d6c936b175c16691ac919713042ac92b5102e1eec3e78bcd119526be33e8a0a9257023486648a5a016512a2d2d5170b4a54549e68a568b4b28fca8a8a98870f3d2411b412f869a1a1436b90a4800f04bc5b48197025e2da455d892b15f2001c10090170eea208460d8692800f24ac57c812f000e2c8c55d8005070e26bc5b488a5046e26d42d28a910eae1a5c4168820936b08dc178928909ee24243ab45a594e2169455d492b870e26bc0978b69282a2d641a493eb02d62d6c8918b54800f00140978b690d0a0e1c4d7834d0dae42940038201157622944958af9202e1dd4410940b0d2d24ae17b85408ea34f8c11b4387957606440978b69070e0d641008751125604b4a0593d48e8b1adc9d687448ea304bc0cb8b68870f04bc5b48197070e2d3c2b389e2870f04bc5b481970cd22d840c8890102520e1c0978b690ea207aa1c3c66916c206440978b69114a0e1c0cb89b5120254fc0948a4909c213dc9ea8a0984023d224f1c75720f126d60978b690d6a2d3c09a875726a519a62d18004825f2aec0978af901922c8c4958b5b025e2be4334812d094626ba334c6d5025e2be40028a0909522d3c33483070ee61db439c8789159232e44f689b5135d19a617b836d000a08041048a71068e364c89444a98abe04cc28880e1059f1db43dd8668825f1b544528abb05e22d6c097892b143612a45918b4f0abe0b3a097c92b135e2d6c2548b4f025e2aec3e08b5489532aec5ad84a90d02278c67f89af0ac604b47bb8775070e1ada67fc9e314e20bc44528a0927f21db43c48a1b205a2c8a50dc3231435278e4f18ced800a32e636a8fe693c72d6c4d7812d1f523ddc5ac87730e721f7c26489e3135d2f963dd876d2a220eee2b383ba8cd30c0c33493b4978f0b4c5ca4bbf840247925dbc2f715fe052a5d3d17906f92e56104827d214652d253cca79167123c6478895697172a3c1698a369703087410d803296f3043c9634ab188a225941cf914a94d30b34a85830b216527ce02e808f08fa3ffa425c3ed0df61e5c7fd839d04560f042df884a92d325a44f98ab1041229a25b8c6090b6d2dbe7f48f2c84d30bfc1344b6da8ce42025b5c2ff298d2d9e281938296bf05ac5cd4b438d023e1259ec5d5233d2cde23a845110511c2e1f6870a866b0cd48c14ae58f224b9256bc7170f3a13bc2418e4d259123ee56b8ae511f52c9e0df81c126d52b96169890295b72a141698b2e95af0b4c48f4ad5a1da3402569c505145d0a4e14982e695132a245994ac9a05a29c2560c0e720d12afe815874a888b48942224aa3a45e4d3a160c2c1262d2a3635e81ab0376490a48ac3630432472a020d2bf0081241648a89049517137c2154a879d02120c7444a7f8c121a8a53cca3d05a62a5a53bc26304d529d629386a494e73c549ef4a6ba96e52bc98b4a5ba36252dc19d4a518c1e49ea2cdc6390b36086c2dd4a498ce64cf43c34a358d0628d2514ca290cf128d636a8f3c9467359c5b54a2da30e546c2344a2b829a0c6a384c6d714361c22512cfad13bd286e1a6874e941f132434393bf27dd28367588b3c844f4ef41134a0b8cfe1a0456549f982d627b61a393ea93d319f46e349e3a2d613dc55249db97ce27562af8bb4939b273450d8559146527362ab94808ed3083c8e84665a2c619943b449c786961d3a4dcd47f15c526de59b855f165d26ce1698a548417082c7ee89ee8417082c10889f491f341247dd91ad0636038c0ae48f38cee1382473c8e7096118ce31989ee8ba7174ca7c41038d06040c18f48f191e623c410788f8935707e47f649a3805a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x96c740839d04d20a1c698803d03aa5502143c0cd201909a673f845d05fa36c212dce7f04b611449c58e8284b7005449a4217aa8211441cf81d480fb008c03e8e8483ab49c4376407d802a3be2011c0cd00fa39fc01190b5096652c424781d527be14c20eace891d023a1c1f784e916a9008e0118e7f03aa01f421085271d163a0c00a8197126e257c22b84351b62254489f857722d1075603e8161819a054624484b6812b13ec291407d80fa0254740848b16320334270867307d241ac74585e510da4bd4853932e829f2464719409580fa0252093d5491745025674380151cfe45ac7ad834320823a247198e1109d62d74434407d889e135400a8a031a6239fc01e807d1d02480c7fc879b0dea2e8c03a8db101e60a5473a407d882a122c9a7402398fa263c2704015824e34c404a807d1b62049c69880ed00ae022400a8e85019a008c0ea8f43035a06fc0de8e891cfa38440a783eb084210547458e81150e39fc277839d07a23fec3d38fff0dea0ab46928b971cea096c691414f819a005474280231e9a0752011c0151d0a01f46d881271a6200dc07680cd0322053c55184b90962039c239848b0912123c2278e811d063a3404f83a10df61bdc7fd8791004610e4745920104d22aec6ae414f802a3a1473f84151d020e742108e8b07d6064403e8db1024e34c40a789cd1cea245455f414f80fa36c40938d31006e03b400a8e85019a1bac376879d0df245f404f8e8d089e123c25b4127802a3a1487c81272052379a093c1291d0e05847088f57019a06f4935807d248e06aa03ec0151d0a049c0d48de700fa34c40af8e11122a2eaa03ec1270352379c00a8e85019a4874211842509ce3a1c0b08e11037a01f2093c0cd03aa424c6988057002a3a1473f81ad037607040df81bd1c663a2473e8e110116057c6f3829505fa39d4227846301e60ab4741839f08fe1c0c1e74015802a424c066812703aa06f470881d7002a31f4698815f1bce185c17e4127802a03340d48de7024e34c40af8e11037a24540ed4127a126005600a8e7e81b301c400340d18822001a04ace870b8605948208de680fb076c79186a909fd007e0789023013d0056066801507d610140428d30802b36c422e849d002a034400f80d9219e0254812401f9a62015c867801f157e0e3c1cb826f21fa1bdc73e85db18fa01f469282870d8901f673e80f101121ea40da81b10cbd007e8678e7d0bb634c402b80f1011203340a7819121761bdc3c882e920be0a9c15e82c30f52007c7388e8d036a06c4744807d1c2238cc741811d024d053e0668d72812b39f40498095012e555c7198e7108d60ca444640d1802a34c46d88e75029e1e5c00a8d311cea36c4068814f88ba1bec3db8807255a2fa413782731c9e1d4c74640d19cea34c402b845d008602247fd86ef172e27348859261049603446f3805502a2085c740904100ae38442e1841b029e313c59e8e8c829f053c5aa42179bce0e7423b83d31ff208c41e0868d09aa162c0a190410b5a067470887f11c6606bc6278d9c82a3379c02b802f021a045408b8e110b8638cc0d78c4f1d1a20ec740839d08ee0f4c7fc823107821a342c98d9d0b5a1fc2068cc7d02ca057c7438e1102a23a0420d80d1207e00bc0908f6907c905461ce83c10b464bec81f40159b621174021833900360074027804d1c9e379c3038e8b0b4e03e40a88e752a324ab410b86fb002a53fa0a8c45d008617040a88e810f2e10741e384d71d0d054637d90bb0322064c0a88e328b83117402183c9073a3e941e085c10f2634b43ce8e89046213bc81f8e108c0f03340428427083e3a1c9708e808bb711ec23c8e8d1a5a3a2219cc0cd1ea50b1622e8704823f424c6d840f9810a0336066889c81a3047c81f40cd9cfe033406a80d31e2239d40688e491b62040469880f90cee20c40848e8501d631f422e82c51c660ce486d8bdf032609bc13b8de71c9e046402a892521220e6c2d1927e86730b1471980d101a603547248db102123a1422e8089020234c402b80cd1e2239d407c8675106231f45788e1102be06bc6f38c4f1d1a1b2c73e82ad067209bc13b82731c9e39c45b58f7e86730424742845d1062022402b8c4f1d1a03e4068867518fa2bc47088037100e2d346c286fb1d023a0c37791870baa2732162c0d101a603547248db102123a1422e80cd1e2239d40808d31058a201c37b87911ee6191c29a8338858b03e433a867701a631f4137827305890ce69728e82858b0ce473840f981f226e2158d0c10baa10c207cc1011a6203e474380d1056227ec06680d5113a034c7888e75020234c441889b717bd0ac62e181650e6d03e608080fb1b62042474280f91d02227406a80d3019a34c478882b1058a04247428477106203ac81180cd01aa034c7888e75006e03ac403809f04de09cc0c88e7103ae1c748ce42c59cea393c162903325590ac607d89fb1b6103f6216800681f320c40848e8501aa31f473f8a811d16176c6d880f901fa34c46f68e7522161bcc15887f71d06461c2df81970c0d176e4ed889d1cfe0424742845d18fa0354540883105a2001c20e8d311bda29b47ac82b108f63a0c74691870a8e176a540c41b087529b641881091d0a03ac8c589cc913b034406980d502123a147448e491b62227406880d301aa39246d881071cea26dc06880d301aa) (ReplayFast.packedGroup 6 0x2d40c880151d0e42b438986f12a8234c4023840109ae1c543cd880f1d020f1c72785a71d16107c07c411d8016379c74384d7008e100400a804b00a634c472795410dda1e547e483c713ca4bf2060c0c10042511a060ce7f0446124c0058de7017e38cc08881491b623a1c00a80cd18fa02dc0c890ad0e1a1c9c22488db0a6a05cc0d781b11c220c5473e40bf817e3a240608191046103060a78e851d0e02fc7448e7f0016379c00a80c11c22043c856870d0f3a21848328e80818302fc74481c70a96124c04b80cd023a063c1b49438817f05246d8819f017e3a1c0058de71cfe139c26b89c2817f05246d88433029e3a140b0804b1d0e15f423c80970016379c06681912212113c73f804709ae100405f84a70f6e3fec38d879710d221c41df8e811c220e6c24891071eba0c7205fc14f1d0a3a1c0a48db1032210cc0b091091cfe10040058de7008e113c373857d08f205ac00a80c1017e03dc73a8f57050a2b3c7088e711c9e13ac0f18575098a0c120b0cd3101ea06920a7c0cd029236c42318489029e05240cf8db082933a1c0058de702c234c407681cb1c66064c0a441cb886605840e586471d1105860ee83a51e8207742488e870016379c74280130322064c7198f571c2205848328e8882c303c423c84eb02c107760ee80f8846b42a474441dd9d023a1c0058de7002a0fac0ee84251cfe3a2c26b82351d1213a443487a30f92065c29142359a3a1aa42738197128507767408e870016379c00a8e85002603c40c881931c663d5c70886471d1215f40ee42318a960ccc0178f6083bb11dc56b9044839734c407681a59d0e3a0c0058de71a6200e400a81a5046a3a120d2ce871a62033424484b70912002c6f38039002a033463e844f08c611846d88e7f081201d40a186eb0322064c3c087171c6621c47e2932d1c220a9c1bb8381220e39f419381b906ad0266204800680273a1404c80151cfe004c1f583ed1d023d8c23585c480273a1473f801521b634c40058de7007e0694743801309aa007c740841d0a5504e60058de7021e044432f4013a1761bec38880f1007e0b140098138834b42ec37d871101e2135c85680130589007e23b845d07da007a0b0c0890016379c00a80cd021e06dc7f282a71f8905460058de71c66064c6988015019a39fc86d81511d09053e05b8021088d05261c58e7e824f002c6f38111002a39fc43494592159031620e808480fb19ac0cb8ded11ed008eaa0905b166d002e00a80cd18fa008c1f5807d1cfe002c1188191024e113c2318db10086050c6988a03084a10644028e871d163a04708839d09da031404f86fb0dee3fec38d8ad722fa24647448e8d1c6606943638b98818b008c03e801507d608c40c88127089e002c2318db11cfe010c0a18d3108323a045018e87019a201470884ed018a49143d1819d1ed6053a0a1cba301da435a093c07d02c2002a006cd5712fd002e73f807d00460fac00580cd1d06003408a88051a62049c74384211d1605240a1805100aa0af46d841499cfe033400688051a6200f4741802307d600540c881491b622e8c076845721ad0526006811520863a247418015034638cc2a9853b129d049e0938db1001600340a4812704b5052608a8148824f049c74580cd0016003440280231a6239fc741839f07d6005441e80ed08ae064493f85a71c9e01540ee4127819a00344028d311cfe3a0c1cf807d00460fac00a84171d0211f41348db11746115c09386eb09d21e447448437091a072c87842698352014400581dd001b3a0c03e802307d600540668e11050e108420b84251d0e3a0469884ed04d2049c4218db10f460b947b5844f12321d34719853503760032143c295050e3a1a15ece4f1b5e169c93e429580163e34296428789ee002c3538f6684e734c400a8079174637b46d78acf1b6109a673f8015032220f412dc1a91b61054e3ce871707a2004c0a9407d9d0a39fc03e90291a6101f60058145002a06440d4807c8463002c0a2407da1b636c2011c02300161d5474340238a56002e1348d3100463a140058e8700fa08c47408e7f22d6075400a95410dea1ee459b825a84d301f406694e28463002c74380231d0a0fd4003807d80163a1c0118e8509aa0fac03e8e7f22d60a1c740826904e608c46d84287802a107c69895410dea1ee40ea8b371d06461c7a285d5089e3a3423d88288463002c8b58e7f00fa0fac74380231d0a135400a82311d02107c69895410de21f240ea8520846339fc1f5800b1d0e008c74284d5002a0f24118842b0f461f24290857d1d1207040d48dc284e708c4021845d127d08d623c857d138901f6005802300fa08d2134c4e909da3a248238e10846b3a1c74280151cfe45ac2148f451d06114449881d58afa3e1c744407d9d1621b40058e87004600542708df31a261e1c73f84310d4e08d4947850b00fa393c79881ef1cea39c413982b71b6101f62d389471209002e0118e8509aa033426f8e7f00fa0754227800b201a34c2005c00b002a31f407a803d2a821bb437a87950f723fe41df83c71d020e6c1cf841b1d063a2c04b90150b4e3a3472790ef124901f6134844f00f909a60118e851cfe002c26a8015019a538c698803d2a821bb43ca8ff9077e3a041cf825b9ec63a0a005c0cd07da1014740800b1a61075673f80231d0a135400a807d07d6)) (q (ReplayFast.packedGroup 6 0x4bc30985ef0d9e0b340ab8aa71ea6406c2968f670ec5002646a817929a203a436b836729c2008c09780090bde18ec3148a3d1462082c5b74023a9a2286a004c63b0d7e04bc36b85ef13e2291451f89f710c600245004015825e0d3436b8221016618ec8828f3f125e11040bc854105c2196415040138dae0b341b19374801739fc0228e8700460fac0058de7007e34c401c801300fa3a0c00a8c7d09ae085c742848b082e011c3768ba300f209cc6d88ded08ce439a023c00b1bce011474384d7002a00fc698807d1d060e7c009802300720fac10b8e85082e3a2c05c8e4f019a1e547e483bf089e115c6d88b250322067c05f90ac808b008c1f5803f1a62004c03e8e83002a105474280951cfd008e0228e850046033425c404580fa3a0c73f839f007e34c400a80f5080a1144334927e804739fc01f8d31002601f474180150916125c7428e89080a55040118b550dd615b4572403f808a3a1c01f8e85002601f4741800b1bce005473f8047073e100422884d7077e48e43cc85350f9203e420f8e8b032e0754292404580260334062403fa1f2004c20c848b007e38440de90c2807f3a1c73f80130832033429e8e4f016e002c6f3810f00b201f4741839f008e023c02286df0e3200fa022c07d1d060e7c22b800b1bce135c023804b078a043c00a820702760114386404b8016379c3c980458e2e00fe43882348027245400981bd019a076a009ce81019a384405a803f09de13b47448e871e8606448498db121f2004a01fc0b50096002c6f38e11021e01f47418e81074211f402e808f0186210c08887190f561be45d784390a6a0114744853b1c66024c0c8819f1b6200fc04f80ef01461b7c73a826f03be095ca078e70812706ec1f5903903110116740807d1d06384402581110e321eac5d785350e3e1e1437c8729019a07040228f551ce2024c09386cb1cfa047471981890316007401783450b5504761598377035e0ca41ab40938322024c08e8e32812706440058de70126067c6968db11cea00fc077809e823b07040668f551ce2002c6f3810f218e1b2c73e40459d0201f474183a108fa384402580c307b2044438c87ab087216445d7871f0f0a210c1f580b50016379c087805d011e033463d8c7f1d1a480432185c70c3a14f472780450dbe079408e85371c65049e0e080cd03b1047602e807d1d06023c0058de7021e0e8402286df03be07043d58baf0a6a0fac066811d1cfa06d409381d90016379c0228fc90df200540c8819f026e36c410280a2824f0ddc1ab832723863a8208ec33729790446708800b1bce00540aa40c38016379c00a87a31ed6055205ac00b1bce34c401c804b1c22043c03e8e831d020e8423e80151cfe480c05a80c31d1213b474381111d0a3d6c29a8baf0f5a3fec377879728e201e41e085f30b463a2c2108004822301f47418015012b550407a80948097002c6f38e11021e01f47418e8108fa0054066844f02223a1473f84571b62012c90180b51d12123425b40c3808e43143d187a71ed61bd406194be8097002c6f3810f00fa3a0c23e8015009644244938f5f032238cc74381af07de13b485681530e19044603e8e8308a239fa060d1e3086d02fe0888e32816f48746d840958dea1ee44b2407d819a02dc6d8807d0912118c25b407d9cfe025404b8015019a3a1405f8d3101ea04e40608e810922461c7b1841b1d1601f4708811d01d206b47e6411f8a6a113208ec0cd002a025c04a8e85017e03047408491230e3d8c20d8e8b00fa384473f8d312a821bbc0718e851a6203d402b80cd023e39f40da811d0bb63c7cac88e70823b005408e411f802a3bfc08ecded11e901f67db807d105e239a060c0151cfe02fc69895410dea1ee437780f500ae02dc6d880cd0182384481f9247037a0074719808b023a06cc0d88e891cfa0dcc0fa411d88ee39fc04b80cd1ffe0a9c07484951d1a24ac1578e710e1639d422791a8818311dc09c80151cfe02fc69895410dd61c5c37780f500ae03349648e890c8e07d471982a7011606bc7ff40bf823e02de04a800b1bce02dc7198193002643e405f83eb1ec6480a05fc00b012a379c05b8e330326004c87c8d311cfe011c00a8143089e054205bc0891cfe02540058de7002a491c708810f0c8e3a240db80b70eb20a9c05f8e81150e4b2427787211fca1e9c07680ef218a34c473a83f125b63a2a05fd161012902de04a92471c22191c74481b70016379c0878059011239fc0238015019a3a1400980f1032202dc23c8e8109223d8c7e283eb083a106c1538fbf04e502de1f68477016b4b2427787210f4e431204ace7f016e064404a80bf1c6602d4744800b1bce04440a48db11d0e005485680c10e1902de0a48db1012a012c05a8e891d0e002c6f38015019a02dc2318e851cfe10042be84d7023a14842758f571c2104760058de70f8e030638b88710181025605a8e89017e38cc0a48db11d0e10cc69881a502c203cc7428e7508c639941488e8107fa02540c88126812b13a40058de7002a0d6473f84d7012a21a2060cfd11c2102d606081491b6202d405980cd1e8502d60058de71d0e05246d880c11cfe135c02384631d0a1004273844f017e38cc0888015019a047405a8191215a1c543cd83c70b46088400581491b6203042738e7f019a379c05f8e330222113c2318e85023a) (ReplayFast.packedGroup 6 0x221c0034111833e0fea05cc52701722f6a087c34720ad02e605c84f70a4e2f2c077c55726f502e62938be6808301042938960808313dc4aa89490d16043c4ab81970d22205c40f87350fbe010447780b9129e1324077915a81731a2c34888170f9e1ab405c857f1e3624d42298ed48083010427b894912aa043c4ab819710920d2409e89130ea20804a648849027a1d448ad84e51cae253c26680b922462e045af410f89ee25243458955032e1a4440b87fd0f9e1f9c02083eb09aa043c4878a9512ba09540b5920b253a40c40248201129e1204a3e844f06b1043e27b89490d1625540cb8691103e1f7c0208327108a211c48f810f11de158c7d68587206e44ec2b7857101ee0ab43c1410f89ee25243458955032e1a4440b87fd0fce168c4898d4d2942240c4ae86ab173a4c8c49a404192921a2c27b804112ae043c8a34041923a252434584f7032e244c7a5883f040204a41178040821f24744a4868b09ee065c34b881512ba1634710891281f34eec1b682f7251a048410840b78c121a82014d24701a60b2405b401b8052006c8f6821e819b19dc26688f88197090c67c40c59b5a36dc1208d0281870bdc3f240bf8c6a203205bc369277102d62b3907881270984548400395de1aac00188af0185000e0498ad126b2065c57780b70d0a024c05a899b0bee02fc67a8ae300063a440518ab2817f2bbc35587d0816b2b6457780b5032e1aac0498ad10d160b6457140b781262b4433d887f11062b9c56c84fd097e1a2c95a8817102a1f9c3dd87fd00e62b140cb80b70a6a03145779321017e1aac2c6929d173a0ef41d986e114aa0bfc0f28aab04b209d417a94750c4d031656c809315a213f495a88170f76266c8fc8912816f2b9c56c809315a213f495a88170f7601cc5628ae1204e1ab42ac91f514aa232c0fb409381262b145718561016e0d641008197018a097c57340c5812602dc1ac899b15c62214062821b13ea292406580072a022bb46df8817103e1cd43ef80cd15c2456ca1580ef82522a92066c093018a27d406580072a022bb46df88170d12065c5628ae30ac219ec3568ad90afe2d9c22987f481972b8c0498ac5097627d2062c093016e0d6488c80c50d5a2b849df8992818b024c52580c3832e2b1457185611e422b6205bc19701262b1457185610186292c4b88349016e2b8a061c0c50126030c57382370d0e221410d821d1492032c17b817b0b3219e2065c093158a2b8c2b088af12e103161a680c315ce024c5628ae30ac21b5c3018913101218a428e82ff0bfd030e56c8093158a2b8c2b08503256a205c40f87df0a8a1604570856b0992453c55586af13d102fe5778197232d024e0618ae1017e2b9c0498aef032e1a1c0018f3d14aa218c55582590b1a4c8422784d50d1e2b8c48586970fb2205c10987e70ffa482c240883522d5030e05f8aef032e1aac9908ae31216155c80f4093817e2b9c343819715de024c5598e9105c64c0452a8aab0c7e09641058614817f02fc571890b032e1a5c40b875b110a04f49f18201099e295457782ff155604bca2b827c817f2404577899b15b22b8c4858129032e19ec442868b0d22205c40f87351c8e1f7c52a953f149202e45528ae081731a2c0cb857f16ce127421987dc81272b8c4cd856315b2000c3228d37104215ac3c7837b06a21b42001c67b10fe220c36b8ae31566024c48581970d2e205c40f88210e6a1f7c3c780031336158c7d6913b0b0e0df40dc82ad08f203dc80c878506b646ec56c856d15c2132455290632641000e57180931216065c00140b7a82a4faca428ae08127355c5f780b915c21ab404980690cf602da05cc0931aae01a433d8197282a1a5c55588170d5e02de3fa80b595de4c842678cf48127355c56880690dae2acc571844f10fe220c4cd8ad90d16200c32284bf0b2a34dc81b8817102a207c410856f0ae21eec3e187df0f1e136ca65837b01ee0ab406587011ed60fb4049400395b21b5c559800306a24c7c48940038dae2acc34b88210f1e207c3ef88170ffa15141be8ae105a21324a0a80b50ad6161424e86bb1f56000a05acaab0da6153c31f882308662bbc52a8cf523b1028e89d869706a21fa440f409580a2045c0d1814081272de427a4013a0de004a03ec34f016627544a5404b81e645fc01d9058808f0db40a54045a2e61fbc3ba83010cc61b7201fc221007e2a5c5738325008d00fe0258045041600fc52a93dd1fd100fe022804b00fa082c11082e701262acc4d9803e8127011402594a080fb225c4fa404b832e0112023c2e714f20a2451e404585ce035c11085a5007f0c9472d4023a7ee2f8a001c009004613244738003069e02cc8828cfd0a8e15341e685df035607b4820832525e9000e00482ff0005008e0bc800903b5000e99c80690046000c58f80d70d6e1e3c1be8a07156a2bdc5378b95167d000e0348197000617fa011d3dd27fe2d94506943f032e000c34b8817102a20843b6878f06fa40b454489b314ba1a2c25f8e2b1fd6405a001d56f001a000c4688bbd178e145a004c6d7069a04bc004916f0c063ce479d94d311aa05e40e880e906ca184c2f780158a5a3d9c67540138dae0ba41b389388013002426884c90cee0d340e881cf23c20f0c36b83630d9e193c009400983a2534450d94d1002a23540bc94d106ce1b5c07494e10012))) (q (q (ReplayFast.packedGroup 6 0x23c04694351c720a3c36243a5a23e1f340cc43a18ef64c32163c08b011e447c78d88b68193239406482c68663158c2b08852858f0e84045808d11a6217444c88e10ac6220c198862f0c5a0b1c43743a18db21a0c1a686c511a622643af88830ac24c34458877d0c6e200417643978bae52ba163c2c711610e3e4cc8ba487171a3c01f42918d1e065ca50822281e33e0c005406b80d6001a060c29115c502860788455018202821c0c63b15850da69de822486b707ec1b686ce86af082c54b4333a03e198c19941d383a62b8a1a1c2411ccd0ce635b876f0eea0bc41838a010412297a19ad43f28461d1a199c3010005009601282fe8653013c21543279526535426793fe863b30ec362431583da3db217ecd6f1d2e091476642f5881a001a16cc42b1915032e16c8fa0818b03140658cf7049236a2065c24f01950ba6153891285cb07046e142df882e1a5216ec68315a90b66a4690c08593245c48e42c5828a463479e9118858708241078a968583145400342bda12641c415242b3a5f64632153c20f12ad0a864d583e0853f3bfc7854295868e4fac1b693e9264a071c27186ce85233ddc58b4289937e01b2143c2871a22351a143cdd71c290a166848d05049609146ed427d8baa3e849ef42799d6a1c8c14f42759cba39dc1218d7484e70b0c1604269964e401212fc19d0289096e593924283b3013421641d3a02e2c5a088c111033e074a0ead433088d06de4848236835f0d2c82841ad8c62158439541a5a4c201b20c4c8f1122d05a6478901680db066c0c9806d12ee062409489f51472032419186a513fe13dc7bb87730e4a1ce43ef88f5028a06b46c0816914ea05ac51b80071aaa4bac7b1856b1da616120cdc06d034905b60c989f500da0624094816d1eee27fc06481a482db06240948a390ee61efc0b6825f144105b60c4812900da25dc51c85630ee61ce40ca816b03361f7c3b58f9d032606bc50981b708b2117c2c1856b25d628dc0b685390a7e27fa0dbc77513ea01b44bb8a390ac61a0435b86ab148506be3438e91032701b40d741679fce18e48c685ba80db064c0b389ff00da41ec0c4812913ea0db403d9317111e095431f8a711485064e036907b031204a44fa8a47032e223c0f5416780da41ec0c4812913ea1abc178888f0edd01b60368167148e1b5403689f5031204a44ff8a39032628843e08a2e832701b40b38a4713ea062409489ff1eee1dd417886af145e064c7e5920f1f6228f425e84f11481064e47a8189145e001c801819300da27d40c4812913fe3ddc3b987df1472219c40981b70c6e04f42dd8a0f04b506de0c4813f032601b40b38a470d0627d409489ff1eee1dc43f586af0d0228e44338a3d044218cc1059465148222040db84c90f8a28da0dbc9f5031204a44ff820b13de0bc4433901305ba290c12c85af13d6102c68f419395a628e20b3c9ff031204a44fa8a39032e37548f9406d831204a44fa8a39069201b40b388631f5e1a0c5108069272a291a0b3c6d704d227d45028189025228e434788f5064a14743c5835105ee065c51581668313064c4fa86811472219c0ea907b031228bc0ec8afd09ce456c27b937b146d06265178a39031206dc0ea88ff032627d43408273282a28da139c6ad27fa1f120eac189036e0754134c32b148d075651c8189036e075451b8545145d07568ac82fe836f06940c480c9035f1cbc5024189832627d451c8189142606bc52381b7146e457c2938007096223d425081d512ee04b40eb83231bf907560d78a47032606dc51b915f11ea149c0038189142627fc35789f50d0228e4a018afd197223fa0dbca2f098628e42b68189142627d434081d4835f06244ff8def20f627d40cb86af203e1a5c57e8817177e08da0c4c9ff032627d40c48a47032e37bc34b88170eda1de480b8201257e28f4105807d034906260c989f513fe0bc451c88672aa2001c5178501035e080418087730eda1f7c0c48a050daa03845bb8563146e25dc51a8a0e83130c8c0c482210f66033427241af832627d44ff82f110ce4afc51e81af24f617b40c481b713dd06be0c992bf147a28140d78cfd0e5d06be51c819313ea27fc319820b122e155c8ad8a36832727d40c98a47144201a40d74193944227d451c86d50326281425488f484bf45c451741939442064c4bb88671435064e0c989f484b72ddc51b41a5834a23d2102d3f1040906ee3378ab6822306ec088404b8496012a12bca270cb5094e2cf8836846b165c5b84231aabe3f02111c00315e5085e0e28334839351340e44213a9a6397a103c4fd0be108167be84c683cb19b416f41dd86162bfa0ecc59b1ac9007e021801e83ab3cdc52141cb8c6e00fa0dbc9eb1485064e2b3819283670ed40034193819227fc0c988f4835f508c47a41a592ee291c4fa812d032e06945028a390ac6147434b81eb23e64f546e288210c5209e44ff820113de0d1c54c41ad825a4f420d2ca4712ee065c8e5856b10ca28e20c9cb53145d063e33d8744831718ac5ce41898646271a0bccaef0d564e220b9c6d5131905861a2835f0e5a0bdc0abd45102950556881953c82a745ac9eb915a82a3387c6a4815f1bf1053e47d88f4810b487449980848293094c80b4143a7c605061928e1c827737f434f8e06827334fc34f8d48826f305466e83f319a5049e2fa8006823b) (ReplayFast.packedGroup 6 0x4fc42cd836d05ee296c061401984220d1c0fe800515c22f54467819705ee4fa45ec8bd104c218ac0cf84dd003108461088217832e07ea108c1fd000e0bfc9f88bd70d12065c34988170cf6273ca00946d21aa2f420fec1a7071608dc1008a8f16f618d45708bd10ac22ee42818b2a83f72b8454794a117a907d6453901e834f1a3c08741a382864afa00cc34727d2098413182f706da508431d819f03d639ec09481a30032395c5a341a3943224ec4b7419fa81a2a420ccc6d50da2268c5358218827304e46a3417d846e02bc508875082cf04cc167412587de001a088d3e30c25033e067842b000d038e36b836509b203a2064c7fb28ed029ea048f65068a2baa047cc4117ee058c619408d81c60d848d6831e80fb04a403e40418082139a045d05d135902260b38fb8804b0094053819711c245743ff88190191009646b802511ba05f440b87fd0eb61cd4047808d11c2220c0d1859110de189c31688b1099e3c62012c17d102e235c0cf80250111021e1318a48804b0bdca2080870f9e1de43ad87351e320bfc0128a4903310226053812506ee1a3c0459441064a4cbc99980888117029c09283770d1e0bec0459333183a038ca4c408b814e04941bb868f064a02260928377011602240468110833f1a14092837701160224046836d06e6067ca209087061204466dc81111c69067e1b9837506da165c0cf80a7024a0ddc347808b011a1d44a678fd5064a38d20cfc0a706e60dd41b688a70d1e01a43af819f061a069c29481f50452166ca5e41f58116023c0468ead24a238f20d3c597014e065c047808d0c16512c45681fd26c23aba0cfc0a7114e065c347808d033e14a430581fd1d4d067e045808f1dca494472141998116023c04488bf11c2220c0d1911f03324c3443788cd10ba22640bf924a824b029c0aa889f102e1ff4176819f102e1ff43b6875b0e6a2a5444188e1034621bc0d38201024a21740bf81770bf50496045808f011202340cc8301060e22fc33381290c4e08c409241a7814e08dc26788de8347029c3478089011a18bc13f81a18412066a0cfc899102e1de49868003014d06160a286872a0d05f60538155832e03264538696814f032444f8155014e21ba0aac15511060824036415591060554169806c82ab05f4044808d04f61d747cb8307025a211a053c8e5014e023c0aa86d5033e061442c885b109a215c2ab8f1b0ebe1f543bf930d0dfa213a0c2c8e50daa05540c281a1119244943998777261a0a5444a41a18192227c47288d30aba022c04791250e661ce47ce878d1166150a0c2c08b011e022443e818510f5067e0aa80a70116023c044819f10fa213443c84c10609067e0d088e502aa067c0d3813503460e8444a41a791722ea416387cd2249068e045808f01120e920d0c8e502aa029c045808f10b2215488f87d50efe4c34427819f8daa0a520c2c4c3060905560aa819f11ca029c06486d5109a21cc43a8ae3068e44940d3873910f21e3489a81a082ab067c4728683014e1b540d18b17068e4fac9f4836d05ee4c940c2854902aa09841ad82110bba1c3a0d1c8e50daa068c0cf86830192158c3af913d112622248928735123a141407041a3833e2394053884f0daa0d1c42d81a3034f3ebc59883310ebd068e06480a710a2216c47286d510aa12a441c419f82fa067c57183a115c604b4420419f8116023489287330eee4c341978351033d0686892873b0fc64dac2b5887b09f23eb20cfc8e5224a1cec3f1936b0ad621ec7d68505122505f6053885c824b18b445840a791ca032405340fb8cf20cf4912812509a502b60998ba8814f02b405382fe815b029c36a80ad286605f407d936b29ca3c041ba8e49172503ee0be80ad014e067c5c980fb268a07d20cfc6d51e0105f636a80a71e0205f436a868303421b120bec0ad033e1d7c034864728661a0c0438089011a4dac9ef94e5038a4944454817d1b720c248a28ff30ca1067ea1986d50d06069c0d186c50ebe119498a8068815b1b540538683015a067c0fd81a703460714362875f00d2533c27241fb814e1b54045808f011a07ea0cfc0a70daa022c047808d033e07ee7808e38833f4dac05380ad0daa1a0c0d381a3245a1b143af84e500d102b636a808f011202347808dba814f023c044808d014e02b40cf81fb042e36ec6d2936b29ca1cc4a614217a86607ec05680a70d060a0c5c98a3526d6085c222428383f6067c056865527bd07ee0cf80ad014e022c044808d03f6071c0e68da51b3e195498b41fb815a067c05394690d0636947da9183245a00b433c857b0112023c0468dbb01ce126c24b876103f623720cfc32b015a067c0538089015a023c0468dbb1b4a0cdc0bb947683f7373c11e8db2833f0a0c22583ab277502b6053808b011202b40bf8da506564e2c6d1922f28be369c0cf8da122d60fb42938cec833f0cac0348087118e05fc6d2875f26ca511c1a7817f118e527c2a8918d0cee0a9477f9248815b28d41a78683015a01a436a875f0d8902b605384c90d06022404686d503f62e4c7cc864703aa1b4491283091b71029e1a786830116023c04680b3033e1b5405386c5051e1d7c4418e3900d2230ca198e3b262a38dc094845b0742222a053c0870d06067c36a83b3014e02b41a7899d24560ae41478577067e0dbc07443b3869e1b5405986830116)) (q (ReplayFast.packedGroup 6 0x1a3c19280fa82eb02bc008800300b6058405486850b2e0bdc33c815510421e3c40b87bb032e08dc10081c702ea2cac52980b51f7244642698dc912f905d62b28dc902e9071e5318a6514ce3e2c53041c5a7c2063a07dc68f038a071a057c597043a016c7ba868505ee06846cc801101f602ba0d0c21b14ed03ee26783470c721a1417b867906da4fac07d8f251e9a11a2057c011000e08dc2cb805b0d0a0bdc00886390cf2454c34780af0bb23e0c294904c815f016c1a38046815313dc2cb800302aa205c3b680a90ea20804a4340a980221d5a02dc0af0c6e165c0018155102e1db402d9355202d016e05780a9099e297402d80030d1e068202dc00300b62c2c0aa88170eda085a057c00302aa205c3b680af046e080480b8b02815f000c0aa88170eda08dc100901700b600443dd8b0b161e3e2c00340a980b6000c0aa88170eda02bc11b8201015102be31b859726aa016c0018155102e1db4054d01708d9016e001859702aa205c3b68751040202a402d8301060e0bbc0948d3b1202055440b876d0402405c0cb8b0104f502a6054805b8b2e1d4410d800302aa205c3b68201202e226c52485970d0a016c33c40a98452557c008800302aa205c3b685970ea208041148fb9141e446402d80af00664c2411c8637141e3ee49b980a90b2e512c34284e516da1f7483087b1278908a6453800302aa205c3b685970ea2080480b8b0104522c4459542299a76016e33b82ef27810046001859702aa205c3b681970d1e4fc43a89501046638a4314827f0506004433b82f9228a087a008ce290d86165c00893f11a765104266805b064a04fc11442838ea2080480b830105de34ec13dc99f031d08cea8082330b2e1d44100801127e2000c0aa88170eda09e417b944104f63ee488c84d305063e240bf83010cc626a40aa88170cf618943fa42838d8638a213fc0112a0240d413dc2f706ba0d140ab427982aa205c3b68201202e145c0aa88170eda080480b8301123a19749d982010602198c80b8a59160a2bec31a9323175108ce1bb9035002108a688c8fb9239a087c7ae82390785087610e94eb046d085e80b8307026624720c7c18f0cae198c7f7401b80364b4a012c0251c5908460128d9a840b00941eb41fd804a313a021c0251fa5006e01286de802f009400b40118b2e168c2df83eb27e2182c008886d032e08bc93685b50d761b0c53f801b298e1d3c0fe800b24b24e2c06b82931d663a7475b9221073e1d043a487950ff218146f6841915ba0a646e08043078107f62cb860b0b6a1b0c008886d0e9e08bc93686bb14fe065c9f882391f72035c149821f1d66014c6e081fd1d6e081426c844683fb115c5c8417182e2417c842401b8b2e182c2da86c324da4f2a008c22f0c1600440fe82110b2e179c93685b512b61b0c7c68ebb00361d3c06b42118b2e182c00882330bcd004630581fd04224fc49c58ee700223bb42f08597042e107493685b51db21aec2288a7f142a37b448a82e6842f182c35381fd04224fc49c58ee700223bb476c8451172100462f0860b27e20fac2cb85a3082a10643538d53227249b476c952b1b9a49f422b8ded116a417c008421183fa182c9f885970bca2d8c9c58211082a1a9c89c926d12b654ac7c791fb1de22a72108c60b1dda165c2f293f12716182c77393f10b2e49b42da8ed91f1e1aec2288ef114fe2e3a0fec1fd0b2e1d4430593f10bce49b476c8b7f12b654ac7c791fb1b9a3ee49c995211dcd07f630593f107ba0f6c0fe8eed114e0fac2d18eef083a3b646a98447007a03d45588ee683fb10544538eee838f165c17b86852a5d071600381c70c360e1c0e241c78bb24e747c18aa3110d07160038a9f05ee4e7411180d7007e1a14173819b0412396c7c18278835b3b647558ede81bf037c11e419f9aaa456a0acc1c5038e4daa038cac91d9101060208bd500e21ecc042c32306c60662038c94f003228dc0428b3500e22a3c5c58bb90a122f4457086d501c246e43b6856b296a4c9458a4071929e00640208bd50daa28dc038808515c22ee42848159052a2c520acc2f116a62e847f389cf025a3e7c1814085929e05645d0804117aa233c36a801907d628dc0388bd109ba158428d8fe714362dec54782e7166a18dc6a7808505a604e20acc4d500d103262eb8218808300645708a370bfa083c57086d517b24a743f78775202e2c54992836d0191006600c8bdb000e1b545708bd100822f547e5894f174212a45288b3480832f4436a8ae117b251b40ac85271f624c645eb80410bda28dc58a81ad0ed22dec19584dc82b32f64315946d17a22e8457086c9129d010657082f10b161a0451b928517721dac34686e1097a483a00cc0190082029e17b80a6808301048e581970ad62f440ac89cf10ca253a0accae10dae04bc5ea894f146e0a44aa59423151e204c5d04041962a02445e881fd15c1006600c8041162a2b845e8819f02b208dc0fec201202e1dd441086451771067e5bd8bd10ac2245c100823717aa39ec0c940418032067c0028ae1162a2cd410b819700822e840fe89cf0a3e20b20fec93b17a1010659a8ae1162a0bc45dc8bd10d16140c41f882d0252273ca6d8040833f00645708b15000e0bc49f88bd7032e1a2495986930252205c3b6901704024afc5ec8ba10fa6455200cc21103fa00642678347000e) (q (ReplayFast.packedGroup 6 0xe4409a41679ece32da00ac6830d0e005209acf6724c904ae2f385ee82231a0c5c840918426024205ac20f02d902a62d28c3481473e9c751405b96a22b8a021c21d0d0a00143a88175043618643c38b45202500a62c88216800b01a40cb8155102e1db43dd80050052010c02d8aef026a0eec0f5405b800a055440b80691f21010e011800500d2010c355818f0a5e2bba021c023000a168c0aa8207102d00a601180050b46055440b8069040e1aac0c7938f15dd00160cb80a9005200140518002800b1a3c111815510421e3c34780e3165e00a41bd837d055a20743f988170eda20540cb800502562ecc0c98bb1117a164416a8adb0d1216745859017041a0d4c7158203047e172c2e686410746010a014c0230006270c0118155102e1db40cb800500d219ec05a80290306016c3fa4029800a0db417b955902221b3c0c6870f0052377a088c0e30d1e1af419293ca816b008c0aa8815102e001405a8047868e070c0ee8046816b1db405a8201022216244d389d9042e272a05ad017134d028e45380b4800b00440b380050432055440b80690cf605e40aa88210f1e207c3ef8817032e059c00285130b7e01a4071822917522cbc1db82331f5a0dec05185870d7612742528b73117a2ecc1028ffc8467008c0cb806913821da44b5422982aa205c3dd87e7032e059c0028513004601a49a080b5241a272210cc0230d1e144c03489bc82cf008c0b3835904024bc40aa881700d219ec3fa818f8d621aac0c78aee82cf008c0718155102e1db410c818302ce0e2a10cc02302aa205c054820780d21a3c33d87f50c5615a411141838d5e198c3558aa911da0c0a054c197004602a20b3c0690046055440b87cf0306081c0b3418386da0bdc7d1826113da05acaac83eb0866060c988856b0a96150c00c4183868e18ec0c18f512432193a0c1c37103061ae4a33420786da0bdc7d1826104aa27b4aac802302aa205c3fe83eb00d219ec103863f0c462bbc10c818300321ab42b487f4843318ec7a883790c9d081e1b682f71f460984aac863b26221fec7a8846882cf065c054c8fd015102be45187f4804702bc17f8155102e01a434780230446055440b87bb032e0cd480f86610a664ed448d402380d2355c0118a570a2d02be3478f6701c61a3c0b38207015e1672103c06902aa205c3dd8167282a08640cb8207203d086635686610d562e7c56f93b51299081e34782231a9a508c6fd416781c601a410382190d62059a10cc155102e19ec6ff420782aa205c3b6819700d2133c11b8201034e0cca0b3c155102e065c347867b0fea088c9788d791a9a059c4168b0a834f22bc80b8d8882af038c0d340a7814e0d7c36b9409090e1b3a053c35f068a1b5c82e8157014e1b6c34386cf0e1e074617b88aa82af472c042852d06be0d149808a7b05ee052c0ab848703ba175c2f082e51ee2352a042c08503a2472a0ffd3c71d7107460e8927b0bae4c020e8c32306c6086205cc0b90a59073e11081a482231a3c11b81110b6d008e011850f287d06de36b83630c210636368849b0d9d038e071808b0175038e1b186d70d9e1934368808b1eb1030636b839923660632054c9d7000602d45d6408b81c6472c2bc8577036e1a3c36b80a90696065c0aa9301103a18fc045863b16623a448e38f670a5a0b840a28c41122221dc475408ba602038c8e58577039e06dc347835925f6196c8df93db05ca022c795852d19160ac416c40a981c6073c0db91cb0ad6065c0aa88170eda074445393dd22b602a409480c110ca258c1838b6f132d07460cb8069114e4f7440540e3869a476c8e585790aee073c0db868f0dae07fc17081d101d2038c3da86131046024425b89990cb64b2c82941ff836e00242fc41cf86be230436d83450d1e1b5c0c686cf032e243c17b8bb7008e229c0ab8263072e42cc343852d19d5016e02d89a50c5e25ea02dc2f100b64fe4317897480b7229c02d8983130239544c341b7836e1a1434786d7045207fc0978d8d1e72073c7b385b3032e0bfc511918d0a5a057413c838f122507fe0db868f0a5a06dc0fb8197036e1a3c7b3814518863dc40ff8229040201a480f93d5149507fe0db81450452080403486850d1e1b5c74886371ece48440cb94c703fe08cc6f8827b04fe4f545268207149d09fe0cb827f15de3b742d4427f832e4f5213dc06915c62ea458b91d31e9508ce0cb806911d2274c48842298d0a08dc36b8637214a534c2dd8597071a1c220dbc68f0dae3dc41148237036e04bc95f88110c6e549ca5c842108e24f6406983630e1d08a626493bf1ee21a149f742178d1a0fda0fac375209e1b420e3c19703e9071609e8750831f065c0c741698d5a434a07dc60922a5031e32e83011af502fe1fe80068153244c0b4891c80b7262405a8a828023055440b876d0d0a165c001805b05ee19e4054817504de004407d823704020c1c09480c7017e0d240bf83cd0f4102fe0aa88170eda08dc10083010cc620640cb867b136202fc4dd80b516e503ee10b80118b2e0714a25817504de004407d41c580b6165c17b8751040234ec0ba826f0006065c17f81c5142e063a0e2c26f27c105d602d86850b2e0bdc33c8175038a3dd40d0c1a1149107160e3805b0006165c0ba875104020bdc69d8197038a0bfc50b417582ea085e05781c78022513407dc05b02c2) (ReplayFast.packedGroup 6 0x8ac3d287d70c95007e01d8015001e1a143418057003e335c66e85d70c36337c1f5806d049632cc6348315061a0c446648c2d1982314c03cc45d036a07f200fc015001e007c2eb8077984203f200fc26f007616fc00786850cda1a0c2f1861b07d6012c00f8cd5007a08ac3cf87a70df21bd487e809718620c5463a401f88ee04d40078b0d007616fc34286c10d721a0c35f822300da092c03b8c6319620c540c78dd31852007c18e407784de11dc342830d062201dc6248c51062a063c6e98c1f1866007e096801e80ef0abc23b868500ee31940bc8cbf062a2d346154077855e015c0da820503fa084401286e519a2113c1cd94471995012e09a8b0d19ce33341578025196a0c341888cc3036a315201dc0150b7e003c09a8cad194e300c2ec85d701ea329465783f9193e0c341888ca1189a0aec0da80251945005600781350d0a1afc01d8ca700960c546518471002a3092025c1350076300c3418c5f049e066a01dc077001e303434286bf00da09345fe831508e22fd4604801588ba065c088400f826a005401d800f00f2300c6078bfd009609340484079801e00ec00a813500f232a462f8ca3049e169c048c6850d061a1c50e4079807601de1288182801f00ec3428683001e3f0a025cbfd0b4e3022007c077009600ec43686b9001e1b4203bc415007617b4342866d0d0601da025c415007617b4342866d0d06012c03bc5e30bdd012e20a804b007621b416689ac809700ec2f686850cda1a0c095403ba36e1ae401d848f091a1b3201dc193002a1a14341804b19d631bc20b803b0c25012e098819307d603b400a813501fe012c024807703620244375807918be0f8c62d407987d604d404b8c79048201e2048c1350f3a3f5c06e8091049603cc04b95470de607a463b40dd826a317c62d8c5d048a3f7a048cca518f2328c1ce8241040d01de00a819301da04c407f804b009206c416583eb026a1b0435f829d00ee1bac10686850d061afc0df8e490b4a024401f40978496037203bc1350d821afc14e82cb07d61e7404b8077192a325c434839d19320f4c24286cb1939025e1f58c6918ce51c44348c6b012e31c203bc79d07d604d403b8ca519460f542768317189901de1f586850d06092c07982a904e201dc379876705ae0ddc01f404b81fe04c40c983eb01da005409a8417195a31cc024824b01e601dc37586ed1fae1be4aa38c8f0362326c02593e7026e33cc30f8ce0836304247974137826a105c65689531cca113c9568c2e81ff04c40c983eb01da005409a86c10d721afc2df8137082e550c6568c730092092c07980770dda1e548c383e919c200841cd81b10abe135c1df844f08ae30bc07f9165037e3c3c14e41b18d0e4d9209bc193085e16fc09b41318d061a1460a8bfb0326305420b8c0b181200545fe8c0f026a300c0d88bff026208fc968413187d604c41ea41b181da0c3460241938d0a1a0c0f5861b182a06c467540ed81da064c60a842112b1064e07681930b7e04d433681c304060fac20a84210bce33749d38cd3195a0b341ce824b01e643cc375879d07a651c42418ce119e2025e04b89ac840703b40f5c6830d0e14a20e1c0ed002a1a143418f0918e503b60c985bf002a04d40e181eb07d603b462f8bfd18e631a4637804918ce0e7410686eb0f3a0f4c2428c750bae080c62d420d826a317c07983e300ea316c0b18c6306223122076c1eb0386064c006803a80f30fac09a807700f203b40b282b7187100ee1f585bf026a33ac6078ca919b200ec12580f3199e01dc1ce86eb0f3a3f5c1e9848519de175c644820783c248f20f5c1c30d0a1a0c0f5861b19d507ae003929f000e10241fe8cc8838700540e186850d06105c30d41c398e6003467541b18386001a076c13501e603b461241938d721b44246856b002a04d43438049026e334c60a8cad18e6331c079824b055a042485484b707d601a422780770dd61bb4377879d0f221be43ca92ad185e230c670839f077e064c27b841519ba27cc1c19471175e06d40d8868d09e5064e36086b90d7e33ac26b82b70abd04de34286830c2501260c98c0900922ff204ec1350492091c6014015802a027409b85ed236e10ba04ec08f002a04dc20a8c0f026a07746544015826e005420b841519d6023e34186871ecd005604e808f002905364628220811f04dc1f581eb0d0a1a0c3438421237e4bec30985bf040e0534192918d011e19c41c28d911359023e0a68c3f041a023c60c8c44841b057c60c8cdb19d1081e342868705661a0c34281eb0c2616fc09b83eb040e30f4619803d026a30e41888203186d081e34292fb026e108481f86830d0e315c62884d702ca229c4a1409d826e1a146058c1508424bec607820717f208345fb809d09d2410c609420d8d0a1a1c15942078d0a1a1c276809d05662fda09bc00712b204dc342848b0cb60f820f5ccb1026a1a143418687193e30140f58cbb0c36184c20b84210b7e32cc65b820700160914ab74207826a327c07986c10d721afc4da818f197a0c7424281651ba5080e12282ab259a0f8a0f5c135193e0776128806c8387104c2048cd2832700f401d8c66826f04dc0c992c31815064e1f883ff1811063e02a8f3283071a0c0cd4179980e374c65f4175998a0c3465b400d8d0a1a0c343800d2ade04c410788fd178904d655f86830d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc4004863b08e202ac05894d3207a4a3c8ad84c910563b142208443130a00cc08a818125f600ac1928cab02b500ae1a5836716620c6c190839326663832004c00d005620ac02f93f1007e0ebc025915b025213248e788e323960d942bc808b00124c041718363208e03a431f92e9086601e402680a520ce1b0c060830b00da021c2f6804f15de2ba44e89176809f2c7c9b693dd0672262c02789dc810f4af45534079801a541c7ae85dd0641017e006804b005620ac8ad91cf00be18dca608bd327c6050c028806f1c3a04f47bd837f0b61017e006802b1056184c01f915b00124c044d085c925960762025c02b22b608847de8bd280570034015807900be4fc431b8bd30fba113407380e50096021c8d68fbd09ca263c946837f0649021e31b955f27c64afc09e8ef480bf01e402f8086811f18dc967402b9cae3ef400684cb004200bc015808f00f2017c2388bd308d63df41d6843f085a184c2f583131fe60c2c0b8803e811f01e402f909317a6021e980803e80f3554490784cb00f201348498f5326fe11aa03cc5272aa210c4215860d1f7a0b7a02fc00d00be483c293867728ce11a423586bb2126523456a842a80bf0034043805f09ce1394339867728ce099c3ee862926da023a02fc00d010e01e405d93f10b9e17541168707044209ac04b8b190856556c02f4097810e02ec9f88091a6da4f74047c0e30171021e0478087001a0144192803f03464fc406693ee811f139433986770396099a03cc079011e10b47be87dd007d023e849808797a600fa03cc079010e40742fd408780f210b47be85b880f300342728e570cee1334a33846b212610b496585e1078501de00682f705fe02cca0a80a280df19dc4838f5c80ab10547e7404f97da088ca4789eb0c2a0bbc178825506762c82025cff502460572021c153044501061698a7c8047146c0034019808201bc5ed804f00aa012c1a786391f8e09bc00c802307d604f4021406f97b6015402788a70032055440b87fd0fce065c5ec8bd50c565274374858d1d522dea02acae128da2f6c33d940102aa205c3fa876d032e013c0fd82ff00d22c54730817c809f075c042804b81c62f6a024c14122b500962728141001f00341a382f727d2021c33c400d8d0e00343418f66801b1a1434180490c360124012800d001e1a143368683084e107c30985eb062232da012c6850d0646dc012804b1f8633aa025c959004b0fac00691b719de04d465482af18ae003c342866d0d06012420f842519b2333c67180f70c2616fc2f58025036a05d2024d1b70d0633ac34285ef001a04d46548ceb001e19b42f28f8318de007e126806c801b003c34286c10d7e00340278221221a07bc51d400d803e00347f0401f801e40a435f81350d82007c152800d0d0a1a0c054400d801a003c08081350d0a1b0434186bf011e01240cb82bd21260c942fc8471084a108c6754049a5f2003a00fd093001d0036007801f0092003420e8cbb026a327c00786850cda1a0c2f7806d0bce09347c18c62801b012465d8135193e003c3418687196e55bc006824701e2318a024c00f0d061a1c2138166803f003c00f8cbb0092012c59e8cb2809732d400383ed1961012608287b0803f1a0c00386871962101c2948cb6802b126485b400f8d06066c025801f002a003c024805500de30345ff8c01055603dc342822104de16fc8ef837724421d0c3b282da80df1afc09a86c10d0a088446281df25f616fc341868700ae2c341288245190e323c0058c770c3601bc1598325186e05940af8c891896106c1c29043190632146408c8d08ee08ac0dc823a80df0fac1548c8f04de16fc34286830d0e320caa086eb0dea403c3ce87b904ba08ac64285d5083632446448be90956229c5da8bed0fda2f2a02ac04b026a1a1400a8049003e003c3418ca71806324c63c8b0d013a32b430d8ca30b7e04d401e8055194a08ac03787a480ab0fac2df8135083632a402a80750dd63f5c9104055826a1a143438165056630e2025c015001e04d43428683009608840f7828b04de443401a8055030601dc6538c0318f230946518c39013a43f422e8405195a212c0038bdf194a059420d8ca880ef060c02581ef221a015401a8685044209bc145801f002a003c341807704a209146438c23190630dc64790fd08ba101430d86ff10962f7c3dc8c8502ca2fa42ea841b19dd01de007804b0516060c0f7910d006a1a14110826f003e00543418c0d17fe2fd4604809d21fa117460a86ff1096186c3dc8c0b07d62fa42ea8c1680970054341819b009301240258bfd048a316a025c24b1bc9012609a8c0318be090463c401f802a04d434286830c2617bc60a8cad191e09140cd4015826a1a1436086830d7e005430985ef23623054656801f009231cc14e824b13dd012609a86850d821afc0f6814c803f1a141378221026a32b4639827119350056342868300f2007c110801517fa00ee11182c300d90056341868500f2007c110803b002a16fc00780770bae186c02483eb0096335a024c0490b7e1a1433686830bc6186c1f5809119be335463a822b2106025a048c06d049631a40488c6680f300ec00a800f0d0a17642f08c1519ca33cc02b806d049632ec6398b07062a0c341888cd3185e331c03c8c58803f00ec00a85bf001e007c60a85d7182e30346058c090123) (ReplayFast.packedGroup 6 0x4ae0018aac8247000c58f40d78006035a08ac00303cd044600193fe821f000c54941078006148a082c003179504060018b9081ff000c5c240e38006277a063c00317e502d600186008167000c5f340af80062c82049c003140101f600189f080c7000ca6a404f80060c9a024c003153d0096264801880230bdc009400fa3ca2c2a002c0090c32512a001c0050006013c5ee4005800a018c008800f009208040018155102e1db4071868f004a074a031c0b5000a003c02482010d1e283c45382230022055440b876d018e285c00c86ad27c24e32024c68f01660d62007c003000a038c347800f009205f48e781c4801f556409e800f064a0a8a024c20102aa205c3b681d280874ef4006400382aa205c3b6800501c61a3c07f80030022024c11b8201004a069c11b8201000a055440c81970d1e19ec0b480430031009610d82f7068e0124031400381fe038c0278b39000601f400288a702aa205c26a8197009e19ec5738025163602bc41692f080fb055440b87790eda013c2b08557003250545738b8900fa2c6a001c04f13ae013c00288a702aa207c3ef84d5032e000c7d68bc3004a1a2c2b68b1b00ba374207fc0e30d1e00fc0aa8819000a19ec05a823727c2283c08040b5800a038c04940b38c6e002479a4093801218dc3479369127a001c0cb8011145a186419281ac809f013c31880031cf601b202ec12900b3456c00c404f809e01641ac819702aa080440b87e70c41016602c805d009e2ca45ba947d152a2e0ca41801880bb03fc3478377021e016602c8003009e00140aa8817102a2dd45c6868b11410166581804f809e055c07f404f809e001c0018155102a1f0c40b87fd0eda1f9c0cb80ff04de02cc05a86b507623fa41008215012616342c78105020e456c0cf93fb114e04a421983030cba0bcc15a805900ba13d44484107820a024c0aa88170fce013c003920d161504160aa8817000602cc3b68f770252456c0024093800602d40cb86b51fd2055440b954b0d661de43b680ff020a024c0aa88170eda000c58e8f770252456c059410580fa041205ac107016a2f22083c1551f22205a05ac0b502aa205c3dd804f000e4d0428380b300061ac439e8532816b055440b80b5286e18ac58e40b582aa205c3b68003202e083c2d1885f14ad02ce059800302aa205c3b680ff016a405a059c003020e083c00280ff02aa205c0598b13022227f431581c6822300642ae8966820f065c0aa88170fce4a7458e40b38c7602cc0838e5726e5041e059834f0c7604a494982011de600c49b94093943e2f944ba404f8012000c0aa881701fe18ec08880b3022a013c09492930402252c130809324960dac109409382fe21aa027c34f00124784059863b035605dc0498107009e076a049c1770126481208ac0ff001204440018155102e1de43b6807d0ffa1f9c0cb891d031604549498133161104560aa88170ffa065c07f811100061de43b6807d0fce062c0824111801207dc0018155102e4a4c107816d01fd041610789fc820305a400c40ff8522055440b87e7032e082c94e8a9a81fb153c00c40fb81da4952012c0ff004a2eb41a380fd0c763ebc07d86d517ba2f0c5f694b9003227e489140fd81f6001c57386ab25e22e245ee86812806255a07dc0fd01f61b547d840fd82e603ee5f680e3021d0096012863905ee030c0b980fb2881030e0028bb480c7296c7ba800f06da04f406140499eea0124007402581fa0d1c012890f06ba46c40a5402581fa05cc07e80631eea292401240638c720d1c17b806281ff0d1c17b8beb176618e407e80ff00c7086c1319417121e018a07fcf7514920414118800901fe04a45f9822314120402082c0fd02e63dd45f98223046e080408081291ac904069a5815481ff13841a3905104624eec34e8e1c81fb3dd417b81a1288103de68b853b1ab103d6122806c80fb405c7bb820100f9003600693ee81e300340e840ed801a0a32074c00d058903760068a68819b003451440c1801a263a05dc00d1fe102e600689248163003421d40ab801a4612054c00d23910296006950281470034a85409d801a544a04bc00d04c902460068f3c811b00345a5408b801a5292043c00d270d01e6006898480df0034876405f801a460202ac00d052d013e00690e8809b00340f84033801a1b12009c00d0cf1002600980091f960c9402640098066002400984af11ce00fa009c01322d606da009c055001212bc8e7805f001a13248e780090842013c01984af12f20884980801300da52bc697405fa602265432740558066013c53a8090809f002402a804f277e014c5be842106a9015648484212a4d013e00484af095a557c1b38033043e44640f688a50842138494681bd103501369f880090392108427080cd121100ce00484d5089e0fac015803321f2149c20a8421064a07244b681d7032202cc02685ef1aa63b6476f8dcd073a2482026c253009a17a4902404d8cd6437a019d16b00662c64751403387022432015c00d1d210026004863b251e534c2389093016200ac68380550a4e10b4309859b04622cb408a8033035e0e5411881e527c602344194033801a0024015863b08e2424c683852700aa10b4309823101624a3ca69859b165a045452489a100de3482015c02b001240f494789a10065012e5128be680673dbc226402b801a)) (q (ReplayFast.packedGroup 6 0x21b436a8083053e37d204dc03f157d025e01f8e091582025a041c0831c11025e6fa808380da091c128824d1bd2342c7c18de0806f03d46fa401f8006007c704813b1c06026401b401f803e37d4701817511b2342a00fc01f1bc2380c0ba8c6d1a150206124806c80e714442828ac680d700fc599403980723a64127824d1a6a3e0413a40398486090411f8d711f023b3a01bd2f91a15002e03a87cb020d001e001803f000e3d3c7c684271aa218340369345157e3ae49e3824b235a398a003c0071dd24be46a880991dad001e295803f0006001c00c825b0239001e001800b000e244c02c86d51f1a29fc036801b023a020c0d3401b80061b5459e815b0d9a1b3c1ef81ac8017000c7c68003007e002c34c8ed7200601b400d814526b600dc1f380e701aa020417581fe806f000c0038609013602440a5401b800601b4005900309be006430485d9014a40ea00cd04b0005002e801811c800f029c005801b007e002c00380a702de057c29581d7245e137c0c9819d0316006200bc2c100462ea2003c03f037a029c6a8800b00d6036402b9247208205746fe802d004e0074017810d02420bec0b280131dd200dc0eb922f268a1d2c0c8817b07c2392475c94111db6372c1a7813d044e025c73181971d4a426c4f381e30df6001c00b4037801614aa00dcf6301fd002e01f8037037a029c6a89247208205746fe81651dd2075c9a28abf1d72002c0578eda8017000c01f80a71aa237f40b28ee90072002c49486a28017000c086802d014e354402b860d0c1e01cc11e92fb073a002c9e38e630556078400d4037807e000c0538d5100ae388c0b781631dd2149c0eb9345157e4d6c12f81a91d7239046e58113006e02cc76d80ad0c1a183c039823d073a002c06093c70556006c05281e11cc502b601f80a71aa22afc0568eb8816700fc0538d511c46058c7748abf1d7202be20d80ad83ba3bb2053c03f00064be4814909303ae4d149219263151a06fc351860d0205026e01f814f16ad023e01f8ab2810b00fc56d407d807e075a03bc917161501ce00184f708424c1a032c0ad15c5018e7368d2902ea399a026c17502ee358a025cf0d030235c2021c043009601340318175029a3462031cefd0a763912026c0d102f203da025c04b01a205e46af404b9ade05d47814043833624b40bf819e807f0214001403b810e033a015c91311e22d0a014d00305e900161f480ce8007012c00180090051000e0018005009600a4aaf953f149250c2002c029000a012c01284e1001214c2002c111005200ac03b803b0096000c31b8009000a204406b808f127a0b9c0aa806508de122408f403b8096000c0048619008500ae0158557016500ae0148223015e1ab4178800300961dbc78e89168007041401f802b018e00a40258009000619f4315803b016605cc077403b8052012c01d8025009a02ea01fc1410076000c33e810f0246088c4068f97015e04547bb403b92da0014192402b807e0016025800500520024015806300760bfc4f09409220650c2031c597025e18dc480921b030900ee36b8029009600ac78080c70012088401d8fc30c36396403e80c70052012c015803b000600247e186d71e02088430d8e5902562d24057405d804a02e402c404f804a03f2021c04b0a6237ca002c04f009600a436b8637000a00240d7867300864da2027c04f028217bc111800300da1da4063404f8bde088c001807700da050c057404b8446041406180691ece04d498187bb0fb6013c025856b2396075a027cb5300ee02ba024c187003100a602486af00c6040411181310d020bc48fe880d104e08043de804f018604147b3807324ee000c0d9822f018e00a4096404f809e088c024813100c61abc178805d0edd013e11180490262018c3578681104e3e74080818f086a031a024c04f015e04040b08077014e0b9c024822300da038c34082090502026c05e8c60814f029c06b404f815e013c0a0822300c606d44f6816b27a6065407141b5809e04520c6c18d21e1064e26f819d032603f20d8c2e900d906b60e690f083573fb41f041a7854e398a0d1c6750bca126497b41a18c76084a0cfce4b1e2e14ec789415f9c463ba40b190031aa105366b4853b1add03fe76b8d5103023b6a04dc09b05ce035c613828080f73d74009407785fe013e1a4807b00ee09549f5815f05ee50340a6804f0c7e4c4491790f080ef18ec03b404f809e000c063862b0b1a19f40af80ff1c2d064e0c98ee2809f068406381a3099e03fc111804f033d068e26781008343057c4f6419f886a1aac24f818e822f045ca78414b829618f20cdcd77081e346a0cbcdcb1d7209dc73141939dd614ec720418f81663c6c082418b838243c20c1c48d21e103fe2ab855b01fd01d61f58074820f0fac08340b587d602d2003c3cb000d06061f9800682ff1014003417d87fe001a0bcc403000d05de1f8800682eb102c00341738a02001a0b8c53509a505b629a8fb48033155400c41698a8e00620b3c5490031057e0bf8018814311d4050415b8c1a09f20abc6d505b90556519800682a70b2c05140cd85f603320a6c3410a81052e2d183b882872d24063414181c6158c0594137a09614ac06740939226246c8fe404d809a0da203ec07d04b2024a001c00317d9012e001804a826b000c4b0413180062642096c00317e1) (ReplayFast.packedGroup 6 0x1e0198007228a01f2003c07f007e00741b6803301a6047400d8f6300b2001c024401d8066009c00e802f099a01ec01d90bd09c900ee06985d303c900b6016808d296e0332004c66512ad001e07b8095023a176402e8007014a002404883190136498201cc115023900de4898d61059100ce29580f680531ebc1ab401395c6144456540119c161cac2c58aec8017002c00880130269007e040891300da247408f800b02920044009c18100e1004609280991a85002e6a08ebf017e3b0a004c0810349001603289548003001400080090026004400580bb2006033c27085d50bb2031c0dd4013800e001400480012006004403384df0076004c00580790cea046400f93f503460a840108063007201b2010c08906d1004e7b1805f0162004c7d080db01ca013c440811700850026002852b0011007e18580aa801301b400080052006004400580bb016e033c2e8808b0bb20acc2f68009003e052c0148d291a6a08fc6a280f5006d004600280010022400c01980ce8023001c000800500ce00f485f83e522ce400c017802107520e9c0a383e70022013c072816d008500f6003900300ce00ee01d804d009500ee6ad8f0502fa3bda01bc06d20060acc4a2801f08e2052a019ce3126ca0f92014c0991a5600da00fcd5b06863a3a005c0050002001c05c80570051002606c80171ad900160368009000200cc002803b1a6a02bc00f80c7013623cc0058d45010608fc0438d2915160292002c0330002002401d8d35003e0acc9b28d29007208fc6a280070222020c0338004807740a40004037800e39b40338e6a8067000481480010012007ca968d29006600f46a2824d1ae2020c003830b015e00dc000823d014600c454580c707d100ce00f803b026e0afc11c814517c203fc089803281ff020ca76842c8067001c0418d712a5a34a46ad8431085a169c02b834f012200cc9c580ff071234f45c34137857e4d6c11e4003826e000a09ec8bb000504ee13980028273056400141358272000a098c199000501c603880028197032c001412f82b6000a05bc0b7000500fe01f8269000504b601f825b000504ae0ab800282475234001412183aa000a08fc03f029d03e607c80028237000c01f88e6822b00fc5514113807e425a088c03f1581043e51a8002821b29cc001410b964e000a083c03f2055041601f810a820700fc81041018946000a07fc03f2a5103f669c800281ef3d3c00140f5807e1922079d46b000503bea19800281cf518c00140e3807e504206fd3df0005035e9b5800281a73e3400140d1a632000a063c03f245d030e01f90de81833ec400140bda62e000a05dc6a1000502e634d800281671b5400140af8a4e000a056c03f165d029e01f8aae812f00fc48f40958c12000a041c60d0005020601f82e680eb183c00140678d3e000a02ec6990005015e34e800280a300fc57a403b8006007ca968d291a8a09346b8860d012e03b4001860d23620a6c028935b26ca037a00fc0030c1e3f2c01d805703da40447c186391ae2095c00f4057807e000c02b8d711a5209346a282bf05ce425ca6682351b1d015e80680d324aa4d6c08d8119178100ee001860f013640a4005cd711a6a091c6a240098136002c01d8e7700120204767403b80120004005803b007b00fc800403b9d9e019c036824f1cba54b40f6901104ae18e400fce2900ea10b2004c00300160004003869f0c1e1834004801f2a5a46c41858311061a00f472e8e9f1d7a00ec4788fa30536247404a8e3e807b00fc0338ac1057e08f4018800480773b2c0b18e1a803f000c01f80070c1a1a7c73b8ac10076029c00f403b80ce19dc01d401f8006244c036860f014a0a9c72840098016000403680090482000c01f860f1226007c1598abf1cb9007e001803f000e1834307869f00ce007c32d80ad014900260368241001600049498789007a015c9cf8003007e183459d860f0bda45cc318892316524a3c004814480af002c0368241174d00f601f80030c1e0df459c401f9cd6058c8208e0e801703d4000801f010601b40018fcb000e54b488b81ef1ce60aa4110826f0a4e029c74a92fb0cb646fc00484d501e60b4402b806704a23a6434d860d014a017402a8a8b1d1e14646da80cb07d200f4749845705fa11cc00585730e7d020e00f800100da09441258e6d015e00c404140af8006183429384e1007e019c056ca8b245e0fa2053ce9502c64104709407587d2039c11e401f803e01d403680838006019c0038251049639b4728869f0c1a08f41858037806e033a03ad35b0001007e000806d05a209440038067003e3a64216952d2022051431c830b069e38a46c5803781ce021a00fc0030c1e0aca000c003000e007c041869f0c1e183405680011c0a00dc1129187065100de05680af015a07b401b8de88003026c6fa80ad0166342c00081ed01ea37a2000c003003e020c30780ad0166342c04d8df501e610cc053826f000e04ec112803500a6380c000941b100e1bec3778d8300ea09140b18de906223762059c999015902be4cc8d0a806f026c01b40ad807e000c04180a71f36001c34d80ad1bea2b0414f40ad80da000c1688de1014e007c041860d049608fc6858de92362424c14d40a7807e000c00f80830c1e0b9c6fa8a790442082c6f04097807e29e410789b312d1020e00180971c12))) (q (q (ReplayFast.packedGroup 5 0x3e4034812901a217b42de802900222d0c009400b800e00349b281450012000406885ed0166400c00a8027020a12c4005809101d2047c00b8288802b000406880b3025e3402006c00900020344059807d027e003433b84cb004a07d400d80df002a0064060807f022a009a00cc10d003a006200dd0f10306032c00cc0d5201a033a006c00109c10026003800101a202cc18680bd059a175c387400589ce0006003806d00ce02cc00080af007e006403e8101003644647dc918d00121b0c096842d020634040168007044203f48e6863700ce02bc040807d223246343618b9b0272193c07580b3157216fc096842d006605ac7dc81210c5208046878005001a035c1a880311c9212d4017867f0d022af2006c00700ce02bc88c918d010201f40968d0f173608847dc81210b4608040c88069245a003401a805319f600dc05784b5013e1bec3f08021010a010409980a68043001c03380b502a1002611085b5004219cc04e80088037001c033806d00020064040803f025a10b40168aa6803302cc00c804706da4c943fd8347249602f400d816701e1006603e8007007e00040368067025a10b400c802d01362a9a016c007061a4f9c05e40198136001c100803f0002019c057812d085a0d3c059809100da01546c692f1271626bc159865b0216038c081816b0032443c06f80d712e60d4401c8d0e8033001c4d792f100d2019c0168d0f00720d4419082ef000a00ec25a801902662b1201dd2f1012500e60188065005f01a401780188063244c196891c805f12d409980a715524152010d4c51c5204aa00cc069015a14cc09e4001807e001c97c852b00da019c05980271ec6006455c803307c202c4018802f0736132c1d48309061600e409481f9000200845538081020e044c13780910036031477c843d014203646938d33048635aa01cc027003206ac019c64d092e037a00dc0b3003500b6003830d01ba02f2013c007019e019c0934009800e033c033842c800f00240698007010604c41b98375018e3922004c0d3000e020c07b813106da0d4403a80af135e01a427b8027005a00241bd878900661eec3fa86af0cc22c2c9da8aaa8067001c069807525e100260698007010603dc098836d00ea02bc48e89410d5e39e403485ed09ee4bbc004402d812e023c07b8007015e02b403580d3010604c41b6806916a60142013c0d3000e020c07b8131084211ac013815306e60dd403a8427034202040e7402781de034c00380f7010602bc33983ab005a05c40b4810c803b037c247810c8037063406b400781a6001c09880d7019202f2003c01b0066034c00c812f0996001a00dd2f90071) (ReplayFast.packedGroup 4 0x34005891d122638040c4400b80160004273811b0212026c09680090002003c571806d002e01cc03480d10bda26fc60889e30402016c073865300222b9a00bc07d00da046c04d812d0012000406880b30122005c4df82210b6650f200bc00f00da2b8c000850d0a222a140738acb015a2094566400f80da01f4096809b0236042400c810f00d2003400480010166005c0328133015a006c4df80e10402003a00dc13300d2008c0738bad041e3b0403b401780fa04b404d811b0212006408780690016002400080d10bda0a14100801701ce006c00e8bad1d8201145d8401d801a144458b8efb122d006e6868df7048a37aa00bc0d9002e343200cc00b0012000400c813300da0a147dc8015019d006600380690016002400080d10bda2ea4056806d010a00641be830f0f121e3406b87df0ad616040118a8501ce1b8c5d64019810a0a1a002c00b0009004e006891d0d5e39e40f9400d8012000406882f706da03e407980bd064219cc054911300c1002e00680010016039c15980b302464d949ad80090b4203ec07680f9128a09b4009829b022204ec061810d0196033a009c0090002002c07380b3024600349ad93650b4203e4034812927ba004c48d802a8027000400580e7001a02cc09180fb01020024159806d137e4f749ad93650b42)) (q (ReplayFast.packedGroup 2 0x1d400a801e8007002c489800d123a00241009017000a01f400080d1021e003c03a84b10005003e00280690016244c340801280130014034800b1226003448e868100fa0004007810f0012039c00981b1202d0026000800900da26fc0028754801f01b40048001137e0014068800f00ea1d52007c00500d2) (q (ReplayFast.packedGroup 1 0xc04a8123000a04b408d81091415001600380010006034409785d500de0c2405e4003813604b4003800b001a000406885ed0012080400182211f72) (ReplayFast.packedGroup 0 0x59800101a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30227 : (runProg 6 (evenMask 217) (s30227,get4 s30227 0) p30227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h107 h110 h112 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5113 u84 84),Z864,Z864⟩,⟨Z1829,Z5982,Z1829,Z1829⟩,⟨(R Z2687 u56 56),(R Z7146 u98 98),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5270 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z6414,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4777 u76 76) u112 112),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5538 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2247,Z6726,Z2247,Z2247⟩,⟨Z3382,(R Z7808 u98 98),Z3382,Z3382⟩⟩,⟨⟨Z637,Z4927,Z637,Z637⟩,⟨(R u80 Z1635 80),(R (R Z5734 u112 112) u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6889,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1861,Z6046,Z1861,Z1861⟩,⟨Z2740,(R Z7251 u28 28),Z2740,Z2740⟩⟩,⟨⟨Z270,(R (R Z4501 u56 56) u120 120),Z270,Z270⟩,⟨Z1126,(R Z5330 u90 90),Z1126,Z1126⟩,⟨Z2041,Z6498,Z2041,Z2041⟩,⟨(R Z3118 u123 123),Z7639,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4838 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5584 u56 56) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2264,Z6795,Z2264,Z2264⟩,Z3430⟩,⟨⟨(R u80 Z681 80),Z4971,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u1 Z1672 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u117 117),(R Z6924 u98 98),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4023 u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R (R Z5184 u56 56) u84 84) u120 120),Z973,Z973⟩,⟨Z1899,Z6154,Z1899,Z1899⟩,⟨Z2837,(R Z7357 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4580 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1163 71),(R (R Z5366 u90 90) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6574,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7707 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1498 u125 125),(R (R Z5650 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,(R Z6831 u98 98),Z2318,Z2318⟩,Z3500⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5017 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1735,(R (R Z5800 u107 107) u112 112),Z1735,Z1735⟩,⟨Z2619,(R Z6982 u28 28),Z2619,Z2619⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,Z5235,Z1051,Z1051⟩,⟨Z1953,Z6359,Z1953,Z1953⟩,⟨(R u57 Z2943 57),Z7520,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1210,Z1210⟩,⟨(R (R Z2183 u98 98) u110 110),Z6666,(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z550,(R (R (R Z4901 u56 56) u76 76) u120 120),Z550,Z550⟩,⟨(R u91 Z1585 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2362 62),(R Z6861 u98 98),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3545⟩,⟨⟨(R u1 Z814 1),(R Z5059 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2658,Z7090,Z2658,Z2658⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,(R (R (R Z5135 u56 56) u84 84) u120 120),Z875,Z875⟩,⟨Z1833,(R Z5998 u98 98),Z1833,Z1833⟩,⟨Z2694,Z7165,Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z6434,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4789 u76 76) u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1368 91),(R Z5547 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2251,Z6737,Z2251,Z2251⟩,⟨Z3388,(R Z7815 u98 98),Z3388,Z3388⟩⟩,⟨⟨Z647,(R Z4933 u117 117),Z647,Z647⟩,⟨(R u80 Z1640 80),(R (R Z5740 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2507,(R Z6893 u98 98),Z2507,Z2507⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5159 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1865 u98 98),(R Z6062 u28 28),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2772,(R Z7267 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z288,Z4516,Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z5336 u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6518,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3123,(R Z7663 u98 98),Z3123,Z3123⟩⟩,⟨⟨Z440,(R Z4843 u76 76),Z440,Z440⟩,⟨Z1461,(R (R Z5605 u56 56) u120 120),Z1461,Z1461⟩,⟨(R (R Z2289 u107 107) u112 112),Z6801,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3443⟩,⟨⟨(R u80 Z689 80),Z4980,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,Z6946,Z2579,Z2579⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,(R Z5195 u90 90),Z980,Z980⟩,⟨(R Z1921 u117 117),Z6178,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7379,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4623 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5375 u90 90) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),(R Z6602 u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3247 127),Z7716,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1536 126),(R Z5663 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z6837,Z2334,Z2334⟩,Z3506⟩,⟨⟨(R u71 Z748 71),(R (R Z5025 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z1765,Z1765⟩,⟨Z2632,(R Z6995 u28 28),Z2632,Z2632⟩,Z3729⟩⟩,⟨⟨⟨Z155,Z4214,Z155,Z155⟩,⟨(R Z1073 u117 117),Z5241,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1971 u98 98) u110 110),Z6374,(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R u57 Z2947 57),Z7548,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4734 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5406 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2194,Z6690,Z2194,Z2194⟩,⟨Z3337,(R Z7759 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4910 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u91 Z1590 91),(R (R Z5705 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 Z2368 62),Z6869,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3551⟩,⟨⟨(R u1 Z825 1),(R (R Z5066 u84 84) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1817 u107 107),(R (R Z5854 u56 56) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u123 123),Z7102,(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R (R Z5141 u84 84) u112 112),Z882,Z882⟩,⟨Z1837,Z6015,Z1837,Z1837⟩,⟨(R Z2713 u120 120),(R Z7217 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4385 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R (R Z5295 u56 56) u112 112) u120 120),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6446,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3092 u64 64),Z7614,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R Z5559 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2255,Z6753,Z2255,Z2255⟩,⟨Z3415,Z7829,Z3415,Z3415⟩⟩,⟨⟨Z652,(R Z4942 u90 90),Z652,Z652⟩,⟨(R u80 Z1649 80),(R (R Z5750 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),(R (R Z5163 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1870 u98 98),Z6098,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u62 Z2789 62),Z7288,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z292,(R (R Z4543 u56 56) u120 120),Z292,Z292⟩,⟨(R u7 Z1141 7),(R Z5346 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z6538 u28 28) u98 98),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u62 Z3181 62),Z7678,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z454,(R (R Z4852 u76 76) u112 112),Z454,Z454⟩,⟨(R Z1472 u30 30),(R (R Z5618 u107 107) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6808 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3449⟩,⟨⟨(R u7 Z719 7),Z5002,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,(R (R Z5780 u56 56) u120 120),Z1715,Z1715⟩,⟨Z2593,(R Z6961 u28 28),Z2593,Z2593⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z5203 u90 90),Z989,Z989⟩,⟨Z1925,(R Z6202 u98 98),Z1925,Z1925⟩,⟨(R (R Z2874 u117 117) u120 120),Z7496,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6618 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7728,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4881 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1553,Z5670,Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6843 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨(R u80 Z798 80),(R Z5036 u112 112),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1787,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1787,Z1787⟩,⟨Z2642,Z7017,Z2642,Z2642⟩,Z3737⟩⟩,⟨⟨⟨Z161,Z4246,Z161,Z161⟩,⟨Z1077,(R (R Z5255 u56 56) u120 120),Z1077,Z1077⟩,⟨(R (R Z1976 u98 98) u110 110),Z6390,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4751 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2209,Z6702,Z2209,Z2209⟩,⟨Z3355,(R Z7768 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z620,(R (R Z4914 u84 84) u112 112),Z620,Z620⟩,⟨(R u127 Z1595 127),(R Z5713 u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2408,Z6876,Z2408,Z2408⟩,Z3568⟩,⟨⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R (R Z5866 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2669,Z7114,Z2669,Z2669⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z889,(R Z5149 u84 84),Z889,Z889⟩,⟨Z1851,Z6029,Z1851,Z1851⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7238 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4411 u56 56) u120 120),Z247,Z247⟩,⟨Z1121,Z5301,Z1121,Z1121⟩,⟨(R u71 Z2022 71),Z6482,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,Z7625,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z421 65),(R Z4821 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5573 u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2259,Z6774,Z2259,Z2259⟩,⟨Z3424,Z7849,Z3424,Z3424⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4948 u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1654,(R Z5759 u107 107),Z1654,Z1654⟩,⟨(R u121 Z2541 121),(R Z6909 u98 98),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3975 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1894,Z6126,Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4559,Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5356 u90 90) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6555 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u126 Z3200 126),(R Z7692 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z462,(R (R Z4859 u76 76) u107 107),Z462,Z462⟩,⟨Z1490,(R (R Z5640 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2308,Z6816,Z2308,Z2308⟩,Z3456⟩,⟨⟨(R u7 Z725 7),(R Z5008 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1726,Z1726⟩,⟨(R Z2610 u98 98),(R Z6972 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4091,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z5225,Z1032,Z1032⟩,⟨Z1934,Z6226,Z1934,Z1934⟩,⟨(R u57 Z2939 57),Z7510,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4684 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2157,Z6638,Z2157,Z2157⟩,⟨(R u126 Z3303 126),(R (R Z7746 u28 28) u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4892 u76 76),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5684 u56 56) u120 120),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u62 Z2354 62),(R Z6857 u98 98),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3525⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R (R Z5048 u56 56) u120 120),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1791,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1791,Z1791⟩,⟨Z2649,Z7048,Z2649,Z2649⟩,Z3757⟩⟩,⟨⟨⟨Z165,(R Z4275 u90 90),Z165,Z165⟩,⟨Z1089,Z5262,Z1089,Z1089⟩,⟨(R u7 Z1986 7),Z6406,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7584,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4768 u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5529 u56 56) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2243,Z6718,Z2243,Z2243⟩,⟨Z3373,(R Z7799 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z629,(R Z4921 u90 90),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5728 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2443 127),Z6884,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3591⟩,⟨⟨(R u65 Z853 65),(R (R Z5106 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5962,Z1825,Z1825⟩,⟨Z2680,Z7126,Z2680,Z2680⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z866,(R Z5121 u84 84),Z866,Z866⟩,⟨Z1830,Z5986,Z1830,Z1830⟩,⟨(R Z2689 u56 56),(R Z7147 u98 98),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1103,(R Z5273 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z6418 u98 98),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5539 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2248,Z6729,Z2248,Z2248⟩,⟨Z3384,(R Z7809 u98 98),Z3384,Z3384⟩⟩,⟨⟨Z641,(R Z4928 u107 107),Z641,Z641⟩,⟨Z1637,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1637,Z1637⟩,⟨(R (R Z2478 u16 16) u64 64),Z6890,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5155 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1862,Z6050,Z1862,Z1862⟩,⟨Z2741,(R Z7252 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z272,(R (R Z4503 u56 56) u120 120),Z272,Z272⟩,⟨Z1127,(R (R Z5331 u90 90) u107 107),Z1127,Z1127⟩,⟨Z2045,(R Z6502 u98 98),Z2045,Z2045⟩,⟨(R Z3119 u123 123),Z7641,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4839 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1427 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2266,(R Z6796 u28 28),Z2266,Z2266⟩,Z3434⟩,⟨⟨Z683,(R Z4972 u112 112),Z683,Z683⟩,⟨(R u1 Z1674 1),Z5766,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6925,Z2560,Z2560⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z974,Z974⟩,⟨Z1902,Z6155,Z1902,Z1902⟩,⟨Z2838,(R Z7358 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z304 7),Z4582,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6582,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R Z7708 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4866 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),Z5653,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,Z6832,Z2319,Z2319⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R (R Z5018 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1736,Z1736⟩,⟨Z2620,Z6988,Z2620,Z2620⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4176 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,Z5236,Z1054,Z1054⟩,⟨Z1954,(R Z6362 u28 28),Z1954,Z1954⟩,⟨(R u57 Z2944 57),(R Z7526 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4714 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1222,Z1222⟩,⟨(R Z2186 u98 98),Z6674,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z555,(R Z4904 u84 84),Z555,Z555⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5696,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u62 Z2364 62),Z6864,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3546⟩,⟨⟨(R u1 Z817 1),(R Z5060 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),Z1814,Z1814⟩,⟨(R Z2660 u123 123),Z7091,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5138 u84 84),Z877,Z877⟩,⟨Z1834,Z6002,Z1834,Z1834⟩,⟨Z2695,Z7168,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4379,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6435,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),(R Z7595 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1369 91),(R (R Z5548 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2252,Z6743,Z2252,Z2252⟩,⟨Z3390,Z7823,Z3390,Z3390⟩⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨(R u80 Z1642 80),(R (R Z5744 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,(R (R Z5160 u84 84) u107 107),Z921,Z921⟩,⟨(R Z1866 u98 98),Z6066,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u62 Z2777 62),Z7274,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z289,Z4524,Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),Z6519,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7669,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z446,(R (R (R Z4846 u56 56) u76 76) u120 120),Z446,Z446⟩,⟨(R Z1469 u30 30),(R Z5608 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6802,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3445⟩,⟨⟨(R Z703 u110 110),Z4981,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),(R Z5772 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z6955,Z2581,Z2581⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z5197 u90 90),Z982,Z982⟩,⟨(R Z1922 u117 117),Z6182,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7390,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4624 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5376 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),(R Z6606 u98 98),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 Z3257 127),Z7723,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4874 u76 76) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R Z5665 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R (R Z6840 u28 28) u98 98),Z2336,Z2336⟩,Z3508⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R (R (R Z5814 u56 56) u107 107) u120 120),Z1767,Z1767⟩,⟨Z2635,(R Z6996 u28 28),Z2635,Z2635⟩,Z3732⟩⟩,⟨⟨⟨Z156,(R Z4228 u112 112),Z156,Z156⟩,⟨(R Z1074 u117 117),(R Z5243 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1972 u98 98) u110 110),Z6378,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R u57 Z2948 57),Z7557,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z334,(R Z4745 u76 76),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5408 u90 90) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,Z6694,Z2196,Z2196⟩,⟨Z3351,(R Z7760 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4911 u84 84),Z599,Z599⟩,⟨(R u91 Z1591 91),Z5709,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,Z3563⟩,⟨⟨(R u1 Z827 1),(R Z5067 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1818,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1818,Z1818⟩,⟨(R Z2665 u123 123),Z7103,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R (R (R Z5145 u56 56) u84 84) u120 120),Z883,Z883⟩,⟨Z1838,Z6018,Z1838,Z1838⟩,⟨(R (R Z2714 u84 84) u120 120),Z7222,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,(R Z5296 u112 112),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6450,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7618,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1378 91),(R Z5562 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2256,(R Z6754 u28 28),Z2256,Z2256⟩,⟨Z3417,Z7835,Z3417,Z3417⟩⟩,⟨⟨Z657,(R (R Z4943 u90 90) u107 107),Z657,Z657⟩,⟨Z1650,(R (R Z5754 u107 107) u112 112),Z1650,Z1650⟩,⟨(R u57 Z2521 57),Z6898,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),(R (R Z5165 u84 84) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u62 Z2790 62),(R Z7322 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,Z4546,Z293,Z293⟩,⟨(R u7 Z1143 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u112 112),(R Z6542 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 Z3182 62),(R (R Z7689 u28 28) u98 98),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z456,(R Z4853 u76 76),Z456,Z456⟩,⟨Z1475,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1475,Z1475⟩,⟨(R (R Z2294 u76 76) u112 112),Z6812,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3451⟩,⟨⟨(R u7 Z720 7),Z5004,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1720,Z1720⟩,⟨Z2599,Z6965,Z2599,Z2599⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R Z5204 u90 90) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1927,Z6206,Z1927,Z1927⟩,⟨(R u57 Z2935 57),Z7497,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,(R Z5380 u90 90),Z1193,Z1193⟩,⟨(R Z2131 u107 107),(R Z6622 u98 98),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7741 u28 28) u98 98),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z515,(R (R Z4883 u76 76) u112 112),Z515,Z515⟩,⟨Z1556,(R (R Z5673 u107 107) u112 112),Z1556,Z1556⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6846 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5038 u112 112) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1788,(R Z5821 u112 112),Z1788,Z1788⟩,⟨Z2643,Z7026,Z2643,Z2643⟩,Z3738⟩⟩,⟨⟨⟨Z162,(R Z4259 u90 90),Z162,Z162⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z7573,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,Z6710,Z2212,Z2212⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩,⟨⟨Z621,(R Z4915 u84 84),Z621,Z621⟩,⟨(R u127 (R u91 Z1597 91) 127),(R (R Z5714 u56 56) u120 120),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2414,Z6877,Z2414,Z2414⟩,Z3569⟩,⟨⟨(R u65 Z847 65),(R (R Z5075 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1822,Z1822⟩,⟨Z2670,(R Z7118 u28 28),Z2670,Z2670⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z5150 u84 84) u112 112),Z897,Z897⟩,⟨Z1852,Z6030,Z1852,Z1852⟩,⟨(R (R Z2718 u84 84) u120 120),Z7243,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4412 u56 56) u120 120),Z267,Z267⟩,⟨Z1123,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z6486,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z7628,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4822 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5574 u56 56) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2260,Z6777,Z2260,Z2260⟩,Z3425⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1659,(R Z5761 u112 112),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u76 76) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R (R Z5176 u84 84) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1895,(R Z6130 u28 28),Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z7338,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4566,Z297,Z297⟩,⟨(R u7 Z1149 7),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6562 u28 28),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u126 Z3201 126),(R Z7695 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z464,(R (R Z4861 u76 76) u112 112),Z464,Z464⟩,⟨(R Z1495 u125 125),(R (R Z5644 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,(R Z6819 u28 28),Z2310,Z2310⟩,Z3458⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5009 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1729,(R (R Z5797 u107 107) u112 112),Z1729,Z1729⟩,⟨(R Z2611 u98 98),Z6976,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4095 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5231 u117 117),Z1044,Z1044⟩,⟨Z1935,Z6350,Z1935,Z1935⟩,⟨(R u57 Z2940 57),(R Z7512 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4686,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R (R Z5388 u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2159,Z6642,Z2159,Z2159⟩,⟨Z3317,(R Z7749 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R (R Z5690 u56 56) u112 112) u120 120),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u62 Z2356 62),(R Z6858 u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3528⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨Z1794,(R (R Z5835 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2651,Z7082,Z2651,Z2651⟩,Z3759⟩⟩,⟨⟨⟨Z166,(R (R Z4279 u90 90) u107 107),Z166,Z166⟩,⟨(R Z1097 u30 30),(R Z5264 u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),(R Z6409 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7586,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4771 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5532,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2244,Z6720,Z2244,Z2244⟩,⟨Z3375,(R Z7801 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z631,Z4923,Z631,Z631⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6885,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3593⟩,⟨⟨(R u65 Z854 65),(R (R Z5108 u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1826,Z5966,Z1826,Z1826⟩,⟨Z2681,(R Z7131 u28 28),Z2681,Z2681⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R (R (R Z5124 u56 56) u84 84) u120 120),Z869,Z869⟩,⟨Z1831,(R Z5990 u28 28),Z1831,Z1831⟩,⟨Z2690,Z7158,Z2690,Z2690⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4304 u56 56) u90 90) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5274 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6422,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4782 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1312 u28 28),(R Z5542 u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2249,Z6734,Z2249,Z2249⟩,⟨Z3385,(R Z7810 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z644,Z4931,Z644,Z644⟩,⟨(R u80 Z1638 80),(R Z5736 u112 112),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6891 u28 28),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5157 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1863,Z6058,Z1863,Z1863⟩,⟨Z2743,(R Z7256 u28 28),Z2743,Z2743⟩⟩,⟨⟨Z286,(R (R Z4504 u56 56) u120 120),Z286,Z286⟩,⟨Z1128,(R (R Z5333 u90 90) u112 112),Z1128,Z1128⟩,⟨Z2048,Z6506,Z2048,Z2048⟩,⟨(R Z3120 u123 123),(R Z7647 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4840 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5598,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2268,(R Z6798 u98 98),Z2268,Z2268⟩,Z3437⟩,⟨⟨Z684,(R Z4975 u117 117),Z684,Z684⟩,⟨(R u65 Z1698 65),(R Z5768 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z6926,Z2573,Z2573⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4037 u56 56) u76 76) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R (R Z5188 u84 84) u117 117),Z976,Z976⟩,⟨Z1919,Z6158,Z1919,Z1919⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7372 u98 98),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z6586,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7713,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4869 u76 76) u107 107) u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R Z5656 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2320,Z6834,Z2320,Z2320⟩,Z3503⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1737,(R Z5805 u107 107),Z1737,Z1737⟩,⟨Z2623,Z6990,Z2623,Z2623⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z5237,Z1070,Z1070⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R Z7529 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4723 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z5401 u90 90) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2187 u98 98) u110 110),Z6682,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z561,(R (R Z4905 u84 84) u90 90),Z561,Z561⟩,⟨(R u127 Z1588 127),(R (R Z5699 u56 56) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 Z2365 62),Z6865,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3547⟩,⟨⟨(R u1 Z819 1),(R Z5063 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),(R (R Z5848 u112 112) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2661 u123 123),Z7096,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z878,(R (R Z5139 u84 84) u107 107),Z878,Z878⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,⟨Z2700,(R Z7205 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4380,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1109,(R Z5285 u112 112),Z1109,Z1109⟩,⟨(R u71 Z2012 71),Z6438,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z7596 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R (R Z4792 u76 76) u90 90) u112 112),Z387,Z387⟩,⟨(R u91 Z1372 91),Z5549,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2253,Z6744,Z2253,Z2253⟩,⟨Z3412,Z7825,Z3412,Z3412⟩⟩,⟨⟨Z650,(R Z4938 u90 90),Z650,Z650⟩,⟨(R u80 Z1644 80),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1867 u98 98),Z6074,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u62 Z2780 62),Z7278,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z290,(R Z4528 u112 112),Z290,Z290⟩,⟨(R u7 Z1137 7),(R Z5338 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,Z6526,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7674,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z452,(R Z4847 u76 76),Z452,Z452⟩,⟨(R Z1470 u30 30),(R Z5610 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6804,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3446⟩,⟨⟨Z705,(R Z4995 u112 112),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z6957,Z2582,Z2582⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4059 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z983,(R Z5198 u90 90),Z983,Z983⟩,⟨(R Z1923 u117 117),Z6190,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u127 Z2868 127),Z7490,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4639 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5377 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6610 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7724,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z493,(R (R Z4879 u76 76) u117 117),Z493,Z493⟩,⟨(R u126 Z1542 126),Z5666,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩,Z3512⟩,⟨⟨(R u71 Z751 71),(R Z5029 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5817 u112 112),Z1773,Z1773⟩,⟨Z2637,(R Z6999 u28 28),Z2637,Z2637⟩,Z3733⟩⟩,⟨⟨⟨Z158,(R Z4240 u117 117),Z158,Z158⟩,⟨(R Z1075 u117 117),(R (R Z5244 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1974 u110 110),Z6382,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2951 121),Z7559,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4747 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5409 u56 56) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,Z6695,Z2198,Z2198⟩,⟨Z3352,(R Z7761 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R Z4912 u84 84) u107 107),Z609,Z609⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z5710 u112 112),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2402,Z6874,Z2402,Z2402⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5860 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2666,Z7105,Z2666,Z2666⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R Z5146 u84 84),Z884,Z884⟩,⟨Z1849,Z6022,Z1849,Z1849⟩,⟨(R (R Z2715 u84 84) u120 120),Z7223,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4391,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,(R Z5299 u117 117),Z1118,Z1118⟩,⟨(R u71 Z2019 71),(R Z6462 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7623,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4797 u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2257,(R Z6769 u28 28),Z2257,Z2257⟩,⟨Z3420,Z7844,Z3420,Z3420⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4945 u90 90) u112 112),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u80 Z1651 80),(R Z5756 u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2522 57),Z6899,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R Z943 u27 27),(R (R Z5168 u84 84) u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1879,Z6114,Z1879,Z1879⟩,⟨(R u62 Z2792 62),(R Z7333 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5350 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u120 120),(R Z6550 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3191 62),(R Z7690 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z459,(R (R (R Z4856 u56 56) u76 76) u120 120),Z459,Z459⟩,⟨Z1485,(R (R Z5629 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2295,Z6813,Z2295,Z2295⟩,Z3452⟩,⟨⟨(R u7 Z722 7),(R Z5005 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R Z5786 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2607 u98 98),Z6966,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4083,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨Z1928,Z6214,Z1928,Z1928⟩,⟨(R u57 Z2936 57),Z7499,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4664 u56 56) u112 112) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R (R Z5382 u90 90) u107 107),Z1199,Z1199⟩,⟨Z2136,(R Z6626 u98 98),Z2136,Z2136⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7742 u28 28) u98 98),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1574 u27 27),(R (R (R Z5677 u56 56) u107 107) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6847 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3522⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R (R Z5039 u56 56) u112 112) u120 120),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨Z1789,(R (R Z5825 u56 56) u120 120),Z1789,Z1789⟩,⟨Z2645,Z7032,Z2645,Z2645⟩,Z3741⟩⟩,⟨⟨⟨Z163,(R Z4263 u90 90),Z163,Z163⟩,⟨Z1082,Z5260,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6398,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),(R (R Z5518 u56 56) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z6713,Z2213,Z2213⟩,⟨Z3359,Z7789,Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R Z4917 u84 84) u117 117),Z625,Z625⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2423,Z6879,Z2423,Z2423⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,Z5954,Z1823,Z1823⟩,⟨Z2674,Z7123,Z2674,Z2674⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z5151 u84 84),Z909,Z909⟩,⟨Z1853,Z6031,Z1853,Z1853⟩,⟨Z2722,Z7244,Z2722,Z2722⟩⟩,⟨⟨Z268,Z4414,Z268,Z268⟩,⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨Z2030,Z6490,Z2030,Z2030⟩,⟨Z3116,(R Z7633 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2261,Z6793,Z2261,Z2261⟩,Z3427⟩,⟨⟨(R u80 Z679 80),(R Z4950 u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1663 1),Z5762,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,(R Z6138 u98 98),Z1897,Z1897⟩,⟨(R (R Z2821 u117 117) u120 120),Z7339,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z298,(R (R Z4577 u56 56) u120 120),Z298,Z298⟩,⟨(R u71 Z1158 71),(R Z5363 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z6566 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7700,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z473,(R Z4862 u76 76),Z473,Z473⟩,⟨(R Z1496 u125 125),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2313,Z6824,Z2313,Z2313⟩,Z3491⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5014 u112 112),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1732,(R (R (R Z5798 u107 107) u112 112) u117 117),Z1732,Z1732⟩,⟨(R Z2612 u98 98),Z6978,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z5232 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7517,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4699 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R (R Z5390 u90 90) u112 112),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2161,Z6646,Z2161,Z2161⟩,⟨Z3318,(R Z7750 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1580 91),(R Z5691 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2358 62),(R Z6859 u98 98),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3530⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R Z5052 u117 117),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨Z1797,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1797,Z1797⟩,⟨Z2652,Z7084,Z2652,Z2652⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4283 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1098 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4774 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2245,(R Z6723 u98 98),Z2245,Z2245⟩,⟨Z3378,(R Z7803 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5732 u112 112),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6887,Z2459,Z2459⟩,Z3594⟩,⟨⟨(R u65 Z856 65),(R (R Z5111 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1827,Z5974,Z1827,Z1827⟩,⟨Z2682,(R Z7132 u28 28),Z2682,Z2682⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R Z5125 u84 84),Z873,Z873⟩,⟨Z1832,Z5994,Z1832,Z1832⟩,⟨(R Z2691 u56 56),Z7163,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z194,(R Z4306 u90 90),Z194,Z194⟩,⟨Z1106,(R (R Z5278 u107 107) u112 112),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6430,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7593 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4787 u76 76) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5544 u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2250,Z6735,Z2250,Z2250⟩,⟨Z3386,(R Z7813 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z646,Z4932,Z646,Z646⟩,⟨Z1639,(R Z5739 u117 117),Z1639,Z1639⟩,⟨(R (R Z2480 u16 16) u64 64),Z6892,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5158 u84 84) u107 107) u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1864,Z6059,Z1864,Z1864⟩,⟨Z2744,(R Z7266 u98 98),Z2744,Z2744⟩⟩,⟨⟨Z287,Z4508,Z287,Z287⟩,⟨Z1129,(R Z5335 u90 90),Z1129,Z1129⟩,⟨Z2052,Z6514,Z2052,Z2052⟩,⟨(R Z3121 u123 123),(R Z7650 u28 28),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z436,(R (R Z4842 u76 76) u112 112),Z436,Z436⟩,⟨Z1447,(R Z5604 u117 117),Z1447,Z1447⟩,⟨Z2282,Z6800,Z2282,Z2282⟩,Z3441⟩,⟨⟨Z686,(R (R Z4976 u56 56) u120 120),Z686,Z686⟩,⟨(R u65 Z1700 65),(R Z5769 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z6927,Z2576,Z2576⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R (R (R Z5190 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨(R Z1920 u117 117),Z6162,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2848 u56 56),(R Z7375 u98 98),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4614 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),Z6594,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3245 127),Z7714,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4870 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1535 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z6835,Z2332,Z2332⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R Z5024 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1738,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1738,Z1738⟩,⟨Z2630,(R (R Z6993 u28 28) u98 98),Z2630,Z2630⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R (R Z4180 u56 56) u84 84) u120 120),Z141,Z141⟩,⟨(R Z1072 u117 117),(R Z5238 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1966,(R Z6370 u98 98),Z1966,Z1966⟩,⟨(R u57 Z2946 57),(R Z7541 u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4724 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2188 u98 98) u110 110),Z6686,(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3328,(R Z7757 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4907 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u127 Z1589 127),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u62 Z2367 62),Z6867,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3550⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R (R Z5850 u56 56) u112 112) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2663 u123 123),(R Z7097 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5140 u84 84),Z879,Z879⟩,⟨Z1836,Z6014,Z1836,Z1836⟩,⟨Z2706,Z7210,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4382,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z5289 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z6442,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7607 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4793 u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2254,Z6746,Z2254,Z2254⟩,⟨Z3413,Z7828,Z3413,Z3413⟩⟩,⟨⟨Z651,(R Z4941 u90 90),Z651,Z651⟩,⟨(R u80 Z1646 80),(R Z5748 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2515 57),Z6896,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z940,Z940⟩,⟨(R Z1868 u98 98),Z6094,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u62 Z2781 62),Z7285,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R Z4540 u117 117),Z291,Z291⟩,⟨(R u7 Z1139 7),(R Z5341 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z6530,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7676,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z453,(R Z4849 u76 76),Z453,Z453⟩,⟨(R Z1471 u30 30),(R (R Z5614 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6807,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),(R (R Z4999 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1706 u98 98),Z5777,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2585,Z6960,Z2585,Z2585⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z986,(R (R Z5199 u90 90) u107 107),Z986,Z986⟩,⟨Z1924,(R Z6194 u28 28),Z1924,Z1924⟩,⟨(R u127 Z2869 127),(R Z7491 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4640 u56 56) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),(R Z6614 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7725,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z500,(R (R (R Z4880 u56 56) u76 76) u120 120),Z500,Z500⟩,⟨(R u126 Z1546 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6842 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨(R u80 Z787 80),(R (R Z5033 u56 56) u120 120),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1779,(R (R Z5819 u112 112) u117 117),Z1779,Z1779⟩,⟨Z2640,Z7016,Z2640,Z2640⟩,Z3735⟩⟩,⟨⟨⟨Z160,(R (R Z4243 u56 56) u120 120),Z160,Z160⟩,⟨Z1076,Z5245,Z1076,Z1076⟩,⟨(R (R Z1975 u98 98) u110 110),Z6386,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u121 Z2952 121),Z7562,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1235,Z1235⟩,⟨Z2207,Z6698,Z2207,Z2207⟩,⟨Z3353,(R Z7764 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4913 u84 84),Z615,Z615⟩,⟨(R u127 Z1594 127),Z5712,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2406,Z6875,Z2406,Z2406⟩,Z3566⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1820,Z1820⟩,⟨Z2668,(R Z7108 u28 28),Z2668,Z2668⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R Z5148 u84 84) u107 107),Z887,Z887⟩,⟨Z1850,Z6026,Z1850,Z1850⟩,⟨(R Z2716 u84 84),(R Z7228 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R (R Z5300 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7624,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4817 u76 76) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5569 u56 56) u112 112) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2258,(R Z6771 u98 98),Z2258,Z2258⟩,⟨Z3422,Z7846,Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4946 u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u80 Z1652 80),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2535 121),Z6900,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3903 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z954 91),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z7335 u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z295,(R Z4555 u107 107),Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5353 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6554 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7691 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z461,(R Z4857 u76 76),Z461,Z461⟩,⟨Z1487,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1487,Z1487⟩,⟨Z2304,Z6814,Z2304,Z2304⟩,Z3454⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5792 u107 107) u117 117),Z1724,Z1724⟩,⟨Z2608,Z6969,Z2608,Z2608⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1030,(R Z5206 u90 90),Z1030,Z1030⟩,⟨Z1931,Z6218,Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z7508,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4683 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5385 u90 90) u107 107),Z1203,Z1203⟩,⟨Z2151,Z6634,Z2151,Z2151⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7743 u28 28) u98 98),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1577 u63 63),(R Z5678 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2351 62),(R Z6856 u98 98),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3524⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R Z5044 u56 56) u120 120),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨Z1790,(R (R Z5829 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2646,Z7042,Z2646,Z2646⟩,Z3756⟩⟩,⟨⟨⟨Z164,(R Z4268 u90 90),Z164,Z164⟩,⟨Z1088,(R Z5261 u112 112),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6402,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7583,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4766 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5519,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨Z3372,(R Z7798 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z628,(R (R (R Z4918 u56 56) u84 84) u120 120),Z628,Z628⟩,⟨Z1606,(R Z5725 u112 112),Z1606,Z1606⟩,⟨(R u127 Z2441 127),Z6881,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3589⟩,⟨⟨(R u65 Z851 65),(R (R Z5086 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨Z2675,Z7124,Z2675,Z2675⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1854,Z6034,Z1854,Z1854⟩,⟨Z2735,Z7246,Z2735,Z2735⟩⟩,⟨⟨Z269,(R (R Z4459 u56 56) u120 120),Z269,Z269⟩,⟨Z1125,(R (R Z5310 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2032,(R Z6494 u28 28),Z2032,Z2032⟩,⟨Z3117,Z7638,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5582 u117 117),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2262,Z6794,Z2262,Z2262⟩,Z3428⟩,⟨⟨(R u80 Z680 80),Z4968,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1666 1),(R Z5764 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4010 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z5181 u84 84),Z971,Z971⟩,⟨Z1898,Z6142,Z1898,Z1898⟩,⟨Z2825,Z7348,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4579 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5365 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z6570 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z7705 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,(R (R Z4864 u76 76) u117 117),Z484,Z484⟩,⟨(R Z1497 u125 125),(R Z5648 u117 117),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2316,(R Z6829 u28 28),Z2316,Z2316⟩,Z3498⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5015,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1734,(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),Z1734,Z1734⟩,⟨Z2613,Z6980,Z2613,Z2613⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5233,Z1049,Z1049⟩,⟨Z1940,Z6358,Z1940,Z1940⟩,⟨(R u57 Z2942 57),Z7518,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u56 56),(R (R Z5393 u90 90) u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2166,Z6650,Z2166,Z2166⟩,⟨Z3319,(R Z7752 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z548,(R (R Z4899 u76 76) u117 117),Z548,Z548⟩,⟨(R u127 Z1583 127),Z5693,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 Z2360 62),(R Z6860 u98 98),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3531⟩,⟨⟨Z811,(R (R Z5054 u56 56) u120 120),Z811,Z811⟩,⟨Z1803,(R Z5841 u112 112),Z1803,Z1803⟩,⟨Z2655,(R Z7085 u28 28),Z2655,Z2655⟩,Z3762⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1101 u30 30),Z5269,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6411 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7589 u28 28) u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4775 u76 76) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5535 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2246,Z6725,Z2246,Z2246⟩,⟨Z3380,(R Z7806 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨Z1633,(R Z5733 u112 112),Z1633,Z1633⟩,⟨(R Z2475 u64 64),Z6888,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3596⟩,⟨⟨Z859,(R (R (R Z5112 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨Z1828,Z5978,Z1828,Z1828⟩,⟨Z2686,(R Z7136 u28 28),Z2686,Z2686⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30227 ok30227)
