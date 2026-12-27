import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s36279 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539307) (lf 7969885249331675054128) (lf 155659)) (node (lf 100067236438178) (lf 8412697168098940895260) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564335817) (lf 7822320309438543102010) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 1130512369530224682) (lf 1941733) (lf 1941733))) (node (node (lf 1695889) (lf 15033171979) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 109962706092076) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 954873079279550536) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 828744804203675660) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261056275853262868) (lf 954857684640038936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103916399583387) (lf 9372062976718496792620) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 1144050653250650198) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 828747003763834900) (lf 3293455) (lf 3293455))) (node (node (lf 10671579287) (lf 6862963500321660567580) (lf 10671579287) (lf 10671579287)) (node (lf 869298094524989600) (lf 125359358771296) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023779) (lf 972858891627593748) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 828752502127362080) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3506553) (lf 1071965575314260038) (lf 1597603)) (node (lf 102816082665643) (lf 9372062967922403770396) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432397) (lf 9150566947541339553850) (lf 5436432397) (lf 5436432397)) (node (lf 1958065) (lf 134704134553680) (lf 1958065) (lf 1958065))) (node (node (lf 11879456909) (lf 105558888153099) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 7084387488397454164012) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 9150593976835685220424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 6493974566855176880140) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 868376) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 12482953274) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1810525) (lf 1026943867457142880) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 7674593213570546450452) (lf 3375389) (lf 3375389))) (node (node (lf 123705863954589) (lf 119857237147676) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 8043618185729653817398) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1130496975293464602) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 972865486751203360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 11068532859376786243596) (lf 15301640232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 8043681241621995257920) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 138001997611078) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 7114244107) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 9371810775139363586092) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106603593) (lf 1144030862041071700) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007229) (lf 7453250294686092181516) (lf 2007229) (lf 2007229))) (node (node (lf 10478164982626875768844) (lf 1144019866924613656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200686117023) (lf 136352327729216) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 138000118751274) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 7969714098252183502870) (lf 3424553) (lf 3424553))) (node (node (lf 3422871587) (lf 7379562406379015110684) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 9150485880549023481910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 101165808181280) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 7305793448880598712356) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 11543085067) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 981894675969933352) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 8412697187890150195264) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056518695862450) (lf 6051198665889813790732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238650343447) (lf 774704900767711256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12886417590) (lf 1116987273641639980) (lf 12886417590) (lf 12886417590)) (node (lf 53332287234073) (lf 1008926169741606998) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204511707326) (lf 7969849200743446724620) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8117414155484147122316) (lf 126450683002904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 175926223028272) (lf 14227947604) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 134702523580428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506487) (lf 7969885235038023893014) (lf 3506487) (lf 3506487))) (node (node (lf 10773348923200854310916) (lf 9150485866255372320796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1477229061658452036) (lf 8486511180285328752694) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 61030076801099) (lf 1130514568150859812) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309923) (lf 101166210596902) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 882809992917844030) (lf 548883)) (node (lf 1035927981531652258) (lf 9371927859933582409756) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107553867) (lf 9371846811632964010042) (lf 6107553867) (lf 6107553867)) (node (lf 69826438324327) (lf 138000118562858) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1026930672914841672) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743))) (node (node (lf 50031738724379) (lf 1116987273641295896) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 116560447045686) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 9150593986731289870426) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 7969687075554907602964) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 774704903586414620) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 828759099197227040) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 118759604600920) (lf 4630683653)) (node (lf 837765199746654346) (lf 94563771711528) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6241738765) (lf 1008908578226700346) (lf 6241738765) (lf 6241738765)) (node (lf 15906513073) (lf 16443179102) (lf 15906513073) (lf 15906513073))) (node (node (lf 1712273) (lf 1144019866924613643) (lf 1712273) (lf 1712273)) (node (lf 864788446912544912) (lf 8043618180232095678508) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 9371972920119112007752) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 7453205258689818394636) (lf 1007675) (lf 1007675))) (node (node (lf 8043618171440365453450) (lf 864791188308672536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956087) (lf 126456320278586) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869853) (lf 1117015860944126048) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 882806691967041556) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454621) (lf 10469851164) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 9371783759039157452854) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1130511268944838682) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539277) (lf 7305676355290286866468) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13422952580) (lf 1138712) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059277) (lf 17046683688) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 900825485704495168) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 111058526912586) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091763) (lf 900814490588217388) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 9150566961834990714964) (lf 66526963769431) (lf 66526963769431)) (node (lf 1126034063100707004) (lf 8781415867995595816972) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 121506840682651) (lf 1026930672914726936) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551866543) (lf 119860189937736) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 666609718516678668) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715))) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278210) (lf 8486457137089800208438) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892581) (lf 1130514567882424352) (lf 1892581) (lf 1892581)) (node (lf 3440987) (lf 7969885242734605287460) (lf 3440987) (lf 3440987)))) (node (node (node (lf 95118293082253) (lf 981879282806915083) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 1008922871206674472) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 9371954901322555981888) (lf 15101206735) (lf 15101206735)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 85767678558232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136352328261814) (lf 981879283881033772) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930389) (lf 1026943867054456918) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 7674737324360576057356) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1035951066443415576) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 15033172054) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 1130514566540247052) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440955) (lf 6051252716781923729434) (lf 3440955) (lf 3440955))) (node (node (lf 125355869642914) (lf 8412670146501176623132) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013063) (lf 9150611981338590085174) (lf 119311039013063) (lf 119311039013063)) (node (lf 109412288176133265261609034) (lf 1130496976098770982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457381) (lf 7969930279830390702118) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 891820490707484740) (lf 1204357)) (node (lf 162730942472228) (lf 9150593952646429409308) (lf 162730942472228) (lf 162730942472228)) (node (lf 99740291233317385788735498) (lf 981886979388653626) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1130514568956166192) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731789) (lf 16643981323) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 136350985551916) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726246480931749908) (lf 1144024264971305032) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 12885426200) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224218816401005428890) (lf 125356540198966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 9150612001129799385178) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 7305631310497920057364) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 9150359765465805717532) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 1130514567211335702) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408201) (lf 882806692772347936) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1613957) (lf 3473789) (lf 7969903274725300846660) (lf 1613957)) (node (lf 26941055131685) (lf 12214255656) (lf 26941055131685) (lf 26941055131685)) (node (lf 7315529741) (lf 9371972912422530613306) (lf 7315529741) (lf 7315529741)) (node (lf 958547) (lf 1130514569895690302) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1026930672914726923) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9371783753541599313964) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 1144024264971468872) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007725) (lf 7305649320498383061004) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236557) (lf 981886979388424216) (lf 18143888236557) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 109964048269376) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 761941) (lf 1117018059967381604) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 7453367392674450538516) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453079196) (lf 8264961085922410414108) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276696404162) (lf 864791191127326774) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400242012120989734) (lf 1130522264061280282) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375445) (lf 7305703376888051138596) (lf 3375445) (lf 3375445)))) (node (node (node (lf 106507) (lf 10469212171) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 981886979388424232) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 8412670166292385923136) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 134704133816400) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1144034160575987723) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 954857686116761644) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882073) (lf 9150593983432754987092) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544902529118) (lf 882806691430170636) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 121506572230797) (lf 116554004594712) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084410014100092207262) (lf 13422641224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 105785658223678075989245982) (lf 1130485979237498892) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 7969786155846221561878) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 9371810766343270563868) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1026920777310191670) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 134700912590880) (lf 16711999689) (lf 16711999689)) (node (lf 3277151) (lf 7231889380094826070054) (lf 3277151) (lf 3277151)))) (node (node (node (lf 774698310208405636) (lf 12885426187) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 7114244136) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 9371981922920320254016) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 10604437650) (lf 85769020735512) (lf 10604437650) (lf 10604437650)) (node (lf 34638576050203) (lf 9150593961442522431532) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866671304) (lf 1035953265466703958) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 7969903243938975268876) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 136347495776280) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 16643981398) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709823778976) (lf 1130488178797658132) (lf 123709823778976) (lf 123709823778976)) (node (lf 3244351) (lf 7674566195271317061658) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642884) (lf 9371900838335818137628) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270279) (lf 9371981917422762115126) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176132714901618730) (lf 1130512369261789222) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408231) (lf 1071957877793341482) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335435) (lf 3408249) (lf 107764488323140) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1035913683316555804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119860392116362) (lf 8265123232001670463546) (lf 119860392116362) (lf 119860392116362)) (node (lf 1958125) (lf 138001461477438) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 981886982677020730) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 8043600165833586163756) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 121510330785989) (lf 9150566955237920948296) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307144792) (lf 693631314737446924) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120407060603027) (lf 14630469656) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 139650191573046) (lf 12685107357) (lf 12685107357)) (node (lf 1126020867820241050) (lf 9371981937213971415130) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162395) (lf 7231862348601457147924) (lf 3162395) (lf 3162395))) (node (node (lf 87045020344130017658339344) (lf 105563585773596) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 16643981418) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 1130534358420930582) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 101165807943712) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 972888576495386698) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 14227767336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124504285802430476) (lf 1144016568390074426) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1007715) (lf 1103500669115629636) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 8265006130714777223212) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151174) (lf 1026937269984608340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056413) (lf 747674510265991180) (lf 2056413) (lf 2056413))) (node (node (lf 51129505521677) (lf 105558888153112) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200686117051) (lf 123158187999296) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832853205) (lf 9372063008604333998182) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 972858889681436692) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 7379535384781250838556) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404100) (lf 8043681236124437119030) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911047) (lf 1130494776672829472) (lf 16040911047) (lf 16040911047)) (node (lf 3490133) (lf 936849888569327652) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1155211) (lf 1144000075715018763) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 1008911876090232872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1026926274868330560) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 138004682096734) (lf 2056371) (lf 2056371))) (node (node (lf 116558702747794) (lf 125351439925259) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076626847213796245654) (lf 1008900880974135340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 9150621005030519259220) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204310388927) (lf 972878683977744396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6936696433977169445004) (lf 116555346771992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9371810785588483047582) (lf 119860995244116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018385) (lf 1130493675819008012) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 972878684648833046) (lf 3309873) (lf 3309873))) (node (node (lf 15235113123) (lf 8265042150715703230492) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 8486484158687564480566) (lf 48933703852101) (lf 48933703852101)) (node (lf 136354878750920) (lf 1130500274499485732) (lf 136354878750920) (lf 136354878750920)) (node (lf 3408225) (lf 891813892429758502) (lf 3408225) (lf 3408225)))) (node (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1117015860944044072) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8043735289215570313288) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 123151745089560) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104751532957843482) (lf 9371972904725949218860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454554312) (lf 126450951569494) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 1071933684510867468) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 864776894657396764) (lf 6375858207) (lf 6375858207)) (node (lf 869299194305118384) (lf 126458467762266) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 134702523645972) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))) (node (node (lf 88858040197222780681601030) (lf 85769021210652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 8043645209526441345082) (lf 14564270277) (lf 14564270277)) (node (lf 7315742765) (lf 1130534359494672422) (lf 7315742765) (lf 7315742765)) (node (lf 3391851) (lf 972878686393663536) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 7969903263730184568880) (lf 286731)) (node (lf 126455515504802) (lf 8486484144393913319452) (lf 126455515504802) (lf 126455515504802)) (node (lf 1712329) (lf 8412616119798322495546) (lf 1712329) (lf 1712329)) (node (lf 1941677) (lf 1130514568553513002) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 15033524320) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9150539933640156676168) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7453160222693544607756) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261056276323049494) (lf 94563771711512) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 105015911276715) (lf 102266795671606) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 8412724223781565628506) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 12819095707) (lf 7084324429206577840156) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 126458870415456) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 137998642167828) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 7453223284083444187168) (lf 3522881) (lf 3522881)))) (node (node (node (lf 873787397950750852) (lf 3539321) (lf 936859785516154954) (lf 873787397950750852)) (node (lf 102815948431523) (lf 11543085096) (lf 102815948431523) (lf 102815948431523)) (node (lf 6241738821) (lf 9371927876426256826426) (lf 6241738821) (lf 6241738821)) (node (lf 16040730801) (lf 138002669437008) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 981890277923356683) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 7379535393577343860780) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 9371954905720602493000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 828750301761896460) (lf 1040507) (lf 1040507))) (node (node (lf 6862900449933387776138) (lf 16643981336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 119859250413626) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 9150612004428334268512) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 7969741118750436147220) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 8486340043499488362550) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 1130500273828397082) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 8781623044573571514400) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 15435874344) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8265042170506912530496) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1130534361642156102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 139646433148939) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 7822320301741961707564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882133) (lf 8265123246295321624660) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 7674611223571009454092) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 954873077803057176) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 139650862661696) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 138001460928574) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457321) (lf 6272631657866327261206) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 7822284264148849655836) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768226848774) (lf 9371846809433940754486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941383) (lf 1130507970812559392) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 7674728330355460833316) (lf 3490135) (lf 3490135)))) (node (node (node (lf 3020136461) (lf 11543863340) (lf 3020136461) (lf 3020136461)) (node (lf 3288719399) (lf 1008916274136809512) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 9371927879724791709760) (lf 6510223433) (lf 6510223433)) (node (lf 991349) (lf 6124985642184786214924) (lf 991349) (lf 991349))) (node (node (lf 47832447000599) (lf 10469212184) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 8265123224305089069100) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769369) (lf 1026940568519524438) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 855760901323079692) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615890572) (lf 136347495612440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028256) (lf 136353669906516) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 1130507969470382092) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 7969903249436533407766) (lf 3522871) (lf 3522871))) (node (node (lf 125905692565667) (lf 9371846795140289593372) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 9150593966940080570422) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076801067) (lf 1103500666968145956) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375461) (lf 1071957877524906022) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 891817192172601406) (lf 548899)) (node (lf 26940786663461) (lf 8412724189696705167388) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181393995) (lf 8412670162993851039802) (lf 7181393995) (lf 7181393995)) (node (lf 13503516619794991923246) (lf 1130534359763107882) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 868359) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 125355869110316) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1035937872303800392) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 828747003226963980) (lf 17114783975) (lf 17114783975))) (node (node (lf 85231410240267290920763402) (lf 1144008871808172056) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 12214517814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 9371954915616207143002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 6051252713483388846100) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749209) (lf 8043555121041219354652) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 134702523662358) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7231916398394055458848) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 3391869) (lf 1071975470918910040) (lf 1155205)) (node (lf 837764100167843978) (lf 981879282806915112) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7315480589) (lf 9150593969139103825978) (lf 7315480589) (lf 7315480589)) (node (lf 1712305) (lf 138004682702958) (lf 1712305) (lf 1712305))) (node (node (lf 11879587985) (lf 954873081494143048) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 8264979109117012951084) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1035937872572366920) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 7674566187574735667212) (lf 2089211) (lf 2089211))) (node (node (lf 8043618172539877081226) (lf 900819985864507416) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823216705591) (lf 12483117114) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1144037459111002208) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 891813891221798932) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454609) (lf 136349911810076) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 1130512368456482842) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178833) (lf 7453250307880231714852) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1638532) (lf 116553869885451) (lf 1638532) (lf 1638532)) (node (lf 130303739125901) (lf 900819985864507432) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 9150485886046581620800) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 138002266046538) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1035947770391609434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 954857684774584364) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 9371927890719907987540) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089087) (lf 828759097855049740) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 1035937872303685656) (lf 103914386186389) (lf 103914386186389)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 1103463281961631756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 7453232285785140805654) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 8486367050803601473564) (lf 11476967587) (lf 11476967587)) (node (lf 126457260597442) (lf 954863183674900534) (lf 126457260597442) (lf 126457260597442)) (node (lf 15504023753) (lf 1103496268653133856) (lf 15504023753) (lf 15504023753)) (node (lf 3473755) (lf 7969930278730879074340) (lf 3473755) (lf 3473755)))) (node (node (node (lf 95118293049477) (lf 981879286095626284) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 15101206729) (lf 8486529200181396406336) (lf 15101206729) (lf 15101206729)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279848181766) (lf 981870486713761816) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644571321) (lf 9150566939844758159404) (lf 16644571321) (lf 16644571321)) (node (lf 136903762026697) (lf 123152416637014) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293443) (lf 7969885229540465754124) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 123152416636952) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 15301640278) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 936825696159399948) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473723) (lf 828750302701420570) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 8486457122796149047324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 9371972910223507357750) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133265261609002) (lf 1130500274633703462) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506533) (lf 828759099868315690) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 909834889216999492) (lf 1335429)) (node (lf 1400875) (lf 9371954881531346681884) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1008908577555529786) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114718415) (lf 1130517867491098672) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 16644137080) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 139649520484396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400518164) (lf 8265123239698251857992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102815008792731) (lf 13422362648) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227823600260169882) (lf 126456051843126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 9371972930014716657754) (lf 121510733439179) (lf 121510733439179)) (node (lf 3424537) (lf 7674566191972782178324) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 9371720694350722990108) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 15435907174) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 1130517865746268182) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424585) (lf 891813892027105312) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 7969930296323065118788) (lf 10000375941)) (node (lf 26941055131661) (lf 12482723880) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124504285802479684) (lf 1035930175990972474) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1007735) (lf 1130517868430622782) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 116554004594699) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7379562415175108132908) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 9372062992111659581512) (lf 65427317907527) (lf 65427317907527)) (node (lf 893021) (lf 7969732107153134878732) (lf 893021) (lf 893021))) (node (node (lf 15944730714125) (lf 1144016568389681176) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 116561118134336) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820701) (lf 1144039658134257764) (lf 6241820701) (lf 6241820701)) (node (lf 3227941) (lf 7674728321559367811092) (lf 3227941) (lf 3227941))) (node (node (lf 8265006124671624773776) (lf 8412535038512355262492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 954873085387358340) (lf 9150449851752004452406) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911075) (lf 137999044821018) (lf 16040911075) (lf 16040911075)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 221195) (lf 85767678558219) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 1035930175722176552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448519) (lf 954868681233039424) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 138002668699728) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 1026943867054456843) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9150539918246993887276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 9371954912317672259668) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 891813890684928012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223348365) (lf 1008922871206674456) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751548590) (lf 136352864600136) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843297) (lf 1130488178260787212) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 882806692101259286) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 7822320292945868685340) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1035927976699150390) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040037) (lf 137999447474208) (lf 2040037) (lf 2040037)) (node (lf 3318163) (lf 7969759143044550311974) (lf 3318163) (lf 3318163)))) (node (node (node (lf 774704907278172292) (lf 13422362635) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449600047) (lf 136347495612456) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1144019866924957760) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 12215050386) (lf 1116978477548142616) (lf 12215050386) (lf 12215050386)) (node (lf 32439015923739) (lf 9371954890327439704108) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 125351439925334) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 909804096851623948) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 774704900767809564) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 17046683734) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709555343520) (lf 1130491477332590612) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277119) (lf 7969714100451206758426) (lf 3277119) (lf 3277119))) (node (node (lf 1368103) (lf 981870486714236956) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 1144014369366818870) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 1130514568285077542) (lf 1941613) (lf 1941613)) (node (lf 3424615) (lf 7453367404769078444074) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597579) (lf 3424633) (lf 936857586492899398) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9371981903129110954012) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 8412697184591615311930) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960209) (lf 134703329247300) (lf 16040960209) (lf 16040960209))) (node (node (lf 5436219409) (lf 1008908577555300359) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 8412535047308448284716) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 8412724213885960978504) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130745) (lf 8781343810401557757964) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073885339) (lf 15033171992) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 1126020867820175514) (lf 1117012562409242714) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163))) (node (node (lf 87046200935750735069642768) (lf 109961632350236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5704818755) (lf 17046683754) (lf 5704818755) (lf 5704818755)) (node (lf 15369789605) (lf 1130491477735243802) (lf 15369789605) (lf 15369789605)) (node (lf 3260747) (lf 7969885240535582031904) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 8781623067663315697738) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 704552) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 9372062984415078187066) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 1130514570432561222) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 116555346771979) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 8412580083304722071596) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1035944469373567060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056381) (lf 828755799320117260) (lf 2056381) (lf 2056381))) (node (node (lf 10478164982626875818004) (lf 1008911876090232856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691372703) (lf 125357211287616) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853149) (lf 1144050653250650218) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 828747003898052630) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 8043618171436002656284) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8265042165009354391606) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1130496975696117792) (lf 16040911015) (lf 16040911015)) (node (lf 3539285) (lf 972878685588357156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1269899) (lf 327691) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 1116998268757737512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 1116998268757917760) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 116558232961156) (lf 136348770959466) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651826838) (lf 1026915279752052780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1117009263874359380) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204511772910) (lf 1071957875780075532) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 8117288054694580748428) (lf 1117009263874179096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9371806279240076607646) (lf 123159530176596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332690018337) (lf 1130494775330652172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 101165136855062) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 8412616103305648078876) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039095364) (lf 9150566945342316298294) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030211084363) (lf 101166076616740) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 909828290939273254) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1187979) (lf 704523) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 100067101294636) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8265096218100487585864) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 5903633720499123699724) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346069) (lf 11543085080) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104749883086422042) (lf 1035922479409578028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1117019159478976598) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 6051207677487115059220) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 900805692213231644) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118368) (lf 14630600794) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7181475939) (lf 138001058529300) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 936849887898239002) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 1116978477548617756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 864793390150582330) (lf 14564270277) (lf 14564270277)) (node (lf 893029) (lf 1130500274902138922) (lf 893029) (lf 893029)) (node (lf 3441003) (lf 101166881685552) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548875) (lf 3309935) (lf 7969930285327948841008) (lf 548875)) (node (lf 126456052375714) (lf 981870487788011548) (lf 126456052375714) (lf 126456052375714)) (node (lf 1777865) (lf 900822187169611834) (lf 1777865) (lf 1777865)) (node (lf 15906676909) (lf 1130517867088445482) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 11543429164) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9371900862525073948744) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7969669056758351577100) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261056276323049492) (lf 1008900880973791256) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911276699) (lf 105565330604086) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 8486511200076538052698) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 7379472334386467536924) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 15033253984) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 1130534358286712852) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 738678306127511584) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3187075) (lf 972888582535184458) (lf 1089541)) (node (lf 6862972516324592599178) (lf 837764092583575592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7315480645) (lf 8412724206189379584058) (lf 7315480645) (lf 7315480645)) (node (lf 1941713) (lf 134704671424600) (lf 1941713) (lf 1941713))) (node (node (lf 1319057) (lf 1008911876090232843) (lf 1319057) (lf 1319057)) (node (lf 11879686289) (lf 7822257251347178405932) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1026930673317609544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 7231844329804901122060) (lf 1007723) (lf 1007723))) (node (node (lf 8043492070650799079562) (lf 17046683672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 123157785346106) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 9150621011627589025888) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 7969759133148945661972) (lf 3440925) (lf 3440925))) (node (node (lf 106113677893777) (lf 125354795368476) (lf 106113677893777) (lf 106113677893777)) (node (lf 5704818693) (lf 837769593363054646) (lf 5704818693) (lf 5704818693)) (node (lf 56631493189671) (lf 138001058578458) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457357) (lf 6272640672762163413028) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1179780) (lf 2684551179) (lf 1179780) (lf 1179780)) (node (lf 97318390292621) (lf 868392) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1130517869235929162) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 900814489246040108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603545) (lf 8412697198885266473044) (lf 48934106603545) (lf 48934106603545)) (node (lf 1941693) (lf 7969759128750899150860) (lf 1941693) (lf 1941693))) (node (node (lf 88521223397517) (lf 109956934729752) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 116561655005256) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701915) (lf 138002266234954) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522857) (lf 7453223278585886048278) (lf 3522857) (lf 3522857))) (node (node (lf 3422904355) (lf 864776896133988380) (lf 3422904355) (lf 3422904355)) (node (lf 98531217821735768159698950) (lf 8265096208204882935862) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 891800695001890848) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 7969876235535350530084) (lf 3359067) (lf 3359067)))) (node (node (node (lf 80999653353768227677749252) (lf 837764092583575559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026930672914726952) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1008911876761583680) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 6272559594774731063308) (lf 958565) (lf 958565))) (node (node (lf 47832446984211) (lf 900805692213133336) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 8412697176895033917484) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426767385) (lf 119853881704534) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 7969876222341210996748) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 1026940568519524376) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 139652204838996) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12986944727638820388896) (lf 891789699885613068) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 7969930271034297679894) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 8043735265026314502172) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 8486529194683838267446) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 137999715909668) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 7969876236634862157862) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 972881985465417790) (lf 77978150488493595035746308)) (node (lf 162730472685604) (lf 8486511165991677591580) (lf 162730472685604) (lf 162730472685604)) (node (lf 58829979639883) (lf 8486457139288823463994) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 1130507971886301232) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 927837191354318986) (lf 868363) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 35737416605737) (lf 126455380754476) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 109958277021768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 7010456379322219577356) (lf 17114783927) (lf 17114783927))) (node (node (lf 85232590831888008332066826) (lf 12214255640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 119858981978166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 8486529214475047567450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 828750302298767380) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 8264916049926136627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7674638256163890004000) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 3416479) (lf 130854232637534) (lf 1220741)) (node (lf 837765199679471754) (lf 1026915279751708712) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315529797) (lf 9371954898024021098554) (lf 7315529797) (lf 7315529797)) (node (lf 130857723101360) (lf 1130511271360757822) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14027071633) (lf 981894675969933323) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 8486340038001930223660) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 9371981927318366765128) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 7969714092754625363980) (lf 2056411) (lf 2056411))) (node (node (lf 1286173) (lf 1144014369366392856) (lf 1286173) (lf 1286173)) (node (lf 69823216705583) (lf 136351925076026) (lf 69823216705583) (lf 69823216705583)) (node (lf 794717) (lf 9372063005305799114848) (lf 794717) (lf 794717)) (node (lf 3178785) (lf 936849887495585812) (lf 3178785) (lf 3178785))) (node (node (lf 864779649745649808) (lf 139648446742556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111478853765) (lf 8043645207327418089526) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 1130514567479771162) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244369) (lf 7969759141945038684196) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1638544) (lf 9329000472) (lf 1638544) (lf 1638544)) (node (lf 103915728511141) (lf 1116992771199516712) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 9371846814931498893376) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 119853881704455) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 8043735273822407524396) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 8412724220483030745172) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975227967) (lf 7453277316283856453644) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 121506572230805) (lf 109958276907032) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200551833775) (lf 125357748158536) (lf 140200551833775) (lf 140200551833775)) (node (lf 105784551419033653416149022) (lf 666609718919331852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326251) (lf 7231916392896497319958) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 864776897476165660) (lf 12013838499) (lf 12013838499)) (node (lf 126457663258823) (lf 9150539923744552026166) (lf 126457663258823) (lf 126457663258823)) (node (lf 2040039) (lf 1130517866417356832) (lf 2040039) (lf 2040039)) (node (lf 3490139) (lf 936838888755429412) (lf 3490139) (lf 3490139)))) (node (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 1117009263874179112) (lf 7449468971) (lf 7449468971)) (node (lf 14027399313) (lf 1026926275271098432) (lf 14027399313) (lf 14027399313)) (node (lf 2007253) (lf 7231790286609372577804) (lf 2007253) (lf 2007253))) (node (node (lf 84023517546408279781031942) (lf 1008892084880637976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 8412724198492798189612) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1117015860944044118) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 891789698342109196) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1117015860944044056) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 15435874390) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709823844560) (lf 137998105296908) (lf 123709823844560) (lf 123709823844560)) (node (lf 3506491) (lf 7231844337501482516506) (lf 3506491) (lf 3506491))) (node (node (lf 125355399856260) (lf 954848890023739420) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 1035927976967716918) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133265261412394) (lf 138001058676774) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539301) (lf 7969786166841337839658) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 936856486981271620) (lf 1597573)) (node (lf 58827831877675) (lf 1026906484061798428) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 102261695627322) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114718383) (lf 138000521216048) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 17046683659) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 7379517379178834346028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307530437) (lf 8412697192288196706376) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161204) (lf 7674539165976971395084) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120407194837147) (lf 14227767320) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 12214681654) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 1035947768177016922) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490073) (lf 7969714097152671875092) (lf 3490073) (lf 3490073))) (node (node (lf 35736342700049) (lf 100066027552796) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 1130522263792844822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457353) (lf 936849888300892192) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 936856480941473860) (lf 11074117765)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802479628) (lf 9371981919621785370682) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 974947) (lf 138001460740158) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 981901273039798283) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 864785692227010604) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 981901273039814740) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395595868) (lf 8781388846397831544844) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 18143888187405) (lf 900825483422728216) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 12885606464) (lf 106115691405487) (lf 106115691405487)) (node (lf 761885) (lf 9372063007504822370404) (lf 761885) (lf 761885)) (node (lf 3211559) (lf 7969885233938512265236) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 9150404801462079504412) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026930679425286276) (lf 7822320307239519846454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007367) (lf 1130534358689366042) (lf 15504007367) (lf 15504007367)) (node (lf 3424597) (lf 882806693040783396) (lf 3424597) (lf 3424597)))) (node (node (node (lf 352267) (lf 981870490002604060) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 102261695397928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1130534362313244752) (lf 2056419) (lf 2056419))) (node (node (lf 117108525670533) (lf 123152416636939) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 9371900847131911159852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 9150611997831264501844) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 909828289194442764) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 103914654638221) (lf 1026937269984591896) (lf 103914654638221) (lf 103914654638221)) (node (lf 9371810785588751548574) (lf 139651399532616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 53332690051161) (lf 720652914045222924) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178801) (lf 909828289865531414) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 900805693153017884) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 1116992771199778870) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 1130534359092019232) (lf 1876169) (lf 1876169)) (node (lf 3342687) (lf 828759099599880230) (lf 3342687) (lf 3342687)))) (node (node (node (lf 647185) (lf 13422911560) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 119853881704488) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 9372062987713613070400) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 12215107735) (lf 327704) (lf 12215107735) (lf 12215107735)) (node (lf 11585104751532957909034) (lf 1026915280154820652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136354006204616) (lf 1117018059967332438) (lf 136354006204616) (lf 136354006204616)) (node (lf 3383707) (lf 8781559983183671934988) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 10469310492) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 123159932829786) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013430876934635680) (lf 1103472078591655956) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309887) (lf 7969732114849716273178) (lf 3309887) (lf 3309887))) (node (node (lf 30239321546787) (lf 1008892084881113116) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399365) (lf 7379562422871689527354) (lf 14027399365) (lf 14027399365)) (node (lf 7315742821) (lf 1130517866820010022) (lf 7315742821) (lf 7315742821)) (node (lf 3457383) (lf 891813893100847152) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 972886383511928902) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1116978477548781596) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436432453) (lf 8486484160886587736122) (lf 5436432453) (lf 5436432453)) (node (lf 16040960177) (lf 134703463465030) (lf 16040960177) (lf 16040960177))) (node (node (lf 1187981) (lf 102261695397895) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 8486322023603420708908) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 8486511190180933402696) (lf 121510599237829) (lf 121510599237829)) (node (lf 16711884985) (lf 6051252709085342334988) (lf 16711884985) (lf 16711884985))) (node (node (lf 102815008776339) (lf 15301640216) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559197) (lf 109963645616186) (lf 12953559197) (lf 12953559197)) (node (lf 9224362949183415074970) (lf 1144034160576118874) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 7969732111551181389844) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 116558702215196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5704851525) (lf 139654620758136) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 1130493676758532122) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 7969903254934091546656) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 8781623070961850581072) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 14630469672) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465227) (lf 7822320312737077985344) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 936857581996605510) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 1144030862041055243) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 8486367059599694495788) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777753) (lf 116555346788436) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 7010528436916257636364) (lf 2007277) (lf 2007277))) (node (node (lf 10478164982626875817996) (lf 105560230330392) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200686117047) (lf 126456722931776) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 137998105485324) (lf 15101305045) (lf 15101305045)) (node (lf 3375401) (lf 6125039690877872898070) (lf 3375401) (lf 3375401))) (node (node (lf 2885984291) (lf 8412553052910864777244) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 8412616117599299239990) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 1130500274231050272) (lf 16577781959) (lf 16577781959)) (node (lf 3359063) (lf 101166076379172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1400971) (lf 109955994943499) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 954873077803057192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656582) (lf 1144019866924793920) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 116558702747780) (lf 139646433312779) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 1035922479141011500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1144030862041235540) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443678910) (lf 7231979437793722482700) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 8117414157133615939732) (lf 123151745466392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 125358553464916) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 1130496974353940492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 1071957876451164182) (lf 3408183) (lf 3408183))) (node (node (lf 55528357437477) (lf 8486403079600620503068) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061188665412) (lf 9371927874227233570870) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 61030211084331) (lf 138001058660388) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 936849888703545382) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1302673) (lf 1138774) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 102266124582956) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8412670170690432434248) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 6272568601973985820684) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 864785690750451736) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559979) (lf 1116987273641803820) (lf 105016045559979) (lf 105016045559979)) (node (lf 52233044189259) (lf 1144040757645852758) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 1008892084880736284) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305052832) (lf 136354072559706) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7181492323) (lf 1130514567077117972) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 972878684917268506) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120685952419553286) (lf 1144000075715493916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646789) (lf 9150449853951027707962) (lf 1646789) (lf 1646789)) (node (lf 7315693613) (lf 1130507971483648042) (lf 7315693613) (lf 7315693613)) (node (lf 3457387) (lf 1071957878195994672) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 8781623053369664536624) (lf 286739)) (node (lf 126456052433063) (lf 9150566931048665137180) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 9150485882748046737466) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130522265135022122) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 15301959780) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 1008916274136924232) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 1035922479140667416) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1008926170412744794) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 7674539170375017906196) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802187414) (lf 7822194192156302082076) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1130488178931875862) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 828753601639006240) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 972891881070067792) (lf 2483134469)) (node (lf 783720904639398026) (lf 864785690750451752) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5033730061) (lf 8486511182484352008250) (lf 5033730061) (lf 5033730061)) (node (lf 1941681) (lf 138003206307928) (lf 1941681) (lf 1941681))) (node (node (lf 1450129) (lf 1144019866924613639) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 837764094462738476) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 9150611991234194735176) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007707) (lf 7305631306099873546252) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539944263818) (lf 837769590141796376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823350956091) (lf 125356808634426) (lf 69823350956091) (lf 69823350956091)) (node (lf 761947) (lf 9371981940512506298464) (lf 761947) (lf 761947)) (node (lf 3473693) (lf 7969786154746709934100) (lf 3473693) (lf 3473693))) (node (node (lf 123705863938193) (lf 126454307012636) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853827) (lf 9150422830154240180278) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1130507970409906202) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490125) (lf 828755800930730020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13422952580) (lf 94560952975371) (lf 13422952580) (lf 13422952580)) (node (lf 95119232770189) (lf 16643981352) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 8486403099391829803072) (lf 6375989323) (lf 6375989323)) (node (lf 2056437) (lf 1130522267282505802) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8265042159511796252716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 981901274113589332) (lf 53332287348809) (lf 53332287348809)) (node (lf 1810621) (lf 765688908775505932) (lf 1810621) (lf 1810621))) (node (node (lf 103914654638235) (lf 1008916274136809496) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200551866551) (lf 13422477384) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 16845283422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 8043645193033766928412) (lf 6644129827) (lf 6644129827)) (node (lf 113263121064130) (lf 8412670160794827784246) (lf 113263121064130) (lf 113263121064130)) (node (lf 9076870067985174806694) (lf 1130512368859136032) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391835) (lf 7674737337554715590692) (lf 3391835) (lf 3391835)))) (node (node (node (lf 95117487743109) (lf 981879282806915079) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 14027448521) (lf 9150593972437638709312) (lf 14027448521) (lf 14027448521)) (node (lf 958549) (lf 6493920523659648335884) (lf 958549) (lf 958549))) (node (node (lf 84022336846697872777953286) (lf 954848888546885656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644513974) (lf 8486484153190006341676) (lf 16644513974) (lf 16644513974)) (node (lf 123709622493385) (lf 1117012562409111638) (lf 123709622493385) (lf 123709622493385)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 1144034160575987736) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 14630469718) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961569) (lf 1130512367516958732) (lf 123709890961569) (lf 123709890961569)) (node (lf 3391803) (lf 972859989193064470) (lf 3391803) (lf 3391803))) (node (node (lf 94569074278532) (lf 8265096193911231774748) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 1026920777712959542) (lf 13490512069) (lf 13490512069)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424613) (lf 7969885243834116915238) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1071961177267748926) (lf 1138821)) (node (lf 162730942472230) (lf 1008892085552283676) (lf 162730942472230) (lf 162730942472230)) (node (lf 58829979607107) (lf 9150539925943575281722) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718439) (lf 1130512369932877872) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187857) (lf 1138794) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 11543593004) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 1117002666804428872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 7231817308207136849932) (lf 16577781943) (lf 16577781943))) (node (node (lf 85232590957989897477251082) (lf 12482723864) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9224227824150619963546) (lf 123157516910646) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 1026940568922259546) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 7231844334202947633172) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777241) (lf 774704904928591900) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520133) (lf 1130507970141470742) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342663) (lf 7969786161343779700768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 3441021) (lf 7969903271426765963326) (lf 1351813)) (node (lf 1417261) (lf 1144008871808172072) (lf 1417261) (lf 1417261)) (node (lf 5436383245) (lf 1026922976736215098) (lf 5436383245) (lf 5436383245)) (node (lf 958563) (lf 1130512370872401982) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1026930672914726919) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 837764095804915756) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 1117002666804592712) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056379) (lf 828752500785184780) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236565) (lf 864793387331960856) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 139650460008506) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321693) (lf 9150621013826612281444) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 972878684514615316) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821505680) (lf 7379517370382741323804) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377182341) (lf 8486367065097252634678) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238163494748198) (lf 1130517866014703642) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1138699) (lf 139646432641035) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 954865381221548072) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 954868679890862144) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1103500669920936016) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 119853881704459) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 8412670155297269645356) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 1008922871877861460) (lf 48934106505241) (lf 48934106505241)) (node (lf 69826438225983) (lf 7969786150348663422988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386186381) (lf 1117002666804314136) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200551833759) (lf 126457259802696) (lf 140200551833759) (lf 140200551833759)) (node (lf 105785658228184424664121374) (lf 1130484879725854732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7674638250666331865110) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 126457663250626) (lf 1008906378532274230) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892553) (lf 1103500666699710496) (lf 1892553) (lf 1892553)) (node (lf 3211615) (lf 972867685774458916) (lf 3211615) (lf 3211615)))) (node (node (node (lf 702640716170477700) (lf 12482723851) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243495) (lf 1144030862041055272) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 9371972915721065496640) (lf 15101206673) (lf 15101206673)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 100066162565266) (lf 1035913683047514136) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576115739) (lf 1008900881645305900) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117015867454554312) (lf 1144037459110920278) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 7674755338759085572108) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 125351439925272) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 868438) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709823844512) (lf 1130534357749841932) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211583) (lf 7305631313796454940698) (lf 3211583) (lf 3211583))) (node (node (lf 1026915284114751620) (lf 9150539909450900865052) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 9150620988537844842550) (lf 14564270279) (lf 14564270279)) (node (lf 109412288167125515646877738) (lf 1130507971215212582) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359079) (lf 972878685991010346) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 972885284000301124) (lf 1204363)) (node (lf 58827831894059) (lf 9150611967044938924060) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860593516682) (lf 1116994970223034426) (lf 119860593516682) (lf 119860593516682)) (node (lf 1144045712428351662) (lf 1130534360165761072) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288604689) (lf 102260353220619) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 7822239236948668891180) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 981894677043822664) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 7969687071156861091852) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 102814874558611) (lf 704536) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 136351656640566) (lf 12685107373) (lf 12685107373)) (node (lf 1126020867820241098) (lf 9150621008329054142554) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522841) (lf 828752501322055700) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293657) (lf 102265050841116) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235375299) (lf 139653412798566) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418382180388) (lf 137998776385558) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490121) (lf 972878685319921696) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 7969930299621600002122) (lf 13221601413)) (node (lf 26941055082509) (lf 13422362664) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285399777292) (lf 1116994970223198266) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 974931) (lf 1130534361105285182) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 981901276328181844) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8043645201829859950636) (lf 12550824083) (lf 12550824083)) (node (lf 65426780905495) (lf 1008922871206690900) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056429) (lf 828753600296828940) (lf 2056429) (lf 2056429))) (node (node (lf 51129505521685) (lf 954868679756480536) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405471) (lf 119859653066816) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305051) (lf 1144040757645885542) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 7674755343157132083220) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 7084387479601361141788) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276495052932) (lf 900819986804178998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 1130493677161185312) (lf 16577847527) (lf 16577847527)) (node (lf 3473749) (lf 891813892295540772) (lf 3473749) (lf 3473749)))) (node (node (node (lf 614411) (lf 85769020735499) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 900825483422728232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 1008911876090413120) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 134704670687320) (lf 2056403) (lf 2056403))) (node (node (lf 85771907383428) (lf 1144037459110920203) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 981879282807259180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 9371972926716181774420) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544365527102) (lf 936849886958714892) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 121506840682637) (lf 1035944469373550616) (lf 121506840682637) (lf 121506840682637)) (node (lf 9371810785588751483038) (lf 14227783764) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332690051105) (lf 1130491476795719692) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244337) (lf 936849887629803542) (lf 3244337) (lf 3244337))) (node (node (lf 12013887651) (lf 8043681221830785957916) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8412697182392592056374) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040009) (lf 1130496975964553252) (lf 2040009) (lf 2040009)) (node (lf 3375457) (lf 882806693175001126) (lf 3375457) (lf 3375457)))) (node (node (node (lf 385035) (lf 14227767303) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 1117012562409111592) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 954873077937373256) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 666609716973174796) (lf 8121147447) (lf 8121147447))) (node (node (lf 100066162565266) (lf 105557411561496) (lf 100066162565266) (lf 100066162565266)) (node (lf 11585104751532957909018) (lf 9150611975841031946284) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354476007624) (lf 1144039658134208598) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 8781623033578455236620) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 819740897712603164) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 125358956118106) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 1130496974890811412) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 828753601236353050) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 1026906483659030556) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 864793388808405050) (lf 14027399365) (lf 14027399365)) (node (lf 893035) (lf 137999850127398) (lf 893035) (lf 893035)) (node (lf 3359083) (lf 936849889374634032) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 108863999950918) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1144000075715657756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241787979) (lf 981886980462428218) (lf 6241787979) (lf 6241787979)) (node (lf 1958097) (lf 138002266783818) (lf 1958097) (lf 1958097))) (node (node (lf 10805715085) (lf 102263910383674) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 9371765739143089799212) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 1008916274808094792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 6272613637970259607564) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073901723) (lf 15435874328) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 116560715481146) (lf 12684992669) (lf 12684992669)) (node (lf 1126020317460381850) (lf 9372063002007264231514) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 7231871355800711905300) (lf 3293467) (lf 3293467))) (node (node (lf 106113677910173) (lf 10469687324) (lf 106113677910173) (lf 106113677910173)) (node (lf 6778593349) (lf 7379535399074901999670) (lf 6778593349) (lf 6778593349)) (node (lf 15369543845) (lf 1130494776270176282) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 909815091967901728) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 3473791) (lf 1071971067906211920) (lf 188423)) (node (lf 11068532857727317475340) (lf 15033172008) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 900825484362317888) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 1130517868967493702) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 123151745466379) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 864785693569187884) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 1117009263874195540) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007261) (lf 7305676342096147333132) (lf 2007261) (lf 2007261))) (node (node (lf 10478164980977407000588) (lf 1116998268757737496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117039) (lf 12885770304) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304989) (lf 137999716098084) (lf 15101304989) (lf 15101304989)) (node (lf 3408169) (lf 828750302432985110) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 837755299711893532) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 900819988146356278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 134702523744288) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 1071957877390688292) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1663115) (lf 123151745089547) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 109956934729768) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 5903624713299868942348) (lf 1728691) (lf 1728691))) (node (node (lf 30238247673875) (lf 85764591550488) (lf 30238247673875) (lf 30238247673875)) (node (lf 136902151184567) (lf 94565114232876) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 9372062998708729348180) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204511772862) (lf 7453340366678639755276) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 8117414157133615939724) (lf 125351037157400) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 126458065109076) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 1130500272888872972) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 7969876227838769135638) (lf 3424567) (lf 3424567))) (node (node (lf 10773096719422698307588) (lf 900805694495195164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1477229061658452038) (lf 8412724203990356328502) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 59930564976683) (lf 1130507971080994852) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1433745) (lf 14630469643) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 8486457146985404858440) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 6493929530858903093260) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233365) (lf 900814488306286616) (lf 48930482233365) (lf 48930482233365)) (node (lf 105016045559963) (lf 1144008871808679980) (lf 105016045559963) (lf 105016045559963)) (node (lf 52233044189211) (lf 136347495776342) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260687) (lf 6051225691885624573972) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 139652607492186) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 106993846205060452603936802) (lf 1103500665894404116) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3473729) (lf 101165405290522) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 8265123215508996046876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564335817) (lf 9371810782835944980538) (lf 14564335817) (lf 14564335817)) (node (lf 892973) (lf 1130511270018580522) (lf 892973) (lf 892973)) (node (lf 3506539) (lf 7969876242132420296752) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p36279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec3e9878c9be301040218df0a28b01643568416a2830e1c25a83c4a27700741164e0f8d5a11242268e11214a383a88cc05b223144c68528e40a24f36ac8528daca23f00bc840511388761bb26c2c02d00891d6639c80788e17205438547398e161c7640a86fc8ddb01e438082970dda1d6238cc05300aa3682384c60915191c1e02c815322251ba601580708dcf00fc89346e390061c72032c065228244aa2e5c05900dd066e0a2886a81cf172c0f6406580ca020c89840659ade1ce48a191371baa024413c80510d761ae435b80651c16096c38c9131030a060c72c8d991b6a057c09880e701f23612073c0b7007e444488f86ab0dd201e41348df904020aec07387070e121b8c373872d0e36066c086810b0a8a085c50f51318e72450c13c86af0d5644c26c2cd85007242a238cc739228609e435786ab0e3244c689883568e3335bc39c9143226e375400e8a291b6a04c40328e0b0d761adc12d81c91bf209a402080210122447c02886ad0112061420d8e591b32393488880b70a0a44ea37bc8270e3501966b78739228644dc6ea8091223e09e4028822f0d5e1ab43558243045a379c00e8021004e28a46da813100ca1bdc3718719228a0d5c0448185083639646cc8e4d016e141408651458e7244c48a1c6bb0d6e1abc12c825d00ba09fc89e51418e721aec35b86af0d5601ec03e807f06ae0a8404e8259227f097489ec1cb045944ee08680790e3644e641386faa26f05fc35786ab04f20dc41ab47398e7238aa374c0b7007e1ba2435c6af0d5a049e02d81268e731abc355873910d6385c1b68357226b01f4154512f8d5e1aac0bf836f06ad21ae8978e0b10d608c46f38233222a35ba893c0b700f21ba637c86fb0dfa1b8c37386e90e5a1c6c385819b021a150c0745115806a442604e80449453060c82e473980fe44bc705886b04f2385c1188de7046635bc01a80448e1b1c34401873890d7449c715836d1c2e21ac51491090d5e1aac0f48de7041637e488a82cb06b5449e43586af0d5644541ab486ba24e21aa88aca2922120a0c13c8df91c2e082c0f48de690d71ab4435807d030a060c0bf8e591b32445472690a51c8612d456b51339072202a898c36d1c5544be35781f180ba07c2896c6ed0e75449e35680830112060c72c8db50a0a449a514c6ad0d5628bc5158a291cb144ae0158044a25320ec3fcc82d0ff1449e20b8e4ca24b0b3407751238e7601e43768700a2331abc356911883e309fc11441e983d2004c0f8512187f6012a88fc1650d5e1ab40b381691b6a366488ec05b2231446e0df81f8a233030409542938526445e03c8755104a1be288acdb51baa445435d86b90d5a14144c5815f02ba00cc0385115825a04bc0988d851ade444e019806ca2231ab42258447221f390c8528e4c94531524514510d8d5e1aac885c07d00fe0d6a884c5d500961adc32a8647005e00c42d05107814e44160188048a20719c43699101a0b61a4a87fc389079543f600a90fb8042079a87cc03107ed43de33c90f58da61bd641b86f5105320a435a505d8d5e1ab43b1c05b02550d56338905c86a70d5404383528de71abc35582870c2e02241ab46f18c1e1b720eac6f30ec5074e0e981d50cc11a5e24787b90d2e1bc441050f38a5e063c2b150f18ce61a4a877c67121b543b605681b2a1d719fc1de84b8a1d31a2433482df0d3d439e3ee86f10f020d8a872d08f0045438e33e86d4a1c3065c1b1475b90721d6a86fc5610f6620b43ec50dd83260d8a86dc6a30da91bbe377877ca1b3038c162480f901e190a86bc7250f6b20743da47c58f8a20e439050d58d561a1436e47158de21c52869c36d06de18b4361869d0ae943463e687df0ed9433e3d890cd90721f12865c0e31ec143260d485748ebf1bbc3af82c4a18f12e4862c7b10f7b20e43de50c38d5e0c3418782b5044d42fe85f8660853f0a9c14f808ca183186436450bf803a007c2c550bd8d06132c85dc0e3097542e618e86c8844b09fc11250b784fa089a85ac69321671584858c81b103a1f6a857c667098211d424641cd839a072c85050ad861a428402e81cb04fe089a855c339061942a60538044a14f101402550a580be115c1c8841aa147035c00e81ec86231abc18b8310a1431abc188509f8d56427618d86c8a137020404481aea133029402350978f1616f6401870c8b6b0f242da85bd0cc142560428022a12719942cb90918d6a1f9c40e882ea11f07340e78660a11b115c1e3508b8802011a844c0a502fa06b2843c0a5210b05f40d75083814a01120dbc0a507f6011a0d8c1b700fa06c2840c403009141fe33486850d3d41f604381b2a0f71aac3578c38a0f3029c0245077904a1eaa83ac5690d910fde05483f7008d41ce22983ed078d41c635a8361105620b43bd506f8cee138c34b506d8a4e1a9c20585f70a1241ae35a87c520d320e44145067850208a2832c6630d2a164c831c8190fcb20b43f250618d4e149c205850ea0bf198c33886a30b8e181c82ec6950da6416e40b9059907220da82bc6630cea134434b505581920492829c66309be1a62828c6630cee1a5a827c47f0902008a826c6a9055a0c9417a504b83a209f410450498a461a9c2a184790a11411e26384632081411682284c9099a310a822cc3f09be315a821cc5b18ce131c62546938cc61a4a820c3bd07b5) (ReplayFast.packedGroup 6 0x47ee2a38ce4865b05c40b98e34842f117c35c81890aba15c435686ab0d5e30646858d07042e0cb46fe41fd83fa01e28fcc2692235307629a9068919701946f786ad0caa193435783bb0b4e171c4658d15183a023413a8dfd053a085457351f7854608a28face531c1247ce05791f180ba09d404651ef854a02328f6c0ab035d46d63678e4aa22337a42f18d5a9c6f358c2f18dfc9aef03c40b8808b010a014c357801d016202e41168111021a0bc46bb473980f21ce40744d3f8d5a106e02f841a9a7b09dc04645c59c16178c6b741c58e361d1c0e2421d850a17120e3c6ab1c6d0716178826b02e2014c35086ab0d5e141c28085e5043e227c10e8c390bfe001c0de81c7038a08bc366810b025a018c8348d3d1a7e00d40394e37850a44426a2c26504de37aa3b9cdf71cb2195432686af1c82171c2d38c328bc709d48da45038bc241a227fc68320d1105e228841680cb019471b43318d6e18b215ec5051be61aac36786af05e230e42f185dd1a8a13fc28181730d421bfc4018773057a0cc261ace4d0caa193435586af0b8e38ec61a51eb9c8a1ae435586af0ae237242ae8c2ca3d335a412c8aa184662a828f3c0b101e14796357805d050208b401086ad08b2106a8f1cd991c6e02dc178811087d31bfc40187d11bfa38046dd8e091c161b3c2a785530aba156c7028e0707d211c2381c70300f147866cb85051b21443e72c8505221d477e8e291dea21f1ab488751698d5a38bc71a90a50a0a38c28acd15922d1477e6fe826d1c6d35de6dd812f1aed47766cb8d831ada02dc099810aa2f745ec6da51db8bca10428ecc07d010601ba8ebc6ad0d561b3c2828a08a38b09ac8e250778aba41da8eace3502fe374a2e2c6ab0b89103e13582f10012002c088840f043d474e1188ab0a29b453472184451c99474637c807895430d7c1788aa0a39f471c1328dfca24f1ab4223844b224d47363108da2a397472c13882731bdd472e6fc826f1c6d44c68988e4a85831ab43558dfd1c061b3c2828d18857b0b0415e9068a393179460f5123a24607ea406c82d101a190a8dfc6ad0d561abc8df83250652308a5d6c6ad0d561abc5d68c6306562fe25fbc54917ed37b61bb8deca28b0a8c1be4bf385e20cba0dcc08701061abc0dc81bf17e522fe35c805500a2015c6dd8d5d1c0645a48a284b50ae238142ae88bea38f09ac1308e0c8b8b171430b51c584e6382a8e1c35f053147062ae8464a22316ec30b471d889e44420fec71d03f946fe35686ab0d5e2f741938ba0a37b111c03c513997622fea3a5c00d00f244e437247018e0208643e9874aa27b017489e51bba37636d28d5c1cb235546ee1788e0aa373072c12c51b782fa03c23c7c7770f1d46d602c86af048a08a28d9c3f909e946c641391af8df601e283bc07908ca41dc37c4db180ba36c28d6cd8706cd46ae357805d048608aa8d4c2f10431469e29184790a86142a8d2c05504314636331918c8e830a341b346ef8dde1d028d1c32706c145de35d86b70d5e097412d8275045936c635791a28ecf20b43b34d718b9207b2323cdb10c8e35c435b802d008a01fc05491770c59461e01690829b63191c6b8802d215136961c483c69b0f206c3be46478c8e461c35586af16562e6c59f89211b4a0c9c1758da7059a361c07d869d1b61191e8c38a451b4a24843238d9d234a0ddc0538d9b009a03fc2028db0a34b1aec6d1820b1b3e0b3c1658d8706fa03ec0528db1221b101402646479b4a03348868646a347074413e822c8c8f1aec323908321520df2323c0cd0d761ae43238657007a00d42528161234324845b0919f819e26a28cec2770401466e34a918f8d6a2064416882a8e8720243a15187a30e463c3558b1506562e6a8ccc0110056058c094519790061bfa8cac07d1b09464e05c80f28d2f198c23b84dd0a4a1a5a8c8d0b10ac5461e8c3918f8d5e2caa8c3d187162946363388694a31320ec3e3c82d0f8d461e8c386a1231a438c8c4883aa31b1ab45bd918b8a922dba8c4c82d0ece45f2886cd7106de366c07c8d87005e44328c3c6ab1735206e40e881aa30b1c0403c518388d615d283dc7c30fbe21023d9c82d0f652fce1168dfc97630d743578bb1230641ea5d8c6ab17620c941958c7297631aac5f983271761460e1948ba4a30306a41be46d58cf6151c36a517f9c62112471b419b82f6066a88cc181223145f6156832b05ed1c1e04f8706906f20e441b90eea2f736842f28daca2e300bc8b8517988aa02328bbc02d22e145d604e9150a2e702ec5144d739ae645cc6a7812f1aa545ce09a81311ae135ce6b98d9b0266355a8b8c6ab008a012c04085cf0c2d44960c29124a2271aac8898616a21b0b348868044a2cb01e489c87469ab345946ac8d5ca2df00bc853516d815245ae201804ca2d31ab470190a51c01459e0df85a703fd1cde40a8736a2cb08dc1198dd6a2c714146fb5161807e01e439c80ec8ecb20e43b2515f815a15ac0da515d81120d6a8adc05f082d45662828e08a22f01640384d598462356271dcdf30b4e38ea14ad117052941a632186b520d2202a37ac6f50da9455e33186f521dd44ce2c9864322661f8a8aac8270e8d1c7638e8736a2a706a41c0515180b200ac0364047808e453e35d86b9005600b40b0514588a245128a6c449089a38ea8a5c6fd00f1452640a8788a28f)) (q (ReplayFast.packedGroup 6 0x43e0238d450d760df41fb809d008205c402985e305e206fc3b986fb104e1c6c3a38219045e4544387812d021e042c05b91e08ee71dcc7098dcd1ca6025c8de4773887a01e404d80991b791c3e04e86bb0d7245440ae86cd817203c22f1c6b90ae21ab46fd8dbb1c1238141af85050aba317a1fbc6bb008e0df435c815f0d761adc12c86b90d5a1abc2b8818705e21b3428289bb18322fe455480630326355a0c3cd5d08423812023c6af008e020c04381871b5a1c3c8bd85e3045a354c0098427084236a41fb8dae8e1f0a248e646e5805e42a2160c5e52271061e02382c1030d17162828c2318650b0603e82c087db1b3c2ae8d0a85830fcc02641c5857e02dc13780410d5a1aac35782f1037e2e845d481ff0a921c3c39d41b98aba30620c3c053008e05946f88621229a472c0c38e311bde019471781b9070e169c0e28d8f016e0b042f28dfd1c6e46ac6ef8027001a1b9441386fb0f0e01e48a0809123a90b063108d150a0a38d20e2cdef0c42019471785a70c9a19542e386bb0d721ab40be8e351b86141468a85e51bfa38dc2f1813102be280a0c3c62b0c9a011c31086550b8e021c04186590d561abc0c38df31c9a38ec0e282dd1b220afc5d18bf105e20c9c70191f7175d071672286b90d5605f46e485711c9615743678d26830f1964326877305ba011c31086550b8e07140c382c10bc617143668a270a0a0fb46f68bac8ee7011c310808701061abc0be877312620b061608e08974b11e483643ed857e0fb2513c5e30426289c5d29111084237d2513c6ad144e2f625d2c5a71c7e10846b34a2788162fb22e2ce5508421712023c6af008e017413a8931845a029c1f446cd9ca610846b643ed9b2610846a843e980260112023c0470c420cb48bd4047808e18848bd83e90d9a24c47188065014e179470c8a2707770eec3569169057a0fb4024802d0056453c6b98a04944f029c1bb91c9035924c632c864d05ba1aac35782f1126237cc6c88e4d057e46d45d4470f8fa61c3c076493185e2196432682dd0d5a1abc4988ba5183e289c2f282bf1bf12e964988a198a0a478415f8df692630bc435686af17422e94465c5050bca3962366c3e90c4245ec32686550d5e171c3668e311bde38bc03280a70b4e179450c8d148d9b193431086550b8e0fa48bd8659008e0b7435782f10d9a37cc6c88e4d1c760afc5d146cd87d218848bd8047038b0bc432c864d05ba1dcc0e28505241e39621f4c62122f61964326804705ba37f47018de91b12382c15f83e907761ab43558e0922b21b3c5ee43e99c16350435686550c9a1a8435586af1c02171c8ff8ba317b22fc45f682ef85de141c28086cd0bc2176c83441c58d5a1abc5d68ba118220ddc49880e31b19011e90083e90c4245ec72188cb0776029c8fa86ad038a38c46e1916900ca179415e83ed008e346450281311ac50af671a8dc30d721ab42b88e330aba341a0e2c3bb22f61c64178910f038a37cc6e4913100821c743678c2323d60af41f680791a3202446b441c585e21ab435784490bca227460f8505038a374c41386fb00f2024404c8d6d1ca60fb468c510f85e20eec05386ad0d5e37548878c3307da011c68c89bb026235ba619ce590d7246c2465c8cb186630d6901908898671964326920c9197193432a85c7014e1abc61a8e311bde38bc03288cb0b4e179450ccc33021228648e4d14f008930d617887731c9a46d461a477385e21aac35791c90bca30e43678772a3931ae472c85050c5646c62b892111ca945ee8bd86469c8748041f486210e3248141dd84531c8638c47258e4d05e21b3c8f54e438d7215c421d91f51c8638d46fb8e591ba6394c8e48041013246c40e24e438d5a141472192111b8601942ae85e51a0d484635686af05e2308c60c855d1ba9483e2f28772a41b0ddc16a920ba10e03ba901d14f2105480607890878022420a1f4d20307d2029c6d086b91c120b04841804d229e0fb41f8856d210d35de37f88030fa238247018e0b089236846fe86ad0d561b3c28282c10a9e15444b385530996421c70383f1008d0b0670586550c9a38042e391ff05810fa670192031c1611246f48041014e36848fa87191b7635dc1f48079012244ac6ae4d19805641e21f4c6ff10061f446dd8e0b0892029c6f48dfd1c121b3c282854f0aba34641f44d779b76380c70584491bd201048fa86550c9a35dc03c80991c0a480422991ff1c12171c1604d779c121bec413871b1aee37f2904c08d002e03c2901c62324063812903c02b2211480e701841d084237fc6ae8031221147d68fa826b04d237ba8fad1f51bf9366610c8007037e04448b18df29aef14146bb4a2f8876111410e8e2e944f480c6cc4a25944e28941938a2ea39f16ec10151c7a38e473c6fd52058c561172901c5e51b1147fe70585a71bd112ce25984af20d147d61378de8a277016c89d812a9b2f05d40bc8d97223236ca68acdef00ca1ab432a864d0b8e38bc2d38d149a331ab432a864d0d560eec2d385c71a321b3c8fa51bf8dee1e1a5d6d1bf175944c635691309c1f383c70b441780be105a721d1ff2402390c9018c232391480e71984531c5d308e35686ab0d5e0bc43678c229c8747fc72a84531c85480670284531c0147fe22a845b1c7d472635686af1c82382472c90a505e247247254217842e41da8fec38723b5) (q (ReplayFast.packedGroup 6 0x358a149c0a70c4638cc20e8e2d043b00c402240b5808e36c405a8e4b1c060bc410e8e4d0d9e18ac8f5421d9c96372435c86ad0d5e188c2b88e4523d6157460c8549182502d60238621065a36c438c86e50c560a4c10e8dd3013210f405a42939ca6171470240b58d7215c48e286af016a087472c8e0905e217940de889d22ca087a10ec6b90ae21ab435585050b8a382c1f68dba83731ae42b886af008638047208e3f1b8e0bc42ae889a830f116c10e40b58d5a1abc6eb8de51b6e0bc428281b8808f061c05a8dad00ae011c6d38d9f1a8a0a4c6d186bb0d561adc35783f70a9636746d08255041608c451242939b4e365c6d180411b66449c1ae83f71b3a082c14992071aa50b0602e9066830f011c05a8da70d760df46cf8d451b46366c04b8dad00ae05ac0208db3224e01e437c88250eaa0d7c0c391c30152082c88f8d9c830f36cc6cd8dad0c8e1ae43568daf0ae215742058c5e816b011c05a8e31030e37bc71a85051c1a0fdc6ef820b0a9638346ef86bb0d5a1adc6fe8255046228aa0c3c0b5008e38c40298dc302ce061c8bf8e0d1b86025c6f7804104c601e437d88270e8e019419880a9080610240248dfd001e0b02204c263037e179410d82310466377c88a8d62858302a435d86b70d5e100c88f8049002600ac12e822a84330a0430b419d805e01220c3c61f1b8638d428286b90d5a38cc2b8855d16e9043e35782f10581042e283850120d102d60ce810f008e02d47268e4b0d9e152c1fb86e8816b06742a58047021e067420481870e021ab432c864d0d5e042c704870705e217942068219183e2ec438780b48217011c087819d030e1c042828c23021637a2387c17d05b910262a584088e0335140b880530cb2193470b8df91cb201042828bad07ee0aec16e8de702fa42240dd820b025a07e439d87d30e3e479c0864187833a043c0238d4502e2014c1ae81871be6384472583f700821c746f0820b0526481c6b446e99bc2384435d86ab0d6e1abc701825505e2474a0c3c19d0a96061a149c23701260a4a2a5c05d0d5e02941fb8045002600ac8bb822a830f011c0ce810f0812152c0c3810b1bd237dc383840d016a308a0c3c0470d76067435b807d02fa067c0c383f704aa4542085c047021e0674204854b0892042c0208047033a10240878d4502e2014c0c3840d1aba024c0528d7700f1152e35d86ad0d6e1abc70591bb1cb20fdc28282551bce08c455444099bf61ba438342198d5a1abc5fc88cb17f5067635d804706fa043c6a282191be638446e4804106be025c7258dc91c9a05c402986bb0d721ab435586af0e3a1b3c03c8c6317fe1be4084882513a21cb48a7815f033a02742ae855b1c8a422c72342ef85e2102210cc047021e2a842a58047021e481c10c42918d9e318a10cc6bb06fa1ae4355815f052201fc177835f04321c0402088a70d9e37da177c6bb0d72057c6ea8dd323ae36146b942198d5a1a8435586af06be1c0422482191a8e35b409889c7136e274417789cc8e031ab472c8d6f0a0a04c44e3454b8d760df46f58dbd1c1e385c02082191c290a4602e86bb0d6e1abc89f8228843335140b880530d5a1aac28286cf18c6259c0cb81950a9e01e48cb87d0821f011c08786b70d76017414086af045208b40e5825d002644220e2c6b90d5a1aac3578dbd1c2a0274282808d08aa15c4709855d18be30641938d0a821f05c402386590c9a1aac08780870112185c2d1854b1be6380c10c817d05ba36440e28e4a84331aac04480870c2e01f435d837d1b920864148454b8d56043c04480870c2e2a840be818700fa08620c3c0470a96103437481868a971aec35b82590cb2193416e86ad1bf637a47048d890a0a0afc3878a98843300ac2e78048821f011c6a2817100a6043c6f98e03008206fc17887010216380c70886bb0d5a1aac35b86af04b235a41198093155208645588747104e1bec03c854b1c951c0670182f11c221aec1be8dc906be102635686af17f21aac5ff8bf71c950a467018e110d761adc35791e8821f011c0878aa117461ba4085840c816b1ba417880ad0d5635140b880530d761adc35785051bee010405a88270df61cd43b7840900f21c04432828f0522446c1fb832904aa2ac2432c2f10d5e102c5fd47019a8a05c41ae8bf3057603d450c40b580a61c6c3a380b51b31103617880471a8a05c402986bb0d5a1adc3578259126208cc0498aa910ca2abc282840d1bee01e40df87008dd30bc405686ad0d761adc3578e150a0a22641fb82551bb22aa411a86e91abd2e8e6a281711bf637a47048041088e14140858e09015a014c6ae809300f21bfc40187d1240606bc2a9856b0a9a381c25584a91b123804078801f20e501c612a807097431bfc03c4aa18d76011c1be9207144f1aec35c86b70d5e09640af8a2705e22e845d185051ba62a846b64ba38d5a1abc5fc8aa906be08cc6ab4ba18d5a1abc6de8d5f1c2a04c428289ba944f1ab46fd8d5d1b763824098835f0a0a271a087c10f144e042c6fa84211ab5289e0878de905e2011c6f586bb0d5a1abc1be8db906be458c5fc410f808e043c383c187021700ac84140b5845e4544383812d1b0602d408541878d761ab435b86af04b2061c17889310842384c72982330a0a2aa2498c6bb0d6e096435686af1abe35b42828aa90e1f35641fbc02f2105) (ReplayFast.packedGroup 6 0x14d43ee480585da0d42401c0350b951ff684781ee8fef00bc0224257850e1402129c02b0b95055612b86c504a501b60aa806c8feb42442ca47f3813e445a3f7c01d03dd1fa60c280f48fcf028c88b47e1806601ca3efc0ad035d1f7635a87d58e620d8a1c7c15502ae1b221c6c38f071a19823e9c1730e691f4635087290ac11f3605c919501e11f0e056847085b710cc0a9c7190d4101be019815300dd0b4e169865305b51f068a383c08dcf05cc37347b98082448a0fec04103f91bd635186f48f5f01548d447a7888247023d2c26523851e8602b91da8f3b015c8fe47998086459a3cbc44722811e56351915686ab1a8c1aa47938072428a3c4c6af21591e1682290428f071aa48be47778072079a3bac6a322051dce35190e28ee31abc85545f18d4a17c22f6c6a50bd917be35285ee8bd71a942f545e98d4a17a2288c6a70a211436353850c8a131a9c28445958cca16520fcc04103f1086e02a821a821b014c086411180a604421e0c04307810efe02183be878b010c1e243c380860f0a0ffc04103fd07ee02081fa81db00fc07640e9807e03a2075c03f01d5124e33384928923199c248448f8cce123a10fc055043d104602b84108d2b198c34a46d18d461b4217ac6a905e9143e353850e8a171a9c28542fb8d520bea17cc6a905f10bde35482f68d33198c34c448d8cce1232369c6a30da51b5e35186d68b2f19942cb45918cca16422c9c6650b251dbe40e880e8ea720743f94751903a1f023a7c81d0f251c4e40e87128e8f20743f3469f905a1a7a3a2c82d0f411cee416874e8e4720b43914733902a1cca382c8150e091cd641291d08e631e143c1472f8f0a1d4a396c7850e891cae3c2872a8e2f1e1438b47298fbe1f7238fc7df0f991c763ef87c28e371f7c3dc47198fbe1e9a387c7df0f2d1c1e3ef87288e0320243fe46ff90121fd237ec8090f491bee40487948df320243f445a190721682378c8390fed1bae41c87ee8dd31ddc40346e18eee1f5236fc7770f5d15fe3e9857e8dbb1f4c40246db90061f4236ac8270e611ad641a86b48d4320cc35a469f90561ad232cc8310d69190e41786b48bc7204c32145c59022190a2d0c80b0c8515fe3f0857e801b1bac006454b808247e228fc6a7234d147635186d48a371aac378451980ba42da112c05d044901ce02c8072882b017c20a441980be1062116c05d0459089e02e822684530174114422b80ba08aa28bc6ab0dc1141e35586dc861b1abc18645018d561b6a253c6ab0dbd128633684a0894b1ab428c44a38d5a146a24fc6ad0a39107e356851680db0164036440f8cd61682206c66d094d102633684a287db19b424f43bb8cda1292198c6690d3d0c4e3578312861f1abc187430b8d5e0c2a196c05b20a9049602d81248247016c091412980b604a2177c6ad0a3d0af61c8908c852700bc83c42918152447a0dbc031036d071e143917883331cbc0cc41c590121d420adc31b04a905660ad86c702b106e60be920a80df016404f806e830f1c2c3b8412b8d8e0de2038c54715ad01963bb879c808f011c02d86ad0d5e01940bd908702550196023818700e21aec35c8045221201f403241878176465482e4167803a417405ac013012301f40224071805a016c35d86b90d5a1abc8cc406582c621aa023c0471b6201946d6917b00e202440528045005600c46a984271b5102466d88da71b3605ac6d0826b1b46025c1af828522e2368c0c38dab00860a146d88da10e32367411885bb222501c603280471b6218848bd406580e201940528e31008a00ac0188d63084e38b2038c0b500ca011c32c864d00e2059c61a82d70372024471541b9850a196432682d70b76081a0b3c0a50d720134022914f03620bac27680ef880615b2038c065014a02d417880471b6201c48e381710e321aec35b86af06ba0de41fb804d008a09540098011005a00ac8a7816701de071415d8bf30eea1f4c38f81b91c2235f46b48d59026626020e2c2e70ba208120dcc2f102e247742828c2323c503be0be82cf01dd059e0238065021f02940228013050a473a05ac065008e36c40528e03008a00ac0188d5d084e37fa038c06500e2011a048c10f1c3d01c6055827700e2004c10185cf009901e60be808c80e302ac0224065808e36c438c86bb0d6e02440388e311c1a37f403c80650bca02d40548403009200b4017802b229e09546ac8d73131d02d60388e31008e36c438c8091066201e630f8a2f1b86059c70680971b62471c0c38e2f008601e437f88030fa237f46a186b90d5a1a843578e330ae238d4282855d057a30642a685df0bce107c17984b280e31aec048837d008e36c40388e111b92380c1af82ee80e3011c04880710372071417880b5015242020e2c6bb06fa36c47058db11bf636ec1af8e090d5a1aac28282908373024419880718c3e01c205ac6ad0d5e00b4015914f1ae626ec20589be80e3011c0c3828501221aec1be81711b62471c38c86b7038e02140408089144e178c0dc81c500561dcc37d86fd104e205438d87470f12103c05a8203039201c205acdb1030e06e40b885a3016a085e1e88048816b02d41e08e411c7e371c282809b042d02d6222843d1c7d02460238db10e321ab419680b51c6237f46e18e35014e111c282829300ca477c2f288cd077638bc8fe8799104e1bec03c80912256)))) (q (q (ReplayFast.packedGroup 6 0xefa8f0c54107d9472e01591caa24300c489051df802a006c010904f0811477622d83c8a3b7022404081b4a3af1a3428351d58a0a04428e9c16f016e03b28e8c3970cc1473613481fea397027402450c5a18a182a8e4c3af0072103a8e3c197238b304c34c51c3a37a19828e0c31f02be286405d8762a37b11641cb8414a377101c25151b5834e45f28d8c6590e0217a28d5c7010f9546a607882dc9ba70c546e94f1b923a26940678b5c9df73c6c78e84ad1df5469e40c87e50b211f163e2813ca1af018c86b51a58c3243528ccc6af062a1b228cbc60f0d1614028bbc5fb22ed4656016804aa3030e848bfc57b0b2145f629f8570a2f71a3419e84a6a2ef0e7c2c851718d8a46028b4c17f1bdd36de2958db690cb21940ae51678af217ec2c8843322cb1c643f551638cb21bf421c51598a46151428450d78282435c24851578bfa07741468240a29b0ca41b15147806e01ca8a0c66309be14bc5d8513f8d0a129a89cc533019e41e2899c3230a371a2c28d5131846e3aea895c1dd0b2d416e2fb905aa24f017c02d853b094544963108500a2470ae4330511f9be2158a88dc463073a40525fdc67517f5445640c86928b8b1714889c71b0919444606d8160a21f14c45d8510987461232881ce590d3d3c067868f01026239a2855c537215543de02c800f00ba00640f6825aa1c7016402e825902aa181475650d989ce0fb2821c31b00b201741519042a1530c7402c805b2151431636e9184a16f3c2c0988e60a15b15ec2c950ab80be016c25150a98a7e06a40af50a380f6003c022508d881617a2845c40b0a11422623b848ea10f017c02d85392089420634190d8a0f311d4262848ea0d314cc34180e3098a033c25d90c5091d419e29686429f57102c7d5505b8af6085482ac40b0bdd411623e849e8b6716cc33050438c06096281cc5f9042a0bec2f587010ed53e7e32c86f90b213e7638085ea9d5b003c00c81ec97f32fe42f54e958d521a7a72cc8630bf2223a729c6771ca51d7e3af883c9cab07541624e53858a1a4c0eac1d51045393641090509c9715142854e47826a04bc74a4e458ede20f26a2cd450c85390e6cb848c9c831b1c1c04e3f8fca1a7c31c85929c7704cc7564e3784fa07441014a5d94d60e7c52e4e358d4617e430490f683af075c0ec86609c6719840ec90a09c63412426485430f8e1f642b14e2f80aa09848c24e2d8392080a715c057088e1cd270fce1f207215747ce4e1f8ab2157c7cf4e178cf21b4a70ac0ab1c2705fc0464e1188b60f32707c17f04f20dc41a84837906e205a706d0630d29382e2bd85949c0f37bc046805b214138162108e03883a39b2700c6631bff463c8284dfd97b217aa6fdd1890a1537e617083308dd31ba43a64df78072036a6fac27906a137ce13c82a89be31ca43504def80ba09fc0464ded816602dc72e4deb818e1d8a39cc03f0e7137a60de82352349379e2c38de58d1e19826f0c013009103de0c080c101ed1d660b4875901d5377e0c1830704fe0d426ecc5eb1baf0c8c109830a9bab18d43684dd386660abc1854dcd8656414482d90da9b9341643684ba386462e8a6e3c5790b25370e23a84bf091d36f637587e29b6f11d46db4dbb8af244ca6dcc729108136de25f851d091e1ed441e4db38a7a1b226d7c53d07d9037605d812281b3037400880d89b5309fc1ac4da788fa0fb26d1c4e91b0536763a387fa9b3718043644d998cd20ee618f86030d910ec61d880150771365e38d86a09b2706242b74d918dfa10da6c7c5451b0b148c2b14d838a7211f42504d7d8bea2fb26bbc7b30fca164431e848c8a2315242884d7388fa0eea6b7c32705f117b641486f10bd935b61d5840c9acf196438085ee9ac70c8c1864d5f8a76355a6adc7b30a8e35663ec85609aaf046c2524d53a1621a4a6a8c5450a19351e38d88210d2535163da848e9a8719c43494d4184fe0d5a693c5850b06008a5d7c52f175d346623e841e9a2b194420f4d07853a47ba631c3170d9130d661985169533149454c4c338c2a184c04681a708de15c2611c6150119304e6c38362834f069c0d0808c982312f43494bfb89862ec25fcc7010cb12fde191836297e70a8c3164bf18cca1a944144bed80ae01545504bdd8cca19625ecc81b0ff52ec68c78692975f014c0288bad832604f25d4c51f15ae1f225d1c18906f52b5e40d8692954315ec2f74a9988ee143a0fdc0410f1a4524896914b000607ea517c059013e02321f1c01103cd0e261c483e3078d28ae01b85ca944f00fc25a8797212e03b2197c26506be0cba512c66b03d9286629f8162938f029c10e49bf817605ec0a181229377048c09380c9083d26de01784050091263e200804c9303187436445c3830a03c22e0c5c10b8619824b3c5410d9124c69038158919b1a3428048cb871a0eca1bac3750d91229e3b787c90a112276841817d002203c244dc6130a0107360e681ec90d70aec07a45e38bc6075416248658066445a41cd1250022011241ac18504f20db4166835090670d5c1ac8319102520c62918642905f09ec154482d810e06b2415c6290d91209e1548825811611c240ec0330b9520561ac8813855e4282408c31f0c06096a19bc3370119071e0c281c68c4b1894364425184a2093c364480f83de00841da480b8cd21b22404c4b501d9095e12b8350900f) (ReplayFast.packedGroup 6 0x17c82783ed09420e2c0698022a66719b4631c6af18c52b5e33186a51ace190c31a8ad6a6631524284532f8a86447a996c67b2657152437a5329924a41bc58c528f80be008c06b928ea64f02241ac48f1832623c26a9cd530ac54c962a38ce2a63700541c5931aa6472d449578b4ca64319c456b531f8636202a98ec7fb0e8e45fa98dc3bb0176035a98cc6630cca2e3a4dfc9bf0add4c5e19492c0a1a3434417d53158cea4792989c01d003e08b4045841aa5ff021c04492fea623060c1ab530f8f8e3562986c01f002a036a985cdf70ec605828d6d1ad0d254c262648cb8a60f084c9524aa18bea2a82982c67d06521b4a981c71b0fd54a1e22c828125fd18c6943862f0c6217bc8d5850ea50f20a46b390cd250d4c06253868d16294bfe116802108354afe95f883ca5fb130c26c8c8ca5f706040608124a5f34b0458a52bb8d464aea8f7c33323dd4bde2618b6ea5eb19c493587faa5e7206434c4ffb8e3612427c4cff71f1215747fd52f18afa359a977c48d09720f4c2b052ed89822da2975c6851135433e23b90cf15314ba682c851ca19f433c24652dda5ba226a973cd77103147ee2a291faa5cb129c32991e8a5c71abc1a592de8d2f033c34b52e1802a07b296fc4a725bb191436452db88b218b296cc2a104b94b5e04381b4a5ab42c42b24837906e1a4a969c3bd0b5517c62be86090be14b463b787fb0bdd4b3e0e5840ea59b350c965c693259319d45b952c78a3a36e490a50dd894a19243568c62999f134c25f8c8c98a7333c4f68c5319b632f486e867509922b5c3be52c58326135496052c3973614745b752c19826414295fc81b23194af6331866716c54aee34f881923191d6601f87589acf1a946b352b99032350a95bcbd921e14ad63389064a567151c5b752b196ba2d84957c665254904ee0c9813aa55b134c25f8b46a557065c47152a983a209f411652a78c5a0a042e486169ba313244a84c2d984e18246164dcf9b9e15642af8dd0a54b1a942fa857b1acd4a8e35192a18ce22ec294fd18f0d314a76338867716314a6e5c785f517314a660c99274a52f1aa43528b2a9caf350c8288b189b9f373c2ae8e568bdb1a942f6528585c6389293bc4d309aa2d4a8f3c6a30d4a2e6a8f2c4c91761475626a84d71245471e0c98df0a1af14cc86b51c18a7e47028c0c4e3238d373633e8dcca2cf029402650d9873e459a513c177144d3a5e2fa8e96a0d305cc8ea4e158bea4602705c2791c29370e23a90688a2311e42884d518a4635423d7c26b0f5d1e9e04c87a68f4b025c3d247a188921e823cec4450f391e6613687988f2f010c3cb43558cc60d526dac53d21b136c629d928497e314e45f84dad8bea382a6d5c0c123cd368619487729b3f14ac6e14839814e20e23b8c3150ee1193602986ad00ae36b48528dab00aa36846d88d9f23ca36d432a864d24ed4a5635686af0252007c09380890836060c023506f8cc641ba93ec5cb006e49f2949d279251a445a948d15b082a11f4947c38b0775355e8ad841500420e546ab822aa51b004c00a928b844e022c20a52898d86140428b8651060e1292943c63d0a1d4a1608d84a2a5071b143619281823649fe252865f214149f600a80331ae6106293dc6c324d949e603f8081044e008420a52778b4e171c44452758d6a1cac09e52738d461962938c6a30d4e2342937c653061549b6273856ca4d7206c34a5269835245f25f8c11b24a52fb615782d491031d1c2c948738be62234300888517da1fec3a3857b24820e641cf83a310e621e45f8852d0a4e220443f926789ce499a5f8c601110a17cc4468bed0de22fc2933c47d1b5d499619e91d6a4c707742fe8dc6a4c309dc103420d83ba17f41068dc70e7f1f9439f525f803a00440f6406d813e01b292ec1c90409496e5ec86928c83190424651cd814645427b9c1bf23993a5e1d18e0a9c773a5c71d8f72a4b314f42504d398cfe19d433d8d38a4af1a3c1e54253813a094a92ac53724a711f425245898b12008a91ec671247949462dc91dc8a33074428c524f814a4432926c97512fe07744d2524b815606b40da82a9077314fc1dc474b84ee080a05bc053016e05bc3a55249898a132c2688cd0a48f029c8865245809a012c0409243802a0f1a920c5fb0b21469e3398579234e1a5291fc52508ee123291ed1010da147d60dd91f49be337c42b2523b83ce103a91cc66d0cd213ba919c60d06da48ca84bd09707893a5e09a812f1d2d48de25a80e8a46b0c9c91252338d960d62918c65b07753dbe3498f6f07b948be0a285caa45b0854826522b8cea1a4a914c1930ac944be8978046a44f06fc3dc5225906e46328fac20b23e9422608d82af0619070e29290888383070c0e085a0a4471a4c910c5a1102d487e3c591490b7a452c00080e8a43b15ec2fa85929edf1c3c4104ea78af21642748ce911ede04cc7534e91826a04bc748521b8cd6366a90cc6710da1485e19390eea42b14ac2b1520186324802895c5fd2255484e18d82a30701484629186f4a41f181484f520d8c0a1b226e4c475091903b60ff870d01d91f5e6e487d6a4170ca43b9920586c2480e3988842a40314ec08d815ca3ff0c8c86a51fd86720c541be51f98a761b228fbc5d303d90cbe0b5832ea3eb098c3dc51ef845a089c8f5c2af23d30c5c18651e7830203c28f1c38307aa)) (q (ReplayFast.packedGroup 6 0x15ec55087fb10361d1c3499177097a03bc4e94365862e1abc02f88430a260d944058515061e428415a82af0862314c9758415002a341c8fb825498a74e049bf8358886301f40448415002a172c8fb825a86cb10c418b88430a264e04357836524de4dd4191834b235a314c5b186630d4a2ccc4ce8b5b0bee1f760c987dc86cb10c45b08843086226744218431062e144c9bf84070d4a2ccc95e8b650bee1ad432c86f906ca2d6c9bc866b16ba15ec8d891770c122d142e78b5e86cb1cc40c98365055e45345844431862e210c28993810d5e10c4937936726ea0c8c1a591ad223645028f7c28904a945068f78b98a2371abc18b851310864e04218926f069646b48a0937526ce465c02f927f0cd6318c17185152142194c44d841507161754683808d04b2028c4d1911b133549fe2fb89ab134a4dbc4d351ad80be14dc96e808d1a0e11bc12c8a2f0ae145062188513062e4dd49b3919710864e048a091ad0cd6318c10385152142194c44d8415071617541718b3d160a28d459881f7073a3f5a8d6c5f716822ce459d8b3d09aa0e8c97390f0a2830c5c937832326ce465c20391ad0baa1a943339141170e2d4c0c992770bee4d8a8a0c6a50cce45045c18b4b0ce617dc26c8bb0a2831a940c984d525822c4c58385f70ce645028d6c3170d4a199c95c91ad0bee13540c9869f258220648788b12886310c493f92d4a5cb11442b652d5970a4de43358667171a2e645cd92f726a549fe18b88430a264dfc93f932326f219ac5a092e509862cd293fc3170a264c8c29b937924fe192c335811f06160c8c3528667080e4ae496a85f7254212f426184d90ada11ac5a352d58d4a199c02f840717224b541d1818926da15c42288d06a64710c43528667170e2e2433885f71762204e2618b6888630c5c421851326fe154c21893231352210c18b937f167e2e640c984d5062e19ac5cd931718c62c5428a8812a6470c5c289884326fe154c991937d13314e0603f808b053a105412c80150b954dfe15192db04aa096420a80350042172c03f80a317e635c430b537d935613544d686710d26205c82c937f132a0ca49be537f862e0abc185832326fb14744cf53238a2610c49918b41168617dc33884d50d4a199c5d853778c122cf2991c66726461a945ce85f70d6a20a41b29059055e172458b8b950c124c12991c4d503261a9433385f70d6a1a7c6f8881908c641441b282af0baa2c1a1b2c72b0e62064c18b83110616041c1918bad06ca018414482588863144c2038431170a0c5c8d6c6a50cce2e042fa91ac886310c45cc84d50cce4d52218c513080e10c418b92b98d4a199c5c7929b235b1a8432c83a30e321be421b92b91b5910c6289884309aa10c44d291ad135910c626a843125cb2d0c59d91ad8af60e8c9624431832613543338317080e46b4083851518c6192c185832325aa19c43528430a5ab1a943338b910bee0e8c35a936d0e620a241b251ad861e428419182af258246b499e8b10a58b49048318d42a573076c953c06104b546b63528b190bee37fa56bcd772571190630491b08a27084c4218317080e4c8c33593790c82465c289937518c61454972832315ae46b46294ad795ae2e6456b92e506464d9c8f7cb8513522cfc9628b1495af084c2038ad68c834c8c2e9864116c217242e98213080e46b695e92f116bd190699193770cd64de4111822110860c5c5cc8b8513522e6c26a867118c6172428a8b93235a2cfc15191ef254e2c542ea81891a8629145a8837d1032205c0fb839d06461ecc3ad8641058546b65cd867109aa064c8d692a7a5b64a9c22f92d51a8510c60c98bb10d26206441087230e522eb42188564a6f74b6c20a51ad851246b29bcc53718c546b626a819323594dde991866b0426101c631853715ad4b6e22892da95af17dc33392f10b922e545c184d515ad4d66242812109494c8e18b935926ea4c8a86cc46321b14dd6357833925be129c28a93738ca61dc2991d35904260c5c20391e726454dc62288414a6470a8c958866726460e8c9b6c5fb0d421c6421b806104ba076c84953238cce2e349af85f726a21a84303871917e6117c2e78433073a4c8a9acc213062e101c9ac851326d94dbe1d191a6a6db465c958934b26d7199c9af92af17264da61d191c38bf6469a289c6af0cd21a1489f880b0a020c0c28991c2a6cf0d1c9b2c68d094d4d7e5c68b8b25e317dc9784ceb897a33ac26184d90a6e15b42358c8c9b2f365c24953598426210c18b86af080e4ac49af880b0a6e4d629b1c4631be14d861d18dc8a6b3199c8f39359170a2e344d48b3f17362dbc0c984bf0a8e17ec88f53598cce4a9459d8b8116d612fc9ac535f880e084c958934b0cce479c9ae8b8d16de4bdc23a83a30bf6390a9aec6670bee4a949a6869f16d618d440c84c30d254d6e35782af1bcd4d662fb92a5134a2e045b58b9103264d5e2a3911ea6ab2e345cd93538bf64a8a9a8c5f70bd94d3e1c8845708294d362fb8d6699d713542618ceb254a33a29a5cb8f255e2e6286eca43149229143048e16908714ec08d90dc8fab1f544214815824a2052937d26f094d4d262fa869ea68f181c8d8532b86524caa9a2c67b0de94d0e352857b0bea4d068488592a67f0a1c316533d8bea4a8a8d8c6a50af617d48d8533b8c3e140299cd2af11094cde0d68570a66b) (q (ReplayFast.packedGroup 6 0x4b9a3d1c57b0cca14d434893370c861d1c96f430181de180430184071386465c6ab83010f4626a2180c0ef13863fec1804d578d864a0c6ab845925110c0636186bd269a465c30086030be6101c18086a526d64e1c5c7536b8d4a4e1c4d292830a62084c9b5430186022a4293cc6030d8a017c28b926f08b2185493c808ca69b1abc342913f25d6140420a91bd072a12941828660a697084c5504ffb81de270c20385330d4a465c30085f31ff64b54299866726964d327fdc533232e199c30086030be63fec54886850a02181c9bc4ffb8c0618048cb85f30601270e0778603080e4e2c7fd89a90c02180c29991e713854e261578dd306661a2416f851905a94676009919c9ff74e247fd86a501de180c9c58407270e4e329c8c5310d4a4b529c6c601134a018c30085310be6101c9c686fd086e0e742e78b4ca7134e247fdcffb01dd4e3e2a386d0a7171b0c4f39282a7131a940778601080e4e2c20380ef27121a942f9857d0bd21c049c6c6670a6219629c4c6010d4a4e24304938ba70e2e2a9c4c6a517224e1e29892d49ff71804301840715162a4c2bd83a31ff60e8c2e685cf15222a0426c92c49ff7180c3008a8b0af617cc0ec85e91ff61fea9bfc3bd099a4dfa9c2c11f0696129432884a6a7072f642f4538183ee29129bfc693103e1bfc2d5537d8af219cc8325379a3624d32974c30d0d260c8c9748816a5a715f430492d2a6ef077451c5375832e37c2977c7290e3a1c6c33d92eea6df151c37a52ef88ea151c97752c78a8e4b1a9aec4c309b2321a721c6671c8534be3578d2ea4b7084c92d8aa0a6a319a48cc5347973a18245ca5095a6ee2d0a384c193031a246a0ecc709152503be07781d926a24d749469095268e26729b6c6850a014d1e07781d926a24a3484a9367232e101c5418b6116ba2d7c58485f90a6a1a943329363268e2d8a9b1c6810cca466a946c8432519425607781d9212a199c9ae89a9134a14c4675535d8d5e14ec18c928125ba355a84ac1d901de42529a9c6f922fd42568cb8407212a1e8a9a8c31526e91e8e2998a8f0bda2e345c983a300c615e421b8ffb0f454d3e6e48b6ea12b465c203934b0bee14cc3339197212a4d363528b8b171e15f432c86850e02140430385e8a68f1a149a38500a69717dc35285330cce1a7c40c909517164b8e339869486032a2c9b78a8c83b3076494092e3060214c44ce52e38a6a0c061808b610602101c97185c90ba62d9499bc6a50bee2d7c95e92b8a5c70c049715323806a01ca971c40725c62d945ae8b630cca4b9e8d886090b9a2d7a971c6630bee1a945b28b5d0af646c432186090e8e2d7c96fd1770b9e2d12180c1d9250203bc1808667080e479c4d6897f135217dc96f85c92572269a96fc9a923ce101c4d292d5874617dc33386a10c864a9438c8747086e08d474b52818a760c64940430181de0c0496a51d1872a474296ac667080e479c54785ff00c6270c3508719086e0e742ea8b50a58317e495cc6590e024a2a946d2b1082949fe26184d519d133ae2fa927e8603199c0ec80ef19d6210c20a830125721b1c28a830f0ba617241918a91173a38d45ca43018bee1a94333840706021a8432c87190e0217242ea928d25164a8c26c8b4ea57319ac8cc92b09087008400a8842a563022c0409140a51b101c0318437073a17545aa4301952617dc180528b8afa18242f443018cce0c04542527f874644462bd86a51f3d33ae67580ef222149d60318436a22317dc35291110af617dc35286670c861d1c91dc3a3248144463338407171e2a2c03186a10e3210dc1ce85d7169933ae2fb8ceb212b0e8c2bd86a50cce3e7a7fdc747248133ae3338b9116d60c0626192a283b3076467585350601279e4f3928d25264442697c3190236129432486c899d714c40ec430181de279c9469293133a14ec88841d9880e03bc10989e703b24ac407789e703b21464109934f080e0c0484a8ceb24ea26a2675c53b0236466432484a4942f0c541578333061917b62fd85ff15e90c0607789e703b24a4c28c8213269e101c180909519d6199c2f68a1d15fa34ec698853b0632046c0b085ff0d460e8c25280cd0d4211cc7fd45ed8bee4a946b385ed142e15dc2be86070a76046c91d8d2ea2230c6408d9110a4eb199c9a8934d254a181c2bb89a526be14ec08d923b8b8e46b632884a4a12b03bc67589e703b2084c2039094860349e435791ad082a00841ca822704ea0a0431685d708e214dc4058301094946b6045914185524b6a88dc451266d425633391e72696270c95285cd26bd33ae07789e703b2084c67549c38cce270a675d1e70cce101c9ae8a8f173633ac629c5ff2545279e00e801f2515270e5478b8d0bfe0e8c03186a10e3210da0ecd28d03b20084421c397071648ea0ecc415212a07640e583648a272a3c2ff806324e90d9620785d5076503be1b28521062e1abc42180ef25be4b8c63183490c92129418391ad086314c429a852d13cd03be42186af062e0d94290880b080e03bc9bf85310862270c28986b3062e14d44f8852d13ce4de4325866b061627a4191857b231a206441187f90e6217a41b08607051218b412a825908de200a077c84306ca101c10986af062e14844058531086203bc4e1c53513dd144e29a89c2886314d44f640ef8a4214d44f8852d0ce2279c9bc866b13d2) (ReplayFast.packedGroup 6 0x19c495b90b124b64cce2e784f6a4b719c459e8b8316f2247c2a281971aa542c692d935a9acf2d0c5ef93f8982315ec2fa83170832007c8ad80890116198c20393ed1acd2f66136841907160e5400a802122b61144044808101de2f646088541266a0eec25e80cd036a4ccc85885f726bd42c65bb8b3b170224742a281970ac642c48c6535f8ce2101c2e48693103220843fc871525162cf45c1891f032e0412999cb4317122e4449285d5032e2d5423182eb1f293046077826d22b6106400f8395071645045ec83170112022c18085f708320e2c1cb915b08b211443528407182217249f74c118426198c203935f0c06103c121862c97b3101c359852117be4fc41f686710b924fd49458bd918214506136841907160e5c1ca8015003e00848ad84590112022c85286a501de19b420385f7278a089c9d2935b2282150499a84bd26662d0c9fccb7f171224940cb8e3116e545060448081011645029adc0210cda14849e58bdf07da0c6425e92b726b64fd29d2c6af27e22ddc5c88b81274a15141578de7276a2e2a9fbc51906154fd65c1852316f14e963318b7717222cec5c08b110a8a19c419486f48b8f4fcc32985c7274a1464141830ea7e74284186827f044d4fc65bb852317014fbe33193ed105243345bb8b8120922daa9f6d3ed134614a45ba53ed8a4614bc4d053eb8a7a49a494750efa74a194c8774beb8cc637fc5f54bdf8a5a4faa5ebcbdf0a462f5a973c53d0ae2446c1dd814306321b24301822725cd4fae2938d0aa7d3118c2b04c5f8a5a149c62f53e78ce619d467e5307a60e0c426b3c3010426359a9f2c6c707da12f49ebc66317614b16191830ea237022429e911aa2830c04362914084db1a94077866d080e11f429c8bf1094a041c13691990be6180c30092c5263226ac54885350dd14ede33d857b0c124a2c1de87fb0ea616aa962c0ef08fa14e4252811f04da19b48cc8de90c022fc433192c5276e26944d693d724f2268c99e84c9133d4f5e4d2866327ce4f829dbc26d258a03bc23e8539094a047c33691991bd2180430185f3020e1a9420393d727ca4fa4077866d0a7246643018601080e1a9423e84a5020e17cc96293d70af64edc93c8a890ce24fac1f683991c194fae25e8d4311f62a14410818f0a8e1ca42b153b7a7c24edc54053e9880e03bc352847d0a721294083866d233217cc96286630dd14f9e25e933ca7cb180c9ecca930cc64d0c0ee8a48a7af198c9eb93d8a7c7418c34953d98cb21ad437e872b27b14b16077847d0a72129408f866d233237a43008bf127924f2c2bd927927c212f429a899b258a26b29f0c53908fa0fb46c193dd87164bd601d83b4a4f74bd4945527988d649ea6f4c33924f109b607785391bd209b29eacc63251b180494653d380c62eb2999c66325414a66300928d0c024f4a6f4c601251a1804999426d81de2fc49ea847d0a724d64252811f04da1a9498c929b152226ac5a0810727be14d45c38063253109b613680ef08fa14e4252811f26b22fc46f453db83ba28fa6f4d3df27952aee2fa8aba8dd31a8403187070e324f62136c0ef17e217dc13689a501de2fc420386e9134e198c35286430e8e15ec2e7917713351ba6352866310521bc49459363135a4d9c4ca426da7aa03bc5f8847d0a72129408f935905da17dc33181070d4a101c9ef86430d42206c3a387070e324f749ed8bad02764f5c06691b1255e12841dd929104da12f41cc843b21e24a8c6d6860d0dd237a29edd3db14fd4f7e88d841500420054947511b8102446a9eeca8927b7018c9ecc437027e0e6406683baa7af018c54553d58c064f4e077853926654f4629a852d14214c5e1949051262e205c2ab90590ee5282e2968a0aa79f03346c149c98a5a14d44e453cd8a6a25f2505c5351415284e296853514254f2e296853513454f2629a89a4a78f14e423e803d00720eea877c5450f9220f46a88d63a1de041c6b153c58c02210a9e1c28d20e144a6304928b2252385a9e0c6690d5e0abc3448660a59f4b3c11353bf96b22d945418b5b16be17e49df4bf38c02456c20c845108b22fcc42153bf8a8a4ed29dec60317e542ce8598d42a7770abc1894e0d8bea38348bf53b988f232fa95bc5f5256e4a2a9dbc4bd258b0e7c96253b5a51644a49c653b38bfa1a7a9d8c3a1266d38561d08e152227444c3f553af88ee4eb623a8ce6a7574bac8ad53a9a12245fa9d3cb7516f243645a4535ba6b60d641858653274b08042e353a38b9a175c9d0503588c640d29d0cb8d170a2e4c86c8b50a21320643d99108a59f1614967539f8bf64e761d18e42a737134c1d0848ca0d7199c835503f97022ddc5a68b8b0a8a118c304903ea7332e245c88b9721b22d529cbc7470ef903be077915b0832020400a8044a72b17e43505393820e084c85052c18d4a2a249608b82a71b182433c86d0a71711dc7215387874635da9bcc1dd20c94dae8248b72a6a70e8c99bd3530f6e1232973c83321854b7e96d915aa51314942958d0aa507090c96d4ffb820e0c3a55dc5f91575205606789248f470aac8504301824a205418740ef81de17cc35e86c30c06180418087a326ce4d346ab8b61133a465c3528b5d16be2c245b1853526c5270e25a8e768f4703bc301938b060218042f9840723ce2d844ce8b6516ba14d43d18b630c022d743328b61080e))))) (q (q (q (ReplayFast.packedGroup 6 0xc34187805d26694d6e02d805d061d4d5627184c909be25129a6c319266a008c08b93f2a6370c646f48117263525764ae84d109ca321a4aec947099a257298dc3191bd24c6c08980f0a66b0ad415b8022a1870c3c186805d0ca6430a999d373261d4cc60ae8161013e06d2994c6a70d4a346a992c54320d9430e19c90c3061e0a04283531b855e0d1c34693f705b94c3e19c84a6a60f20a48669060a5cf0e2c20a52dd881646c257fc5f70bfe2bfa962c6a7105243342059048a583132426f8c90a56f150c9879048a53313849ba4dd98afa18246ec8e16a52717dc2ff8afc9ff7084c7fd528f8a82366e18c866b0d5e366a941c1a506f949f62ff8ae8a4f3102c9da525b820e0c32902d2050da546a619982af235113f68c692bb102e416427e938ca363148c8d851e58cee47928d8c6a51052433432c87010a8a35448ac81070c7a18dc2f786f504264b128a0d08f03cd446e23c9330a1b31a2415788438632210a68ec6a30d4e347281fc53b2526058281ac0cd031205726f4c2af068e0c326d1c2af068e0c2a670c6a72715210e186830b0226045c28c91a89067151c87945138716106220bc7510f910c0602f80ef0cda047c180853d082e34142b8915b0832022c0448021003e00541ca838b251e089c9f583bb0632050c4194301823e09b42038b7b170a148c180851327462e62289c26d06022e342fd811f170a2dec33184070a250c06180826d023e10649e285ed170a101c5c6866516f6144e29186a70a251ba62fd86a08603047c20c915b01de0c041c58603072e103c044889b25b6194c12191408603456c22c8451277a10641c58603072e103c00f9283062e180c044808b0cda1abc4b383008a2720a4866904916dd047e077866d08fa14e4289811f09d2368c2b68daf08d6210c9ee411f81de19b429c851308fa129408f8bf104da1ba48cc85f30c0237a493c93e1097a2e644d491e7173619c429a93d68dd303bc29c851308fa129408f935917e24f7a289c0ef0a7211f4252810717e209b433686af0dd24d346828ce1062a202c300892113522e149e58b8d23ce063c2894ce181de19b429c86e91a0a11f49a684a5020e2fc41368ce1167e26a45c293cb171a479c0c985138cca144a374c0ef0a7211f4252811f020e2fc4136866d080e40d48cc85f30c0618046f489a927962a3c98c91e70dd140d6077853908fa12940838bf104da2e6459f89a9170a4f2c94c8b8d0bf640d48cb8b9325c6469c40c83990e460eec066813aa06b2e342fd866323ce1a849aa8707097a4f3c09d4d058c06318a670c60127a9210e30086af08a2105442183170c4904ee297813a8c83132426f8c8c8b8f17f48d3426d81de09b42e3853d09d215b42288417082a11f41c58dae8b8f09b4320915b08320e2c2e685c70a42114422c85d70ba64bac2038ce10bea4e649d38d0524b5338681f93988b8f1904077826d22b610641ca838b07da13ac22885d30cda446c2f985cd25d6101c2e390d924b633849d38d058a8a4ed45a7839f2069338629685271a0a33849db8c92a1b32f7c9cc4e7b8a8a4c92320c26d01de19b429c934d01de14e45f8826d08fa129498d866d082a446c2e685f301de11f429c84a5023e09b45f8931b082a174c2eb8081035e19b488d860324fa101c8d8938908fa14e4252811f26b203c45f885c727964e6492d8641134e43644cd46418c822a345898b6d123e018c0c780e31cf5496e5a58b83276e2da2320c6650c8146c6077826d0a722fc423e84a5263610542eb866d2236180c2e981070d4a101c9e585c72732199435a91b125821cac84a81d90c124f4c4d3511ba332318c95845c797222e045c58b6b0a8e4ed2136c0ef0cda1abc02f826d0b8e14f420b857122b6106404580890042007c00a839507164fac94783bb0632050c3648603044e20ce9f990c31066194c44d45c78b8e09b4077840722b61064044911b232e226c3298b7d170e2e545b885f70afa150c23c90490f961c042f7821322824c648365141803e19b430088430622318c2a08124a23709b42e3840716fa2e1c5ce85f70a8a4ed45ca85c926322e945b850ef8a4e14b468450b18a8a3682718c0a10c592fce2a4854519d92f665ec8d090a5228425ecc5230a5e281a2e3c26d01de1abc8ad841908a2116401083950716171c44d85170ca619bc19c8bd90a7a15c488d83bb02860c649f9860325b92f6620c838b072a005400f802122b61a945ec85f517e6150499a84bd27ae359e2968c118a4e2dd25f9c5f50112198c352840727da049498393e527e52f6633686af080e2f642a083190d92180448e8b8127e22ddc59d8b6b032e38c25ecd3ed0f2b198c35285f72335171e1368419072e0e5400a801f0042456c22c845101164294077840717b20c545f993bd27d617dc1138dd30b8e150499a84bd0f2a304495b93330cc64fd499e4c1196fe2e2499488190f8e4daa3cacb8116ee2e44588891d0a8a41bc9da881b21de2e2a2e3d15b01161064010845908a24ef41138dd317e617dc18a8397003e0224852805f080e4fb409290c30b8e0c8c60893d922522e0c5bc85450f2930465c8912917152f66136841907160e54010915b08a2022404580ef0cda1abc02f92e704da10641c58397072a0054010915b08b2022404590a501de101c8a08bd91822150499a84bd1ace) (ReplayFast.packedGroup 6 0x4e945d2534b96e62e6c2fa91e71abe11cc23e8b650a5612fc9ce4c97992e2d2296ad34b2255456638787ea9c931d1c3ed4dd596d62e34588891d08f242f43df87c708164562679d263147931be5b38b59097e4d82635cdd50bd50b6e9d4878905b614b42f688ff1a3a31ac5bb8b911cf631bc5c6840b04da3922637c3190d3e4b7441d8cf31b42515428e4c6b98da31bc630840b1cf64ed42e68c6a8217148c41490cd0d3e20ec33d851d0a3e042c191810705560c327fdc40b25a91b5e2a286670d3e1b5c41d8dd48daf1514291869f105220ec86686f10dae392c2f583231ff5515619190d917cd1f5e3eb85628fab1f5428e40718a8a01c2a29c67b0cfa2c2aa28c6091579512e2bd85eaa7534ea46af4e338d5e38cc9f940ef81de128a4f3c53b0236279c251536f99ae32e433d936ea8831cbc3f6543b952636dc54253ff96ca2d848948b5ea75311f49ff4cc58a56148c6624d0f8d4e1a9468753a1814a058a181c2b5060651029bac28121a93e7632c857b1f394cbe0fb85aca56f148c9975299882e12ea822d1ab0bd1333e248930322fd23fe9f288fe992f134c33284630ac2325c3ec48ff8f120b6c5c682db11fe175c3c4852d0d5e0c643348b4d16ba15043648ccf28762dda667c46308162dac26392b685b714b416d4bf781c6040a16dc8ff0bae1e242f682db16a22fdc3c48b7b16c2046c29d847d093e101c2e693a097ef19943538b3f08c64a6449042db8f1217b416d839f0d4a19949d449658a82046c82242db8f12175c47f82db16922fc45a242db8d4a19942f6896508c60e7c20582da92df2fdc89f49658d4a19942f68829219a102c8248b4691ff175c24487890bda512c47f896f166e3254687896508c61a94667496f8a5617b43539451169a5044231937512dd51462958c45282231b247fc5ed11fe2cdc5bd86a51692118c48c8ccf8a56199c94c48ff8a5617b43538477074623fc6678e4291ff0e8c295941108164e4467084d711fd4d2e3f5870f07c1433e20583a3247e433c3db81070e024d2c85053b189a64ec2a27cb7716ce51361d193f8a8974ffc6af532588f24c92a24cb8d288f0e8c67045ed8bee17b2a22c6af27e6428400e8021090e075a9a1c6652685508686686f12841510e352866721223a5aa20d0d528570a04113503180260074a154ee5873a40cc81884211dc936466c887caa87f05740af803301b550f623a85c4a85b50b463b84cb12854bb69768c87098a251aa1dc53b0236355c25153958d4a4e525d4c67517511e262e98788a873022423854378502145aa1ac0c501e54dd633384d726e947fe30391fea86703e42b1527b8cc64a8a27ec4fd24f550c6866850aa85f065c88f542d898e13844a84d5b89a6356c8574d5989a63562a15c0db0fe5437e1ce846309a6437c91f53ff823614ec18c93fea8530c8c89f54278fe600dc0b0542588f2150c85e542388c64a62a10c40b20c218f4a0fc5e9283b181c9b650fb873a390a1d9c03d21f60ecaa0dc2cb061536a68508da90619506600e8021090d505e11a8436a7ff197c24293f300264ffa905c34721b14796146920a9b372d845848b570d4a47923c4cd9b0f11430e19c90c2a8031a8c3528d3a9b3714ec6cd53bf873a42ba978c52d25754a3e9518b7ea3f7181c28047898baa1e22726d27d2545146618c85188f4715f497885a104261e8a661c53119851e26a09928f24ee1e249df852d1c9a2d4c5b18b7d173211dc20594009c9b4a3c3c493bf282649dc9ec92bd282e3934586852d1bfd3936296941327b24af47268dff160d393623b839d280248fc205871b1c9a2c526acc477073a118ca00923f08161ecc8fd8d58a82f4a3c3c493bf0a5a504c93b93d9257a50568c7905116114efe93b8b4b161e2e1c5ad93bf16e9504623b840b281f134ca00c39d08c6123421986fd0f6d4efe1ce86771a8f351c91f4de58bfe17dc56845199bd2044c08b85188f134d9c9479277277e503c95e853128264f6415786af0d421a7c38d871f10321e246f28b7c8f13504c18c847728223384247810707320334a00878927e6103c00986c30fe537962988b49073a43c47218de516f1504e2fb85ff151d50467258a9908162e6aa07c53116962dd4577839d19c14efe9478b5916c2102c2e493be8fe705743f98160a81b11dc83051a9802600841d945199ba6146434691a8992f1ecc34f86a70c761a9464b848c9bcb11cc6f24cc38a5a149c661540b8c6e390a6f2c66b0b023792a04c52d18f534763528d1ca4fb17dc93e4e4b88ee392a577c5f70bfe2bbaa03c545156d325e1ce8c96a80b1a9c3528cc6a807334c26f8c84a80319742c293f2a7ff036c9b953fd851a0d829fcc4751c85433e29290cea6bb4cd41855277a6ba49dc9aa895b249232fa9aed3fd26ba4fe29feccb719a2133463d53fb80b600649f953f99942130467653f181e20b4a9a6c883269947ee8fd8b9aa7df13245a353eb96fa13245b353e58d0a4c3a9efc45926d94f3e5b78921162a4f3c23c90bca7bb4e645c38b710996248a9ecc6a70d4a2dea9eac6770cea2c2a9e9c54316e14f3e5bd854316dd4ede27b83eca74f4e9c48984cb168d4e9e27084c7122d4e969d18b7f0a862dca9d1c5470a8a2d9a9ccd38b123613445b4538b89c6132448b537386324cc4186817f02b94dae331929ea6bf)) (q (ReplayFast.packedGroup 6 0x42c57a82af151e17f49d48e56a41706248c851bba2ee2d52691c29f070133d665a8a3c97d3132498b4519a36233d407782af17d214b428c4be9950e2a142648be88a3346c467a80ef055e047c69193dd0a3146c68c480ee8b131a9429393068b0f161c2c4510188f21a84996871f0646496c285480f992e28fa077c0ef2732203a077c0ef170a203c0778a8916d219d49b9480f81de4a2201ec03d101d41ee33d80e31b423cfe83d84ba9ac711e469ac69319e7206440b87c720b2358c2854cb58bea07749054c978af617d49bc40ef81de047c9ee40ef81de148c3538cf50cca0c6464b8a8f0bfa1a8438f85230d4e37fc58a8b6f0a3e4a840838de9173520de3388836992f03bc67a8c97263617d43328cb50bea148c33292c516e532d629192a2992f03bc28c8cf497d32a1453d854308f2414440b87bd217a23ea28cc6650a324c9458545198bea148c35386651bfd140e8bb8b4881df03bc67a811f0a0619b42a08bf1199a4fac28c852d16fe2dec332933c8a332dec5438319067214641858b0d0426414440c87e50ff2512c30385070d1633cc5bc450381de33d457a850317d24e945bd8cb50ce244049c68b79150e17f45ac852d0b9e325a5f4c5030632046c1868be92141344628e932110792fa608d853b1abe192466682130a5a0c8c29d8be8996b132426a8cb481df33d4332811f01de1b2c6888bf11a69344607786cb19ea199408f8d111a6b2a1c9f5852d0bfa4a3a688c6cb19ea0c6408d853b061a0c8c6888a851506132496390352875344618c811b2142084c18683230a7617f42968be98d961a8c332869f0cb220ec38092c323762a82077c0ef0a062fc49b38b7e81df34443518cf50cca047c0778bf1150e4fac59b8b0d0bfa2fa2077ccf5023e03bc5ac8531150e348e9f593da81df046c29d80ee9a23140c67a811f17e22a1c9f5852d27b533d667a811f0cca2e649928b7097db0d1c3468bec9a17038c79f4cf58216047c66acbf116f933362f9919897d34c5c6ff4ba989922ea2286cdad08161f8c866850c95fb11e468546d783ba29ba281c10b15ea0c642818b6509aa2e6c8678b7e8a072bd45cd810b15ea2d942958319023642841098663254a101c6d8410b95ea047c3c4831928022bf469a8d2315ee3354698852b0bf2199c085865f05560abc5f4867d1abe344423b91b10a061b5a085cafd023e1e2457a94011a6a348c66a86671a622bdc2fc852b06321a7c41d8ccd1a2246c436b85e1021633d2666c31902360c34191851d19e92bf608f8b87023e343c3328af528020c649b08ccd16022bf4575857b2362042c5704ccd823e2e6408f8ccd0a564d846088b7ca6c3279c8c4c65f1abd279e08d831913ce42826cdc73b0ef5343e2fe85f515f933a629585451c9646243b94ccd823e2d8a57ad4211b362bd43c48ccd15da34842fc86a50cc64d846744be78c26375257ad4211b361e245ae852b17ce2bd4352866315b617b45fd4be7a8421e246cd8b5d09aa14ac18c94571a1e4e4ca1e936717cd50f626a852b0cc617b46ff53939a1e135429586630bf250f41a3868d1b46084c5d88635272550f6331852b0bf21354a1e54578632046c6f48b8d28ab198c35285f9287b37fc58854219b361e249fbc11f171d4e4e41486f1272617aa9edc5fd0cca4f646ff8b0ca7534e1c40c531da63a512a831d0630d314e4e3038506a6e717d49ed920a9b37366c5ad92890cca2e145b486a50bea4d862988bfaa513047c5c350318d0617126cdc7890bda366c9449367206144266ff8b14a0634f5488493d909aa14ac81851098632046c6f484d50a564d8458a8b6f20a211d488453618d4a0c6408d8de90cca37fca268b0aa5332a445be8c1117314a266cd811f0a562dc48ea8b9908ea4d4a6cdc11f16c62b449b3852d1b352b462fe85f515a1366e3328d9aa4171a4c831d063215940c63328bb09a171a0c0718d0a9bf71a0c6fd4d0b8a86342a7fdc39f234d37ee0718d0a9bab185414f92830119342e94c850a89ff1a0ca1e411f89fe047c3c48b8089ff047c27f8b8499a70c8c2f14c118d4a3fea5f6c2af27ee2fb227fd031023e13fc9f28b8916ea2da433284790a9241b25efd28919a5178e33d84790a9237ec86d44ffa062047c18c84ff1baa0abc86c83231822178c2fa866516ea4cb45b445e38bea1a943328d0b19de2f7c23c8829081643342f14dd5823e19942fa903109fe2ce45c48b75161e2da460883292659178e2879393254913fe27f9031020e047c60885f50d4a1994414942116e913fe90590310af61a94332811f063213fc6ea82ab06060c3c1918b75161e2da448d84790d06038c2f14dd58cd2482c18c86851c6615049b984971bf113fe334920b0d0a40c42bd85f50d4a199408f8319288a0aac6ea852116ea2c3c5b48b5b08ee13fa6eac6af0cd20c6436488ff8c324db216dd12b1489047e16d938911fe1e2408f9031172239ec6ea8b76a6970e8c25f93f8999714ac2918ccaa0630c6408d853b1abe197c23e8c6fa0624fca08fc66505b64e2447f86690f120c649a586a3023e4e946378541233217cc296869f0f7e4d8433286a30a5a1a7c41d93a9271a4f3e2e68b7898df1a8c3329389063214b42f6869f0c861efc3da8c6f279e4ea633292dca6c34f3c5bd411f823e36c29a5c66511fe2dcc5cd934b16fe) (q (ReplayFast.packedGroup 6 0x142c157811f23122dec353879f16c1171636b850b055e0aac08f91890d4a15ec332853107461f245438a7b08ee19dc2e247c998224f6a3d1c0e31eb11b5e28582af023e1b5c8c48b588daf149c2fa86a50cca5052285c50b16c2279c29885ed28922dea285c3190dae279c28590cf150d142e36b8319219e047c28589e716fe19c467a46d78a16279c08f8b590bea19945b28527254519062938bb08a17047c32085e30a161b5c5bd86a70f3f149454786650bfa442236bc5e30c820c648678a87161a19dc64b8a3c8a17142c2f1c68d068e210a285c64116b2149c08f864115a250143328dff0c86206c878919717910c0e23c90ba823f047c181918917d24a645b1430381de0c6429f86af056e192c18181a9287e0c1427fc37d105649a2181c0ef063214fc357880b0bae0ec418191e70be613fc5b786d716c113fe2eb83b1060646248f382af055619942bd84ff12e214c423b850b28a60e8c2e2450b8cca2dcc58c83a3206113fe07783190a7e1abc40585d707620c0c2f982af09fe25c429385e289ff0abc5848b6516660ca407783190a7e1abc40585f30cbe046c24f84070b9a4ffa181c2af0556197c33280ef0606357c9ec93ab09fe2dbc5b08b15074614c423a86830b8a15e42e68b9289ff197c6af85d7063214fc357880b0be60abc155857b0a1614c427f847726a516860d0880e89ff14c43328b67161a0e8c27f450b8af619945ab8b0915062d645a286830816149c23c839f0b423fcc3f1879f0a15178e3328b5716662c245b294532655142ea0b8dac823f1e8c2f6850b28020c6408f89e717d22b6c3c49401219e2f5a08fd4010cca0c6465f8cdf13ce2fa408f8cc88a1717b4077853f0bc606a49c48c33020e046c5e58c610f92149423b8a9707462e6c4a6923f0f624334285854924d22b7c6288a70952f0c6486747c9952e2d5c5b285490a4e11e4635850b0f921d1c6d69377150531ae1cf8b4498c32d645bd8b67074611d42989336979713b48c145e38bda199418c8c33023634742f18bcb18c21494a234c6199ba32f45f3c527023d2f2e68e8ce5198e1b5e1d186d6952f33742938bca8daf14c49fc45e39866046c18c85ed12e2178c8678b568bc730cc08d8d1d020e199418c86d717ce2a5c86c83230a4e178a54bc54908f2199459985270a161c7c4208da1272a2a5a36bc4791866041c18c90cf0dad25c668e85ed16b214c44b84c5188be4b5236bcad50dae41843e48747215930ce07783190a7e31ba5f5d43110511b4633d8f3f0da12f9e292811e84835104120494d991a2efc5f5894c979732f45e58be712b12fae2a48dfa97cf152423c8dfa8f4719043d18be717d3149c2988cc897cf2f4418c93fb01de1a144074bd186320d2c089830c978f0e7c8954af58d3a3d4a54dc3490c2a141a3d1c5ed0c822a6c3428af50f12190434293290d1619bc332831917ae433c66c840b0b1220a408387a295eb1a1457a4a9b978e2a6c3c486a70bda2f445ebd39d19b52f465e38a9b0632433c5b14bc78bda190454d8af5a652332456dd44d19cd2a6e18c86410cd2511408980ef27f6203a4b8d44f16b1203e29f8c330a011e2623b93b88c8303bc29f8db11aae34ba28cc5410941047e2a4910081df03bc3c48b810f1203bc5c6852d0f1214644b885f7055e194c155865f023e03bc6af930f101e198c5bb864116d619c473d869308f21a9440c88170f8e1fe440690592092179c2f08c6a92e314b44b848db8afa17aa407c4c9153519063528af90bf22faa28cc11f01de1e2428c8641023e03bc3c48319101e25c4359852311b62fc46898ce30ce213243498819102e1fe482c8dd90a3a3434191868f1085236e29580ef0f120c6446d8cc519ae32e408d867125d125c6320811f01de1e2418c897117e22bd42fc8af915b62b9403886710992358a57ac97117e2190408f86630d4a03bc3c48319109a338c96e8cf69537138c4af49718c82047c35280ef0f120c6446d8a9b12e217e45678af915b62b9423a867100e234d254dc78901de047c46d86410632046c29d830d06462a6c2fc8acf15f22b6c6db9035258d2a6e18c811b061a0c8c3208d5f08e642843c480ef023e236c33186a50d424dbc38d848f019a40fc6d849718cc64a845c8480f8c82047c0778789101e2fc44b88bd70a4631846898be919c525c64078bf10c82047c35280ef0f120c644b885f915362be456d8ae50a8e132423c8cf320a125c6331869f109a20ec6718cf718b242c45e8480f8c82047c077878911b6203c2958cd718a24c5c5e3480f8f1203bc407811e91b749fc9844519855e1462407ca8b101e2daa320d3670c8121363319314901f1324a2a4641823e03bc3c4851995164e2c2969454823f1e249fb80ef8a3203bc5c2410b86320ce4861850702262f9a077c10b01de197c2a08641097a128406a83ed023e146415a891b269a13941d38b4a8c8303bc28c91b1023e0abc1558b0f0cee2dd42bd86a50cca1a4c40c880d08f22da208fc11f0a322e1a085c10b0a3203bc1578a89161e19dc407451981de0adc15a865f023e146457a854124b612f425083ed01aa236c32084e3074e213499a48db91b625c401184e1074e32ba92dc51901de2a3c2fe811f17320abc58a865f0cca357c9ec8b7b0a4637fa57ac51902162bd426a8b6095eb03bc28c8b610a56) (ReplayFast.packedGroup 6 0x40ce2a093b6a063195c3644d0988fa4eda673cbf319ce151c684502b95d218245734ff3864e39527d1c2870c2d3d4e8c68817104641643988e7a9c0f381c59c4f3f9556151c5534c7198e22d945aa839d1a6933f667e8b008bb746344118731102e41641aa85db151e39ee9fe90dc98a3330c6284c6fa80e2ae25efcc6f17be347457f936b1739395e19383629cab2a449fe8a469993403481486cf20551e263c493ad199138ce7d1900706be0d5269dcb651c662e22662cb551a3e337c6968cc51a7538ce54b8b549c0f151c5ab8a97168d37fe5da8bbb09aa2f026fdc6711caa350a6dbc68f1b5b313c3304b9f864e2e7a6d4c52d2845358e59c8b31166a411c59e495da6aa2572665c47d18a92f7e6658bde9aaf01fc03e83569a6b2d945c48b5516e614ac8574d2599ca18b2689cff91f7608c47f74d0d965a08545cc4cfd9a76085461d4cf399e648f2627c2b1189d1bce37986c899ef00dc3f34cf399e648d467acaad0c122aba679d451157d339603f80810c2d313e15980228de71bcc0234bff97fe313c63a4ce3832e331e29684630ac931a666a897116812ffe63a8bff18d231cc33186a90a5a17dc5d84c2da31a48f49128821064e1ca4616852d198e158266bc4710c59335684a8b3e985b30b46144cc78d4619c4912832727ae118c2fb8c04998b17dca084901822a12920f7c1ef120132f623c854921d5328e2a0904f0046034c2504c718e3620845c4905316a931be6388c6f2805301e607839d180d31c66598cdf09a634b2637c4d909aa328a499c325126531ae956942c871b0ae41c64c618a7e202a62ac53b083d2a5e2318a9698a32ce45988b371666151486f4c4f8ce631c253cca7903ee349261ac1a7011a01a48e04c33890a12925f3c2eb27e12f5e3398cfc97971a548c693e695b70c9c1aa4acb8cc6130c8874a97873a134c8194a71865233a24f3c53f0d9125c695f921892b301a412c433786521dd219ac335066d254618f806905420962480c90118a907be0f784c303de137449c493789061052481c4db1241142e97b850a83df313c2688936823f07bc08f84db098a323a480cc5b098a24fa431cb51108713345b7479f96aa13345b945e389b213944a845a18b42130c26e89028b432b2c26889008a1732f426889588a07140c26c84c31589140e56584cd1585125e97e8c81099a32f220bc4c109b6245a1a1c4770a4a2faa0f7ccbf12b6133c641411f929e13044b1410b83de047c33680ef0a7e0d0c35783190d92042c0d483330c4e0df2085cbf1021603bc20b84e727aa16843498819102e1f943de84970af62c542858b7a892f4f54281849722ee2c1a24bd177092d16865cd857b27c646ea285c92106062dba24bc91306062d1a1a1c0ef023e07bc085841709ce13a41a18b9915222dc45a98b9d142e0e7c5f8810716fa149c2a48a4703ba143220bc0ef068b06a424b434383de03bc08f810b09d22e645b88923162e2e7466a868308f2102c29385490606105c28441ef86860ad408f80ef0a7e197c28584a101aa07bc1a28691055e0b941f68fbb0b4217b42f183b50716171442145e381de14fc32f83ed094203541d393348b43017402c88631fde08d476c450b86860abc1a2811f01de139c2f68bf11085117661f8bab01c624d21a1c11f01de2fc42f683450cca14fc18c85a10bc6117428592cd10321f941a18143081a0e648bf879e868703bc28581a10a7e0c6418683430f9111762d08e5710321f9407785e317e2199429f850b27aa11742068641073245fa2f1cbf127b21994077831909ce178c3cf92cd10321f944a645e396aa2d245f38b468b4319b40778bf1063214fc35785e30b4203bc2738842929b15ec8bb4843a7aa4f6433288430c834f643208b7a90874f5434988190fca19942bd8bb10a4e140a400c52716fd171608d849e868b0d142e2811e8f3f34745bd8b6f17ce2e6a2e2c66d01de1abc29f83190b4318942b6450b81de125e29f856e88bb0c640d081431b510d16285811f0cca03bc18c84e91a1e210c157834508ba1e7a1a2c843055e0c6408f80ef0a1613a46878665068a117608d85a116e22df45ce854916e22e945be4345892e0c6415793fb01de19b42748d0f09ce199418693f3214238cc19183450686008410992570b8a2fc42d0841922fa13a40c481a708ba181ca2588010e620d8c5a04843823e03bc274850b17e22d045b88b1712462df45ce854908f241ea36bc07f00fa0d622d0d4011a3634ec5f38cfe8a17047c33680ef0a7e0c6435786c90a161b5c421865f0ca60ad42508a9b0a0e089c30d85a1061d210e077853f06321b5c18684a70ca212841f6814321f215d236bc66d01de1abc29f83190d92210c32986d690870d2c1a480ef0a7e0c643e4c5c50ad91e7e077853f06324fcc00987f28daf15b430d85008b43050c2ba450b8a16194c253850b069603bc329811f09d2224c407450b81de0c649fd8bd10a1614fc61a450b97a20c649fd811f01de0d242e2850b22fa0d24273853f0b42069c328868b0db20c0422e90ff0775142e18c80ef09ce2f441a485c50a1645f22e2c46908de381a285c34917a20c649fd80ef0b42050c8af81a70d161b649f9830108ba00841e544ff8af617a2181c5490605042e07790a909fe191408544ff81de06a429f83190d5e0ce427f411f8b8a)))) (q (q (ReplayFast.packedGroup 6 0x13f41d98a5094ab102c51e4a53842a08ea1d9d18d10461cc46c983b294a3294c8c6832710461cc46c983628a07279c62886571b5d13f652a85ff0cc62cf459b84fd10c50ece72b83b2892f19ac30086f303b212f467a8777092e1ab44f3928d0946051c2b7449783b2140c24b85f90cc64aec400c5310a4e2d62379c1d90de62e749608b888de703bc3bb8bdf12ba07621d9c74114a107662e4866b0c020ecc61381d9173a2a4c55a87770cd618041d98c2703b22bfc2ed8b9d10024a343798cf5180a1902400c66310024a7a320c47d093e052c1dd41d98eee0ecc94686410cd6180461381d92526332c55ecb41165a0c9c5be8b951732102c89441d98eee0ecc94686410cd6180461381d91996350c4118731102e416455e8c190cc617fc951852716452af633185ff2546149c59b41d98ce2198c6658a5503b2294e3318aaf1552294c5564a558cc62af455b8abf14a717dc27e464187661ddc300866b184e294c54892bd16822cb41938b63172a2e642988e3483b30c9c3ba941303b21902379c66b0c020ecc6138cf50eee279c37980471aae0672529c3b30eee19c434988230e62205c82c86630d4619ac3008c2728264a8c52a8acb1832294a565ca8315962a12379c6010cd6279c32a840f184e1bcc60a90f90c59309e357831913cd30161d7804a956b4af459786a90bfe4a7c2988b649567052c92a4a558a622c7a529cc530a622cca3bcc53115050ece1d98b9d01de2bfc2ed8663253e14b45c445db8d521a9461c43b38b9203bc3bb83b316822cb41938ff30ef241645ca8b99268e385a1d9ca5301de0ecc3bb8cf51a12176c55a866318be314a2edc5db18de33ca529c0ef0eee2f7c1d983990eee301466580ef15662ad42ed4a518cc629545298a510bf213f255acd4310461cc440b9059156a30661938e7a956b198c55a8aef1852306427e8c268bb7198c67985db064e1dd481585450a4e40d260acdf3008e1b22559cd43103e1bec3318c5f18a62aca602c7770c022ffe95892e697bf2d045c38b2d064e39543bc90590a3a2dc255ac6630bfe4bc2559cab3157a2ae48238ab4976305fc6ab81b49557016c02e90a094530c9c9fe43b394520ecca00877725262aac0778bdf18aa11cc5b18e43073a2d4a555c5310a5a3342527c601219d28a63bb928c886728a4316415388c614aca0784330c76054a4b8cfeb22623e9a413c8271fda3b3c11a8fb2904f209c11882371d89209e75982331f59209619382f68bb725c455543b398e22ffc3bb80ef17be17241d98cf5239618045d88c15185a128c27781470bb6181c3ba83271e7e2094413828d1d9e10a480148278a62293a412c6632546209c6f245db985a198c3168e33104a1b3c6028ee10bb610a495d4c158eee172460a86070c3e48f42778e070d32207c37d83991ac530565ff877701de2f7c67a84a307661804316877701de3054412cd57104a4c425d8cbff0eee03bc34c88230e6217241d98cf50c0219ac3798c33185a13bc60a832306c606245d84c1589de30525d8ce330d9e2ec2619c66b0c021ddc2e48bff19ea1bcc2778c15064633543ba4c1585d63322602d03b0d9e40ba5ffc3b317cf180496d8d5897631dd47a981d9151d20be017804a904f350c41086710d46198c5d885f9185230149778c1487670ecc3bb80ef145235642e4882f104e0a248e586991032208c3d9873106c22f9c2778d3b073234d25f3cc2d0d9e13bc77b903d084240ea08cc11918650ece3bb8a2901de33d45ef8d5909461ddc5148d5901de37cc2e4882f17fe2f7c66188271c9a046463484ef18aa196c2418be70766381a5f3c60106ca004c3a58be69ab34f1420a4a29811628a2661c2e309de33225efccc30b922f7a628c0310095301e03e943897bf2f7c6038c5099eb15046fb87770a7e14ec29085c917be314493b8c07a57a33d41938c07185a1b3c6ac4c07a526303c6038ce11841412614682109c9b021c89a4df39aae37ca413c0af104d20be672882e9bef14fc0774a2981020aa23bbd1cb0c0219ac18e8a290a7e06a44f3815f02c61ddc8b9914494530c748e58601145237dc85881e583ca012a6fbc6010a8243743bb4cc5a78a106a3bbc66b063a1b2432a919921b21ddc2074a29863a472c300866b198a37dc8cc86c90d5a28a4151914304b2011c97f9313261528a61fb8777863a057c0b18a290eed35666ac8e4c9bef33141fb8cc5063a472c30090df1bee0a8c0f1904904b1335e03f808b19ad44060c187629bef33141f18df7198a0f8c86f853b239605643b1807d03390f8e00e83e2a1bf0c7407782a324260df419982e6998b0c748e586010cd633148cc86c90caa103c86c90dd834a013286cc15f02c6016c51480bb22e600ec023838b0045393657792ba9ab348f42a2927d257533d695e8cf515de4a8c5c34cf5a57a39346ac4cc5a4ee472c67a8601063a42c429d92bd0a42347457f929f198933d630091cb063a42c429d852119ea2e1c57792bd254533d695e8cf51ab34a4c5b18b7d1ab22d4a726d2250a8a3932867c01300420d9285dc0e900021cd2858c2a304b942b650b82e6a12b0b9c909507b8c3e15d2830c2a304aa41261be903f84fe08b267ad413254525c667a8aa90a8a25c281acaef254534fe6868a909453008400e86ad0ec628a40448d3f008d170e16c85c305a9) (q (ReplayFast.packedGroup 6 0x15c4277492783120a9415186bf0cd20bac0268e252306249a984c169095a03aa942c43f0abe0f5c23251d58c5615c252cc66914b1358633482eb1ac129661758e1a92fb19a49424927924e47524bcc011054a0112493c6690cda249c25f84c916c5249e334892726110f3e22d83ce9253130c644492789862e1a47cc66b0cda0ec2004c7391b2600241df48f7924e24a240ac8151359237e46f88f7032e063c4bc48f794b206344be48df91f223dc0c988dea6ef031c0915373815233ca5cfc329173d12e623c84b8a6df14b45a55361814e01322c4c5f70b11227e35486a5113d123e23a84c3091d3c2620592ae9c7738ec78448558a6a149c42a50b78a7e4cc26b6c53d09ce35b244cc6a70d522262463c5270a5a231a408c05900ba2042822c4e724b122de2988527116d3db67b68da09e17102c2fb90450a113c1603184388fbb14bc3ee4effa16e3bfa74ece9d1ed204cc7854aab855e2aaa748ce911e09471e29791c6a6ab017402d834727754d3619586f4a53f1e3c94f534780ba016c8dfc315061d1e5e3cb91bf20d10ae6010801f05714cfe301880aa67b150418e8de4a66f1a942fb85350d3d4cd69f18db8a6631aac364532f84b6028605085caa65714bc34f5325874636e2990c3a316c54c5e052819ca62b19a433684f4a3ab19a43368b5723aa2da2988ca3f17020774544530b885e3882984c66d16b54c1e08d8a16a5fb06a42b752e98cda245c97492f789ba2d5a728c1091691372e25e8dcf1b96156c2af8e50a5e315e47cf52e98cd22dc2888c5f52221304e33b8c12a5cb13744af42fb842a0bea96ec681265d47be0bd9332a09b0c948268361042647ba96cc06904b94b5e33692d5863e259a966c1dd24394b1e19c83789aef35dc88a52c583b64192961c0a5035d4b0619586771d8a07548c64ad7873a14c42fd8ad69d8b07dc76252bf80420064009831926b94ac633686ad0a721b2290cc54524314ab629b853f02494a8636186c704b1437e2a090de985300ac61450c780760fb2845cdc908ea431a17ac32b055a0bd27b5c47921153a2e9508f6b1d154a962a083baa54304d4745529f82d602643815299850208b271fc68103ee38fa901c4530799453663484a69edb480c8a64f118ada02b42b74ea58cce14cc34f4e8f9d1e04cc0978ea49d1f3a3c09a8f6c9e0b3c147374f0f802a0122784ce751e1204c478a4f039e0604c47874f059e2204c47824e8b9d4604bc7454f6b82663daa949c1dd171d4a3e58881dd14f50b46103820305a2074a286c5270a194a2618e815ea4ff1bec1f041d183a2473a92dc4fb0249495e29e856ea4ab114497352538a7a15c291ec123076b00441da42f7855a0bda744c05500a63a22774c443089a3ba21dac01f07690e36010801f071948d607c8e68931f02a44c748ef941a23bc0cb89caa46302940be81b4936326c44be81f7141948960e8827d0401487e3438207010e03d28ddd33102fa057206dc02d01b546c605281b4a31303d4079807d002201228bfc45707220f3a005c00500161ee20adc60302b545ce29b84a4a2bf0a141035145a5ca107a6c2c5431b0944d6297911e9a23132468851318a7a11ac93651298a66033c249510f8cb61292722ce4521b53fae3568feaa2131c5c3dd47cf8a9a043437b87cea1bf413c1f6433b86760dfa41fc6ff107d4376294869ea1b3198c29a92ba9c6715ec37c87011c66164a867c31b228940f63318535253d3e763328f9ca077180c8cc4e078986381c6a15035844203ba817c17b024540ae21f84ad23c511162228387077d400e1b586c8901305dc4044ff38a72494a3c8c7b30f213fb619e82e69fd714ec4054fb38c06427a7d6c323094d1d7e33d875f0a393d4e08d865f06193cfe2178dc89def194c32884a50d8e0c3223dc52d0d3d02ce059847b09753b8622f93bc9d9f042428f4ec5855a0b0a759c541217139ee3b382f49aa714ac26a8d5287f30fe41dd4e55831a3cf271fc2ad064a0b0a71ac5f50fca1fe46e38e339be6076c10982549c0f20643d98dc89bef48c420744ff8bea13fa2e2c53b0b8937ce2fa944a9bcb1aac90d4db98bea45fa08cc53b0231176e35185da9b4f14e46d346e780a61b9a6c9c03f243d358e61380ee9ab719949d94d3b8ac236e486d4d398cce365a150c6651c7d0a6e150829b011934d629386429a1314dc2b84cf58d0a1404143913e99e700b40244ce189ce15ba66ac3bd2039332e29893be999306ac6344c1398261a52611c6131845330e309808c98e309e499f4c6f8c2a145a634c341067e023262fc1930a5e158a629c5450ee530e66e9833304860df2619c06925b130b62958d5a9853027488b4c199a0232cc2608cde982b0c9c37a4bdf8a4a33825ebc3271639286618e81a91431249e1938926959714c4a044abd8a5a213255ac47d09021d8a559c9c704b9294603f92d683cb05ec3b1414b829607940a5831f23961804527c25d0eef0a9402646f3a2b6011a281c585149d13f6300825b04ba103c14e85850459125e69c8bd68767096c12e829d045907662a387d08297172433586010eee33d40ec84bd0de6125c28183b3184e4a4c9468b9d02962af224bc3b3023e07620a5c47d1b06052c24f43b383b21e7c37981d9097a180433584970a060ecc5598d82876719ac300877719ea076425e86f3184e) (ReplayFast.packedGroup 6 0x1d437186db021a153c09685530322426c72f41eb9cf207ac0608e5d00a6097c0b882631cc6010410f9185225a007c14285a71cde45fc1e590731ce20f947018e72850b0c8c1318e630186030400e800304e639944358f72843f1134224908283d7000c0f5868f01e907ae2d18e79018239740b8832304c6398c02080c50186097c008801d1a9e352c330858104e6399418981bf05e20a143d7821f045e179473882cf1e0207ac73081dd1cee141c3678c30859f007c21d8414850b014c12f80b10e92455437191af0222113422484fb1cde42947384273845a47a41134263859e098a138c2ed0459098e00e820084bf098c12f801d0402098c1388e7904e60a12138c26304be00748e7426384be005c00e80031cc6098c1348e671cca09c4683822684e3398c1388e7908b239c41e38e7304c6399c20e89c71cd90f1e1388e790006115469e439184e212d42d390ba82cb398c2dd8e36821f000c07840ed9cde0f442028e7501da1e9a075c5b70082009472f8405224239b41e98e7710ba41da02fc287004a397c00180a706da017c661835881d309ec8bc40b59b260efa03bc0a90099000e00183d1021e39bc044807d01d5000e3c58e730006043c21e40038f1639cc0b2860d004a397c03b8e6b030a060c72d8ded1cee000c1f48e75095603a436f87108007000c3c58e730b6e043c73780b51cc6059403e80fd1cea0fc40ce93611cc247d473340778f1639cc2db860d0006009472f80b51cc601040b2826f20ee39da001c78b1ce616dc0878e6f016a398c044805700a601dc7388e5d072206040c18e5b1cd639dc00184ab078e0fc473a46df8dbe1e9a2dbc0990b6d18362d1810f1cde0fcc0878e6f01120f32087c7590f1639cc0878e5b030239740298165016a398c020817d1cbe02640c28e6b04de39dc1e89076821f043c73a83e980fa4432087c5b70f1639cc04c810f01fa02d4731930907d218323c5c4030eb301f4026473783ae08b2306c2bf1cd516fe04b85b7804a397a1f4c165030a060c72d8ded246e39da142cf331cd503ae9218048816b02d472d807d010e011400982cf040102d60758087016a0802075c3e90b46009472f807d0b7616fc73c8e6f01d603f402684051ce903ae226807d043a39b415d80251cbe16dc739840301d639ac14285bd812e18ac73345b7889a0e0c04c83d3050a0f04735878b030616f46f688091ced0fa603e808707d2080a254c53d07750f0e25a83c2850b0594139844d1386364c3ac805503f3001473283c50b4638da0bac2bb0401043e94286df0e2101e6055807881db10fc3d691490952478a075c2830152009472f816921f2012473680131cee0e0c10184b50b46425c075402583f239bc2db8e7902ea16dc73c924f1cea009421f861f1ce50096052821d1cda043c73185b71cf2074444e91e3004a1e3472d912d03720aec07641f987e6459a076c0ed037607e410581758c42399a076c3f71cc1001e2d1827d1cca09dc73382851cf200fc12f8e2f0dba18343678e76800705d401f82bf0002452c8b08737000e07fa000c001000603b285dc1ff0e1a474a841ce7122fe39ba83bc44120ed0fae1f58e72a0571eb43d5870b2175017e007805f00f639c402484031ce60fcc3c38e6e84cb029c046416b82d6099439a426b80aa09ac8a54d3d84c609a473391f31cc910f621e84431cde39c473c85b922fd1e1e36a8d3d0f0e399a69ec9c71c091e1e21e80990086015c0e88e7702da41da0e8c25f04c2098c1338e651cc6074473c46d587a639b401883d10095077e1e38081009102de2258e76804b043c7318263014a010c927821d1cea39b41c18e6907ee420c0268e61004a100c0dd820b1ce610fc04d902b016e1e1c3c68e5d0daa44b40fc82bb057e39ac0ef836f1bbe3992087c5b7021e39e22dbc6070b6e396c8828d3d1ccd44164e38e6d089a22749278e7523c61e3489680a50dca01340228e610026441413b85cf040544166a78d4b1cc609c42d381bb03fe39a415f83771cd609e40bf924a9a7b029410e8e6d113a1134927804d1cea0f4420191e31ce6452404d87ad233916de05285b722d639ca2dbce79014a05f46a78d4b220a399c841800f0b6e022c92583771cd116de69e91f11cc616dc73251059cf2113444e80a5043a39b41c19105077e45243d6924f013639d48cec4650ab239da44ec9c3113a396a882c3d707a639d40db8e6c8a2b0a0422c841522b6008428a822d1a0a089a167c2cf1cd13cde8ce80489e670b2c7344385870e0e147378e6d07ce4412780c055244d3ba610588399cc220e41488e729073169c226809b22de0fdc73a8e5f250a0f5c3d69149078612a62548e768f830af4738479982ca03d22dbd36107a2271c73683f3080639bc77485a707061f044e38e6d014e015413880410b4e1e642268383057606e472f8e69107239ac02683d108060f0494f8e7283bf06f411881de8b6716dc2d94e8b863e01a40b14e299136023260fc6a5183d250627284df12a5157e2af85591f0924ce7458f00925b23dc499894091ef23dc4964dbf91f625fc0678a82920314ec4804c1f8d4e1aa460f4d8b9c0a3cca4bcc9791e6e109c7394979885e107473849278cd20a8c17589271b7e25e49278e2492f3249c6df897925d246dc6c584ab1c51249e493862b0312101435f86690cda))) (q (ReplayFast.packedGroup 6 0x399c2df82bb00ca396c0bb801d040a001c100400180ca396c00082bf000639aa000c00b1cce077c737805f1cf2169c06580651cb605dc25a825f016205c400091608007002c73381df1cde017c73c85a70196000c15d8e6906da0d649b682e88197077c73780651cb602c413a82791cca39ac15f82171011017e0058e6700ca396c0bb81df1cde12d403a8e5d04be02c4001827b03d6030c8b0805f05760afc72f8e6b06e202ac1a881170359030e03a8e5d003e007402a80571cca030c738405f8016399c13d81eb00ca396c0bb81df1cde12d412f80b10e72458491a82bb057e017c735400b80ca396c0bb81df1cde12d412f80b1002216fc0128e5f001639e4065873901fa429c73a40cb803a015473280cb2531002e2df80651cb605dc0ef8e6f096a097c2d38ee90015032e03a8e5d03be39bc0328e5b01620bb41838e6b057e20240c3832e8187116411681210835002e0fd800b078901d60ef8e6f00ca396c01f825f00a605bc03a8e67018616fc2d18e77096a112c381878f07860f141e8838318a239b203ac0751cf2005c001827b03d6099403a8e7900ca396c0b7805303be39bc01f825f0876116422a87031ce239dc739878f0195030e03a8e7900ca396c0b7805303be39bc01f825f1cce16fc13187030f1e030c22c84551ce239dc73980cb870e12d436a83be8187077c73780651cb6000c03a8e791cce032c73b84b5002e02342df816f04be014c01f82630e061b8400f8ce50d96154427d85050185032e2df80751cf2044473180651cb6077c73782871cd60afc05b821e80eb044473180651cb605bc02981df1cde113403a80cb03be39bc0888e6300ca396c13a82791cca39ac0df82bf072239da065c1df1cde044473185a700ca396c05880170006032c0c8808f0b6e16fc0b8808d1ce6399c15f84511cd639a473b8e7106da20143cb419183be39bc22681111cc6019472d816f00a6064403ac0751ccd06460328e5b0222398c0c88e69057e39ac0ef8e6f089a05bc12f8053007e461436e80cb0b4e000c919419183be064473740cb83be39bc22681111cc6169c03281071cb605bc029803f04be02c46a48d4d05760acc065847302e246148b081fd225a12dc77481ff0376070439e821082e3077c73780651cb602c400b8003011e16dc0468e7308a239dc5138e708223007408881710b7e1d2c73341718222098c00e8171043d098e0ef80b71cdd044600e811105063ccc100411184e239ac2dd811103be39bc73c8191889a064210fc1df1cde06460328e5b00a605bc058825f13864582088c1df1cde39e422680651cb605bc029803f04be02c400f801d0576071c73385bf040248948d7808b1cca1bdc178811109f6106c0c88e7083bf0fcc00f801103bd085e3868f72838f09dc00e817482e30aec102406580ca004403f80448187106c73840758b7e169c8fa883880cb019400b800302e2023404780751cd6098c731804101823974029825f0162007c00e8e7702e6105473884471c562e848c287550dc644b483482ed045a39942a582bb06a20d7414f82991ccd01960b880c50186007c6a78d4b00ca39bc1f985b480cb005c001817104c6398c0328e791dd20994733410d89f6106a032c01702e2000c04680751cd603140618d4f1a9616cc0328e650c2e030c06285b3003e007436c8661045a089c2c582fd054a180c2cd825c80cb007c06080c3018a05c400b8003011a353c6a582631cc616cc10f808f00ea39ac0208e5d00a6097c0588e7702e62e8438186e30db6019408684151ce104360b98d491a9a0e1c28290690822043417985e70bbe14d47d186cb096615420b8c0751cd6098c73180410182397402980c304be02c400880171a923534040843b04e205c47328285059a39bc1548e79038e11647398e771ce205cc28286d5070e2e848a587030dc645240329069021a085c222841105e616942d482ce85533ba47338e69106a0db418882a8859b098c731827102e2399421d80810082030472e805304be115c22d8e771ce239e40b985050e0601941c287a0850b09c40b88e650182397406282851cde115c22d8e7705de39c473c85050bca29d2142c2cd1ce6098c731827102e239940df843b0082030472e805304be02c46a48d4d050a39e422c8e771ce205cc28286d5070e2e848a587030f721b8c8a480650b4a16a4834810d088a104417982cf895e177c60e42858876030472e825f05090b3613881711cca10ec04080751cd6098c73180c11cba097c00b8453038e39bc73c82859cee169c0b98f0084e316dc73980250b7a397a0b8c0751cd605c473482cd0f3105c60b8801d060208b210bc43b0102085c1e0417181823974029825f0876098c731804117421b8c058801d02e106468348e7682e339dc738827120d101d60608e5d018602c400e832300ea05c4371828508b2064473b42858182397400f80c302e21b8c19180b1003a39dc20a81919ce241a41788190843f39dc22583cf1cdd05c600f80c3018a01d40608e5d02e2014c12f82631cc601040f58ba11cee353c6a58441089639bc2e083eb23b907ae00b8003011e16dc04684551ce501d60608e5d02e20c8c06180b1002e00740018e7903d6023c2db808d1ce6114c2288e6f1cee39c4367850500ea1e6c3ce819184e6399203ac5b71ce639dc2288e710a0a) (q (ReplayFast.packedGroup 6 0x112c5cc853f1726479c2e984af16a22e3433285790bf645dc37c86590a4e14c45bd8b611a3213a49f0444b973612bc5a8869109ca350c21d881902961f945c684458af245da0cac4e50875062e2d184af031617345cc418b97360c9c5a8888b111a19c427288370eea1a4c22788230e6247148d181950316099c862443b93522e6c33891e70a6a10445cd8375167e115c59589a916de112c49043e1895e2d4429e853716c22dec26c839d247e1c6c41090f11726465c2224375895e2d441ba83e10a7a2d8426c843a87c30f84257886287c30f8422689a906ea2e6c8f382db0cc6350c40d845a87c30dd45cd81a90ade12f41f0437586ea12bc5a89197172619cc29e853716c22dec26c839d1a8d0dd644784af05b62d448cb8b9322f62c5425981a306ea24842b684e516de480c07a83bd219512ce447857108d211bc634861f0a2d0dd6355856b0356068c611931506ea18b222dc5350c86504c2fd909d0cd62e321f0cd43103e1bec3658691095e2d440a59269171a117c1cf83e085b712bc5a886010c062e34547839f0966116c40c87e505b512ce2578b510c022e341cf86c3232e2e4c2bc91770fd61c3c259856d08be2dbc2669040896718045c684af16a2465c5c9857922ee1be440f84bd21e112be25984ae896f4c0c2c844af9736175c5cc84b70df2207c6a184bd095d12de2e78b930baa2e342bc84af09ce48ec5b044b38bae2e642578b6f0cea139c5b084bd232e2e4c2ea8b8d0af21a4c40c87e5247512be2eb8b9908d615b429e853f0a6e12cc5b089a916f62e6c8cb8b930ce612ba259c5d708d615b429b8b7b0a7e26a429e8b61173219c4257c697124112b69318a4488b72e6c33888430d25115e3578603062e10ec5b084538cda36ca21dcb9b1a8620643d9853108764d3a226c9a90d5e1ab494a8647165604245bd444b831a415c224cd871cad10ee1ce83a308762d42222cd43173510f62128b6e887717545c6442587d22e6426889208823504c9eb43fb8af216aa1f4c5d716a20fa41f5c5d317190fa65b785cd17260ef42bc839f22ee1fac387892107cb133c1ee43cf89b22b5a1e3c6ad08fa4f1c3fe40ed863603b21e2cff11db608cc7fe43c38bea17f455f43c18cca199c63e43bf84ba055418b9298872f17fc9954391872213342f143918722134426e8c768723250c2618944870f31ac9768c7b12a6133c65b438583ee038c16342d985ae0b641418006870715e491d436d8cce35121acc6770687198c8cd432f862a4b1a189c6a9055a2032179c32724f6350c41b88230aae0bca17ec4e31a850bce3988e5685e3182446d42ef897e02ba176c3270a390b5614f8008859f07a40f6860323710b361fd83b0857714b49f442a98b76457a094c41f02510a66030823312e10a1603f882c84fb2d3413ac3a3168909c652e8271073a2992138c3a314b909ae11b82331f4909964d38b5f019e247a131c09f22a1097e052916884af095c2534241864a0cac626421f883a10943e8421782be00cc0ae408380f6020c0d942098c8618e42c842018746333a03ac31b00e907fe05d812483fb15143eb41fb99ce34b20fcc4d527ad07ae120859283bf1aa49eb41d3872e10620e8c5f51f39071e5bb8a3d150e498c5bc40c1942e374c19980c11c6e0b720e0c63920c906ee0c68806832319d45b341878a66275a0bac01f002a035a0b8cb59019e268208bd249022e13742718cb682cb1b141bc4117a49233b492484d7197d0446088896d12b612fc4b141118222204c4a9411189aa3742087c6510cbe0b5a076c2a306f103ae18e8315024503a623e86711b060eec25e83992669032e302840e81934284185810719a5031e16284ab0ee5030e19582ad01c613446fd40b7842a0bd205ac4c3015d02c688b8158815f11d41d18531091901d630192b080cb0c64357866d12cd017e3538667068500fe32e864f05a900961438e12801723dc4968329065624ba004c31d06f9001e0e982028003002c73c80011cde0fcc002d251002a012a000c00b1cf2019473381d122da39cc2db80251cbe000472d8169007e10fc0028e75080a31448b78e6d1cc20f4c004914b2292001c731820b01d5002602a885d1cca082c0b24005887e05a407e83d7095a017c00280088017019473381d122da39cc2db80251cbe000472d8169007e110c03a8e6f001639d407e9285095a40aa005ce6f22da002c739405f81fa0f5c02f407587e61f048b68e7318a23812032d361138e39b48b68e73004a397c1f980ed1ced017e0b484ad0169002e20280251cbe1e1c738804d0096020400a8414800f10fc0269121009601fc736801307a60e0c10185a307810006000810e800702bc074400183be39bc05b8e77003a00047318003050605d40008e6300060a0c0328e5b02ee077c73784b500ea397412f80b1000e458402a8e65060e4aa2003c01d0015000e0008e63003a39ac00180070b7e399c13b800b82e2168c10140079cd6001c0ef8e6f0162019472d800310121c443c7870b0002398c0bb84b500ea3974063803f04be00748b0826b000a39941e2827d0b46030c1048e7905ae1a3436788c2800f077c73780b100ca396c00188090e221e3c38580011cc605dc25a803f04be001c8b0826b03f1001e03a8e5d0192353c6a585bf1cce09dc16885a302e1000e0008e63038e) (ReplayFast.packedGroup 6 0xec6d34565830637ba2b1c53d09d215b22b0c0d501a6161a2abc283040d02ce2bc84c301651426284818f032e2732284c8f1127910f629683a309aa35da17ec6630c864f5c3a3863522ed087e3508bdf0e3e087c284418b9cae361c17e402987d22e640c58b8516de13240148b9b0a8e1582014c55707d22e645b7818b170a132421e8029167e158c59591c500522cfc19183252601158e0c58b8500522cfc1f48b99087a2dbc26486750d26208439485651b0a2dec40c87b30e464d9c1808b151b62304c4d48323094e194477b841f020e14e45d68f3f16c115861f48b99087a062c5c28029167e350c41b8821064e1ca45958563242a317c180852316c226a44b28b7a887b00a459f818b087a2e1225dd159208d12b62a38d3a887b065c49044258c064b5a1f5c3250a9d066634183bd0af207dc2d741698d023b12014c18b170a00a45c685d516a2118c0b48b9b00522e342e98b9903162e142ea8b5109be155c95990b282d300a45c685c9172605a42e9926517322c5452286730d2a205c3ad851706460ce47628b2a82d300a45c685d500522e342e48b9316de19fc212860716a20ef40b48b9921e2207c37f85b122f64e0458a416987d600a621e86650aae062c5c284bb17322dbc0148b9b0a8e066454785fd254500a625d8b9903162e1401489a90aae45ec8cb8b15172615e48788819103e208437f872902d2159422f84ad151e4ef430392dd148912b63918d5b252e4ccc0838063027905a625d8b99232e2e4c87888190fca15e48bd8b1516de19d4332818902d212b4547416982d2433c189833916550fbe1f7925089772dbc0c58b85005226a4490818f0b9a2e4c25d86650aae4f948f38b9b0a8e175c88f90f316a217f43ed8a8f0ea205a487544bb8b9a2e4c94b85570bae116c5a8416988ea05a2225c547269900a62ab818b170a0c740148b6f084a151c2a18b9b16f6465c8bd853b17262c546f28681171a112c3018a8f01de4a5c25d88ff1731112e2bc86650d0214ec7f592b11a5e2e645b09297165611d4156922121e100a60148b6e841f183c93241999736155c0c58b850ce2112c19190cf24161a4a014c12d06ba062c5c2842503320c8c1078b9908961aac19c92970ac217cca0992d700522d822b0c18b170a155c42644bb8bfa4f5a225c8371735083e18e8557041e180c7f593d90bae112a25bc0e30b15083e0c5842501de2cac0cc83230aae2e141078b9b0b521472107c199067a2c54156892103320cf458a832303162e14840875d0ec21f9438e90bd0c7a11d45b0933d0bae2e348bb8b5083330c740c58b850332433c1bd80ef1656083c16f8b151242038c25b420f831610940cc90cf01de4a5c2ab8b990cea10420ccc4250aae062c5c28189033203b454780ef252e12ec1078b988977062c5c285a50ac506660c484250aae062c5c2820f03322e6225bc58b227e2e6a107d19124550666490819f084a0b7c58a80f501c61a747b3416996c211e403a8b7a81a3180c15182cf216102ce25b8dc8813307dc107402988ea19d426a852b0d26354c40c881710421ecc3de8729091e372425d80b30ac200a40b480f901a2026438281988b532a3c5cd91e7107620f46ad881b171a350c2e98b988b4b1f646ad83ea8b170cac156875e8b0314ac9774557831614b45c24551a4c64e5c3a0454f855a420226bc52902122faa257c53f2191124e0c68e5688af14c49c3444d8a6243ea21dc663257510ae2bc92dc87c319ac906437588aa009216dc4d10f4506ee28b862306f9062e2578b51031606ec16d8b9925d644fc67a936d0ba6187c2b685730a7a14dc0bf8b6107624eac51789031dc90b6e0dd818b095e2d441ba83e1167e15bc2b6818916de133430f85010a2e1a3419192f88377062c8cb8b93095e2d440dd8b6109d22dbc5cc82db08560e641cf8b8d087645bc207443b8cea15dc32791fb26fd10ae0dd8b6109d22e640c58b6f232e2e4c2578b51077a19d425e8f6e837712f40c59197172612bc5a8839d16de332c1de87b7032b1bec1ee418b9242479c2578b510316115c2158b6100ca26a429a819503762e620cad1e70316115c2158b6100ca12bc0ca8b5088572e6c2578b5109b610ac5cc8ad70876052c5c6442b895e2d4426d8531073a199c8f3818b1736113459f84570cd2309c4d4818d019e124c6cb87b10f76504c5b790cd0e5634140a085370856446c5bd4457860212bc5a885f30d86180430182db171a2e641cf845716c214c426d8d390216467a22bc4af16a234642e68b7b1726149c22d444d895e0dd45cc84d708ae1b0c22684e909673c44026444d93522d8406c80cf089a11d45b7445789ae26a41ba8b990cd20c5435784af16a21b246d9853716c203645bd80cf073a136c91f87b10f7a115c2b38b6f0cf612cc1819389162912ce34e921288af462c79c418b9656062c59f84b308ad11362578b51073a11344d48375173219a42a58a8f00c6435c0008189239a15c22a5c6032139135e1ba8b99095e2d4429f81a924d215bc22f84bd09d22dbc5b0839d199649fc3db44b386ea2e6429085310a6a2d844d484e925f9115e0c58b3f06ea2e648f384af08972d440ddc5d30b9a2e3422d8b9283172e6c8f3832703162e4c2258b9908ae06ec4d4445b8cca15e42fd909122ed06ee2e98b8d0cca17ec0dd44579726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc4a58b4d0bf60e8c9b389370a661a145cc8df9097a34e2608c0b3129630444cd4c3b8fe24b72608c6850cd21aac18c89e7169a2b0c25e91a5068e37e25efc64f0a012b0e1dc810a92972d348cb8ac3129e4da44a54ac3969a2d4c26e8b4f0ce630e2324c6491ec524de067891286cf06341b346498d3a3d52059cb45016614845a683c115860f045ef8b4d0166148429b864918c9186e0ed934281670f045ef80b30c362d3449b8c7118ca1924561cceb191919262fd8648926f1a1444d86690d56129c8cb88ab0306048c242878a915745cc49b84a28c37186c5a24649897e11d45cc939c8c370f045ef80b30c3614ec5a68b4b0a561aac6cc8b990b9a17ec32486430e8e1ed4177926304e23a9a324c5fb0a562e649a58ac48c3714ec342889b2156129c4078cf5030624048da84a309064dc2059cb1d17be0f040598c7d0bf619246088815187622ac3558537232e45ec6268c7f176a11bc2348579055a31a48a685170ca2191464086070c3645cc84e810720722b0a608c6490bf618a464546498bf6320c32488151d2a206461e9277182130f65cc8537232e31fc9b190f1176a12f43468b8c8c93320c61e85fb19021924645cacb187731ec6418b99109a31da324c8ab0d5619248cb8cb7077231fc5da8ac3055a0c9497182151915191e1e092770a62191c61d8c8f195e11d43204ccba39a38c48a84abd8bfe2af2645ce7b103130ee2fd8c3a8c530c7429d90ab24d21924998862908de11a4634917085df32741778c8a81672d342fd8531232e02ca661cd150a0132de34684a7069e203a324d0ab0c921914480880e8c8f329c65285310bee191a638c5330a562762635c9bb094531961d19111193d163e33a847527ae1a4c40c87b30626163c6e44c4d89ea15b261dcb990c864f5c3a386352475191e5cc8646887b14c41d1843d0c6a18dc88992409873115c88a4beb89ba2faa619c60f0bb130465cc8643103643c46084c31845a4a6413f85068c8f191c64441878a4a061a1adc35b243930262be8c08984b498c0ee828d06b70d6c3f64bdf97be2d12604c2ad0d021dbc3fd941e97bf30741e08b4d16920e8c2fd853118122f7c2e68caa983b465c2ec492d881624b2608d19718fd30261d18bfb881650744964beb88ae4bca5efcb9925e12eb618d8380974319cc1a140b396a62d145a7827d169a02cc5a3407380e6451c01983ba8b8b0c647a985c49737130c6484b998d4a00a25c9c6850a7213a45c6d0ab100f0dd428040afa4764c0c05747fd900e1ff228ad30f0c8a194419c8517062a49bc99985370a2a107a0f2c1e502c52e1623a836c96f717ec5294b6f863a454a5b0c31b07c12d462fb908c967f11d418941799f023ef42ae8fb881c303840bc8e52965719b458ac53d26612bde27690e895af13146e44a8f8a7235ca53ac3192111297618f825494a71a9c69a443d8bf610f2522c5fb25e1289e2fd834293871a1c19849a988ea488a4b5c53d24d9259e29e856c92cb17dc9b549538a7a33824a2c47d0659250e3f4913e927b1504206492f8a66033c247492d9b7224866ce84fe8267348410a8c248263248477f412f825e04cc0988f12825f00040978eaa92433a7409a812f1d0d21ae9d2886b16e9240e35f856c812b025476b809b1d95025604980951fed1c2e03d804886b71cbc385423184623aba0e4c50106b5039e01780e7009201fc71681c91ae123fe02880571d2523de18b830a91e3015402880571d81236e27381178a7a1032088c11702212276356866108cb1214241802281cf00bc022807f1c5a07240734443888611921bac4a70ade0dd42b6488f8a5a4f32134c46f0c59086e35186a9187506fe0df82690435223622c84148fa7014c3e9488b83060c149bb486b971215245b448638672217618a830a90730c0436d4835949220b60ee8a92902b14d429889d290132dcc2618b64900f257465084cb129d201602a80511d7d07ae2fe828d03ba07aa3fec95d12c6323c2708cec8f23343c57b85f91a610f6e26090af0f220f6a3ebc31f13551f46040808903591f0633291108f732e7c60442fd8bf60bf23d7c3270f391eb67dd8ff904163f7a3d3c05902a91e8e63883568f430a1c1ab479d86c6361c8c6479b902a2d923ccc17112311e5e49189ab019e2d8a3c7d0591c2d1e3632e82d88f174ddc85f81228f0f1b1c362910f081d11262248d428ee708b40aa4761876a0eea284c50918ca283c0c6896a8ebf23944e0819713b11d668de841e8e97041c25241298252127a3a4c32b0a391cf66738d1e88af17ec22b4375815a0dd22c0c4c10b01062e0cb818a81830acc06047398a564e6a38ec67b271d1c46344921e8e1b0c74941470b8bf2294a382c5271ed51c0e29b91448def0c74619410b8b1a042a371c52f17591b7e0538f3682b70a8c0ad44978d22125a2dec6030b791b6e29c8d18880310049b946d580a23a220c0c1812239028e0518a2a82a7199c0a946978c064182323c66717f518c635386308c8317d49a9460d8a4a30422f3c52b2761178e2fd944286cb18041b245df863630e2181c67b0605170619f94368b7f14ec32044978ce2125a2dec31b2161047e1c8811e8b7717d498e45b7862a430a2dac5251c9516ce0f481ed03964a822d8c09f145516ae3318b7c8b53027c91745a5807243922c5c0d701b2) (ReplayFast.packedGroup 6 0x31c63b41df8bf63a520dfc4c3168d039660180e51801061e1cd8b07001a350c40b9059074a2c740c38325037e31c42978c7a837f19dc2fd81de830f350c40c876705ea1e0c0848107055a205c3ad867706560b0c0f98dcd0eea113c72981770cc6154c5a681870a6e128c25282bd08e6194432d831320be15e42bd8caa830f19dc3318b99030e31e40ef8d5b0b1e17d40df854d0dc21d321d2c67713a630e44ed439b960e00340598ca913c619dc5cc85fb0a6a0d0a19bc92918f9039629985fb0875037e5cd8c84801b037c00680e518ca1ee46a1881720b20cdc58e832b1696314c22e8b48866f350c40c8b99177a2eec19b8075152a14b46ad43379776350c40b9059103219c45cc8bb91a7a151490c8d5b216a181c7708a9481cb003493b800d01ca1ee458e8d43102e41645a58749168d0c9664d8749191107d62fa8e3281cb003406f80b317322f0c5de8bb51bfe2eec6a1852b103203941918d5b152a433c0c4867117762ed46a98547176d0396059875f1785003600687b9163a244c0618b46801b037c00680b317862ef44958bbf0ce207d41918d3501c907d60d490cf152a325c52540e5863a14fc336883724d22edc2a48bb90d5a1892006c0df160e1ee458e800d01ca12f41a240e58cee30e45a240e18426056a006cc7d1252299496088b1115e0cac15686770cc62e646a187751bf6206440b92690e8a1ecc3ad845f0586322429881f508ea381c24780e5101a0e941cd80cd001a28642bf80610bee178421a40df8166090458387b9163a037c22487fd025a0c940c58b4a81bf2c1c58e80b304821ee406f8935018630fa06fc12d10ea32042a982ad0cc641446e68337064a394c40c881b01c2113c06180df0ece20945bd87ce90eb25240618c888f7302cc5aa44499886344461f4325855a41446e683370892394c40c8823089e1d9c39882f5104a468c13083248ebf2eec6888bb688bb0cac3b2845d05ed1b9e2a2921088bb041c7f943e98a8a3db2192c0970dcd061e0c3832513a50f064a589d2864b14cc2948c7884830c945d5832504822fd2192c7b9064a2e7c5e140b3878245ec60e83c127ca02cc60e868507d2117444d89dd0a7211f433686ab0b9a1e2c24f9195252111763af8c1d27562d340f4845c8c3319b429e84e920fe18641b4837320f6435230cd07f0d56202c312861921a646923afc3c107d21d7c3b0c2530b791d7e0598c1d07820fa430186ab0636114c2e68075169a2c7433285fb18124eac3368fb30a42497492f80f3135e2c1c5a38b4912264e9c57e43e9878202cc355842507d21d8407743e9816619b43558c1d0d0a10940f4875f08fa277407a8a8110ea251c51b81dd160e0fa458e8b471286244a4a3c6ab016619b460e8685084a1d7c23e887503d22a044ee80f5180629945de8949194a3224670894381c608547a1487583ae08aa3afc6ab0166109460e81e9169a4eac355842508bb250c5408a37160e2d1c5a4891300520774071840b1e890f0643a936707810f1e97d82dc8783307434280b308ba19b443a85391a0a0f1c3558b931a924e1407a8b4d15022cc42fe866505c206c43af8b9914c60f044bd48df8cca3e7a22ec45d10ea307434280b30d5607a46fc84bd09d2250c6a48b4d150217ec598866503620b8446f875f83ba3e043af81931a15117660e887508ba0d2c89f445d983a1a1443a8a9b01661734103866d1a0a4eac6a3853d0d56109407a913f0646297c33289af128e31046238a571756312422e81f708163d2a4a3c1b117321f7464e8a63190e2eec4a381f701c639524d7c9af13ad297e6228949193632242658c1090eb307443a8c93169a17345638b3091bf2e645318a6114be237c4bd854322692b1e58e8a3712262b1c540819703ba0a342a8835b19552b1e5638c9d184a327a649c0b30ac63072604cb99193a324c5dd8c87193e102c23c8c0890eb1aac0598c1d084a2d3443a899b16622d2c3328b990bf60f024eed13f03063fca2b1d36d0c3e158a43ac53d09d221d41ba476186724d1c18a866d0a7a4cc428a85b713ba30f48b8832d865a04940ff876093bb0ce418a86ab23de145c4c0837c935f27744d789df13aa23944bd840b01c607dc7a54d4f842a4b426a6c66d1d65352e2058479021243442874d49884a03ba6a3c5fb0bee32923e2c7c50a1d351610a8df29a7b2eec2918bb89a7713dc7cb4d398646460269acbc109a22eda57ec10915f934be51781549a3f1f8c3788df29a33413c25049bf8a7a11f46c189bf22e53456297884c9a17251c6438bbb031a342a687c2151541276629a852d13b133ae03f907c99c307745a6441d9eca3d7c20e8f62884f109c669ccd3084210747684cd3a02610bc76a44279dae408c2139014999f428c6344ca7a202129a0f2c1e502c132560048fed0701323e3b19288991b1f9c2ba4c8b873224f2640cb53122613445a34c7f994e25242688c8886eb1a141ba936c98cb4fbc5a54c4da0c600a2177c0f7237502ce17780b3067244fc6264c3d854e30f2626c0b305de0ce428d85d88e1b0ce49a380090e1a067c61ecc230a2d2b2e283865310c5252e4f084c313a9191e33a8342878350a43ee42ef968a252c3238b4d15960f045cc85fb0c861d1c3da8c3d0b9a0bba61ec27d1d4d304664d8c8913b632540c990e71b09191e323894b9822)) (q (ReplayFast.packedGroup 6 0x2dac6048ac90bda300a063c0c3018e07e42fa86a514964daa0fcc6770d2620643f2921d0cda07e429e827d1a0a493449782ef126323d40ee88fa85df0634177492f950a32d451d42ef8cee1a4c410871517ed09f633b86931032205c3ad8663023b4cdc08e41f98d220ba40d887091f2e101427b40c7818619dc34988170eb620643b380c705de07e413e810b125d09f634988190fca36e434882e9129a25f4202827c83f319dc349881905de17d4352869109e60b6c48d81f912290bbe22b8b5685b71a4417482db01ee464c9188930818f19dc34988190fca36e41cc80c3102e1d6c3b380c705de042c600892f97c20fac53e8cb514650bbe2a0831f0c06311a063c0c30cee1a4c40c87e5243a208c39888170eb61d9c063810b18024c445f083eb032e29f43a08a32818f17d4352936b0cee1a4c40c87e50a8248740ed88230e621d9c34882e9063e180c8268aaf05de031c497852d1235031e40b905916d22c845b98da1018e4e8a497c0e31b1a1092061cb3b0cee1a4c40c8c45166a1ecc0618999122224bc59940c38cee1a4c40c87e518a619b44e4853d1a0a19dc3498b35102e1d6c40f86ff176e2cc451a891116360664061854f167a44cc5a149c9988a27242fa8c658d4a4daa622c6770d2620643f28c4518a525f64be8e270771314e59d921d189328d40ee8a7e988b19dc6228b3b0a7e180c18f869310321ecc3f28db90732311c59a80b51665311e2298657077636d48ca4c45967619dc35285f512920d0a621c2150c1237ca620c2ad163530fe99b89a4985f0a145174bd3a3120b6a058c0f501ee464c03e817d01611c263848bd2982317e49954bb78d220b945db8910981324741f58b26980720e45298b769803042c55d4aaf8d56109252bc5ff155d04764cf899911c60fac4cb4017802e047247fc53714ad110e3578d48887b135421e409b8136110a0e0c6330381222e329888a805b014c47f402ba29e004494a86bb0d721abc356802b005a07925fcc6a517f10826332820897eb1a8c7224697863a3752100c5fb040107f629181fc83f314ac0fc4153873a054a14cc31b0d2d074635281d083831ac40e0416b85120a6204bc09702d52f962938f0a8c8314c432045e78bea179a2f1c5310bc50bbe8c982ee97c323ec916890e97a74aac4d14bc98c06114a2bfc57f082a022406e8ff29117197c44591728bc302242f04bc5918e4daa5e1c5351399274629a89d081bf037c26684d919812efe2948358977b12f42ba8110940b14d42938a04941f14d45074bbb835214fc50c80bb25112ee62738344817b046c900943f003a02f49f94bb789ce2e6c16d4bb58a6a27da5d5c52d147d1b8603e86e0973f14c45af4b9b81e6464c24092588e07139c6d3847d0e0626bc1d3841489af11e42a484d6971b007c20a49698a6a25a22a6c5350a9927ae29889ea93db14d429889ec8a9b14c42a64afd88aa072257dcf951d4610bc7c84ac98cda180c3578c271a910eb61d6803908192b1e01c8158958719dc3398be4823b0c5c00f801126ba4d7c110811d01192afe18084a2957700a459a8b21150a48b4585461d8682067c004861d0a2d27a629889e893cb19cc4f249e98a6a27a24f5c53513d52a863048028952b2f8426a8bc894cb180433590b894c714b42988b5a94c314b42988bc494bf0b9c1bc49f18a6a14c44f84a57834615c21e1c3c3157631b22cac63d0b29283e2968a0e949714c429a899c936714d44d94a0d923a13445b54a01855a353a4f2c6750cee2f4a4edc5ff0bee2bea4ebc2a30e191d6629b87589007200c12a47598c9e1d624e9cde50295270604f8258935f15fc6c149858bfe17dc564497b8a4e2d22445c88b094d25a62938a0092c319c43694115994e045412b495781b200024aac4af19ee28624a5c63b091904a629b8128929314b459c49478d521a9455747598cb61d6428049438cea19cc5b642779c6e09da49ac67516ad00d601a803902c524a62ff85f7157d0b661a6861523ad02e6327865d0caa196c33582d9017203c40438185125124ae03f8a2a84ef080c13b825486d30da436441df9b56077a494c585040600fa409c4d5102523be2fb8028916323bc0c6819312d122be0c98cc690eb14b429a8a0c8f43060c3d04865980e43b2401c80304b120de040808903652096346834f094d1f3e3578ac2864b0c949728cb889bb137465d84d112ad137626e84c312c11e0e193932c8ebf17dc20592b88e9b0e9c65147498bf611ea3a2c5370d9107ce0089116821f1aa40f94007821e001a370c19f063a14ec08a858e8bc32a3c91e8ff28b1f2194944457f88fa14e42b0c1290176127a2a6c52713c9034618d80d0891f19b4356847d0cc111b601683ba88cf119c236808c8893150432d8561094110d64938e4c88274cdc52989e48783431c25043a58bda1a7a1cdc39b122a13445ab439b8986137448b43378a6e2e32192c4d109862552189c41f24d2104c9b842f7868e29d217ac6a321e90b0e35186a51a6507ce3528c2e83bf02e471d41bf8a6a27020c3c5351309039629a852713ad031e40c87f9250236c41098407154200a2006cb53001a2c1c1cd80c71902350c40c88170ece039458e832b05ee117472840e59372239406189d4818f0e6c583800d030e0f040728337102a0ab419586770cc606fc0ef875d1076) (q (ReplayFast.packedGroup 6 0x30060f2911700fa1d8a5fbc08b264d2b4635691f8959f2b445674be1a65e0952567c5ff159d2f4e29b935897a3063c0c68c6692db25b40c9893e8e8b1ab43a24bbf8cca4d021b6d3af06d92ede35386a918411cf60bb8f7e83f7339c0fd873d0a863402582c601081d2b7639b815495931ab43794abb8b3e17624bcc9791b163cc2559c89b22b52ab63008585081d06ee63481ba92c714d46ad47fd92c61ff2553ca3506fd258e4ae8962954714f484e4a979fce3f941e98fe88a9f00541e541d58d2607542a74a618356308a3efd0750fbd28d603f8087035d282676c9027085e405a4facad3152e2bc2490c9212439258e4fa84e1098e258a4fac96d099e33b24e9c4b520412746708936c93971bac3d848ab8a6e22aa4e4c3d30f8127164b18ced031e27ea4dec08b22b9262e33386590df20e842c8863d1c850f6e1ce83bd07b5261e356853b07c124e61d780d5151d039607289390a4e14d450489f325a6280a0dfc9d1037e14d44e292d3139525f6293891892ef14d44c3495f89ca13344af43038a6a0c0a49dc5350a4e262a49cc5270321241e29a89bc91d32094346853726ce14046358459082a22ac472c01f0245231e65c853313ed161e6f385871b6d222e3388b7290fb35644558c550ca20452104c6951032206c3f28208902714dc2b743598d520d62408c65b081120362618c388e97017402c825a8e8717e49b5473b8afa182496e44138bee104a38ac60321ed138e29683428993204468392d9011911ce36386c51bed0fae84388c687bf14b44ff4367a3962aca181c52713410bbe3a5813a85d314b44fa42db90262d5c2648b5a858b298c1a1427d8d5a1a2c120c88b0cc107e629a835881871a9460840998d4a198c9a4400d8a8e0aea005c029001a002c486400d8132002c2688b0a8017002c1cd80988017030c006800b0cee026425e86630d2a206c0fc83ab1b4e2464a098a528187003400580990bda247433b8695103612f43318e0d0732294c6d38918801b02642728691190244c4006400b8016030c33b86630d2a241c40c41f9922607be2668916823b23a426688e48187026406184d125ed030e04c84e509a2002c25e86910186175464040c38cee1a945b585f51c1a0e646d3899f177e2d9a006d3990131002e04c869105ca002c1cd86770d224e64006827d1239003634a88190f8e12f47068399127a36bc6d39193122e11fc48c84190e0a102c2558f54801702641cd809909ca134433b800b0d2a205c3ad831f097a19b40068605273242dc56480c30482304c07e82c5055a2c72061c87d075635b46da80d50cb6437c0f180ca801b0264272869127322b24898800c80171a4404c80c303f207bc34882e5023a19b455783b906a6002c70c41f981321a4456481ee823b24ec26489388187026434881ef0132138c26886910186315c2a0831f2262274a061c11d1882026427284d10cee1a4400680c30132138c2688c56823b026434881ef0d5e026427184d10cda0ee462b40c398b21a5440c86a50cc615ec706880d0732047204cc029013224340fc809901860b6c174869910461cc453d828d06ce2652174c6991032198c99b897685b7030c04c85f705b619ac3008d63160a1a6440f86fb10321cec5188a7b16060a3410a823d0b9217545858b13160e0ef41ee842f07bd0b6e34c88190fca28c4947921d1621030e04c80c30d32206433193371329030e2fb86910132030c17482db04fa298463240c38132030c58886991032115c58440c38d220ba404c81f90c061a644108729063e030c5578b0f1632065c0c58d8f160620e458641f981322c1209bc18f157104762398db4817b01348e59195274102660fc80bd05de047409b86770d262064181881f0e86198c99b897f051a02642e489a686071d9c3528a2312fa25d42fc8ea506b228e42948839147904de08e8a7f0bf224444cc86770d26208438a86a5166a038c0808103026e4daa08ec3030cee1a4c40c869105d2198c08e83eb120f4cdc47143eb8cee1a4c40c8663266e1a4427a8bd3133d0476300866b0cee1a4c40b875b1032198c29e8c6302390c0e0d8869105d20c0c3848d3a86071a44174869109ee2cd45e9891083f31a4405e82e903f219ac3008c2705b617542e486770d26205c3ad881f0dfe1d0c40c8767060627241f5828d245a026459443eb946a241c55683eb15b928d62be81f71c7e16bc55183bd154d27260fc80bd0cd61804613869105d20b6c2e483030cee1a4c40c876712fb288c9168a32870b49848af862c860719dc34988170eb620643b38a3512222c6c55d8b3d055a0e1216dc53f063e25f420289d283f319dc34988190ece02f4300866b03f2358c1818be10c0219ac6b186770d2620643b386910baa2aec27b82da81a703540698d2692934984103915f19ad24be2ea84f686071a942fb894926d50bbe2ea80bc84fb0c7c063c541018d07e634880bd03f2148435285f71c0107e618f80c78baa274a061c53d08a6311c8908e26817b19dc33186931032031c61f80c7018619dc34988230e6220643b386a503f229045ae827d151617b49168e010e822c9c290852503120c6405e8b7684fb19dc34988170f7a1d6c5b58603063e221c48e8c09060236c45bb8303284a2e445c090b70c9619145e8880e83f3031c06186770d26205c3ad881b0cc6) (ReplayFast.packedGroup 6 0x1a4429e84f9221e36ac0f944f9892e1a4c40b87bd103e1bfc22380e50875111e4c289db0bee17fc56f8cbd15d10b069e5843a801b2bbc00682c0886308ac2ea8601081e000424b8693103e1bfc5ff941308761b6c072c0e5140904860908ff28723421c42a8e5908750dce24b8929087606fc5e141f385d607ca19dccef18ba324445789fc85a34fb493d42c18bfe2b144c488af15b10986331826110321a4c319940a84c31ecc4a5422b82ae08ac13082c1086109864778b9904c10b06474854c84570e4424b8a4b04550a661938d6f0eea1774014422b91de08aa14bc0d90d4a46846c0426192860d0a115d1e727ad034e32d80d3254907ce32d86550f1900062ea815722f600020f2c9af1b06369c1c5857e80034d84000895d0b9218044ea41bd8d22052a06ac541002203540f240cb83e62eea049c1a90a7e0c742c7400180020a9c02640018b920002033d087113e2f12013cca7151d00063488001157a00040ab802722f6019c04986050636097414b829900262ab42e580a31a49024e302831b04ba19ac29e8aa30caa032c05185b10ae1019e302866b0d5e2a8c302831b04ba019c32780cb01463494515402782ae45ec01381bd00020d740ab866b0d2218045f3822b120e0b0414b833b07021b1c27b89af1376024a05ccb05017211ca0f0c8111609024e4788d131ff23b647f790251efa40a40498261088e05cc28288670dd906f60ab917b0c0206f4335815704560b045f380010d22241c16881e0858308a41608cd685bb261464f42d189ee26ba14bca3521361f0c60141e189ee125c41381e084571abc18a8333142e0df48bd817b0fbe28d484d8c02837b18040ab80010cd61a4429e80270d560b6458a833d0d1a499441283730c3e15d464182d118a22c141dd865d1911009e30080010a7a19ac8cc81bd004d07862ed893b28260d0a0decbe70db5009ea0984970bb60c0c1a140018002055c348917b0295000658181570002181418d8255004e0972060c333207d009e060833300ce193c06585b1219d00063488157000206f458184ef22f6009a0dec31506660de2000cb0302ae000415783150666374c50b89b31b560b743278b052352316411340c18a060a6451a822c804f140c1158601004d00063488b0309f20d74281822b22ea0002013c35d120e000606c858d104e36fc0008f1d1e4a3c9c01381bd04c2024c14b87570e660782033cdd304461814060831515560ccc157866b04ee0f1c16e889d00ce42148674bbb835214fc5dd8c8e960718040ab917b13ab304c026411d8a6a047427284d113a92af618e80c6858b14b421d415799c20b1465481570d22031c18c831f0b832c0c53d8b0f16161aa455e42c59952002c348850319b20a8c0ad85c11435055e6548691058a0c7c0638cf11952002c16286050cd6339c84f85bd0a06055c14c4cf199520b1400589d719cd0b16654800b058a0c7434880c6858b338465480ef0cee504c16242fb8cee1a541a188190ece14b454482fb16490b1694b82c499cf1a4450d4ce199521a44665831d001517062e0870d045933662e486911952002c18e8ccb14c6504c01486a51529332e300866b216e286a654cccb19520e462ea8390999732a452580290bee32e2660c469037532ee9ea83429973198c34c881917321a7a65acb99068532a62ea9361195132ae5b38109133d32a6005869105ce32a2530c1a314c132a6628804d232a02942398380994f05d42bf44df969e137c5c143df9036294c40c86a5266e0f7c34f4ca5a396271c0aa4ca38d8e097264fcb9913b24daa64ec5d512b9252e4a5869e993714d493a481d97c2207403f822c878f0f1c8f4492b925608b250dc5d5029526ce71b941a920f45446728cca87bb27f450d83bd07b911768c688170ce21a8c22e85ed068511764b4890713d211744d94c938ce21a8c1a18a2d8bf628b252bc5f714ad20ce2658832945b17fc516489d9a4e2272610c40b1841322636682dc990f481c3728258990b098c8e685749907196c2078495236531fe22a851693031aac4c08516847708ec6cd93fc9857347c90e4c179856303c25f8c1685f70ab417d4c7d8c0613223aec69f0eba38fa54aca9526d531ee35581d718612a5654a8342953b18d43398ac3177e077454e427d88fa1d6413e4c798a6a149c5034c7783ba2efa61dc57b1c6a30ea0bec7e901ea05f48674a4587462912638c33f0682119c9de46838d062f5433f8bee8d071a043418cfa98db018c5704a018bf22802632c3410245316651a837c806f079401b9426929f0ef44a740dd8ac2105404480dd0949315e65f8cd9077a320a2f0c5e1076a04a23fac6650fe91e1e3628787081e016c6934c5588b21402569cad300c627ba629ce8f1e0600025c6cb8d205d30de35486a5186d311e99d857083e30b040f8850693d7049c0c184a68827104c33989ea8827198c9eb869313da14c440c881b08252be62fd8af892bf1a444af8c7e9883065c6204c458cea19cc6784c018c6a2efa2d6c5790b592a563398677152900de01b8c00988306344c64c3f832e06345084c398bf61ad25e8cbd1127e065c5084c1399ca09a2608d38d0c1238d441d4af98bfe2be24e7c66525e124fe49f8bd1139d3026298939e92db240404648f392da23ca601c6170c59178628985e12521119689384650949)))) (q (q (ReplayFast.packedGroup 6 0x181c34982151bf90cbe9ea82dd065e00a219dd0a300021a441cd851714c2254c2ec432f8cc61a5464b8819266e25fa189c34303e61aa40ee8a7c81a71a4406980b485bb02d400082dd0626083c50585ed188a32d2189c00105ba02d4189800114162a2c5888b270bfe0d62189c3391416146c2f68ac3196905963368339062a14e4958898105ce059216ec0b522f60b72174c47917c90b7605a91970d22000405a80d315164f244d2802916222c9c10a82ad05ba2dac6a5826116ed0b760008691016a034c5938b11055a00a45c5857d1586043c5ae8b6b0cc6130c4d440d3862a0ce49a3917b05ba30f404482e701a50b76173832e858b12f46454277a15214fc189896c84c314f423e8703194e178401341bda5920d0a0abc2e716dd02d605a92070b7902d60008157037a2be4524882d016a2e2429681f3838230041a140b5837a055c05a81f30352249413086f9103e09dc4a98b5484ef13949654261949220b410bd21d005107ce0008157037a292441681c115262be433189ad0a6a42446e38bc7172e173c5aa40b594922d9454983a322561fac38d80b516e506f60f98157037a085c2fe918d10321a8c33182b904c1085e0ab81f304ee06a48c688190fca0b144a98217146d0b160de82b9a31a20643f292cd005109de0ab81f3037a463440c87e50d46258c4ba912b178e0e641ee899a837b463440d86a30cc617ec0de9067151106f68c688190fca06f45dc8a81042f253401441f382ae000416e821703e508ae1d18b5e842f463440c87e50bfa077415c92630d46356c2e78b9e82af00040ab8b9083f34734131925282af055c00081f9151608ac19d85ff058a221c2a0866d231a20643b3843b0a4e2ddc23e93070dc22c9c18986ad03520c7416a8d230052046419182c9042a161c17c8107042d07e60008a8b03f209dc2f682e917720b121b9c1a923050b161628b8085d300048c6881f0dfe19c45c58b4d00524b4c5b54277800208ae54586710d4617fc9e4834283f3000419d415782ae000433181f9145a09da0fcc00102ae07e41748a93253a08aa174c00102ae07e4338822b0002055c0fc85fb0ce21a8c2718a8883f32e4433886a303f217fc2718b8083f32bb429685ed087506165b2843d1711055e0c2800103f2292434882e702ae2ee41b941f9949207ce8c688190fca07cc51c9325005107ce53585311925061617481850d220e4441682e71bba07cc5b786271a9907ce416853d00022be40fc83df09ce32140f98eae87bf4a743cf869307be20620fcc1c103f10f7e3f28bc70f7107e64c981f9153d0e460c2800117210ba60c2800117220ba41b2c3a316c90ba60008af9172220b42cb86f9103e4a7434a42b98fca0d942cb418585721a441c882e90ce20004115818487bb139c6d383031ab5061629e866d03090ba634882e907232ee41738373a6c22dba174c001151606f62fd81bc857300048c688190fca19c415c82e9067617ec0ee912b20ca18fc1d181a9063a463440b875b0d222c24173891506f60c8c8408b5686cb2f1c13a433b8bfe10ec2988b5c85d32a2c16ec5fb05a31de421d42b985722a2c2fd8a4b08750ae68c688190d460ae45258d5a857327a414cc5ff087509de52486a3231a2064130c47b147d08ae64b802883e7018c4d64157945a463440c86a302ae288c4b18974837b10ec29a897e830b11746668157a79210ea08ec31d14bd0396235926881a7428c1bd81a3053d031e20a80b985724742033c31d15a100fe18f898680371ab4843847d1b6d003629884d9073a0982000c5c90baa055c05c868d0d560034000866b0d22180416c801b063e1094281827718a2103c17581f3007e061444d84c8803718040ab80b90d1a006c006869101de039406381bd183e08ac20780d307d6396408e80668457301407240679cb2019a0dec119210e24e46938787091e0ea462740e580360034077869124ee298ca09929726d502e60de800c8037175400681570d22000400d80b91995006e0ab80e5104a1a3400680010cd61a4416c889b101e003c00d807b06ca48240f941bfa156203a072cce7001b03940068c9c81cb23bc11580010d22175400680e509ee11f429c8d8303ca0f0409080d6801b055c000822b001a1754300866b0d222c5405ccc51017104761a1867309bd00ce019881c81cb198c34c83df03621a44507850926d60bac6e0400d801a17543cf85d5001a23bc08e843a801b08ac2ea80010d22125c34988210e5200340728a13037e0e64168829906850b461608d1c853317dc2168c73143e48a469541bf892e1a4c41087290676284c40f86fb0f2a34dc65890471a550396006822b0baa180400081570d2203940df840f0172195422941bf91de0e642ed84970d26207c37d903d07ba278a072c00d045614f43358d0515fe125c349881f0dfe17540df8d1d01ca0d0a0dfc839045502e617580b8801b003424b8693103e1bfc2ea88ef0876327c50788750a6a4b4c174400d8456003400085d50cd614f468288ef0876125c349881f0dfe14d424b81bf0052267c4d3860925a60d5419389b8837f06fc4e6400d82ae000424b869310421ca440f86ff045617543488373072210c427c82dd0532003416882c189ee369a14cc693102e1ef440c8767075e349c16084470a72443c09081070532295a27cc64f0cd6) (ReplayFast.packedGroup 6 0x103c80882050cb60e747ec8bcd04160fb49238ff4849f093c2cf8ed3202210bc148901a8b5f15e42d7479580fe01f41a840df81be3062182c3051bd51e3ea0c908e812303cc07a801101211e360bf913e8f0f1e1c7a78e7f085e3d323c3c0fd0f0d1e2e26284cb14d11e1e7c68ea1085e3e2a3bcd02f22e508ee146823a8c47188c9b647758c061d5a3b0d22524c205523afd1d108351d6603f807d06a244fa3abd207149d1d367758fc9046e400213cc27921a91d262ab915f21a91cf61e683cb01023c3a399c68906611c8e708850085f71ff427b82fb02ea12861e5901c85f71ff427b81b11f2e24fc4e28c3f129e0bea1fcc3f909411c367968f2907a63caa236c049043a11b2381c4bd068a0442219d203079a384421943db88c60f6a31fcc531d220f4c097c12f1ee204bc7238f068b0b28bc12e437b8c7e0dea0f1c6050b0a078c20746ff82ea477a33bc9c11005166634686ab0cd6166433b46e18a8e1b8237dc54317c90e4e8bf83cb0726107a376c57d17f11b8633d938d107e4b4a36cc47d0d5a19b49e391408d2f199c5a2467f9676065c48e4677875e12541d48dac83ab11dc0ea46558cca1d2231fd1ed06f118f635186a9156118ee0ee8a808783390c31e88de8567151c33d86a326ae2e8c37a42b1947a077454341578cbe0ac415983c10942055c06b40078d1219a400382d28c6b1a8c9ab463392b633440c789ee8c2f474420c45e1a1e62872060c25904ba072c06045dd95e224240c789908b831b141c045bb89d243a21fdc3a107f516c63328531148912ee1cf84bb0889164623a84c11c29163e35181d887f70ef433f8dc90f6e1bfc1fd8500891f123c2c8458789a619e41de85472115123e31d848f0fd515de2318c2c8abf157c7e645098cca36ea1fdc60707f5123e38d873887eb088c95f40d580d603520c2c0870112185a0b9c05d0f4d05be10985ba82af1d3486f40d381a61cf479d40d382de05cc7ad40cb8b4a008601092e08127024c0658762804b09f4348858d004a02d42718ead05460474386833f0682034c34586d918e21762069c6031c5225440e58c30804b09f4348858d030a19b42a080b509c63ab4151842520760474069865702ae26f41fa802521290fd69de847107ea0ffc1f64185816a076c2848185091e4632284c69109f20a8c0ab827c89f31634271c1e90169137e2fe8c768993265c2998b1e895b1a442ec449785ce03b2248cdc70f1e1f8a247c81908f71f9410b4365877600e4150c7ef01ad09f613e85350bf606f40ed81f284fb0a844d689950cee17ec1b281bd03b6070413e8447a7960d0a13ec66d037a076c9be81f3134e09f41814365933a20344cf42a1837a076c2fd918d10321f942cb839f07321b2c1508365133611ec9e541bd837a00049e48001037a125c477843b16d619d41a186a917224d9c593403380660eca174c54905d10bbe1d18490848317d4014422b80c6455a0dec22b095a125c0de83470d5e0bbc9e585270d1a17ec120819123ae281422386950c0e15ec211938285df06f42fd8497095a0d1c01486a50686146c4a1422b949612b424b81bd068e17ec10480290d4a0d0c339851b045506f624b84ad055e06f41778a4a888f28140c88e0c85df14d42fd89ad27960c0c8c6847d10321f9417791a70b22111c2bb868f091d0bbe1cc839f1b6a266a0dec0b500020d942fd843b135a2d0c1048399073e1ee40de86a70c662dfc34a853908fa2a3c40c8db5019a1c8c1778b88895b125c0149297095a132426f93cb11d20c0a26fc5fb0cc61f041a1936b073218dc33a84bd1b4e2c845b38cab0b1113262fd8a4b0f820d0c1d18934895b00a42fd84ad06ca132429a8303135a329c07442418cda11f43ac824089931aa421d81bc86cb17ec525843b06ca0822256c99721b22cba24bc0b50015082633182090c6a18cc7cf447b89ce369c18144658d4e116a22ec6a9177d114e298853511cd112e64084cd09ca245a223c535134d10f62988976886345a4697442d8a7611921f5c6ab1a990f7e94a878a87bb1a943af43918d4e229a1acc67b08950cee29487c481d314e4074432f8c261a5a17dc35d11610b7633d84ac840304b43cc41d58a6208020b2c8e526e104ce0b180bb2201034e18e81d4816b02d48bd8001016a034c34881330c060a8c82186f7023a0d0419f8c231c5231c434585d882670b7400080b501a60bec3078133065e03bc60f85ed1ace0592099c0b505f6000406982dd01de185411485ed0c1e184c0878ac3065e456c099432fa146184c18e86910dc20cbc61142fb85ba000406980ef05f6307c2f68d67197504ce271931115da340c69081331f550bee05a800101a60b7429d80ef05f50cbe14f81d5834a0b9c1c0416583aa059217dc313020e0bea0b2cbab02c90bee94b80290bda0bec2e04313a35a140216ec0b501a642a40d4831d24d211bc66040d38ec2034a0b2cba11485034e05a917b016a000416e80d302ca4f2c1978a2d14660d6451841658bda00a43528165147e25d468a8a3a82cb0ce434880290b6e041c28d89e50626059464b8a89150a2ea45434313992e2a2421e8a8283ab0c4c31986771539034e19780d3016a28cc0ea851b067507565188677064628ec47a84d103a90cee16e832f016a290c2bc8a310cee034c5198a23000228b428b833b0052)) (q (ReplayFast.packedGroup 6 0xd0c2e38399124619542988ffb12fa246c48a9267122505be0b7889d123905be355891d0bf61d5c15681db12620c6c0b789150bae244c1cf933f0c3216f429085cd1236018448f846308724594222416f8d0a0b1c0b785cf123d0ab615684168a1335140144417923a17ec489839f0b2e1f8c375875711ea45ec48684170963173448f44178332245a163c685091205bc20b891e855b1d5c48786a911ea24742fd917b0ba2243448f82ad0d0207dc6e385090fc61d6c37582c70b5e12c448b4757923a17ec49180b503b600a42bd875720c9227644e868d261d22764868025124623d444e839f0bae244a44ec33921aa181c2fd889d0c1e247a44ec42b1b7a3a9a0b7c5790bf60c6c29883a324761f8c37c86eb113a243c19c85070c0e05bc486842b11e905be6d1816f005122763548bdc8e0b1c1401447e983721fa41be43bf80260efa0b2c46908d622ac0b2818302f644fc27a881282cb05944dd4185830a227443e85d30baa204c4b684f48ee718ac3b9487d90fa25de2e98a1a90fb180444e81190cd61d1418e803f184e14dc0c28d09215611a465b887c92db22740c28d0910721b6c92a802688271acc2094961a6ce002c8fe833912bb188428b483f8c121cec41f930492b728742058a06913b17540c286012396174c8b69361105e31448ca857122fa4b7c000853d1139255e2fc843a878f0abc1e3494f805218245ce423b842a08ea0c2c1850baa4c5a0c2c5d30309160e2c1840e830b061405585d5009906162ea8185035601320c2c601030a45b43164185800217240c286130c2a253c44981a6929f02942e481850c0206b40bf84a70c9e087420741858baa18040a58c13030a06b24a5c5350bfe190a2b4c569008a18b24a1c0d5037924fe5ca8a73077a299a49dd28f146120d641a8b90926324c448e4939a49a4c440c981be926f0c7455349358f2e255a494cb9b1d0909de0678b0881270724049865104ed1f4e8e580ba8f57383401447a58c0e30aa3cfc1931f5a4712320c1f7011d105e48a85c9123a245c48984750982190401443fb8d0a105c1fd47578cea245a3aac8cd00151cd634a88190ff200a42bd85f51c1a002c34686a511f6356c39a86070eaa17bc10a879f121d1d560148e0d0d2a206447d86a50846356a39ac57b0bea108c2f446cd92c22b6c2f58323121e084c3d344418ba62472210c06b04b10f9e4178756871705fc96140c58d9a03c40628408871328ec0ee8a8481370c1c81f40978f4a025c3aa408f811e3f74201809a817f036406b80bf07d9023e90389371fae023c10e40cb9d5a032a15ec54b03d1099e1e8804c82ef159c022409b809a023e0478fe101523f742ae8420811f3f8415e8fd9013a3adc04780a91fba0f9c0548fdd085e3f5c1c5888c811f3f8c49a8051008602a47ee84410712023c133809b0f561cd43e98177125124d60538fd4857b0af404e8eb6884302947c343e788423f6a15ec0a91fba10bc2108fd71fb60f9c15e438981523f7404083d107123f7c1ec83d71fae36947ec4389926a020449c83891fad24e60548fdd013a24de2178eb6926b02a47ee8fd907a63f5c04e8eb701523f74040842125ce3f6a494cf771b563d22484d0fd07c6121a483c0c106f10dee173837a92031abc97f905c8de71bcc36448f18696145a30ec22104b1005e00b808d024a08848df432f8c3a0cba473ca2f0b7908ee193823a91cb40b44e98f5c916326148c748a7933624dc5a24887a2ce15ca022c57322ce15b429b857312ce14fc44380e9114e03640de85d70f2e02941298045002a106c4bc48a781b206f422c85d704a622763cb8978910f18842b6853f0d8e1b0c2b985d503d219dc0e58875805e07b2433c4ed06e920b61e8873c903b131425f891a9023180c52e41fd832e07f237dc4790df50dae363836b0ae108de7df8ffd046e3b6a16ac2d5034a02323f7ca4725262a423efd2df008d1f1635586af009202048858ac8872311e42a483908f87076c05a47a7855e23da3cfc3470a0d1e663328b4c8e17003c385476188fa360c4df8bd31abe162a28cc5f725151206052821c88971a548c6867319590eee5eb8b30858b3a0415f8eb6841317543008209081e43e44e3862c84130a44149862c81b7433c18d86768177058c0af80bb01b506fe6248b3a81d30ff462840d58e3a1a3c06a40378a82360c28c893d090200da06ac0e90ec206fc18f86030a8219b41dc8d050e8a195c06a9045009506fe0df839904121ab416242099ace17ec10442c58cda03a430192d4837f03a418f86030ec215043369031077503a62c685ed0ec2112c2c680290d4a0b14296852726220ac423e80e9120206fc41a42c584120b149b5444b8b1a17b43b086910b9e1e641cc85970df2207c22586988f3324f425e8c4c8ec3173c8ca422981de08a238ec025001518ee31d8a368bbb17745788d8515d51b4668b8bdb03ee29da1eec67106850e4e08d8ad10c960c42127c52707b9049e25f85470a5611d438e86d1107621043d98729286641e2051c317174e0c6c17187d7063e1b1c05182bd24060f3487f8393079602040448bdb002a049c08485cb19a63dea051cbd517de2f041de8a4d06360b8c18f86c50bb2093c3cc8fb70f3e3f643b080a307091e7e10589c71fe91e665ea8bef077a0c6c1718a4d049e3edc36386c503c6) (q (ReplayFast.packedGroup 6 0x17245c0416982d22e0c10785cd170d05a61078b870ba600a45c0931102d24d0c1898b2482d32a2410a858d0afa083c5c38a3f2622498c6128c2b0fc62ce430386090eb61bac5c4816924ca2c3a15cd2631b7a1cea107ca89005217e435282b9041e2e0c339844685732a242ff820f17060ae417f852105ca1aac1078b830ce62a2401480ef0afa1a545928819104608543fc87310bd6181c5328b390016475c19193fd147d0bfe1078b830ce632d2172cb890d46083c5c1867315120bfc1728b810bfa111a172c5d505c90bfe54486910bfe083c5c18a1b05730bfc5c0420f8b922e0438e85c917022a2451f93110572083c28d8b39068e0a34592835b00510ae62e48a3f15122e0415c8b88862703bc9e542e595122e2433886a30d22198c0a589a324d6252a163cb87110600a4163833d24ca083c3038b8305ca0e641d18b5b062606f40ed8c2b1242084c2058dd3004e2dd2189c32f07d50b1e014857b0bf62e1c1638b8885ff4c449be42e58bf6469c5c34283a796186c0de415782ae1982130c385011d095e18b829d0c390656335920e82d34b748ff816882cb076c0de414787420652049d197028e024c30f8d08828f14dc2808651083e4db40498d0902ca051c40983ff252213d20ddcc6d13f5059629b845108aa330a0a3c093102610046844093812642ac65b88e88127024c29b86ad028e19a434292eb26da44fc3c6825711560bfc86041478126002c29b86ad172a06ec0bf83130a0209843288645083e45cc180917f0f2a0d440458283035a05941728147011e18942d392e720363b4c2179010862706ec0bf90ab014a308a130c17f0126002c29b86ad0a021944322841f22e60c048bf80f71bbe1e54707835101160b940d68165077223941e28ae0837742ac29b84a70a2e19443098615083e45cc0d383011719068e3cb827d1e3505960a28c2e812742ac0498165034633240d58c6f011905960c286290a2a098429b86291a1214540b24093837645ec28a85370116020404483131a12114463f8455012631aa189c0890a2a14dc0d48c6b08a231542b686510ef2004420290988377145429b86ad06360f841898629071a107c0dd808908a211640918d090a2e007400885a906e240fc92f8154837718a485585370a2a0c4c1c6841f0636105400f8123205e01f40dd88fe871b19442428c65094d0c4e29b917309460c4c241888c866f2df43828b70855b13ac08a84e7055a0cdc1c68443176e2e1c5b88523032e1a7c5a087bf284a45ec58b438d855a0cdc27584e708862edc25e8b87256e2dc219bc4eb16f90ab62758b7d09d6139c08a82ad066e12f45c38b710a8636143ec87c70e090cde0c48bd122f64252156c4eb16fa13ac2738115055a2f445c38bd9097a1a9c9e9911e855b13ac2738bd9022a12f415685b72652041c34f87d9066e2df420b84790b110ab627584e717b2045425e8bb70d3e20a43df87d9219a1bc41c685cf172a0ab419bccff1a52346c2a18336855b13ac08a84e7055a181c9328b7d082e0fec5c3441789d62dc21fdd4250a3e26d40848ba6871b177457043378bc234a2156c57d0bd617a410a8c2083df15ec3fa416f8caa206208cc38d25e900de18e893d006e2554077411582de247406180e11246045448d85cd0bae247c08c891282df061448d852d0ba6248c2ea891320a6206c33180290d4a17dc321415b868e44fa061c0c3124a05bc1fd815b055905be06184171249030e19b80c31236061448e80e102b6248a061c913124a05bc48e80c30ba6052a061c91302de247406185d31245030e47186910052248c48981ef01c224740c2891b0cc6350c40c882101861ca447d88af057624442a280751231105e49180e1123a0fee0c282ad855a0cde2eb892301c2175448e42ad922a245c40e8a631236244c2c08821055a350c49142ad8b9a247c2c383a1088105be296858d0d46105c48e80e10b9a248a0adc5d70b9a247c48e8115124a245c33d8913088a1f8c37592d3005104560b7811481c31a44070891f066e056c1568924866f1a4438e80e1123e00a42bd85f5041e2494163c7c32569045625881151226175c08a89130bf6199449182c72386206c1d18a53122a24642738760822b1aac22286f9103e0b1c334811511f60ee421c8028858f4b8c49141198976245a08ac445058e1fac38c87e30de20e7c08a891900521a142fd884920b624b4205890f0c0e49d4478880f11c50456342889b0cd20cdc1fd88ab08a612f408c87cf02290b1e2968531123624542b182c682df16340b744398bae1734489891f073e0fec5fd891887f710e45c9891707f62452229c87d0052244448e822f11ea24c4146835b2636243a21cc8e308a614a45c98918882f116c48f42c79246056c49280e1123e0ab6307875482b7248c070891f005215ec8c688190fca173c8bb891281c300a42bd85f512461c74070891125c6206440b87f920b2056c49282ad0c121b320adc0290af617d4339906503b61eac39a81bd07462abc48a40e1924619cc014857b0bea1c7483292e303b620643fc80e1124a499430385eb0426374c4878d4502b623ea070c92325c620643fc80290af617d4339906503b60ab430480e10bd50ab647d89230ce217f4351918d06860ab440c891f12c614c447180d512290ab6491918d103219c447d85fd0d46) (ReplayFast.packedGroup 6 0x3ec79e40f796da43a407b8b4726c231448e5804d232a20bc048807700fe02941038587056607dc1058bcf09c23c72159cf211e460f6478f40f7968e03dc4cf8c51239601348ca804b0e7a01dc03e81ab002218fc95684b2850b31448ca840c81ef03dc2e68b6c846f0e245b5420d94c62efa0dbd2070fee09720b2c31d0cd2366431284af01dd051e12e802f0b6500ae01587c481ef43a458581f7063a175c2e98b6b041a0cbc542406d81ee174c0368b6b147643a4585907f16e6051c54282b90051051e18d82a30c0600a43048c3a80db175c07b806d138643a40a38a31146e08dc08a414782ca051c1414165938643a42a981b701ee43a43208164846f038c1de84cf105a3d848c98f34836f06dc2ab820724c224da0f2c31b267d073e334854b0c06484c151851482ef05dc31641478bae4d8402684b30356390207bc9c3039e270c0a380f716be06661e8853d0965051e4e181470ba62e2a0a3c9c3041e06640a384c7039f175c5a74147938606648748b1320fe2e5c0e785fb0cca051c10741cf8bf61994107852d063a045426582b2828f269c29782b306b20c5459440f793862db487489c306621944036907f172e2c4c0a389a71626122408a80d901c6370c2628efd0a8e152407b828322e62de20a3c47500da0d1410785471b3e1ec43de90bd022901b603689c3028e09944e1806d0bae2d3c0a38b5f20fe2e5c0e783450906083a0e7c06d0333270c5b64147866203340f2406d8662033432881cf0332051c1988653138641fc874823714de07dc047904b0aae49741029261036e2174009837f06362cbc0368ad512e2085466e42378332051c1988653138643a411b808f03ee28e211bc2a92096155c92e820524c206dc42e801306fe0c6c03680290c12403c11b832b154906de2ab926106f106660db814720fe2dcc142820f149211d42eb85d316aa2e440cc89cb0e710a160db907f09120d143cd41b7828e0cc40db8285064a045426280e30c821c447ac4325868a033c4ba4285836e0d144cf80cf819e04520dbc48914c606dc2eb85d3168e2dac1d08b6b0d4617ec4e741b7841e12fc2a39028828f03344e190e90bae174c5858b13160e2c441de8285161206dc23a84c1074214cc24681470f6d0a1619881e58ca2073e0748408836f270c8748b0b132a2c4c1a2820f02cb175c2e98b0709762c42068d207005e034208bc1850bb1037e70584a680770c6c36286bb25ae06c406f803b09ce4c5a06fc6c50d764b5c18d81b10d8e037c08b90f90ad9037e01d86c50d764b5c18d81b1030a1e4a01dc6c50d764b5c18b831b036200ec06f84e702ca02ac02641658362139c1428155045a004c84c40df81be1b1435d92d7063606c4363856c81bf037c01d86c50d764b5c18d828503621b1c2b5851b00260c5c3b940dfa1f2037a0abca550051047e3328a4081bf0c6c36286bb25ae06c436381b70ad900ee36286bb25ae094a011c18503d1006e9cc803b005217d4352839b00360d0c0f986750ce6076c4a18b6c8037006c13d8023030a0c92011c27b0046024c404918d10321fe43388691023e142c70684230a32173c26e401b84f6006c01dc1851419006e25e80231b4e0e6413d80930d661c748d3803b0036222c706401b803609ec011847d210e1ab425e884319f22d1c22481568077134407040238a4e2d9c26881148037006c01185350a4e27ca011c01b09a214d429388ea8037006c011803b099a14d44fc403b8a6a277a011c01b0d66008c2bd803b02ca4ad201dc27b012612f434880df1b4e0e649648e0c804709ec00d818512bd006e25e801b0cea008c6d38399075600a470693c8804709ec011818513d1008e13d80930075006e13d8093097a006c01188c700771acc0de89ed13e2076c2bd92b48047061413d401b8d5a19b48438d8308fa369c0f2803b07320e9c1d581bd0242008c2d281cf0cde2ed4359827d1c1a006c8d38cf884f714b4141427984f609e22c3c7871f1e3d4407c8f26826f04dc47088fd0326241209bcc41026e260a2c0c62126d915de30181e88ad3131c2c7456394c6196228fd3df0829055e29e866d0d1e055a28dc0bf081914562b38568847717e411d43dd8bea0f7227aca39019e25d226bc39f1e3512c60c28a4088430c7c21044858d5a2402241c39d0aed0bbe29882ee87f714d41fd445b8bfe326a1f2c08907c9114e2708ce2888f2794341430583060c12220c665148910e63528a0086cf0ff41b344178d4e135a00dc66d003510061fe8ca487ff0c7c63e43fb8bfe3c121f2c08b15f90f8692f8124878b29e45f1428382d200341078b87147e0b1c587802505ce2e042e48b8303ee0a0a163c20f001a0b1c2ea8169001a0e1618d832e86ab15f45a842c7858e2e02197c82f0ee90a0e0768557011d083e2eb85cd065e2e0a006c02906aa2d2c1c28b870bee083c0068b5a841f0b945c1820f070a2e1c01482e517060354141438585ca17345c1435585ca173c5c142e5870a2e1c00588ef02d2168c1c282e5170e2f2c40c87f917122ce4014857d0c1217ac56d835504262c941c6c3230f4d0b9617283858bae0cbe2e98b4b17022da42bc91770fd61c3c1cf83bd07ca0452172cb870cc619cc1728a630d2a206401483138d4a17dc34f42ff8bee4152172c169155e268c5c3866325c6206499b8028841f))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7c02f913f19ea07c4063834f009e023404e86d480bf1a1401681f1008e017c9ef86850d5619a40288055227e33d40c183511d760b248e88414808f00b4342805300ae015402381f11ef1011e016804700bf1aac334814f02a221cc36440478d0a014402b805503e23b02016c05700a2015402383a70226058c760802d00be44fc67a81672201017e0cd804702c600b4028805700aa3b04089805f1dbe355c2b2405f80ae058c028804700be3bd41d38113029a3bca02fc04700a2015c0b18113005a1e8476f83a703023a0c779805f096a12ac7738ef10b720fc4708419b874e044c0238163005a015c02880551d82022c044913a82cf0074116416382260e9c0b1808b01124f7c22c835702ce066a0b1c113074e011c334805100aa058c6ae86d50336074c342913f060a1d7a0e9c6d500a201543d08ebd00aa014436a81811cfa3b1c8528805096a017a0cdc0470daa014402a8d5d02260e9c334936d03360d4c18286890c2d066e028804700aa3b249b68ec702260e9c0a68ebc82c7044c1d3928726da058c6a0816782ce4db408983a7008e014c0288e991d360534746416382260e9c97f414d8d9e017c46b854311a1044e1d381132756044c0a683a7008e014402a816303363b1c8ad804700a2015422891db1d863a7c2ae820e83370c1c125815882c7011c1d38113214a01440a686af0cd2074c289841922b611fc1ca845923b612349e0815902c60c2430b86871112412c435819a82c7014402a8ec91d8e1b3c75e4113808e01440a683a7063e015c02a8ec1005a0c1c76f913f0226476c0b18ea90a4215042468ef300a6015c02880550d9e3bd422a8eef0aba231424288d48227011c0288057005a015476083071dbe044c35783a7063e013c7798425267e341c24681491d9a3aa41af88a30a8a22920a6c6af008e10dc0a6802c886f1abc1d38047063e092c20c814d02be1504986414d829a3662125d1db22b5017e45088c3064e225a023c0470c9a017c29d8d9880bf017c023864d00a6015c02a8437095e4b5c12593ab1ef112be531887910fe014c02b86a71532199438f86e8886f174c442405f808e193418f8603084a3fac24685d300be17dc2fd88d880bf017c531805300ae014421b88c516b62a641d18d90886f199402b8051095e22d41d184370dfa49ca257c05300ae01446a887cb0dfa1c0421b8d7d074622ea02fc05311a6232445c854500bd12369388a6300a6015c46888bd0cce2a6486688290bee2372242c5f70c61011e0a8804688ff4a94547847f0831112629f8485008f011c6cc419b9d723be42d38eec82cf4bfc9898762808f015c02880550d5e1ab432680471aba11246b440478c9a059c35686af0336123404d822d008e022c8ad448d8c9a446402a8d89117e3822242c3f3090901be0378c8c890b21c44308051030a22142e688890af207ac42d4449a62612121f9c3f308922242229d2950c99112601b84e910f200dc27684e90892214418e81a90a7e1f4a224c0cf0e4a1ed408a913910f5033e299805300a2033a20ed06b153110362e6888887e70fcc44843f583ee13d408a43f3841e174c296805700aa4ce401443b38cd221cc56840cf819e04fa1d3c53b0d5a36621cdc67510190e261798555242d0dce141852d273217f465c42d580120b521a2c4531c921112195cbaf10a1090e499895b13c22844231902283bf46e412e417d848640fc62c822c82eb1b0c5f086c312560eca06dc6030546036a0b2c6c303da1d2a0abc2c7022a1c240c78998826b1e5c786412197a223ca08ccff520160d7c7c940f787ae38ea07ac3f501dd03462bc84de816324c478d8dbf03ba13d2004c19f001102866bc8d7b0d9100de2e980f70162045407a90e90122481c01b80e31d0a03a48b68f5f085e3d9201bd20701a216f407b80b1022a03d48748091006e4a3c2eb80f31e8e46548b38fc9096a028207ac4cb041d03ce1f9924481bb156c2af40b18bae01dc2eb888681433ce47b380f91f4101b606c9207230e02ea01bc0f7022a00dc26785d7146d00de03680dd006e05d407b90e92326045451880e302ae1064324406d81e60c6c0588037014201b4058811501ee43a41a280e30232175c8b340f3a1d228c487480f7006e01b405880f501e604540718a230232018c1318e8482333bf47a0818f026a481c494820e81e750d407981b903be451c20440f58bae465206ec03702ea01b429c858b08fa048406e40b1806e25d2036c115006e13d406c80f721d201b4518897501c63bf407980f5037202c2050d0e901e606e405081de8163077c00891d880db045407b84c5147100de08a80f7006e133c51b806d0f1614fc1b9406d81ee045401b84cb00da06a4107406d81ee045401b84cb041e03dc2a08115006e133c8c18a36806f174c0be80370bae0ec201bc32b21d202c46ca84250cd2150401b806d21d21a6c2eb8165023105f619590e90162365418e86691ebe05f42a091e11b4e194432f86170c4a10720bec5d704e102c6079817d01610d168748a3081630044058432ba1d203dc08a80e314610c9661190d481ef28ec2e680f685733f247e283d31f95034606881e881ef175c07b40a181e61fa400880a084ef243413b8994856716742bb40f7822a2d1c5b690e901ee2c2c0fb8c51009a1cf4048807700fe02941038a9701fe) (ReplayFast.packedGroup 6 0x49dc17880a9014e0cf42cd8827000227d45a9433d8c0210da17dc5d505f61a340a786ab0cd600c446542fb8baa180432e841485e30b643468e28848706140a784f284130ea42c1414f8baa053c0a9c15303cf004c0254153805e079a0a7c6010b9207240a785d3030a000420784f70cb640cc20482eb05f5053e0e485d3029e054c61485c90c0210cc55d8001030a2d4c5ca8a91001a2dc41de84c70e99054e2e9818509ed053e892805383924a3436d81c90c021a2c32785d508661a3434282e300160614104868b0d0a2e54346860722be014c0a7808f077a054c80f4053968e32bc2be8052839307241d58c50839318041f5866b039214e423e8a8f233215849e2857e8393072430f81850392184c30090a308960d042ea829f067a0fac2e9824305e2098c1b787fd09ee2822178c2e71c81090e225833d0b92072430981850c02105c967841d0ba6111c66286ab089219ac2ea83eb13d63794801836908a24fb4239932305e2090a228c5d52329112e25384498c02193c21bc5d5082910764318653261d07263008417259e072419c8aca85e3006c17841c9830a18045ef8b050ba60724280865107d60f8c06b841c83932f7c93285d30c02061420b91c908920d0421b81c88893061430091c90ba6141c21bc651083b24bc2044417867e31ba1f8c66307e110564178c51081d0fc68f38642874f011c40c86630d3e10ec3538b7e868707a40de409789a60d0c4c5402d805a025a195c02d23090a560168294864b0a9c2c680b3064a2d5433887ab037a03540e34325864a1634059844b102e416440c87f916aa00a45a785f5271a4a2c20386db168e15245a4432597d62d12153c1db08f609d640c804684cf1f3c077425184a21f9a108c14f1729071e1cf827480f701ec133858d0b9a2cdc54382b1038e28f43f6828d0e5a084203dc07b0f1a0d0486a8621082901ee19583a708220a9c040807b1a4602a420891fd0d0a0c744f586cb0b9a0c9411e83d113a2472c07491950c7e0fc2192c4110d0a226c19282a7074e39046234415806e1a741bf4325999e428c1924411a49e00da206c183227d0fce41282e087cf1a7425986c707cd073e1d381ce87e327cc50184bb13fd0f168e58146877f1cdca0c822c84cf099c1d9c61f26d9099e365823d07a2180c13382a50c5a472c41783bf00950e9e34e8036874313c41cac0371bf1000e001936c86c31a74047435f867a44fa1a1c3a10c721ac4247424b89d200da11ecb7f047a092c059833b8bae2df2195d2eb199e44fa184d1ef23f9092e2ea8b48847b2d2411e85d504950bc660f8410859306145bb42bd830a1aac336853d0579092e8bd802516ed08f611c8b49047a17545bb423d96461aa42fd858d03221a541a1881910020c0c3f28aaf01aa071a11cd367001508d603f80811869074e1f08a168337459c0cd416b92e205ac11a8fae8337481c18d9361105e170412e418181d6059e346868505ce058e4ae837882a72e5436883c50a86053a0a8c1f7162d053e5ea864114e5053619c8517000647f209ac477089904860c2929a802f4d6c00b40cf8bf6105a032c5f707463644a06405f85d603640d881210269015e8d582fe80ab26ac0318a9080a7326465786fb1941013e2fc82f0805b00a4027802d1afa1fec028c81b008d013e02b8055009e20643fc8051111200a42be85f70bdd01462e48884809f00b4023c01b0d3100b61f98871005a218442d806500a6014402a828d009e011c11e86b3027a1c1c3c08740809f01944488193041e013c0ee81851109013e146806500a2015411c8151008f07143bf8740805b00b4428804700be0fcc029805700a221fc438828310f6064c23c833a808f017c016804710fe14a4428404791220534342804f008e14f42748806808f014c02b80470e4243340a7805f10fd011e023802d00a60144428813d019e0634425414f9532143c23c88b2829b0534016885907e622a402f88d100a6015c02888c308f20cec0c6884e829b22440a6814f041d05460c68114829f019402f927100a6015c02a814f0ffe1c7c0a9818502a214a4242415180be015c02a88c90a6a4aba0a7c89100be053c0a8815380a6015c46785111181054602b805502a1053e448805700aa1c7c0c2814f02a317c4206414f80be233c46c85290cca1ba20a6c02d10a20fcc02f805300ae01440a688d11152064c19d84791185053602f805300ae011c5d78721219a354443f405f80be2254448802d07e6024c4288871041e2ebc0c987070f0225ba089c0930505031e3328c3880bf00a402f83f3018e014c02a886f1ade21c2063c76b0eda1c043838d7d005a0fcc438832b110a06141414065805a214202fc047062e1a8c448802d08a6017c42b8535267e14dc29c88d511762ebc333872b0d6a17ec2e988d880bf0c5c02f8891005a114c99f8537041d017e016852d0d46224402b85f700be214c2a393b50819017e02b8055175e1c9c395870100bd011e1f98870805b22441f98057089200b402380c70226231443485ff10e6019445a81530bae22b2089c047005a083c291887300ca1a9c029805710c221e42ff841c818f011c18c83b2808f21c4023802d00a6015443788951ade0c9c3b3877b06c2395c063828d10da065c42340c790be4384422405f8bde18bc35a4047805a19a43558685008e)) (q (ReplayFast.packedGroup 6 0x17c02388190126198c057885526aa227c03240af8c06017c16c801f1136011c40c88250126198c683808d04d211bc30781bd1c5a02bc1e3854d183e0192057c60f008e20640498663068e307c02284bd08260196477869e803f0474342868d00be1a2c5ca8119003e00740498789015e4af43378653162e2dc45c78b7d005214942c88b5308d64c84934812b00ca0c6c9de82a30c0e30ec52340658816149454880550872019459681070ee104ae014840b171e2dc42928b17003e180c095411d8d0a1a3402f868b172a046400f801d01261e2405792bd0cde2fa458b8b71171e2df499080290b22102c5a9811d02572a4421c8b2d022a2b5c26287b702161bf422d89aa823b11ac5ca860305c605441304119830a0072057c685015e2d8a00ec01d015f1a3402fc0010015007e2bc857d1a61007600e8a630d0a2d8c3428b7105061a2c5ca801f171e014e2bc80ae803f17541ed8b52803b1a140884017a61e014c0d484110002024c090833922f606ac08a91ef062a194432988630ee207fc0928011003e172c20c801d0f2e24d402f801702c6046463f83b712f104663558b6105ce04aa02fc001265231e456981bb098a0db200ec093024a00740ff8b2b0a7a411419685170c0a50aa029c41106720c548bd805323de0ce418a917b08220dea029c163023900664b8816b04623b2a000c0190756000201fc6a721b9000600c81850032000401f805300be17248bd8c1f27da504c54a405f83920062012d18f008d00068bd80190002166c00c8001004a16741f54025807e0064000805307c6009433586ab0f1e24248914053a61e009600c8185082e194c01283390b6e218c113801d030247bc4b040258cde006c34988190032014c531868d0d1600fc60f805f152900660b38019033e0d0486784e28033138c08c917b02ce00fc012814d094e0cfc1f28019034a383c6348ead086100661f2833f0032023403480590d8604cc37b414da61e00968bd814d003619bc012803f0d26205c3de828316222ddc5b59425022904ce19f83e5227a2544634411982ce04640d290a3026504660b3801902320204099cc232779016e92f80b480b30c74099928880330c7402d8019001e01640b2815e82330a6c0b38691023105360b3926902ce45ec2718175035242a401f814d046a065425383e5229906560b390a909c605d401f81a9029a4704035853f0d56191412880b482eb06a429f834123aa00220b3c1c3232e065401f86cb02ce0f4411e917b004a2b0c00d8693050620643e389a502ea2c9a0e1d197007e1b2c0b383d1047a006c8bd8025158606f415e80250d22068c34988190f66070c5ae419589c606f419c82a306124c3c92f81812665058e1bb816282eb3b3c5b54167a32e12b209ac6ab0172106a08cc31d192900fe8bd8025007e028c0878093050614b4477884d16d5028e19c831502ce129a02fc9e50cc600a41b485f90afa29ec53e8a85167e2a0a01fc66b000200fc2ce8066807f00fc049869109e6017c01f80a301b21a448bd82e71e5d017e01f80a301260eac02f40a381260b6a02fc29714c636fc3a191a0807f14e40ca81c88067174c041803f26ce00cc2e4925d0756028a01fc185007e020c00d8029252e017c19e8a6312c9017e9e58964807f020c2e985d5030a30dc02f833d007e2d4c014927716c62df42fb813480bf020c0c283ab0b92174c019805f0d1a175439193d1186e2e5414189ab16a600a45a08b710326118c1de84c70bee37c46e288651c79017e5ca925d00bd028e171800b0829020e01986050b92175414882931a4a067202fc2e302a2023a019c5d50ba6028c019831f02964d9c3028367239613f2019c0a300664d942e98001173a06141d585d3000217245ca82e50ba600042ea808300be2d4a041c0010ba62dc202fc1850ba617542e48001172a131c2a384830dc20aec3ec87db0e9e1d448238cbd07320bc41608d1a80670eac2e980010baa06149e883230066017c0418a21142227ec23184c705b9020e0c283ab0ba6175400093d1064600cc02f81190b922e54041819305c904666338c750f0a316c23182dc810706141d585d30baa0004191803300be17245ca836305ca2dc43c08729098e331a02fcc4b194227846598b4703261f52019c5d3000217545a9803301460d1c346805f0cd60464041849b18f61002041c5c90ba600045ca87d716e20ef436380330baa181402f82090796028c1d5818502ea075c02d808283af0ebc2cc8d18810701640418e9082eb17242e98001172a1f5c5b883bd0066028c1a783470baa181402f820907960eac0c2801d024610041248e91106e097a08cc3af0d5618143358de502ea2f8424c81d68067028c1a385d50c0a017c0c285d303c62c1432d84f707da1024363803280bf06142e980010756017a051c5d307560b8c30281850b9217544a4841d0ba600045ca83ab220e08741b390f909020c5c051862d000a1e5404781f714b624fc08c441d8b92078c10285d307560b8c0008415811e2e540a8c151148d103e40192990026172c0ef43ab8baa0e121b4c029151a17e43488369075300a4352801b26d50da60c2816914c614bc4d3814f14350cf6557814e85f71a9c41842f199b64af499b89ee84230b8c10842438ba6090c2ea870b05f617548e588250d1a4d9c0f88185029e) (q (ReplayFast.packedGroup 6 0x2ee09580bb13422cdc0c68b67026613a4082413396ce02ec59b89a1031a04cc082cb59020a442489c4133833204aa082cb590402136c082412b8256174c5bb807b018604ac09985d7005504ce05d81b10256268414183d109c2472c0259195009a004403e81251c761a74499412b96fa16ac9f6802927b2011c40c869f24fa17d40198b768207061460d40bb820602ec5be804700022dfc351881b0b5626844a58a8682070eac5bb80bb16fa000418185fb074d02ee08180bb13420454141818f050600dc16f835f274a493c7cc410381762bdc015803709d20b7c1af80c301b205c4080c0f301d245b438640e38746165417740bb81762df413e8b770b562c340c2828307562a1c0008b7f0d4626844a5881b20de045205dc037097a02ec27489a1161a04545ac8b67040244e407187bb0e2e040205dcb6701762dfc06dc07b01a3174c5bb40bb806e12f410789a1161a04540c7883301c61f6c38981028153077482440a18bee10ea036c3a30a19016e8b6806d00b61af4316406d8cd61b0435e806d005e07a451281cb190d01b6054840500da02ec06680a101b619a43368797022219a49038a1905d502ee050805b0cd61b0433486bd1bc61fbc055d20704b901b635f86c10cda01b435e805b0d82481c12e80a10cd619a406840a9a2ce028402d86bf0cd61b04334866d0d7a20bc8e587d304ba1e5c05580d08143036c05080a500b619ac36086690d7a06dc27182ea8143028433686bf0d8202ea050c0a9080604ac334866d09e602a409580a1026604e4336848b1b962d6a099c0ab1afe372c14140a18cda04cc6e580a116b504ce1fe8e38815304ac336802b026602a491c81399c9e373c14140a981521154238412b8d7e15c44c7856e81b7036c09586690cda10140888e248257187c09580051c3904ae710802b11f20f4c70d40db8c3e1afc481840501b638741f78015213215c206dc903080a00ac710866b0cda0f4c1668e1a81670f6401540ab8cda0362050c4c325d1021e056916880f30bac213405ba6c2428c35f866b0c8a192c36086690cda1af404380db01b202ac03c837706e202cc05082d70f2e016c07840ab815610d40d640db810e19a433689c7248e100c90380db06ee1c0c71240db8cd20bac52c930b1ac1021e35f86c10cda021c05dd2070175021e33680d90cd2021c35f86690cda029c886916d177a35fa043c7970dca06f203cc089010e1914325837706e201e40cf82d701671afc33586c10cd219b435e80d9016503463f78d748167068c050405780ae16d2033c6670a8a0602015c1630b9a2d3c0b185d30052019c2fb81750c120344015867902722d343cc81d105ea084c19180da80cf00a40598a370fe2019c0ba873b160d02ce0b185d3169a199409c8b990255019e0ba867901a204e40b185d3169a1e642bc8067005217d45fc818705ea084c1c64067954205d2015c1751542034401581750cf204e40b185d30f322d34059831f1fd600a45a485f500ce06540c382a32396241a0cac1630ba62d340598669184e110c0e3892c80cf058c2e9879905be2cc403386af030f0eec17a4067822a058c059831f1fd62d246308425041e0e1c0fe402b960e00a40158175146e20fc598402b816605d40b1866900ce00a45a4802b1a9a1a5c127418188ee2fd2068c1630ba604e45cc8b4d146e03445404165863a150405e413982ea04e429080b302c62a040b2931f0d5a25ea0b2c139146e058c59885d302ca2d341dd8aa10cf205ae3598e170922481441e820b0ea616b20b2c6af0a4202cc0b186691a0a202c18c81868273148405981630ba62d342bc8a3702ca1abc9a8880b16620c642a881eb0272266a0b2c1630ba62d3451b92630fc61bc40b185d3169a2c7462180288167058c2e987b9005205945a786090afa02cc598860315022d345cc8a370c760344490842903d505962e68162816702cc01440b78d3a3ed2059c16b0d861adc2f9816302ca174c0f280b3169a18ec2bd8b5515022c1c05b88810ed105960b18037097a1b0c35b86690ba607945a681e90c762c74133818102ca1ee20c0cb4d02c613a41d888a701b2071c78c416582c61b0c35b81e50be62d1c0b1803702ca04540b185d30f3200dc25e81691336063c31a417582c6174c3dc416b82c60b7c01b86c50c4e493c1c0416582c6205427489d882c72d4c0b2816282cf006c0854165830a4dbc5a981650cc62e64458804682cb05940198b4c82cb2d4c02388190b1a198c5cc8d4726de1a7a0b1cb4d064a045208ec0d91f6a135c78b409986c23f9a011c02900460474023881914c6026208ec11d029b017c0198242823b011c40c80af0046298c331814d015e008c00f81630506135408e41638002008c00f8b5b1666006c3cf414d8626285208ec00100be0b1c4d2879f167502be02f811d006602ba099c4d91281043e087869e823b209408e412b84821a7a08ec0af063e1c5416c801f023a0ffc0408e28823b02bc18f871526ce0b6400f913d023a226c683411d8c060c7c4ac8e28815f198c0118a63008e20640778243074a00d64a38373021d008e011805f008e206405782d9104a007c44d81850a7e1aac18f83ff07721c5449381a7011a00d403482ce815f024c33180af116e4d5444c9102815f209400f880f004706f405780228233198c60f869e815f) (ReplayFast.packedGroup 6 0x11c40d82750b1a17b4331803514a604d201ac03f0b1a00d432a8b2481ab0dcc3318a930bf605a41c4869e817f00fc1b98ab9008e18f40b740518bf6014406a80bf0cc62a4c5cb92e30b8e206c0d640bfa26219c4015839f0f5501462fd816700a22ccc1e783a30056470c2e78b3c80a302fc028877c82cf2d941cd8b72817f0b4401f80470876206440b85310fca416458f8877064e485c8d18adb0f5e063c227828f051605b4235832b00561b74222894d0c1501ee141804710321f9440d81bd03b607042fd8597074601ec5258d5b150501ee2fd8663035900fe01f827b0bf600fc38e804710320dcc331843b0d3e07cc35381db001606f417b8a7512162bcc69c8ac0807f059c11c819f007e11f42c681bd278e01ec1509044807f002c05f80471032198c4bf85fb007d02fe0cf8047103217f43f2858d037a076c2cb8399017e01ec18183a6817f14f427383ad017e236a0d6c399073e294c01592670015067e0d685fd037a076c02388190382198c0cf41ad837a076c0e08047103216342d0843d08ae2b3c9b5419f94961a7a0c7c79d08760624290857082e705fc705858481330f4434283bd098e1c8c04c409b84b2026c0ac40ab9c3e40da02cc0590d6e0c7415180aa80b31b9435c86ad0d5e0c741fb837d240e0162072c0e5025d05862768036825f14fc18e80bc824b1304015411d825a037a080c4770a56087a07bc603016a159c02293bc81bf1f5c042c6030315000e04284ed09d2037c2e98085076613b401584e9000607a434e919522ce04048be80b10239038609780f71d21037e2e983b0810b4db430f81ac801f0ae40078fc307aa3f1a007c3d707b23f02001c003001e024c34286ab07ee00bc14885750a7a06448fb400f800613b4417400381c20a940708685000600dc83f83f30bae226c683800f0091000e07080930d0a13b42748003094e226c36186c70e9609e434286ab011a0d2c8e5819f04b5000e06f8685010a02242538003024a15c41b5831f0fa1037e276870b0d0a037c3118570824b1aac30180ae81c3024c34286ab02e607240aa81c301c2219c40384a726da33d4274812508aa067c2b8930f062e0c1c3e88cf302c104960b981c903861a140aa80e1100e13a467a84a701261aac0e5834b033d038623781ad09d201fc0e481c302aa024c34286ab024a03840cf4125812613b40258015010207240e1841b22ce4654628807700fa3a2c008812509d2121c03f86850d561b140c791fd1bd20b8421341cb811a37bc9ba41c9839214fc12941c9839213b48e541c982e60dd20e1c6c3194506b6022936c834f0cf450d41a394ea002a09ac0930015016e02d81348173016c05c419f80b60efa0ccc05b0de5065602d90c08323016c3c740cb80b6032a0c7c05b15b9063602d87448317016c568418780b61f3a0c0c05b077105d602d83de82e3016c1c7416380b640ea09cc05b1ac504ce02d8c268207016c4f340e180b6318a06dc05b2495034602d91988177016c41540b580b641d2057c05b0d9102867c28f690a0a3e0a03dc47d0a7206f401e836480e3002c33188ef14a5002e03d8b3700e2036c0054071817601c408a80a1001600dc05784f116fe2c341078b67096e110c59140af8142002c05d853f063a00dc27481a90fa501c600585d300e202840158b77073e11143f5871b015e20045ac90af16cd02be050802b16ee01c400580af0b760a0c25d8b66815f01ec59b40a18bae002a03dc07b01a2002a03dc00b00f62dfc05d8a3d0142175c0578b23016a2a1c061c31f065d02d605486ef145102be02d800b00f6030c01580bb0f9e133c5b340a1947a002c03d8b7f017600a40508a87056203bc11d8b22814302bc59180a1161a0b1c005807b16fe1a8c32a883b05da2d9a057c05b001601ec5bf80bb1a0a110c5ac93cf0a421a8c22040a1947a002c03d8b7f00e220fc0144071a79e002e05d8b7d00162dfc057833d16ee002c11e8b7d00e219cc34a88190fca1112038c0bb00162dfc5be80af020602ec0058b7f16fa02bc19e8b7680172df405a800b16fa1b2c05d80471032205c40d87f920b200a403885f901c2028459183f106320abc6ec8801020703545bc40a196fa01c40708029008e20643f28db90ff2255c2118d0e80e300a45be8071026604e40818b250a5a028209cc13300522df4023881720b202d45bb8b37030a1ebc90b800d0ab617dc179413380522df402388190fca02d408a8133166e2534992818b00562d64898800c82672c8c038c07100522df401981330d660282099c05b055e2df4023881720b220643fc80bb063e00a46ec8603184e1b2c09993f5074d04ce02d80bb0c06309c5be86cb0266340c29683a6826700a45be86a30176035453183dc80e3016c0148b7d008e205c82c88190ff21f9405d807115520c641578d630be618046ec8ae5264a2b9c06a8acc80e302d455b8b7d008e205c82c921700e22df4571818502c62b92070c6cb02662dda05ac13901c215e45be800116fe19c405a85fb258903865be813901762de406a8b5917d603820b1c04710321f94158821682732ddc5be80010267286c05d412b873e44c401540bb822a02ec164812a817704cc05d823d03221a8c1818a26826702ec19d802a820b016c68240bb81762df4272810516ee06f418181db03820bf2082c1850255)))) (q (q (ReplayFast.packedGroup 6 0x413f805d0426022418b860303a6022c082834b08ce18b402c8c22811700a42fa82610dd902263018317031a002c3538133046a061400086af179200a4090857b047a237a022c17f008a0a7400b913701b5021e045842d03f50116019801702fe011404380a50365021e0448017010e01145578bb08113011400b808717620004301801702fe0224043809d008a0d34316802904620084309809f03b60ffc0d8409f8af6083204ec35306a218543164087811201140bf80170c060c5c871808719d606cc41b809c810f0c5c301809f04fe095c40884210066021a04fc31721c60224022817f002e180c0da91db013b027c0b9825903b6084c01480330c5a1e94000408b8c06173c1288c1100c90226022817f002e02b40da4087828a0732042c31f21c60d24557801d1c51011600b8087010a05fc30180450f4502163578084808b180c3168287014a05fc3098431136e0112043c0a508d611a4043819d02aa204412940858c060c5c08280b502ed005e00b838480eb01d4042808b013a03548bd800b07560224000409d802e022c03a831b0546180c5e487df23960302045c01706360a8c1d58603092e022c05791cb2285022e18d83c481131994032803b02de033c0e04059813a051a00bc01708064ef200bc5cf06360a8c3018059002e2eb47f68ce5036d005e02c86030546173c18d9043036e0a1c18d8081035633940d2809f02e6005c33b81df02f901662e780ed00b233948bd82e680b303b486786030546173c18d80590116022496d912f015e03dc0d7831b015e05c40a492a103be42b41164059a19e0c6c82182a30c0606b408e805905aa05c40cc8281254106b618d840f1006005c10c417b8af6084c17f41638ad200aa06ac1630756374c50b83330442433c06a909b02f6239a09dc00d005200cc98c81ad00ea06f40058ba5039100361ae800d027606f641c81fa827700a40199319000217d40b386a503a61ad43958269027606f2134c4bd285e045209dcd83019a3fcc083813b007506f601486a503a61a8438f81fb04d1059e0428029006600042fa931904f2110c13e811902ce06b40de8b350a5a0d6213ec27d038109e60199319005200042fa8085038209e40c7827d80ca0a0c0b7867b0a5a151c60a4279806600a400085f50af6070418f82af17e207ec13ac00b005209a403287cb0e3e19ec20587011082436c6eb85ee800300045c7411d8002047206fc00101bd054600081508423000410841218002048202ac00100a909a60008336837700040dd426780020ab2130c001129d097e000893484a300045ca424f80021fba126c0011a7d09260008c5684830004319423d80024c8211cc001182d08d60008c788463000461b41fb800207ea113c001176d087e00089c48437000410d421780021e42107c0010f2d080600087d683ff000468641fd800233f20f9c001280107ae000932883cb00045f941e3800243ba0ebc00117b1074e00093d083a3000444941cb800232fa0e4c00119d907060008b70837b00045fe41ad8002319a0cfc0011321063e0008b4082df0004596416d80022c5a0b4c00116c5059e0008bb2829b00045e6413980022bc2094c001160104660008c7482270004680410f800234b2046c00119bd01c60008c0e80cb00045ce405f80022b82023c001152100ee00089aa806b00045234025800229b2011c00113dd0086000929a803711f4005400180360004019941280031a4400080210036008c01280471032198c8f3869e804b069c531402380424f2c1d44021830a006e010801b068500860008021006a2e42010c0290076008c301801b000200d41618065037a0094126925f0042017c9bd847d025100968c68819006a00944f488ef0c8d01963018023031a00ec00d805fa31a206401a896911de046201dc0230c06463440d8317031a01c2012c03513ee198c99b40238bee006c01a8a0b0875006e00d88ef0016011c40d803a8037006c3568181008e208c39880230002044c01a84e300be00945c8405f806a2c9a012c035004a28a45454025806a2cea011c023004a002a01dc66314a5008e00d853f0045009600d8035000214fc08281390be60b0c33185270049008e08d8abe80370a0c000852d008e206401a82c30cc60192000c00105060534011801b155e011c40d86630126002c2f68a528037053402f868d00461aac34882d90036209444d81bd03d23ab43018bc9011a341c01d826912a630ca00dc001058e017a000c14d0046043c00d805f000200d45578b3b006a1a343cf89a4821f05b40b3855301de011c40c80350cc617b4296810e82cf017c023881b0d1a008c331816700160bec0a785ec82cf008c36c81bc8227059c0b4811302db090c02f41139492059c019811282d300cc0b3411382ce1b2c3488a1b02d2044c2a9888f053225ca0b4d18d1032044c3518663072e288a0b3c0351481044e14180350961035650b85390bbe05ec0e940bf951e002a042c059084901ee2498114806b0a9c01a80471036198c5bd800a806b00d40de831f010900d627c803480a3107c005403f9fe6002a01ac03f008e01ec40c80350d52195201ac03f008e01ec2a98035103100fe01f81130bb6011c40b905904ea014405f80d5006901460288113808e206c13a858d0cc617b40b386a90caa294c089800a82cf) (q (ReplayFast.packedGroup 6 0x36a408a405b804e017400f85d3232e018402d8115164e065c53e8b290aa228ca030c01f0bae00ac2e9800f232e1aac301831f1b322abc9b38feb0a42302c60684650015017600f85d7005601a4269800f00ba180c18f8feb001611dc353844c80bb007c2eb802b0006009c2e9848914c6016c14180970cce2c9c0428a8b0d5250a49e1401f803e009402e8243042e08c400f802500ba090c8cb8251000600042bc824f04f62efa02ec00f155e05a400f800f025a037c11380330002465c2d88250803f003c09680030632110c00f805d0c0600cc06f801d000207ac28380290042181c31081f5257a158a02ec00f000603ba013c027031e003c001801701de0182013c00f004e01744eb8061a2f6009202ec0270c06003c18f818b00162abc2eb802b00062ccc02e84770506179c014405d8ba62cea013c003232e003c2e985d7004e0b6402d917b00f2021c0df81e904520f0c59d8dc70fc61fb4378872f163629fc01482151a8a0d6c7d3823f05120b2c030826b13a2169c02e4087804e45ec2e98b3b004e016c8bd85d30786475c3038079037e371c3f186f11636142453f4079a32e2cf202dd31b001d009e007800301de0092007c079010e00ac007802500b6009c8cb800304a21764171814f003e2a6c10382110e4613bc93b8cd480f3022c043802b00f2003c8cb80030ba61d241418b11171607dc04c8b6a8117021c015800327960e7c044c7c10051021e007802700b6465c00185d50bae085c0f4825103a6000412782e30af2376c5df4079810a01e401585d70069021601a85d3148101e6001828300f212ec51d4079a32e290a036c39f0055016e00780a30049003e8bd800f0d5623340ca802726ce0c82007c0270486148400785d70052016c000400f8d1a1404013868d0d8e003c8cb82430bb21a745f681f103d2000c30f862109e20d7c0d8849d22ea006409b8afa801f1a348cb8723004e090c00188cd0c3e00ac0f485d9006e06c40749175009a012c8ca800f00fa0044926815b02460382013d197004e194c3468685004a0074128801711ee412c043402780da175c3bb802700da180c01283170bae00cc1e2810480db009c012801d094d009e019919700064d9c01486a500da094400085f500f2074c0428027047a273a042c399139d01e6001803300da0004014919704a202141cc933b00f102160eb85f50d4a273a03ccab322f601b4129807880db00a408a91970bae1c8c001917b036200ac3528033050613840ab806d01120ef459a8b6b010a267a044c6a5167a2e2c4d380858cca17d429789c9238d01b67c9869d1f3501a6001828280b7093c9a14025804a016c3ac8069221a41fa034c2e100b70094342806925d6140402d861f006e1a740749207084d01a601285d7004a1a141ca80250d0a226c034808921aa428c036829f1be901b60369197004a1a7404490d500d21a1404285d308fa14e424f817501161e54236408b863a10441c0408980d2009404286850ba6465c355806d08fa14e424f8175032a03a42df4069804a021403485d3000601f44ee840d180e0ec4251853b0d3a454421340858d0a1aac05c851e80db000c2784069804a175c4178069239600942c0815480d300943428c310026175c0254025a32e000c03486010baa2524036806900661754015814f003e07c48cb8251000600941ce8151049a3f442cf8fa4804b007c1288025029a07dc391824909de49dc7f3406da32e09440348033029e076c28182050baa007c0f8800302a2093493b84ef1fa501a68cb825100024c642fd806d049e005c034803502da05bc0c786a90eb901b600085fb232e09442bc8003050605bc296845c80d3000c3558a63084a074a02ecfa91d6208cc7d84045a2ee00aa001c045003e14040018093001600a402286070816061400084ff0ff61d1c02cc23d1b71011600181852262307200ec603062e016400e8029006601141a58aaf00ba094c12d405d862e180c95881050a421abc55780010bea19940ed80690cbe194c15b805d07320e7c015826701961022034c3170109011600e80890646005c01980210002199409d800d037a046429693451669007601480330d4a008400b83170c06016400e825505120224034401d80b20224191801703b6011400e8029006600843528023062e1abc3018393032221d2035c4630055011600b83230112076c014803303e600840118059062e180c1c98045060a01b2022c017064602240ed8029006607cc010802300b20114188808b00d62b1a011c001257a178c011408b80660ad40f6406d805200cc000857b004202240ed8059062e428408381fb04ea002c0fd806d039501a695e8a6300d102161f090a08047008c5ad405980b209140148307062e01140198001010a057c0ac85410a76033400581d502d1021601980210112074c00b80332632016414480290d4a01a61919071031d016601486a5011201640158033000200842bd806903a60e7c46f4069810a01a40054085806600040448029042613ec0f18f0880472ccc3ee802280d30c1c29d8abe80bb15ec2fa86a50fe901660198223062e0114301805900ba091c0f680390135017602c8223060e022418b860304ba01a402e8084810f0b8c0a8808e810b180c18b825d00d600cc0008087005101761a5808480b3173c12880332632) (ReplayFast.packedGroup 6 0x9c014807b0036002c1fc8107019a018c03280470076013c04381fe804f003c0198085010e086c95e88ef00ca05a41418111004e15140804027804e00cc0428a63257a003c03288ef24e61be40b4801700d2020c53280290002093c74b408581b200cc042820f14c623bc27981111e2a36041208b85043d02160c4803314c64af400788ef0109009e007818f006602c4013808d001e00340238065257a23bc53186a30d3e1dec057816e81630a0c53192bd11de00ec0c98084806705a495e8032815f28a401a4033801e00ca056c03b0cb20714056408d86320232044c1dd001e0222046c6af243601ba03bc0370d3a092c03b92070336459c8ca804d248e20bc02585c106fe01f41c080130022353418a80eb044a24cc00c898d249a05e2044c02903e607ba038c01f01120002033c6a7043601ec0684061849e424a02ec1bf262220d449d893907d100f630481fc8067003402380650a6223bc05786430f6a196437c88290eca06140198001007a14fc033816f005207fc306939105f2101c02e4033830a0004019818f0012093c030403380660c9c033816e804f01c4096802680e3063c041853f0d4e150495e80b7001e01c4043808d01622c9411c810081630c9c032408d81620192038c541257a02dc043808300e22ccc04683270163148437a8637016102de007853f0182020a058d06d0051021e0078a1b00dd021603282830382044431a406f80de019c221406f80ce00040438a630222070411e81691b921edc37c912b0069019e052853f0002008c08584bd00ce0214037865f001501be042853f06320c3485093f304fe004c3f9806f02be06843e44067838200a42058527000215ec332831900ce446c15587cb0e020bfc10980c8810f008c023405180a2374a031c12d003e1fac3838055027d0176083808680a305ec014400981ca0024028806300ba03940048185041e00dc05881e91e36083c1d881c7016d018e072800900a21ae48b691670ae101460b0820e8013033429e824b030a005c0008051143206a418e925702ba12f40c3857119ee12a432b8ab50176060c0044051a262092c08b81850496005c0f4824f000204ac023821700a2165c3f587ed0e321cbc1258185000204ac00b821703f200a4065806308b608fc2f28eb480a3033430886070496003c03281c1030a0004014857b0a7a4a44174801b00a1032e125803a818f3d5c07c8f9480a301ec02840c3807601540c98d54818307940878543022502e62a3809318bd02d60c28001025608f201ec033031e008c05a803d08be011c00f803b001e0614235846908de01940008055239a01b41fd87a90e56050409e820f020e074401f81c1021215240b783351dc500f6019818f0046015405c853d12d6259c2b882630382003c0c28065000204ac01e836f1dc63b742a483b5092a00fc817830100a100f6768803d049e3aba05cc0550172098c12f40b982d202bc00f88ef0ae612f41078b85038102d60118047007606240c28001016a15c42b980790a7a12f40b4823d247e1edc37e845b081600a205ac1850002008c02a80af003e23bc22f846b00da458a057c6a30d4e04d40324033804600cc023801f0076003c0c2806500021a8c063872f015b08ac01a403380661a8c052c00f00c900ce011804700760a0c0c988ef26561dec019402b87a600aa051c4610055027e1eb802a813b136c015409b87aa00aa04cc4cf0055025e1de802a8127131c015408b89f61062005c4a50015021e251800a810b046c00540838a76002a03dc539001501e629b800a80d31ab400540678cf60e42030c5fb01c501760e7801680b7062406e40598ba6069a02bc00f12ed008e007800d801a005c0c7806502de180c04193190d4623bc011869f0ef6015c0058059031a01ec100405981064c6403286a3002e23bc34f883b031e0c9c141851d0381015e4778065002e020c98c818f064e4cb40e0402380461ab4293800a804708bc00f81810046298a019c7410069009e010800f143600ea012c22f006a093c11d4023808e003c0c08166803b003c0a5400d80521a940198001263217d42bd8025003e1964380801d0426003417f800a801b005c012800f003e00cc0008029263217d435286590df2063c3018317031a003402c401d801e005c98c86a5000217d400f86a10e0e190c01d857b031e0194301801d062e0c3c185810705560abc0b6867d06521dbc136802700161b6c0c680230506076c95386e2804f003c03283170d5e1b9c23b8283179205a2012c017031e003c0328603003a0c5c3578103050600340b483010b8a002c012830f0616041c1578a7102d9009600e83010b8a002c0078017031e0c5c3578603020600340b480f5050600a401980010af601941099035004a05b433e832900ce33a4155810704e5009600e83010b8a002c0078017031e0c5c3578603020600340b48283005200cc000857b00ca47ac0838056803f14d401d400f801e009400f85d30bd9003e00f85d70186003a012c01f0bae1a140078003004e009422183a0804f000c141805d003e175c2e98027001e465c02d8aaf16ba00ac08a834516bd016e013805b0d52007c2eb802b0ba601a408f806080d3007c2e98069004e175c015835d1516045433f84e10e821e043948cc680d31994013805b0d52007c2eb802b00c3))) (q (ReplayFast.packedGroup 6 0x2d7c1d1809d0d4617ec1e0400780361a8c00b8aa10cf20014003832702d5001e0068521020a2c7c2648525000d004e4d6800780d2001a002c00b000a008401d40058036003408a8047013a0014014400d80360044006400580a600e2000c0010009004601b80048013008c002c00f0042006c0028055009a012c03f807d0026004410180f10b8600fc169400581220012003c08300c1001601080090032002c0078005131e001c9039121214e004c00a82050036443403f807d010201641ff83c9003e24ec7db802b1f6900660059207005e07a4372831f059d002600c8005003a013c01e8021248a472c8ca9361009a4484417804b131e009404a807f00fa0044003925b001e002c103893301a6016404789b1004e01040518f8902f209bc1058009045e0a5200fc08f000a009c15f82c5085e018a00ec01b003213c4002401980420014019801d003e09dc132805700320fd40474019a396412c07386df003205546df401f800a00cc00e80d900ae007a013d0090056402a00ec00500ae263c8b3917c800b45b4010800b000e006c002803102a600d400e8043005a016c49d805f0652259c13883b12012405c032809f079a404200ec01b000a001c00d803102a600d4021802d003a002c49d805f046e0ca401390db23ca20ec5458a8d0fca15e402240359f76027c0598fb721fe3ed2013c549004d00c600d802122da001c01a803100d500d60058049006a0012024c02f03ce07b201ad1cb038612ca018c0b3013e029c88380490a9e4042016c02d00a200d2016c05b172e016c524802d006201fc00d803500aa378410240318062081c021c055006900c602d8a49005b023c0fb805b006a015458c4005800a45b400380e901660172002c02100b6002c00d803500aa01ac7fc80670c3e00141548007203a10fc021802b202e0874018848103ce01640f68f97201a1eb4016406b803618ac00380a7220e012480b801500561282033c01b001645b4003862d0c060acc7dd806b262100fe157803e80bb40642ac8282801b0034142400980120172000c3e7000101960048bf680c72bd400040619b32000202fc009037d016e83f800080b3002436b405789da000202ac689000101463438000809f13ac000404780122cca01fc00906ad00f600481b08077002459e403980122cea01bc69d000100d61988000806713a4000402980122cd2013c0790ad9001e08a80071f2a009c81380fd01fe3d5c3e68f2c804f1014003919500960134796801100fa03c406340078002388c0149167000e13b40134007801200048b38a51236248c40bf85d1000d00a68c381b922ce3cb47ab80fb080a409a013c001204e1ccc0138f2d23263d5c07e91871f29009e07f80fb1f2a06e47ab402598a2465405f402380120b8200fcc51131e01340258f291e5a020400a802b07923caa00ec6790cf62db2004c0010bae000401b869d0002007400f80d9006e13c40048c511e5249144c78f2b00563cb200fc001003a00dc09784f0803b000401b84eb18a2000401b84eb003a1aec03b8001003a00dc8b784eb232a11ca00ec001006e491c34e801d04960e041c58378803b00042a0831d006e13ac05e400d8002175c00085d3232a03cc0008c510812150437f801f006e14f40d8807b22da094c026807d01022514062810d001a00740f4899f249a026477d80a101f23d1a006c00103d200dc0d8893102620032010c5cd0001003600688ec803f1b1c197401d98a638ec04d8e908037175c000400d8142016c0558fcf0a0a3dd2005c5d30003008c005818f000206140078065003a0034010802700f6006c039801f001623bc0e0828300aa01ac01980c310ca35aa010c5d50001007600e8001001e25dc2ea8185018200842ff805f033e04e433d80b901261f6c3a885c9007a0942010c00f0bfe04a200ec01d014a003c00081850182094493c8028803b1724000400d800201640134001801a149c052800d03820074037802100720004332878302dd007601180470002199400f8021014a00e435180ac801b0084013801d001a00940378039001e0004332827c804b006c8228953028600fa006c00d014a000433286a3003e1a7c3ec80a500760a0c0e08833022900760118217003a149c3538025000100760068035004601bc0528283000201b410b866500d6007201ac023042e003c10d802700360034000803520660e64030800d04f500d610b800f0436000400f802580da018200bc5fb002d003601c800f006a01940068025008d00d60b7802300de007c10b8001016a011c04480348073002c0c7403380d6058a012c0250051007600f86a302c606ec8b1400b8016173c00e8165004d007600e800100da01c200ec5c90015005e03689ce8017005c0058027006600741f1803900b2035a00ec00b004e175400e860104120f2c019800f00ce061412887e10382025c3fe8047003e17fc141805500d635940ec8064806700cc0058027009e078400585d518a1013e0058185125d00f604b84b88067009c007800b030a167c05f80c121fa015c045932300aa00a42058ef28017002c0138075042d002e005802700ea093c0078251000215e42c987e30dd600d4130842b02d9002e0138075042e093c00085d90052009c03a800f04a215e42c987e30de2002c17f835500a200f2005c7e30de2) (q (ReplayFast.packedGroup 3 0xa0c003800b1516180c000400380260a0c00185a30012001c0058b9115424d84803861f18a21cf48028fff00564002009c00d000e002c5ae800f17222dac550812702290026006800700162d7408a84c516d5001e006800f0042006c0038b65172e0e8c0048115013a004c3db86f90705004e006800f16ca48fc894801280130034007800716ca0e8c00280171525001e0068021000a001c0048a8316be00549314009800e006c0048115004200141d1809d002e2a342bc86791542490408a80050fc61fac82c871b0da648fc8948323064e25fc0d18a7c802f44ac00ac73f0151001e006801b0042001c5cf800d022a) (ReplayFast.packedGroup 1 0xd001e002c00d80011472290452486a31476049423a8c0880030004003800b00422e2a000c01100360014001828d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36279 : (runProg 6 (evenMask 217) (s36279,get4 s36279 0) p36279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s36279 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3809,Z7714,(R u1 Z12 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5030,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1862 68),Z5522,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6468,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4287 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5196 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5668 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),(R Z6907 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4774 u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨Z2304,(R Z5816 u107 107),Z2304,Z2304⟩,⟨Z3388,(R Z7058 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z742 71),Z4923,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1658 u128 128),(R (R Z5397 u26 26) u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2535 121),Z6155,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z7401 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R Z7753 u28 28),(R u65 Z33 65)⟩,⟨Z1051,Z5056,Z1051,Z1051⟩,⟨(R u38 Z1928 38),Z5564,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6550 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4435 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5222,Z1222,Z1222⟩,⟨Z2185,Z5691,Z2185,Z2185⟩,⟨Z3124,Z6935,Z3124,Z3124⟩⟩,⟨⟨Z644,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z644,Z644⟩,⟨(R Z1547 u90 90),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2348,(R Z5839 u117 117),Z2348,Z2348⟩,⟨Z3451,Z7102,Z3451,Z3451⟩⟩,⟨⟨Z788,(R (R Z4944 u26 26) u90 90),Z788,Z788⟩,⟨Z1726,Z5423,Z1726,Z1726⟩,⟨Z2611,Z6248,Z2611,Z2611⟩,⟨Z3672,(R Z7483 u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),Z5590,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6644 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4607 u107 107) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z5246,Z1359,Z1359⟩,⟨Z2244,(R Z5760 u107 107),Z2244,Z2244⟩,⟨(R u126 Z3206 126),Z6976,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4837 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1589,(R (R Z5350 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u126 Z2393 126),Z5906,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3510,Z7198,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z825 1),Z4979,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5452,Z1788,Z1788⟩,⟨Z2651,(R Z6311 u28 28),Z2651,Z2651⟩,⟨Z3719,Z7539,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4191 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5130 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z5626,Z2035,Z2035⟩,⟨(R u121 Z2964 121),Z6887,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z499,(R Z4734 u76 76),Z499,Z499⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5283 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2260,(R Z5789 u107 107),Z2260,Z2260⟩,⟨(R (R Z3261 u111 111) u128 128),Z7005,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z703,(R (R Z4871 u76 76) u107 107),Z703,Z703⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R Z6062 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3578,Z7274,Z3578,Z3578⟩⟩,⟨⟨(R Z889 u26 26),Z5000,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1844 u4 4) u52 52),Z5489,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2731,Z6380,Z2731,Z2731⟩,⟨Z3773,(R (R Z7594 u28 28) u111 111),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R Z7733 u28 28),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),Z5035,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1873 38),Z5531,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2836,(R Z6484 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4295 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5201 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2136,(R Z5674 u107 107),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z609,(R Z4782 u76 76),Z609,Z609⟩,⟨Z1490,(R (R Z5317 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2316,Z5821,Z2316,Z2316⟩,⟨Z3424,Z7064,Z3424,Z3424⟩⟩,⟨⟨Z758,(R Z4928 u107 107),Z758,Z758⟩,⟨(R u65 Z1689 65),(R (R Z5402 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7434 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7763 u28 28) u111 111),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R (R Z5064 u84 84) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u38 Z1933 38),(R Z5568 u117 117),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 Z2920 120),(R (R Z6558 u28 28) u111 111),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4467,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1229 u84 84),Z5227,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2194,Z5697,Z2194,Z2194⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6940,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z650,(R Z4800 u76 76),Z650,Z650⟩,⟨Z1560,(R (R Z5335 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u62 Z2358 62),(R Z5848 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R Z7129 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z800,(R (R (R Z4948 u26 26) u90 90) u117 117),Z800,Z800⟩,⟨Z1746,Z5430,Z1746,Z1746⟩,⟨Z2633,Z6264,Z2633,Z2633⟩,⟨Z3679,Z7505,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1110,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z5594 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z6661 u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1368,(R Z5254 u117 117),Z1368,Z1368⟩,⟨Z2248,Z5766,Z2248,Z2248⟩,⟨(R (R u126 Z3210 126) u128 128),Z6981,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z682,(R Z4843 u76 76),Z682,Z682⟩,⟨Z1594,(R (R Z5355 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2413,Z6029,Z2413,Z2413⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u67 67),Z5468,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6328,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3737,Z7548,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z287,Z4223,Z287,Z287⟩,⟨(R u7 Z1141 7),(R Z5150 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2064 120),Z5637,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z515,(R (R Z4742 u76 76) u107 107),Z515,Z515⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5288 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2280,(R Z5796 u107 107),Z2280,Z2280⟩,⟨Z3322,Z7017,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R Z4884 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1633,Z1633⟩,⟨Z2495,Z6080,Z2495,Z2495⟩,⟨Z3593,Z7293,Z3593,Z3593⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5015,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1849,Z5497,Z1849,Z1849⟩,⟨Z2740,Z6404,Z2740,Z2740⟩,⟨Z3780,Z7623,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5040,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z1897,(R Z5551 u107 107),Z1897,Z1897⟩,⟨(R u120 Z2857 120),Z6512,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4307 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R (R Z5206 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2161,(R Z5679 u107 107),Z2161,Z2161⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z625,(R (R (R Z4786 u26 26) u76 76) u90 90),Z625,Z625⟩,⟨Z1498,(R (R Z5321 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2321,Z5826,Z2321,Z2321⟩,⟨Z3430,Z7075,Z3430,Z3430⟩⟩,⟨⟨Z773,Z4935,Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5407 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),Z6212,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3653,(R Z7445 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,Z7804,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1077,Z1077⟩,⟨(R u38 Z1940 38),Z5576,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2936 57),Z6580,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,Z4491,Z387,Z387⟩,⟨(R u121 Z1276 121),Z5234,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z5704 u117 117),Z2204,Z2204⟩,⟨(R u62 Z3181 62),Z6952,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z654,(R Z4818 u76 76),Z654,Z654⟩,⟨Z1579,(R (R Z5340 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5858 u117 117),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3489,Z7146,Z3489,Z3489⟩⟩,⟨⟨(R Z807 u76 76),Z4959,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1759 u102 102),(R Z5439 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2638 u52 52),Z6280,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3707,Z7515,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4059 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5107 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z5611,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6678 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4647,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1376,(R Z5273 u117 117),Z1376,Z1376⟩,⟨Z2252,Z5772,Z2252,Z2252⟩,⟨(R Z3232 u64 64),(R Z6993 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z687,(R (R Z4859 u76 76) u107 107),Z687,Z687⟩,⟨Z1600,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1600,Z1600⟩,⟨Z2427,Z6036,Z2427,Z2427⟩,⟨Z3531,Z7244,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),Z4990,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5475 u107 107),Z1818,Z1818⟩,⟨(R u116 Z2700 116),(R Z6338 u111 111),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3754,Z7570,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4263 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u102 102),Z5646,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4747 u76 76) u117 117),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1461,Z5296,Z1461,Z1461⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5802 u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3337,Z7023,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4899 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1640,Z1640⟩,⟨(R (R Z2504 u111 111) u128 128),Z6108,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3609,Z7302,Z3609,Z3609⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5020,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1853 68),Z5502,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2745,Z6424,Z2745,Z2745⟩,⟨Z3786,(R Z7651 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3859,(R (R Z7745 u28 28) u111 111),(R u65 Z29 65)⟩,⟨Z1044,(R Z5047 u117 117),Z1044,Z1044⟩,⟨(R (R Z1922 u102 102) u117 117),Z5559,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6536 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4392,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),Z5214,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2167,Z5685,Z2167,Z2167⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6929 u111 111),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z4791 u26 26) u76 76) u90 90),Z632,Z632⟩,⟨(R u126 Z1536 126),(R (R Z5326 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u111 111),Z5831,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3441,Z7087,Z3441,Z3441⟩⟩,⟨⟨Z779,(R (R Z4939 u26 26) u90 90),Z779,Z779⟩,⟨Z1712,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1712,Z1712⟩,⟨(R u116 Z2589 116),Z6232,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R (R Z7450 u28 28) u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7837 u111 111),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1950 38),(R Z5583 u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z2942 57),Z6614,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z5240,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2210,(R Z5755 u107 107),Z2210,Z2210⟩,⟨(R u126 Z3198 126),(R Z6968 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z667,(R (R Z4829 u76 76) u107 107),Z667,Z667⟩,⟨Z1583,(R (R Z5345 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u126 Z2380 126),Z5868,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7167 u111 111),Z3503,Z3503⟩⟩,⟨⟨Z811,Z4967,Z811,Z811⟩,⟨(R Z1764 u102 102),Z5446,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2645 116),Z6300,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3713,(R Z7526 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4119,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R Z5120 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R Z5619 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z6708 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4679 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1391,(R Z5278 u107 107),Z1391,Z1391⟩,⟨Z2256,Z5781,Z2256,Z2256⟩,⟨Z3255,(R Z6997 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z699,(R (R Z4864 u76 76) u117 117),Z699,Z699⟩,⟨Z1604,(R (R Z5374 u26 26) u90 90),Z1604,Z1604⟩,⟨Z2459,Z6048,Z2459,Z2459⟩,⟨Z3550,(R Z7253 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z856 65),Z4995,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5483,Z1829,Z1829⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6360,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3759,(R Z7590 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z4275 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5176 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,(R (R Z4761 u76 76) u84 84),Z547,Z547⟩,⟨(R Z1471 u30 30),Z5302,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2294 u76 76),(R (R Z5807 u107 107) u117 117),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,(R Z7035 u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4908 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1654 u128 128),(R (R Z5392 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2509 57),(R Z6130 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩,⟨⟨Z938,(R (R Z5025 u107 107) u117 117),Z938,Z938⟩,⟨(R u116 Z1858 116),Z5513,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u62 Z2781 62),Z6448,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3803,(R Z7693 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7719,(R u1 Z13 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z5031,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5526,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6472,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4288 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5198 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5670,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z6911,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4775 u76 76) u107 107),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1484,(R (R Z5313 u26 26) u90 90),Z1484,Z1484⟩,⟨Z2308,Z5817,Z2308,Z2308⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z745 71),Z4924,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R (R Z5398 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6160 u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7405,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3864,(R Z7754 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1054,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1054,Z1054⟩,⟨(R u38 Z1929 38),Z5565,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u120 Z2914 120),(R Z6552 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4439,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1223 120),Z5223,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,Z5692,Z2186,Z2186⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z646,(R (R (R Z4797 u26 26) u76 76) u90 90),Z646,Z646⟩,⟨Z1553,(R (R Z5332 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z5841,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,Z7103,Z3452,Z3452⟩⟩,⟨⟨Z794,(R (R Z4945 u26 26) u90 90),Z794,Z794⟩,⟨(R u38 Z1729 38),Z5426,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2613,Z6252,Z2613,Z2613⟩,⟨Z3674,Z7485,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5591,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),Z6652,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4619 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5248,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2245,Z5761,Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z6977,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R Z4839 u76 76),Z679,Z679⟩,⟨Z1590,(R (R Z5351 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2402,Z5918,Z2402,Z2402⟩,⟨Z3512,Z7203,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),Z4981,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1790,Z5453,Z1790,Z1790⟩,⟨Z2656,Z6316,Z2656,Z2656⟩,⟨Z3722,Z7541,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4192 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1135 7),(R Z5131 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2041 38),Z5631,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6888,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z503,(R (R (R Z4735 u26 26) u76 76) u90 90),Z503,Z503⟩,⟨(R (R Z1442 u84 84) u90 90),Z5285,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2261,(R Z5790 u107 107),Z2261,Z2261⟩,⟨Z3318,(R Z7006 u111 111),Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R Z4874 u76 76) u107 107),Z704,Z704⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5380 u26 26) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6068,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,Z7279,Z3579,Z3579⟩⟩,⟨⟨Z897,Z5001,Z897,Z897⟩,⟨Z1846,Z5492,Z1846,Z1846⟩,⟨Z2732,Z6386,Z2732,Z2732⟩,⟨Z3775,(R Z7596 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨Z971,Z5036,Z971,Z971⟩,⟨(R u38 Z1879 38),Z5545,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2848 u56 56),Z6492,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R (R Z5202 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2151,(R Z5675 u107 107),Z2151,Z2151⟩,⟨(R u121 Z3055 121),(R Z6922 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z620,(R Z4783 u76 76),Z620,Z620⟩,⟨Z1495,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1495,Z1495⟩,⟨Z2318,Z5822,Z2318,Z2318⟩,⟨Z3425,Z7068,Z3425,Z3425⟩⟩,⟨⟨Z764,Z4929,Z764,Z764⟩,⟨(R u65 Z1692 65),(R (R Z5403 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),(R Z6194 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z7436,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R Z7765 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1074 u117 117),(R Z5065 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1934 38),Z5570,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4476,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨Z2196,(R Z5698 u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6941,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z651,(R Z4801 u76 76),Z651,Z651⟩,⟨Z1566,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1566,Z1566⟩,⟨(R u62 Z2360 62),(R Z5849 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R Z7130 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z804,(R (R Z4950 u26 26) u90 90),Z804,Z804⟩,⟨Z1752,Z5431,Z1752,Z1752⟩,⟨(R Z2634 u52 52),Z6268,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3689,Z7506,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4011 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1112,(R Z5090 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z5596,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6664 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨Z1372,(R Z5268 u107 107),Z1372,Z1372⟩,⟨Z2249,Z5767,Z2249,Z2249⟩,⟨Z3211,(R Z6982 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z684,(R Z4844 u76 76),Z684,Z684⟩,⟨Z1595,(R (R Z5356 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2415,Z6030,Z2415,Z2415⟩,⟨Z3524,Z7221,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z4986,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5469 u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u116 Z2695 116),Z6330,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3738,Z7557,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z290,Z4224,Z290,Z290⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2073 120),Z5638,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z518,(R Z4743 u76 76),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5290,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2282,(R (R Z5798 u107 107) u117 117),Z2282,Z2282⟩,⟨Z3325,Z7018,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4885 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1635,Z1635⟩,⟨Z2498,Z6081,Z2498,Z2498⟩,⟨Z3594,(R Z7297 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R Z913 u84 84),Z5016,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1850 116),Z5498,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2741,Z6408,Z2741,Z2741⟩,⟨Z3782,(R Z7633 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨Z1023,Z5041,Z1023,Z1023⟩,⟨Z1908,(R Z5552 u107 107),Z1908,Z1908⟩,⟨(R u120 Z2859 120),Z6516,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4308 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5207 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2162,Z5680,Z2162,Z2162⟩,⟨(R (R Z3092 u52 52) u64 64),Z6926,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z628,(R (R (R Z4787 u26 26) u76 76) u90 90),Z628,Z628⟩,⟨Z1499,(R (R Z5322 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2326,Z5827,Z2326,Z2326⟩,⟨Z3434,Z7077,Z3434,Z3434⟩⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨(R u65 Z1700 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),Z6216,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3654,(R Z7446 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7808,(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1079,Z1079⟩,⟨(R u38 Z1945 38),(R Z5577 u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2938 57),Z6584,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4555 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5235,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,Z5707,Z2206,Z2206⟩,⟨(R u62 Z3191 62),Z6955,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z657,(R Z4825 u76 76),Z657,Z657⟩,⟨Z1580,(R (R Z5342 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u62 Z2367 62),(R Z5859 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3491,Z7147,Z3491,Z3491⟩⟩,⟨⟨Z808,Z4960,Z808,Z808⟩,⟨(R Z1760 u102 102),Z5441,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2640 116),(R Z6284 u111 111),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4087 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5110 u84 84),Z1123,Z1123⟩,⟨(R u71 Z2010 71),(R Z5613 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z6680 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4651,Z473,Z473⟩,⟨Z1388,Z5275,Z1388,Z1388⟩,⟨Z2253,Z5773,Z2253,Z2253⟩,⟨(R Z3233 u64 64),(R Z6994 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z689,(R Z4861 u76 76),Z689,Z689⟩,⟨Z1601,(R (R Z5361 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2454,Z6040,Z2454,Z2454⟩,⟨Z3534,(R Z7249 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),Z4992,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5476 u107 107),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6340 u111 111),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3756,Z7574,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z4267 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5649 u117 117),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4749 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1464,Z5297,Z1464,Z1464⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5803 u107 107) u117 117),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3339,(R Z7024 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4904 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1644,Z1644⟩,⟨(R (R Z2505 u111 111) u128 128),Z6112,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3610,Z7303,Z3610,Z3610⟩⟩,⟨⟨Z917,(R Z5021 u107 107),Z917,Z917⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5505 u117 117),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2772,Z6428,Z2772,Z2772⟩,⟨Z3787,Z7661,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3860,(R Z7749 u28 28),(R u65 Z30 65)⟩,⟨Z1046,Z5050,Z1046,Z1046⟩,⟨(R Z1923 u117 117),Z5560,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2907 120),(R Z6538 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4393,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5216,Z1210,Z1210⟩,⟨Z2171,Z5687,Z2171,Z2171⟩,⟨(R u116 Z3106 116),Z6931,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z635,(R (R (R Z4792 u26 26) u76 76) u90 90),Z635,Z635⟩,⟨(R u126 Z1541 126),(R (R Z5327 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u111 111),(R Z5833 u117 117),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨Z780,(R (R Z4940 u26 26) u90 90),Z780,Z780⟩,⟨(R u38 Z1717 38),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u116 Z2590 116),Z6236,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3666,Z7470,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,Z7839,(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z6632,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2212,(R Z5756 u107 107),Z2212,Z2212⟩,⟨(R u126 Z3199 126),(R Z6972 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4831 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1585,(R (R Z5346 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u126 Z2384 126),(R Z5871 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,(R Z7178 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z4971,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u116 Z2646 116),Z6304,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3715,(R Z7527 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z5125 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z5623 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4716 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1392,(R Z5279 u107 107),Z1392,Z1392⟩,⟨Z2257,(R Z5784 u117 117),Z2257,Z2257⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7000 u28 28),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z700,(R Z4866 u76 76),Z700,Z700⟩,⟨Z1605,(R (R Z5375 u26 26) u90 90),Z1605,Z1605⟩,⟨Z2461,Z6052,Z2461,Z2461⟩,⟨Z3572,(R (R Z7254 u28 28) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z864,Z4996,Z864,Z864⟩,⟨(R Z1839 u52 52),Z5486,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2722,(R Z6363 u28 28),Z2722,Z2722⟩,⟨Z3760,(R Z7591 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5665,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6902,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z550,(R (R (R Z4768 u26 26) u76 76) u90 90),Z550,Z550⟩,⟨(R Z1472 u30 30),(R Z5303 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z5809 u107 107),Z2295,Z2295⟩,⟨Z3384,Z7039,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R Z4909 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1655 u128 128),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u57 Z2512 57),(R Z6132 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7357 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z940,(R Z5027 u107 107),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z5517 u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6452,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3805,(R (R Z7694 u28 28) u111 111),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3824,Z7723,(R u1 Z14 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5032 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5528 u117 117),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u126 Z2816 126),Z6476,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4291 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5671,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6913,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4777 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1485,(R (R Z5314 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2310,Z5818,Z2310,Z2310⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),Z4925,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6168,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7408 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7755 u28 28),Z35⟩,⟨Z1070,(R Z5059 u84 84),Z1070,Z1070⟩,⟨(R u38 Z1930 38),Z5566,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6554 u28 28),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4443,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u120 Z1224 120),Z5225,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2187,(R Z5694 u117 117),Z2187,Z2187⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6938,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z647,(R (R (R Z4798 u26 26) u76 76) u90 90),Z647,Z647⟩,⟨Z1554,(R (R Z5333 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z5845,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3454,Z7114,Z3454,Z3454⟩⟩,⟨⟨Z798,(R (R Z4946 u26 26) u90 90),Z798,Z798⟩,⟨(R u38 Z1730 38),(R Z5427 u117 117),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2629,(R Z6256 u28 28),Z2629,Z2629⟩,⟨Z3675,Z7489,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z3979 u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1105,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),Z6656,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5249 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2246,Z5762,Z2246,Z2246⟩,⟨(R u126 Z3208 126),Z6978,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z680,(R (R Z4840 u76 76) u107 107),Z680,Z680⟩,⟨Z1591,(R (R Z5353 u26 26) u90 90),Z1591,Z1591⟩,⟨Z2404,Z5930,Z2404,Z2404⟩,⟨Z3515,Z7209,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z828 1),(R Z4982 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨Z2658,Z6321,Z2658,Z2658⟩,⟨Z3733,Z7542,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z268,Z4197,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5132 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z5634 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6889,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z509,(R Z4739 u76 76),Z509,Z509⟩,⟨(R (R Z1443 u76 76) u90 90),Z5286,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2262,(R (R Z5792 u107 107) u117 117),Z2262,Z2262⟩,⟨Z3319,Z7012,Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4877 u76 76),Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5381 u26 26) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2480 u64 64),Z6073,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,Z7283,Z3589,Z3589⟩⟩,⟨⟨Z909,Z5013,Z909,Z909⟩,⟨(R u116 Z1847 116),Z5494,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2735,(R Z6392 u111 111),Z2735,Z2735⟩,⟨Z3776,Z7608,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R Z7737 u28 28),(R u1 Z18 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5037,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z1885,Z5546,Z1885,Z1885⟩,⟨(R Z2850 u56 56),Z6500,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1193,(R (R Z5203 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2157,(R (R Z5676 u107 107) u117 117),Z2157,Z2157⟩,⟨(R u121 Z3057 121),Z6923,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z621,(R (R (R Z4784 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨Z1496,(R (R Z5319 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨Z3427,(R Z7072 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z770,Z4930,Z770,Z770⟩,⟨(R u65 Z1694 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3649,Z7439,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R (R Z7767 u28 28) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1075 u117 117),(R Z5067 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u38 Z1936 38),Z5571,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6572,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4483,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5230,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5701,Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6942,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z652,(R Z4812 u76 76),Z652,Z652⟩,⟨Z1568,(R (R Z5338 u26 26) u90 90),Z1568,Z1568⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5852,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3469,(R Z7132 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4951 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1753,Z5435,Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z6272,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3691,Z7508,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4036 u76 76) u117 117),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1113,(R Z5100 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1996 7),Z5597,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,(R Z4633 u117 117),Z440,Z440⟩,⟨Z1373,Z5269,Z1373,Z1373⟩,⟨Z2250,Z5768,Z2250,Z2250⟩,⟨Z3229,Z6986,Z3229,Z3229⟩⟩,⟨⟨Z685,(R (R Z4845 u76 76) u117 117),Z685,Z685⟩,⟨Z1597,(R (R Z5357 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2423,Z6031,Z2423,Z2423⟩,⟨Z3525,Z7240,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),(R Z4987 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5471,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6332,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3739,(R Z7558 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z294,Z4227,Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5155 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2075 120),(R Z5639 u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6893,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z519,(R Z4744 u76 76),Z519,Z519⟩,⟨Z1447,Z5292,Z1447,Z1447⟩,⟨Z2285,(R Z5800 u107 107),Z2285,Z2285⟩,⟨Z3326,(R Z7019 u111 111),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4887 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1637,Z1637⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6092 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3595,Z7299,Z3595,Z3595⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5017 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1851 68),(R Z5499 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2743,(R Z6412 u28 28),Z2743,Z2743⟩,⟨Z3783,Z7639,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z1032,(R Z5043 u117 117),Z1032,Z1032⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5555 u107 107) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u120 Z2860 120),(R Z6524 u111 111),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4311 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),Z5210,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2164,Z5681,Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6927,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z629,(R (R (R Z4789 u26 26) u76 76) u90 90),Z629,Z629⟩,⟨(R u126 Z1530 126),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,(R Z5828 u117 117),Z2330,Z2330⟩,⟨Z3437,Z7078,Z3437,Z3437⟩⟩,⟨⟨Z775,(R (R Z4937 u26 26) u90 90),Z775,Z775⟩,⟨(R u65 Z1703 65),(R (R Z5410 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6220,Z2585,Z2585⟩,⟨Z3656,(R Z7448 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R Z7809 u111 111),(R u65 Z67 65)⟩,⟨Z1082,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1082,Z1082⟩,⟨(R u38 Z1948 38),Z5580,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2939 57),(R Z6592 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4559,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5238 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z5753 u107 107),Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6958,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z663,(R Z4826 u76 76),Z663,Z663⟩,⟨Z1581,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1581,Z1581⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5862,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3500,Z7154,Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),Z4964,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1761 u102 102),Z5444,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2642 116),Z6292,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3710,(R Z7523 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4092,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z5111 u84 84) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6688,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z484,(R Z4659 u117 117),Z484,Z484⟩,⟨Z1389,Z5276,Z1389,Z1389⟩,⟨Z2254,Z5777,Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z6995 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z692,(R Z4862 u76 76),Z692,Z692⟩,⟨Z1602,(R (R Z5362 u26 26) u90 90),Z1602,Z1602⟩,⟨Z2455,Z6041,Z2455,Z2455⟩,⟨Z3545,(R Z7251 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R Z4993 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z5479 u107 107),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6348,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3757,(R Z7578 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4268 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5652,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R Z5299 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5805 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R (R Z5390 u26 26) u90 90),Z1646,Z1646⟩,⟨(R Z2506 u128 128),Z6114,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3611,Z7316,Z3611,Z3611⟩⟩,⟨⟨Z919,(R Z5022 u107 107),Z919,Z919⟩,⟨(R u116 Z1856 116),Z5509,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u62 Z2777 62),Z6432,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3789,(R Z7690 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R Z7750 u28 28),(R u65 Z31 65)⟩,⟨Z1047,(R Z5052 u117 117),Z1047,Z1047⟩,⟨(R u38 Z1925 38),Z5561,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2908 120),(R Z6542 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4405 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u120 Z1212 120),Z5217,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,Z5688,Z2173,Z2173⟩,⟨(R u116 Z3117 116),Z6932,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z637,(R (R (R Z4793 u26 26) u76 76) u90 90),Z637,Z637⟩,⟨(R u126 Z1542 126),(R (R Z5328 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2346,(R Z5834 u117 117),Z2346,Z2346⟩,⟨Z3446,Z7091,Z3446,Z3446⟩⟩,⟨⟨Z782,(R (R Z4942 u26 26) u90 90),Z782,Z782⟩,⟨(R u38 Z1723 38),(R (R Z5417 u26 26) u90 90),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2599 116),Z6240,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3670,Z7475,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,Z7845,(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1981 7),Z5588,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),Z6633,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4587,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5242,Z1352,Z1352⟩,⟨Z2242,(R (R Z5757 u107 107) u117 117),Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z6973,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4834 u76 76) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1586,(R (R Z5347 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u126 Z2386 126),Z5878,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3508,Z7189,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z817 1),Z4973,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z6308,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3716,(R (R Z7528 u28 28) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4143 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z5128 u84 84),Z1128,Z1128⟩,⟨(R Z2024 u111 111),(R Z5624 u107 107),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4719 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1393,(R Z5280 u107 107),Z1393,Z1393⟩,⟨Z2258,(R Z5785 u117 117),Z2258,Z2258⟩,⟨(R Z3259 u128 128),Z7001,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z701,(R (R Z4869 u76 76) u107 107),Z701,Z701⟩,⟨Z1606,(R (R Z5376 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2463,Z6056,Z2463,Z2463⟩,⟨Z3574,(R Z7256 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z877,Z4997,Z877,Z877⟩,⟨(R (R Z1842 u4 4) u52 52),Z5487,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨Z2723,(R Z6364 u28 28),Z2723,Z2723⟩,⟨Z3762,(R Z7592 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R (R Z5194 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5666,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z6905,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,(R Z4771 u76 76),Z553,Z553⟩,⟨Z1475,(R Z5308 u117 117),Z1475,Z1475⟩,⟨Z2297,(R Z5810 u107 107),Z2297,Z2297⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R Z4914 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1656 u128 128),(R (R Z5395 u26 26) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2518 57),Z6148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7358 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z942,(R Z5028 u107 107),Z942,Z942⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5519,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u62 Z2790 62),Z6460,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3806,(R Z7696 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z7729,(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5034,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨Z2825,Z6480,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4292 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R (R Z5200 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),(R Z5673 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4779 u76 76),Z599,Z599⟩,⟨Z1487,(R (R Z5315 u26 26) u90 90),Z1487,Z1487⟩,⟨Z2313,(R Z5819 u117 117),Z2313,Z2313⟩,⟨Z3422,Z7063,Z3422,Z3422⟩⟩,⟨⟨(R Z754 u111 111),Z4927,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1672 1),(R (R Z5401 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6172,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7413 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7759 u28 28),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R Z5060 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u38 Z1931 38),Z5567,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6556 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4465,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u120 Z1228 120),(R Z5226 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2188,Z5696,Z2188,Z2188⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6939,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z649,(R Z4799 u76 76),Z649,Z649⟩,⟨Z1557,(R (R Z5334 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5846,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3455,Z7124,Z3455,Z3455⟩⟩,⟨⟨Z799,(R (R Z4947 u26 26) u90 90),Z799,Z799⟩,⟨Z1740,Z5429,Z1740,Z1740⟩,⟨Z2632,Z6260,Z2632,Z2632⟩,⟨Z3677,(R Z7502 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z3983 u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1108,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5593,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2950 121),Z6660,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5251,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,(R Z5764 u117 117),Z2247,Z2247⟩,⟨(R u126 Z3209 126),(R Z6979 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z681,(R Z4842 u76 76),Z681,Z681⟩,⟨Z1592,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1592,Z1592⟩,⟨Z2407,(R Z5942 u111 111),Z2407,Z2407⟩,⟨Z3519,Z7211,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),Z4983,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5467,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2665,Z6324,Z2665,Z2665⟩,⟨Z3735,Z7547,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z285,Z4221,Z285,Z285⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2062 120),Z5636,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6890,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z514,(R Z4741 u76 76),Z514,Z514⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5287,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2279,(R Z5794 u107 107),Z2279,Z2279⟩,⟨Z3320,Z7016,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),(R Z4882 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5382 u26 26) u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6076,Z2493,Z2493⟩,⟨Z3591,(R Z7287 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5014,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1848 68),(R Z5495 u117 117),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2738,Z6400,Z2738,Z2738⟩,⟨Z3778,Z7614,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R Z7740 u28 28),(R u65 Z20 65)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5038 u117 117),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z1888,Z5549,Z1888,Z1888⟩,⟨(R u120 Z2856 120),Z6508,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z334,(R (R (R Z4300 u26 26) u90 90) u117 117),Z334,Z334⟩,⟨Z1196,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1196,Z1196⟩,⟨Z2159,(R Z5678 u107 107),Z2159,Z2159⟩,⟨(R u121 Z3059 121),Z6924,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z623,(R (R (R Z4785 u26 26) u76 76) u90 90),Z623,Z623⟩,⟨Z1497,(R (R Z5320 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2320,(R Z5824 u117 117),Z2320,Z2320⟩,⟨Z3428,Z7074,Z3428,Z3428⟩⟩,⟨⟨Z771,(R Z4933 u117 117),Z771,Z771⟩,⟨(R u65 Z1695 65),(R (R Z5406 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2566,Z6200,Z2566,Z2566⟩,⟨Z3651,Z7440,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,Z7783,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z5072 u84 84),Z1076,Z1076⟩,⟨(R u38 Z1937 38),(R Z5573 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2935 57),Z6576,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4489,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5231 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z5703 u117 117),Z2200,Z2200⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z653,(R Z4813 u76 76),Z653,Z653⟩,⟨Z1574,(R (R Z5339 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u62 Z2364 62),Z5855,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,(R Z7133 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u76 76),Z4954,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1758,Z5438,Z1758,Z1758⟩,⟨(R Z2637 u52 52),Z6276,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z194,(R Z4047 u76 76),Z194,Z194⟩,⟨Z1119,(R Z5105 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5608 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6674,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4635 u117 117),Z453,Z453⟩,⟨Z1375,Z5271,Z1375,Z1375⟩,⟨Z2251,(R Z5770 u117 117),Z2251,Z2251⟩,⟨Z3231,Z6988,Z3231,Z3231⟩⟩,⟨⟨Z686,(R Z4847 u76 76),Z686,Z686⟩,⟨Z1598,(R (R Z5358 u26 26) u90 90),Z1598,Z1598⟩,⟨Z2425,Z6032,Z2425,Z2425⟩,⟨Z3528,Z7243,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5474 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6334,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3752,(R Z7561 u111 111),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4259 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5156 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2076 120),Z5642,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4746 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1459,(R Z5294 u117 117),Z1459,Z1459⟩,⟨(R Z2289 u107 107),(R Z5801 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3333,Z7022,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4890 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1638,Z1638⟩,⟨(R (R Z2503 u111 111) u128 128),Z6100,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3608,Z7300,Z3608,Z3608⟩⟩,⟨⟨(R Z915 u90 90),Z5019,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1852 116),Z5501,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2744,Z6416,Z2744,Z2744⟩,⟨Z3784,(R Z7648 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R Z7744 u28 28),(R u65 Z28 65)⟩,⟨Z1038,Z5045,Z1038,Z1038⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5557 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2877 u117 117),Z6532,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4387 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),Z5212,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2166,(R Z5683 u117 117),Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),Z6928,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z631,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z631,Z631⟩,⟨(R u126 Z1535 126),(R (R Z5325 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u111 111),Z5830,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3439,(R Z7085 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z777,(R (R Z4938 u26 26) u90 90),Z777,Z777⟩,⟨(R u65 Z1704 65),(R (R Z5411 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2586 u52 52),(R Z6224 u111 111),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3658,(R Z7449 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7833,(R u65 Z68 65)⟩,⟨Z1088,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1088,Z1088⟩,⟨(R u38 Z1949 38),(R Z5582 u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z2940 57),Z6600,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4560,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5239,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2209,(R Z5754 u107 107),Z2209,Z2209⟩,⟨(R u126 Z3197 126),(R Z6961 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z665,(R Z4828 u76 76),Z665,Z665⟩,⟨Z1582,(R (R Z5344 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u126 Z2377 126),(R Z5865 u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z7158,Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),Z4966,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1763 u102 102),(R Z5445 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2644 116),Z6296,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3712,(R Z7524 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z5115 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R Z5618 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),(R Z6690 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4671,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1390,(R Z5277 u107 107),Z1390,Z1390⟩,⟨Z2255,Z5778,Z2255,Z2255⟩,⟨(R Z3235 u64 64),(R Z6996 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z693,(R Z4863 u76 76),Z693,Z693⟩,⟨Z1603,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1603,Z1603⟩,⟨Z2458,Z6044,Z2458,Z2458⟩,⟨Z3547,(R Z7252 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z854 65),Z4994,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5482,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6356,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3758,(R Z7589 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4273 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),(R Z5170 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R Z5663 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R Z6898 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4755 u76 76) u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1470 u30 30),Z5301,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5806 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3372,Z7033,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R Z4906 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R (R Z5391 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2507,Z6124,Z2507,Z2507⟩,⟨Z3613,(R Z7322 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z926,(R Z5023 u107 107),Z926,Z926⟩,⟨(R u68 Z1857 68),(R Z5512 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6440 u111 111),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3801,(R Z7692 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R (R Z7751 u28 28) u111 111),(R u65 Z32 65)⟩,⟨Z1049,(R Z5053 u117 117),Z1049,Z1049⟩,⟨(R u38 Z1926 38),(R Z5562 u117 117),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6548 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4408 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1217 120),Z5221,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2183,(R Z5689 u117 117),Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z6934,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z641,(R (R (R Z4794 u26 26) u76 76) u90 90),Z641,Z641⟩,⟨(R u126 Z1546 126),(R (R Z5330 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u111 111),Z5837,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3447,Z7099,Z3447,Z3447⟩⟩,⟨⟨Z787,(R (R (R Z4943 u26 26) u90 90) u107 107),Z787,Z787⟩,⟨(R u38 Z1724 38),Z5419,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2602 116),Z6244,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3671,(R Z7476 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R Z7847 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5589 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6636,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4595 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R Z5243 u117 117),Z1358,Z1358⟩,⟨Z2243,(R Z5759 u107 107),Z2243,Z2243⟩,⟨(R u126 Z3205 126),Z6975,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4836 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1588,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1588,Z1588⟩,⟨(R u126 Z2390 126),Z5898,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3509,(R Z7192 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),(R Z4975 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R Z5450 u117 117),Z1787,Z1787⟩,⟨(R u116 Z2649 116),(R Z6310 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3718,(R Z7530 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5129 u84 84) u107 107),Z1129,Z1129⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6886,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z496,(R (R Z4733 u76 76) u84 84),Z496,Z496⟩,⟨Z1427,(R (R Z5281 u107 107) u117 117),Z1427,Z1427⟩,⟨Z2259,Z5788,Z2259,Z2259⟩,⟨(R (R Z3260 u111 111) u128 128),Z7003,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z702,(R (R Z4870 u76 76) u107 107),Z702,Z702⟩,⟨Z1614,(R (R Z5377 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2472,Z6060,Z2472,Z2472⟩,⟨Z3575,Z7268,Z3575,Z3575⟩⟩,⟨⟨(R Z885 u26 26),(R Z4998 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1843 u4 4) u52 52),Z5488,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨Z2729,Z6368,Z2729,Z2729⟩,⟨Z3763,(R Z7593 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4283 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5195 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5667,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z6906,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z559,(R Z4772 u76 76),Z559,Z559⟩,⟨Z1476,(R Z5309 u117 117),Z1476,Z1476⟩,⟨Z2299,(R (R Z5812 u107 107) u117 117),Z2299,Z2299⟩,⟨Z3386,Z7054,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4921 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1657 u128 128),(R (R Z5396 u26 26) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2530,Z6154,Z2530,Z2530⟩,⟨Z3617,(R (R Z7359 u28 28) u111 111),Z3617,Z3617⟩⟩,⟨⟨Z943,Z5029,Z943,Z943⟩,⟨(R u116 Z1861 116),Z5520,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6464,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3808,Z7708,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36279 ok36279)
