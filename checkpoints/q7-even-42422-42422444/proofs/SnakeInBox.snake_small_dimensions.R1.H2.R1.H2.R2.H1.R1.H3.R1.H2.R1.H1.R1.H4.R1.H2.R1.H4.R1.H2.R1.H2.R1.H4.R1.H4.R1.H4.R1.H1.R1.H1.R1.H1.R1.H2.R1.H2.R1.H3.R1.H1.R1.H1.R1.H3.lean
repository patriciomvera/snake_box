import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s31574 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156845821996) (lf 155653) (lf 155653)) (node (lf 837769598262853778) (lf 1130507971080994852) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098995421161226388) (lf 6493992585651732906004) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3547567) (lf 1044949469739286608) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 9150566939844758159404) (lf 2214731789) (lf 2214731789)) (node (lf 106115691421873) (lf 134703463465030) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 104459510726678) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 14631256219) (lf 8412724220483030745172) (lf 14631256219) (lf 14631256219)) (node (lf 1630279) (lf 6493884492663606050824) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 8560199065293870940192) (lf 7047258185) (lf 7047258185)) (lf 3424633)) (node (node (lf 1342104577746755618) (lf 1103473178103300116) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1053962173263995074) (lf 8781559980984648679432) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1859795) (lf 7674755355251759988778) (lf 1859795) (lf 1859795)) (lf 136350985551916))) (node (node (node (lf 1409359877) (lf 123157785346106) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 1130511269750145062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 855765298966937620) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 12013756563) (lf 8486484158687564480566) (lf 12013756563) (lf 12013756563)) (node (lf 9445602264933327044768) (lf 1130525565012131902) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 7453205266386399789082) (lf 55531981545509) (lf 55531981545509)) (lf 3522881)) (node (node (lf 10625612834976808763408) (lf 1130493675550572552) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729259987013) (lf 1044909887320145928) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 7231916400593078714404) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116558433779736)) (node (node (lf 97318390292645) (lf 138000118136854) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 666609716570521612) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 882802289893998640) (lf 16712130743) (lf 16712130743)) (lf 126456320278586))) (node (node (node (lf 11074183301) (lf 116561923440716) (lf 11074183301) (lf 11074183301)) (node (lf 32439015923739) (lf 1130507971483648042) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868826) (lf 792721498568917014) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195163)) (node (node (lf 1252030384833749010) (lf 8412670162993851039802) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 42336097181763) (lf 1103496271203270726) (lf 42336097181763) (lf 42336097181763)) (node (lf 9003074083391570215076) (lf 8191210137324945391642) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667)) (node (node (lf 12013838499) (lf 1103496267042521096) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 738665111585325064) (lf 57729796874249) (lf 57729796874249)) (node (lf 909419) (lf 8781695104366632828964) (lf 909419) (lf 909419)) (lf 7527172385566955733016)) (node (node (lf 8707709976289488486540) (lf 138001058578458) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 7453232280287582666764) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 909834889216999492) (lf 2056379) (lf 2056379)) (lf 125357748158536))) (node (node (node (lf 24740152582149) (lf 136354877866086) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362592315) (lf 1103490772168654896) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 855780690384781334) (lf 6510338081) (lf 6510338081)) (lf 3326247)) (node (node (lf 101715094446217) (lf 8634031095177303195712) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182403) (lf 138002668650576) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 765699903489130528) (lf 135805726941383) (lf 135805726941383)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 1130493675819008012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747592) (lf 792708307113869320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974947) (lf 7453367402570055188518) (lf 974947) (lf 974947)) (lf 1671244)) (node (node (lf 4362477613) (lf 1130511269347491872) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 7674755338759085572108) (lf 1745107) (lf 1745107)) (node (lf 17249018081) (lf 8781560010671462629438) (lf 17249018081) (lf 17249018081)) (lf 128657491050586)))) (node (node (node (node (lf 548883) (lf 136350985551916) (lf 548883) (lf 548883)) (node (lf 169328146415636) (lf 1103496268921569316) (lf 169328146415636) (lf 169328146415636)) (node (lf 135254830104774) (lf 7453232284685629177876) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227913) (lf 1071984262045827160) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 8043618185729653817398) (lf 3288473609) (lf 3288473609)) (node (lf 141300197744825) (lf 138002669437008) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 909834881834975254) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 4228128799) (lf 8634112174264247173210) (lf 4228128799) (lf 4228128799)) (node (lf 1468216364308684866) (lf 5903624711100845686792) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 128108608659657) (lf 1044923081460219936) (lf 128108608659657) (lf 128108608659657)) (lf 3539321)) (node (node (lf 12550774955) (lf 1103489670777962516) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 5682263784414951669772) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040053) (lf 936842186887659562) (lf 2040053) (lf 2040053)) (lf 112162400469046))) (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (node (lf 1107989974220161190) (lf 1130514568285077542) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210304249880) (lf 7674755343157132083220) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178773)) (node (node (lf 5704458261) (lf 7527136375461634375738) (lf 5704458261) (lf 5704458261)) (node (lf 5033730115) (lf 1103490773510832196) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 828753601236353050) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227973)) (node (node (lf 10625756967207516176400) (lf 1103478674856214536) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 44535120453641) (lf 7453178234893030866952) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498218) (lf 792723700276658212) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94568200896536)) (node (node (lf 95119232770189) (lf 138002265882646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 909804095509020684) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 7674755358550294872112) (lf 2039929) (lf 2039929)) (lf 112163071557696))) (node (node (node (lf 1188963496839159812) (lf 123159530176596) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 105015911211163) (lf 1130514568553513002) (lf 105015911211163) (lf 105015911211163)) (node (lf 745549) (lf 1044923081459761174) (lf 745549) (lf 745549)) (lf 3178785)) (node (node (lf 18143619768341) (lf 8412724206189379584058) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042054213) (lf 1130525565549002822) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 8560199061995336056858) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 12013887651) (lf 1103503963624030216) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 7453232278088559411208) (lf 110514274869385) (lf 110514274869385)) (node (lf 909391) (lf 7453277330577507614758) (lf 909391) (lf 909391)) (lf 9150485864056349065240)) (node (node (lf 1450151) (lf 1103492969715548186) (lf 1450151) (lf 1450151)) (node (lf 5436465225) (lf 8560054939110678544396) (lf 5436465225) (lf 5436465225)) (node (lf 2105589) (lf 1071965575314260038) (lf 2105589) (lf 2105589)) (lf 123158993305676))) (node (node (node (lf 1207006484530069517) (lf 7084387488397454164012) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11732417495893935570974) (lf 1103496269726875696) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510288929) (lf 936845484885409814) (lf 6510288929) (lf 6510288929)) (lf 3260715)) (node (node (lf 101165338624136) (lf 9150593972437638709312) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111478853765) (lf 1130534362313244752) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 8560081971703559094304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457383)) (node (node (lf 1368103) (lf 1130500272888872972) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 891813890416492552) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 8560199068592405823526) (lf 2023669) (lf 2023669)) (lf 1867876)) (node (node (lf 12953460909) (lf 137999447425056) (lf 12953460909) (lf 12953460909)) (node (lf 1794259) (lf 8781559983183671934988) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 1044939574134636606) (lf 3162371) (lf 3162371)) (lf 136354475212896)))) (node (node (node (node (lf 1335429) (lf 119858981978166) (lf 1335429) (lf 1335429)) (node (lf 34638307581975) (lf 1130534359360454692) (lf 34638307581975) (lf 34638307581975)) (node (lf 16510599366) (lf 7305703368091958116372) (lf 16510599366) (lf 16510599366)) (lf 3178765)) (node (node (lf 5436219409) (lf 7379562420672666271798) (lf 5436219409) (lf 5436219409)) (node (lf 106115557171361) (lf 138004682702958) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789603) (lf 936859778536783894) (lf 15369789603) (lf 15369789603)) (lf 3244351)) (node (node (lf 6375596059) (lf 1103458883646619656) (lf 6375596059) (lf 6375596059)) (node (lf 1468229558850871362) (lf 693629111150755848) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 136355080093924) (lf 7453232293481722200100) (lf 136355080093924) (lf 136355080093924)) (lf 3359103)) (node (node (lf 129205167038635) (lf 1130531059751780372) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448837) (lf 6272559594774731063308) (lf 5436448837) (lf 5436448837)) (node (lf 991351) (lf 891813893100847152) (lf 991351) (lf 991351)) (lf 136351656640566))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (node (lf 136902151184537) (lf 137999850078246) (lf 136902151184537) (lf 136902151184537)) (node (lf 103972048137830297449857048) (lf 8781587009179482718228) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3326229)) (node (node (lf 83572884127876) (lf 8633941019886220738618) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 1130517868833275972) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 7453250302382673575962) (lf 128108474425509) (lf 128108474425509)) (lf 3211591)) (node (node (lf 15033958561) (lf 1103486371437723656) (lf 15033958561) (lf 15033958561)) (node (lf 48933703852101) (lf 720650713075810312) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 101166076330020) (lf 15906726117) (lf 15906726117)) (lf 7084324427007554584600)) (node (node (lf 130304007577765) (lf 138003608223766) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 7453205258689818394636) (lf 5436465223) (lf 5436465223)) (node (lf 206716307046488) (lf 936845485422542896) (lf 206716307046488) (lf 206716307046488)) (lf 125357211287616))) (node (node (node (lf 1188989885655154697) (lf 123159932829786) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 9224218816401005428890) (lf 1103509463463952426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 90165859352598) (lf 1826911) (lf 1826911)) (lf 3293473)) (node (node (lf 48930482233367) (lf 9150611983537613340730) (lf 48930482233367) (lf 48930482233367)) (node (lf 97926681115941660810297348) (lf 1103496271471706186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608643271) (lf 6493992592248802672672) (lf 128108608643271) (lf 128108608643271)) (lf 3293529)) (node (node (lf 6778298403) (lf 1103512759717183496) (lf 6778298403) (lf 6778298403)) (node (lf 128107132035269) (lf 7453250292487068925960) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040935654) (lf 891813892429758502) (lf 16040935654) (lf 16040935654)) (lf 8412724187497681911832)) (node (node (lf 1564843) (lf 1130525562596212762) (lf 1564843) (lf 1564843)) (node (lf 101553310987325458780586000) (lf 8560081960708442816524) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007229) (lf 122058139484248) (lf 2007229) (lf 2007229)) (lf 119860995244116))) (node (node (node (lf 112161729912964) (lf 8633913990591875072044) (lf 112161729912964) (lf 112161729912964)) (node (lf 12819325111) (lf 1130525564072607792) (lf 12819325111) (lf 12819325111)) (node (lf 141302345490641) (lf 111063023042582) (lf 141302345490641) (lf 141302345490641)) (lf 3211569)) (node (node (lf 50031738740763) (lf 9150539933640156676168) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311429) (lf 138004682096728) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 7453340377673756033056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375473)) (node (node (lf 1324114369164140578) (lf 1130514566540247052) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 12175328519692063703115) (lf 7453340364479616499720) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2007219) (lf 7453277332776530870314) (lf 2007219) (lf 2007219)) (lf 100067101294636)) (node (node (lf 483379) (lf 1130534359092019232) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 855765297221779476) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8781560015069509140550) (lf 3252619) (lf 3252619)) (lf 136354877866086)))) (node (node (node (node (lf 1597603) (lf 105565599039546) (lf 1597603) (lf 1597603)) (node (lf 105015777091763) (lf 134702523793446) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332377) (lf 8560081965106489327636) (lf 53332287332377) (lf 53332287332377)) (lf 3293453)) (node (node (lf 1812127763) (lf 8633941017687197483062) (lf 1812127763) (lf 1812127763)) (node (lf 141300197630113) (lf 1130514569895690302) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442819) (lf 122052099637270) (lf 15772442819) (lf 15772442819)) (lf 3375425)) (node (node (lf 1318945) (lf 1130488177992351752) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 792708304429301768) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080077512) (lf 7674611236765148987428) (lf 136355080077512) (lf 136355080077512)) (lf 3539327)) (node (node (lf 26941055131685) (lf 134700912082966) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 7231790286609372577804) (lf 114912724082829) (lf 114912724082829)) (node (lf 974903) (lf 1044936280431722544) (lf 974903) (lf 974903)) (lf 116560715481146))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 136351858475160) (lf 1130534359494672422) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 855768595756695574) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 116558434312324) (lf 8486403096093294919738) (lf 116558434312324) (lf 116558434312324)) (node (lf 15235342531) (lf 1103509465208782916) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 909828290133966874) (lf 130307497435301) (lf 130307497435301)) (lf 3342663)) (node (node (lf 2885984291) (lf 1103490769484300296) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 6493992579054663139336) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 7674755351953225105444) (lf 15906676909) (lf 15906676909)) (lf 9150359763266782461976)) (node (node (lf 130303739076749) (lf 1130493676758532122) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 738667310608580620) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 1071953475720118320) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 112163608428616))) (node (node (node (lf 13422895236) (lf 125359358771296) (lf 13422895236) (lf 13422895236)) (node (lf 105565801365676) (lf 138001058758704) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101321435) (lf 909818389160312854) (lf 15101321435) (lf 15101321435)) (lf 3211559)) (node (node (lf 48929945329673) (lf 8043699256020504772672) (lf 48929945329673) (lf 48929945329673)) (node (lf 117111478853827) (lf 1103509465611436106) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288199) (lf 7010510433512864399392) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)) (node (node (lf 125905692565667) (lf 137998104707084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747652) (lf 7010555456314998652936) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047094321) (lf 999900283486847014) (lf 7047094321) (lf 7047094321)) (lf 1490998)) (node (node (lf 1958079) (lf 1130494776672829472) (lf 1958079) (lf 1958079)) (node (lf 15034097868) (lf 7453340366678639755276) (lf 15034097868) (lf 15034097868)) (node (lf 210014640652382) (lf 882809986475393086) (lf 210014640652382) (lf 210014640652382)) (lf 136353669906516))) (node (node (node (lf 647185) (lf 8043699245025388494892) (lf 647185) (lf 647185)) (node (lf 175926223028272) (lf 1130534360165761072) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709957996704) (lf 882809985133166614) (lf 123709957996704) (lf 123709957996704)) (lf 3375413)) (node (node (lf 10404369013426501148690) (lf 9150539935839179931724) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8412634141899923931268) (lf 1130534363923857512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032807) (lf 7453376406470775062560) (lf 8121032807) (lf 8121032807)) (lf 3359091)) (node (node (lf 126456052375714) (lf 1103509461450686476) (lf 126456052375714) (lf 126456052375714)) (node (lf 129207314784459) (lf 891787498916200456) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023603) (lf 7453340383171314171946) (lf 2023603) (lf 2023603)) (lf 116559775957036)) (node (node (lf 12282388643) (lf 1130496975964553252) (lf 12282388643) (lf 12282388643)) (node (lf 5704818709) (lf 7453178241490100633620) (lf 5704818709) (lf 5704818709)) (node (lf 3318163) (lf 8781587038866296668234) (lf 3318163) (lf 3318163)) (lf 109962706092076))))) (node (node (node (node (node (lf 286725) (lf 125355869110316) (lf 286725) (lf 286725)) (node (lf 3422855189) (lf 1103489671851704356) (lf 3422855189) (lf 3422855189)) (node (lf 134154714382484) (lf 7453223277486374420500) (lf 134154714382484) (lf 134154714382484)) (node (lf 3383707) (lf 1071971067906162768) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 9150638997438796218412) (lf 3288473613) (lf 3288473613)) (node (lf 106115691421857) (lf 134703731900490) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040483) (lf 999903577189629974) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 119859250946194) (lf 9150593983432754987092) (lf 119859250946194) (lf 119859250946194)) (node (lf 43435608825923) (lf 7453115184498247565320) (lf 43435608825923) (lf 43435608825923)) (node (lf 66527500738633) (lf 8781559994178788212768) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 1342130966025822242) (lf 1103478675661520916) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 128657491845314) (lf 999873890375893000) (lf 128657491845314) (lf 128657491845314)) (node (lf 1859763) (lf 909820589123387434) (lf 1859763) (lf 1859763)) (lf 102266795671606))) (node (node (node (lf 2483101701) (lf 126456320278586) (lf 2483101701) (lf 2483101701)) (node (lf 1107989974287311026) (lf 1103490771497566246) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 53332287234073) (lf 7453367392674450538516) (lf 53332287234073) (lf 53332287234073)) (lf 3260687)) (node (node (lf 14161240211) (lf 8634058111277509328950) (lf 14161240211) (lf 14161240211)) (node (lf 9445602263833815416992) (lf 1103509464806129726) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 720660608680460314) (lf 57731139018789) (lf 57731139018789)) (lf 3547567)) (node (node (lf 10625756950164884619280) (lf 1103473177297993736) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 40136939708425) (lf 6051225685288554807304) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 7305703376888051138596) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 119856968712216)) (node (node (lf 103915728511147) (lf 138000520839190) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 8560172052492199690288) (lf 2023655) (lf 2023655)) (lf 128655343566906))) (node (node (node (lf 13221666949) (lf 125358016593996) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371814629418) (lf 1130511270018580522) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126020317460381850) (lf 909815090625380374) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244315)) (node (node (lf 1252030385236410391) (lf 8265123232001670463546) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 55531042021443) (lf 1130517868967493702) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041038983332) (lf 7453376403172240179226) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178833)) (node (node (lf 15235063971) (lf 1130517864806744072) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 8560027915313891016712) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960527) (lf 828755801064947750) (lf 7449960527) (lf 7449960527)) (lf 7822320290746845429784)) (node (node (lf 8707709974640019669132) (lf 1130507970409906202) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 747674509863337996) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 909835988728627270) (lf 2105595) (lf 2105595)) (lf 136352864600136))) (node (node (node (lf 1206988890464952324) (lf 6863008545114027376684) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 4362592311) (lf 1130512369932877872) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 882802288551657494) (lf 53332690018385) (lf 53332690018385)) (lf 3162411)) (node (node (lf 101715631349897) (lf 9150539929242110165056) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747322053) (lf 1130525566220091472) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 7453277327278972731424) (lf 131407143297191) (lf 131407143297191)) (lf 3391845)) (node (node (lf 125355399856260) (lf 1130494775330652172) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476249731208) (lf 8560081958509419560968) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 811059) (lf 7453376409769309945894) (lf 811059) (lf 811059)) (lf 1736788)) (node (node (lf 3288702993) (lf 1130512368859136032) (lf 3288702993) (lf 3288702993)) (node (lf 14698586323) (lf 909804096448970764) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 936853182003937342) (lf 17249018049) (lf 17249018049)) (lf 136354072559706)))) (node (node (node (node (lf 548899) (lf 102266795671606) (lf 548899) (lf 548899)) (node (lf 20669825044) (lf 134701180977188) (lf 20669825044) (lf 20669825044)) (node (lf 14899888326) (lf 7453250299084138692628) (lf 14899888326) (lf 14899888326)) (lf 3260681)) (node (node (lf 5435957257) (lf 8264979114614571089974) (lf 5435957257) (lf 5435957257)) (node (lf 106115691323553) (lf 138003608961118) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 107758045659158) (lf 15504023779) (lf 15504023779)) (lf 3391803)) (node (node (lf 6375612447) (lf 9150612004428334268512) (lf 6375612447) (lf 6375612447)) (node (lf 12027736546106405347394) (lf 6051198663690790535176) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 136904835915977) (lf 8781695102167609573408) (lf 136904835915977) (lf 136904835915977)) (lf 3187075)) (node (node (lf 15772000427) (lf 1103490770289606676) (lf 15772000427) (lf 15772000427)) (node (lf 5167996997) (lf 5903624713299868942348) (lf 5167996997) (lf 5167996997)) (node (lf 2007269) (lf 999892582073565226) (lf 2007269) (lf 2007269)) (lf 116560447045686))) (node (node (node (lf 4630618117) (lf 119859653066816) (lf 4630618117) (lf 4630618117)) (node (lf 106115288719513) (lf 1103496269055787046) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900407449987481624) (lf 909808494495481876) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3195157)) (node (node (lf 10182981044251920580612) (lf 7822284280641524072506) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 1130512371275055172) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7010510430214329516058) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3260741)) (node (node (lf 123708011454617) (lf 1130500272620437512) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745223) (lf 7674539163777948139528) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 8560081973902582349860) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 116558433779736)) (node (node (lf 103915460059277) (lf 134704133701654) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 76971719704588) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988264484952) (lf 909823887658270768) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 116561118134336))) (node (node (node (lf 9740205143287027277828) (lf 125358553464916) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 9224227824150620029098) (lf 1130517867088445482) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794709) (lf 1071944679626637334) (lf 794709) (lf 794709)) (lf 3211553)) (node (node (lf 13745439023113) (lf 8634085135074296856634) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 1103509465343000646) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 999883785980543002) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 15235113123) (lf 1130525561388253192) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035271) (lf 6494019600652427411464) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960551) (lf 792724799788285990) (lf 7449960551) (lf 7449960551)) (lf 8265096191712208519192)) (node (node (lf 1564849) (lf 1130514567479771162) (lf 1564849) (lf 1564849)) (node (lf 6510223439) (lf 828759097855049740) (lf 6510223439) (lf 6510223439)) (node (lf 2105581) (lf 936859785516154954) (lf 2105581) (lf 2105581)) (lf 125358016593996))) (node (node (node (lf 112711552835717) (lf 7379535393577343860780) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691405495) (lf 1130517867491098672) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510223393) (lf 96762929217558) (lf 6510223393) (lf 6510223393)) (lf 3309867)) (node (node (lf 101165808427144) (lf 7822338331533634011208) (lf 101165808427144) (lf 101165808427144)) (node (lf 125907571875973) (lf 138003608223832) (lf 125907571875973) (lf 125907571875973)) (node (lf 8781695141208057757862) (lf 8781442900588476366880) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391851)) (node (node (lf 161631833481250) (lf 1130507969470382092) (lf 161631833481250) (lf 161631833481250)) (node (lf 58829979607107) (lf 909828288926007304) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 8781559997477323096102) (lf 2056437) (lf 2056437)) (lf 1884262)) (node (node (lf 12886352044) (lf 1130525562998865952) (lf 12886352044) (lf 12886352044)) (node (lf 1728707) (lf 720657306387398676) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 1071961172301512766) (lf 3187075) (lf 3187075)) (lf 126459138850916)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (node (lf 65424633159703) (lf 1130496976098770982) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830104774) (lf 7453277320681902964756) (lf 135254830104774) (lf 135254830104774)) (lf 3195149)) (node (node (lf 1204243) (lf 7822284278442500816950) (lf 1204243) (lf 1204243)) (node (lf 106115557105825) (lf 1130511271360757822) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772475619) (lf 111056580591638) (lf 15772475619) (lf 15772475619)) (lf 3277119)) (node (node (lf 4228112407) (lf 1130480481410842632) (lf 4228112407) (lf 4228112407)) (node (lf 13490512067) (lf 720650709317632008) (lf 13490512067) (lf 13490512067)) (node (lf 128108541542600) (lf 747687704002871332) (lf 128108541542600) (lf 128108541542600)) (lf 3383707)) (node (node (lf 15772115115) (lf 1103512760522489876) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 909828291610361904) (lf 8121147495) (lf 8121147495)) (lf 105565599039546))) (node (node (node (lf 9463472261) (lf 128655746220096) (lf 9463472261) (lf 9463472261)) (node (lf 105565532897432) (lf 1130525563401519142) (lf 105565532897432) (lf 105565532897432)) (node (lf 1794139) (lf 1044916484390453268) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 116558434312338) (lf 9150449853951027707962) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235326147) (lf 134703328460868) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 765696604954247194) (lf 125909316706469) (lf 125909316706469)) (lf 3227975)) (node (node (lf 123158188531864) (lf 1130507969201946632) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729796874309) (lf 8560009900915381501960) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726093) (lf 7453340379872779288612) (lf 15906726093) (lf 15906726093)) (lf 7379472332187444281368)) (node (node (lf 103915728511117) (lf 134705744510998) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 720652912099065868) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 8560226095687728234544) (lf 141303956185273) (lf 141303956185273)) (lf 126456722931776))) (node (node (node (lf 110511187370117) (lf 125358956118106) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953559227) (lf 1130531061228175402) (lf 12953559227) (lf 12953559227)) (node (lf 6510338139) (lf 1044925280483049494) (lf 6510338139) (lf 6510338139)) (lf 3227941)) (node (node (lf 48929945346057) (lf 8634112156672061128762) (lf 48929945346057) (lf 48929945346057)) (node (lf 97926681115943859833552900) (lf 1130517869235929162) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608643239) (lf 7453223284083444187168) (lf 128108608643239) (lf 128108608643239)) (lf 3342681)) (node (node (lf 3020201989) (lf 1130534357481406472) (lf 3020201989) (lf 3020201989)) (node (lf 114912455598217) (lf 765686709349597192) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 909828290939273254) (lf 7449944145) (lf 7449944145)) (lf 9150593950447406153752)) (node (node (lf 1958059) (lf 1130531060154433562) (lf 1958059) (lf 1958059)) (node (lf 123709085556937) (lf 855785093665898508) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941693) (lf 127555697705048) (lf 1941693) (lf 1941693)) (lf 123159530176596))) (node (node (node (lf 13691617421) (lf 8486367059599694495788) (lf 13691617421) (lf 13691617421)) (node (lf 105565935583414) (lf 1103509463866605616) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025113761) (lf 114361557975062) (lf 123710025113761) (lf 123710025113761)) (lf 3244337)) (node (node (lf 1270046982769172498) (lf 9150593976835685220424) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 125908377182341) (lf 1103509466953613406) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 855771896036704288) (lf 1908841) (lf 1908841)) (lf 3408241)) (node (node (lf 12282290339) (lf 1103496267310956556) (lf 12282290339) (lf 12282290339)) (node (lf 12175328519692063694914) (lf 855758701897170952) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2056439) (lf 792726998811541546) (lf 2056439) (lf 2056439)) (lf 102266124582956)) (node (node (lf 417827) (lf 1103473179177041956) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 909808493555531796) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1071965570348023878) (lf 3260675) (lf 3260675)) (lf 100067101294636)))) (node (node (node (node (lf 106663500726404) (lf 112162668904506) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107957927) (lf 138001058676774) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 855785094202769428) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 10403094675) (lf 9150449851752004452406) (lf 10403094675) (lf 10403094675)) (node (lf 7121298999747529801888) (lf 1103496270666399806) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442787) (lf 127550328864790) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 35736342700049) (lf 1103469878763061256) (lf 35736342700049) (lf 35736342700049)) (node (lf 1646665) (lf 855758700152012808) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 765702102512386084) (lf 1925227) (lf 1925227)) (lf 1245208)) (node (node (lf 26941055131661) (lf 137999446966294) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7305577262904345001996) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 7453340386469849055280) (lf 7986798647) (lf 7986798647)) (lf 119859250413626))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (node (lf 136352328261784) (lf 1103478677137915946) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 909811792090447894) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 30238650343447) (lf 8043699252721969889338) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161633475) (lf 1103512763743715396) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 101165405241370) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195211)) (node (node (lf 2886000675) (lf 1130512367248523272) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 7010501413119470108680) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 909817290588504100) (lf 15906480301) (lf 15906480301)) (lf 8264979098121896673304)) (node (node (lf 6936768500368374268044) (lf 1130494776270176282) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731147) (lf 8560027917512914272268) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521933496) (lf 8781695110963702595632) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 116561655005256))) (node (node (node (lf 109961364447364) (lf 126458870415456) (lf 109961364447364) (lf 109961364447364)) (node (lf 1564735) (lf 1130507971886301232) (lf 1564735) (lf 1564735)) (node (lf 15034212570) (lf 909820588183601174) (lf 15034212570) (lf 15034212570)) (lf 3227943)) (node (node (lf 48930482233353) (lf 8265060184905422045248) (lf 48930482233353) (lf 48930482233353)) (node (lf 125907571876035) (lf 1103512764146368586) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 7453232291282698944544) (lf 128108608413863) (lf 128108608413863)) (lf 3342687)) (node (node (lf 125905692565637) (lf 1130488178260787212) (lf 125905692565637) (lf 125905692565637)) (node (lf 936859236700815496) (lf 7305703361494888349704) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337872) (lf 1044936279760633894) (lf 202317522337872) (lf 202317522337872)) (lf 1523770)) (node (node (lf 1071961176731369638) (lf 1130496975696117792) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15034097864) (lf 855760900920426508) (lf 15034097864) (lf 15034097864)) (node (lf 210014640652350) (lf 7453376422963449479230) (lf 210014640652350) (lf 210014640652350)) (lf 123159932829786))) (node (node (node (lf 647199) (lf 9150503889449974857772) (lf 647199) (lf 647199)) (node (lf 175926223028256) (lf 134702926594110) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668512) (lf 891817184522125334) (lf 140752589668512) (lf 140752589668512)) (lf 3391797)) (node (node (lf 120409073868947) (lf 9150566957436944203852) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412670170696942895236) (lf 5460866824533992112136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 891800693055733792) (lf 7047274569) (lf 7047274569)) (lf 3252619)) (node (node (lf 1400875) (lf 1103512759985618956) (lf 1400875) (lf 1400875)) (node (lf 119860459299010) (lf 7674755336560062316552) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056419) (lf 855777393594843178) (lf 2056419) (lf 2056419)) (lf 119858310889516)) (node (node (lf 12282388627) (lf 1103478676735262756) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 693635712381304852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 999910174259609674) (lf 3350935) (lf 3350935)) (lf 112161729380396))))) (node (node (node (node (node (lf 548869) (lf 126455380754476) (lf 548869) (lf 548869)) (node (lf 20669939748) (lf 1103490771363348516) (lf 20669939748) (lf 20669939748)) (node (lf 14967005383) (lf 738671708655091732) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 8781695128555888640080) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 7379535399074901999670) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 138002266783818) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1044939574134423574) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 2214846491) (lf 9150611997831264501844) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 630578720528236552) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121032777) (lf 8560226086891635212320) (lf 8121032777) (lf 8121032777)) (lf 3473785)) (node (node (lf 1342130966965354539) (lf 1130500273425743892) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1679437) (lf 1044909887320686600) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 8560199070791429079082) (lf 1728691) (lf 1728691)) (lf 105565330604086))) (node (node (node (lf 4630585349) (lf 128655343566906) (lf 4630585349) (lf 4630585349)) (node (lf 1107986675685277862) (lf 1130512369261789222) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526963769369) (lf 882786896731209748) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 945853788618653843) (lf 9150593966940080570422) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1597507) (lf 1130531062570352702) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339076) (lf 7453223280784909303834) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178821)) (node (node (lf 10625756967207516225552) (lf 1130494775062216712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 6272586614173472079880) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307900334283) (lf 7453277329477995986980) (lf 130307900334283) (lf 130307900334283)) (lf 125354526933016)) (node (node (lf 97318390292621) (lf 138001460477974) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 8559955859918876213260) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 7453376415266868084784) (lf 16577781943) (lf 16577781943)) (lf 136351925076026))) (node (node (node (lf 13221798021) (lf 128656551526476) (lf 13221798021) (lf 13221798021)) (node (lf 1414164371814629402) (lf 1130512369530224682) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 794715) (lf 936836688792256534) (lf 794715) (lf 794715)) (lf 3277083)) (node (node (lf 1252030385236402194) (lf 8486484160886587736122) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 46734412161093) (lf 134703462678598) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 7674755346455666966554) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 12013854883) (lf 134699301928968) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 6494001586253917896712) (lf 114912455614661) (lf 114912455614661)) (node (lf 909415) (lf 7453250308979743342630) (lf 909415) (lf 909415)) (lf 8265042148516679974936)) (node (node (lf 8707709976289488437388) (lf 1130511268944838682) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 7453250294686092181516) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056429) (lf 936857586492899398) (lf 2056429) (lf 2056429)) (lf 116561923440716))) (node (node (node (lf 1207006482650996740) (lf 7084369473998944649260) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 4362592287) (lf 1103492971191943216) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018337) (lf 891809487940616214) (lf 53332690018337) (lf 53332690018337)) (lf 3195179)) (node (node (lf 87971199090824) (lf 8265123235300205346880) (lf 87971199090824) (lf 87971199090824)) (node (lf 125907840344261) (lf 1103509466014089296) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 7674638256163890004000) (lf 135805189808295) (lf 135805189808295)) (lf 3457381)) (node (node (lf 1026915284114751620) (lf 1130496974353940492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8781442887394336833544) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7674755353052736733222) (lf 679987) (lf 679987)) (lf 1785946)) (node (node (lf 4362477585) (lf 1130514567882424352) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 8191264172823892541452) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 8560226103384309628990) (lf 17248821441) (lf 17248821441)) (lf 125359358771296)))) (node (node (node (node (lf 1161964990027153412) (lf 105565330604086) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1499191) (lf 1103509463061299236) (lf 1499191) (lf 1499191)) (node (lf 16510599378) (lf 765693306419363860) (lf 16510599378) (lf 16510599378)) (lf 3293449)) (node (node (lf 3288604689) (lf 8633913996089433210934) (lf 3288604689) (lf 3288604689)) (node (lf 141300197744801) (lf 134705745166440) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 1071964470836232214) (lf 15772459235) (lf 15772459235)) (lf 3440955)) (node (node (lf 2080595991) (lf 9150621013826612281444) (lf 2080595991) (lf 2080595991)) (node (lf 1468229558448218178) (lf 7453151213295266594824) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593)) (lf 3219847)) (node (node (lf 102815948431523) (lf 1103496267847827476) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 6051198665889813790732) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1044928579018358826) (lf 2007253) (lf 2007253)) (lf 119858981978166))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (node (lf 136902151184567) (lf 1130517866820010022) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601361141784) (lf 8560199058696801173524) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227925)) (node (node (lf 117108257235091) (lf 8043645209526441345082) (lf 117108257235091) (lf 117108257235091)) (node (lf 13356277955) (lf 1130514570298343492) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727093284) (lf 7453232287984164061210) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342661)) (node (node (lf 12886220952) (lf 134702523547656) (lf 12886220952) (lf 12886220952)) (node (lf 48933166964745) (lf 693629115311538184) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224435015574619766954) (lf 855785095276511268) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 125354526933016)) (node (node (lf 103915728511141) (lf 138002668584982) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027648652) (lf 7453178237092054122508) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161192) (lf 8560199074089963962416) (lf 206716307161192) (lf 206716307161192)) (lf 119859653066816))) (node (node (node (lf 1188989885118226436) (lf 126458065109076) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9224227824150620029082) (lf 138000118513706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794701) (lf 792723697592205334) (lf 794701) (lf 794701)) (lf 3244321)) (node (node (lf 48929945346069) (lf 9150593969139103825978) (lf 48929945346069) (lf 48929945346069)) (node (lf 97926090784102505085681668) (lf 1103512763877933126) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 1044919782925336602) (lf 61029808136231) (lf 61029808136231)) (lf 3227993)) (node (node (lf 8338730055520019054755) (lf 1103509461182251016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614601) (lf 828755799051681800) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 855785095410728998) (lf 7449960527) (lf 7449960527)) (lf 8412670144302153367576)) (node (node (lf 1958065) (lf 1130517866014703642) (lf 1958065) (lf 1958065)) (node (lf 5436448841) (lf 7453277316283856453644) (lf 5436448841) (lf 5436448841)) (node (lf 2105533) (lf 111063023157322) (lf 2105533) (lf 2105533)) (lf 128656551526476))) (node (node (node (lf 11543879812) (lf 7527109346167288709164) (lf 11543879812) (lf 11543879812)) (node (lf 12953575611) (lf 134701986283568) (lf 12953575611) (lf 12953575611)) (node (lf 53332287299617) (lf 1044931877552914454) (lf 53332287299617) (lf 53332287299617)) (lf 3326251)) (node (node (lf 828750302635262088) (lf 8265096218100487585864) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125908377247941) (lf 134705744511064) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 909828290536620064) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457387)) (node (node (lf 161635054706722) (lf 1103490769752735756) (lf 161635054706722) (lf 161635054706722)) (node (lf 12175256455500821782594) (lf 936849886690279432) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2007267) (lf 999890383050309670) (lf 2007267) (lf 2007267)) (lf 1917034)) (node (node (lf 1466419) (lf 1103509462792863776) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 738671705165316116) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 8781695118660283990078) (lf 3195139) (lf 3195139)) (lf 128658162139236)))) (node (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 1103478676869480486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 7674638249566820237332) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 1543675923) (lf 8043645207327418089526) (lf 1543675923) (lf 1543675923)) (node (lf 106115288670369) (lf 1130512370872401982) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007363) (lf 1044946171204288534) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 6375596055) (lf 134699301388296) (lf 6375596055) (lf 6375596055)) (node (lf 15503794375) (lf 738665108095549448) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 7305676355290286866468) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408255)) (node (node (lf 1053944578930204834) (lf 1130534358286712852) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 828743704692031500) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 936849889374634032) (lf 8121147447) (lf 8121147447)) (lf 109963645616186))) (node (node (node (lf 10000343173) (lf 112163608428616) (lf 10000343173) (lf 10000343173)) (node (lf 136352328261814) (lf 1103509463195516966) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376087579) (lf 1071938082557329428) (lf 6376087579) (lf 6376087579)) (lf 3211543)) (node (node (lf 954846693886673028) (lf 8043681238323460374586) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624729795) (lf 138001863344196) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 7453277323980437848090) (lf 130307766132933) (lf 130307766132933)) (lf 3260743)) (node (node (lf 1335331) (lf 1103489669972656136) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 855774095059959844) (lf 15906726061) (lf 15906726061)) (lf 7822194189957278826520)) (node (node (lf 130304007577741) (lf 138004682096662) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 7453223273088327909388) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284712) (lf 999895880608448560) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 128655746220096))) (node (node (node (lf 10201669764) (lf 126458467762266) (lf 10201669764) (lf 10201669764)) (node (lf 12685107373) (lf 1130534359763107882) (lf 12685107373) (lf 12685107373)) (node (lf 6376087631) (lf 792724797103849494) (lf 6376087631) (lf 6376087631)) (lf 3309861)) (node (node (lf 18143619751945) (lf 9150620990736868098106) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926681115943860034904068) (lf 138002265997386) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 738678305724858400) (lf 131407277777095) (lf 131407277777095)) (lf 3244383)) (node (node (lf 6778363941) (lf 1103463281961631756) (lf 6778363941) (lf 6778363941)) (node (lf 128106595131529) (lf 8560054936911655288840) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 936849888703545382) (lf 7449944113) (lf 7449944113)) (lf 9150620972045170425880)) (node (node (lf 1564839) (lf 1130534358689366042) (lf 1564839) (lf 1564839)) (node (lf 123159329734856) (lf 909828289194442764) (lf 123159329734856) (lf 123159329734856)) (node (lf 1153058959936815292) (lf 1071984267011932264) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 125358553464916))) (node (node (node (lf 112161729912964) (lf 7822320301741961707564) (lf 112161729912964) (lf 112161729912964)) (node (lf 1581121) (lf 1130531061630828592) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 12348751894) (lf 141302345375905) (lf 141302345375905)) (lf 3260721)) (node (node (lf 1270064574955216914) (lf 8634112164368642523208) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 8412670172896167502018) (lf 1130534363252768862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274597) (lf 7453367399271520305184) (lf 7047274597) (lf 7047274597)) (lf 3457393)) (node (node (lf 127005875298467) (lf 1130517865075179532) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 7453367386077380771848) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 8560081977201117233194) (lf 2023651) (lf 2023651)) (lf 105564659515436)) (node (node (lf 3959873587) (lf 1130494776941264932) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 81369766215700) (lf 5973385237) (lf 5973385237)) (node (lf 3285391) (lf 936859779073704010) (lf 3285391) (lf 3285391)) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 116560715481146) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 1130507971215212582) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972287513) (lf 909828289731313684) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)) (node (node (lf 12013707411) (lf 8043699250522946633782) (lf 12013707411) (lf 12013707411)) (node (lf 9445602264933595545776) (lf 1130517868430622782) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8634112179769926238370) (lf 130849266401302) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961)) (node (node (lf 53330676293657) (lf 1130491476527284232) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453701) (lf 909801896485765128) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 8560054952304818077732) (lf 61030076604459) (lf 61030076604459)) (lf 102264782405656)) (node (node (lf 24741897609229) (lf 134701180551190) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 7453151215494289850380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 8781505959779352690736) (lf 16712130791) (lf 16712130791)) (lf 123157785346106))) (node (node (node (lf 11074117765) (lf 128656283091016) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 1130500274902138922) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 84668301131798) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 10256632915856673923090) (lf 8265060181606887161914) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15235375299) (lf 1130534361507938372) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 7453340374375221149722) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244363)) (node (node (lf 11208532131) (lf 1103492968507588616) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 7305649318299359805448) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 999889283538681892) (lf 1957999) (lf 1957999)) (lf 8633913979596758794264)) (node (node (lf 8707709976289488486564) (lf 1130496975293464602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989319) (lf 828753600296828940) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 909831590682116158) (lf 2056427) (lf 2056427)) (lf 119860189937736))) (node (node (node (lf 13423018121) (lf 126459138850916) (lf 13423018121) (lf 13423018121)) (node (lf 35738356244535) (lf 1103489672657010736) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 93464394285078) (lf 1843297) (lf 1843297)) (lf 3260711)) (node (node (lf 88520954912905) (lf 8043735284817523802176) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111747289283) (lf 1130534361910591562) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 747685504979615776) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)) (node (node (lf 94569074278532) (lf 1130491476795719692) (lf 94569074278532) (lf 94569074278532)) (node (lf 8560226109437932765320) (lf 7453277314084833198088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 202317522337840) (lf 1071957877524906022) (lf 202317522337840) (lf 202317522337840)) (lf 1572928)) (node (node (lf 1450033) (lf 1130500274231050272) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 7453367388276404027404) (lf 1728595) (lf 1728595)) (node (lf 210014640521278) (lf 7674755366246876266558) (lf 210014640521278) (lf 210014640521278)) (lf 125358956118106))) (node (node (node (lf 148439304486928) (lf 8265096202707324796972) (lf 148439304486928) (lf 148439304486928)) (node (lf 175926222913568) (lf 138001461477438) (lf 175926222913568) (lf 175926222913568)) (node (lf 1153045214564843680) (lf 909831583300042774) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424565)) (node (node (lf 12483518610) (lf 9150611993433217990732) (lf 12483518610) (lf 12483518610)) (node (lf 8412670172895966150788) (lf 6051162634893771505672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 7674755349754201849888) (lf 66527500755017) (lf 66527500755017)) (lf 3375481)) (node (node (lf 58827831877675) (lf 1130534357749841932) (lf 58827831877675) (lf 58827831877675)) (node (lf 128656552321218) (lf 909801897425715208) (lf 128656552321218) (lf 128656552321218)) (node (lf 2056403) (lf 7453367404769078444074) (lf 2056403) (lf 2056403)) (lf 126455380754476)) (node (node (lf 12550824099) (lf 1130500274499485732) (lf 12550824099) (lf 12550824099)) (node (lf 134154714497220) (lf 7453205263087864905748) (lf 134154714497220) (lf 134154714497220)) (node (lf 3449251) (lf 1044946171204403274) (lf 3449251) (lf 3449251)) (lf 116559775957036))))) (node (node (node (node (node (lf 286739) (lf 128654404042796) (lf 286739) (lf 286739)) (node (lf 20669939732) (lf 1130514568150859812) (lf 20669939732) (lf 20669939732)) (node (lf 16577716423) (lf 828753600833699860) (lf 16577716423) (lf 16577716423)) (node (lf 3211529) (lf 1071978764487606360) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 7822257256844736544822) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 134704134553680) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 1071961172301299734) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 2214846487) (lf 9150612001129799385178) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 666607513118081032) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 8781587015776552484896) (lf 136904835916005) (lf 136904835916005)) (lf 3506553)) (node (node (lf 1342130966965346338) (lf 134702523645972) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 44535388921925) (lf 666609712141336588) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 8781559999676346351658) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109963377180726))) (node (node (node (lf 1409392645) (lf 109964048269376) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974287311014) (lf 1103492970520854566) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426767385) (lf 7453376399873705295892) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 1220629) (lf 7379562422871689527354) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1130534361105285182) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 738675007189975066) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195205)) (node (node (lf 87046201075363972919787536) (lf 1130496974085505032) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874311) (lf 6493947543058389352456) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234498250) (lf 7674638258362913259556) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 136349643374616)) (node (node (lf 103915460059301) (lf 138001997414422) (lf 103915460059301) (lf 103915460059301)) (node (lf 936861435992506508) (lf 8781316788803793485836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 8781541988576371720240) (lf 2023607) (lf 2023607)) (lf 109964048269376))) (node (node (node (lf 1122313) (lf 136353133035596) (lf 1122313) (lf 1122313)) (node (lf 103916399648923) (lf 1103492970789290026) (lf 103916399648923) (lf 103916399648923)) (node (lf 745557) (lf 87966836064278) (lf 745557) (lf 745557)) (lf 3293467)) (node (node (lf 1253401) (lf 8634058113476532584506) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 138001997561926) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 909811793030365210) (lf 61029942616135) (lf 61029942616135)) (lf 3244369)) (node (node (lf 15235080355) (lf 137997836812296) (lf 15235080355) (lf 15235080355)) (node (lf 128106595147973) (lf 828753600028393480) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927759) (lf 828759099599880230) (lf 7449927759) (lf 7449927759)) (lf 8633977029991542095896)) (node (node (lf 1450155) (lf 1130512368456482842) (lf 1450155) (lf 1450155)) (node (lf 53331750412365) (lf 765688908372852748) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056381) (lf 1044943977549987910) (lf 2056381) (lf 2056381)) (lf 119860458373196))) (node (node (node (lf 9887797121270329483268) (lf 8043600165833586163756) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228341815) (lf 1130514568956166192) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 909823886718533654) (lf 53332689952801) (lf 53332689952801)) (lf 3244331)) (node (node (lf 101165808427156) (lf 9150566950839874437184) (lf 101165808427156) (lf 101165808427156)) (node (lf 125908377215173) (lf 1103512764549021776) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 792721501253402656) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539301)) (node (node (lf 125355869642884) (lf 1103478675124649996) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 855785093397463048) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 909818390100131878) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1835104)) (node (node (lf 1369129474381414416) (lf 1130517866417356832) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 8560199054298754662412) (lf 14295916691) (lf 14295916691)) (node (lf 141303889002688) (lf 999903577189843006) (lf 141303889002688) (lf 141303889002688)) (lf 128657893703776)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 30239992635415) (lf 1103512761596231716) (lf 30239992635415) (lf 30239992635415)) (node (lf 16510501062) (lf 7231916391796985692180) (lf 16510501062) (lf 16510501062)) (lf 3326217)) (node (node (lf 5436088337) (lf 9150422830154240180278) (lf 5436088337) (lf 5436088337)) (node (lf 106115557171377) (lf 134706147819630) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 909835981346619414) (lf 15369789635) (lf 15369789635)) (lf 3211583)) (node (node (lf 4228112411) (lf 9150639029324633423974) (lf 4228112411) (lf 4228112411)) (node (lf 1468229558850879559) (lf 666607517547266056) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1117020816129425608) (lf 7305658340891777351716) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3416479)) (node (node (lf 129204227498147) (lf 1103509461987557396) (lf 129204227498147) (lf 129204227498147)) (node (lf 5167996941) (lf 6124985642184786214924) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 882806693846089776) (lf 2023543) (lf 2023543)) (lf 125356540198966))) (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (node (lf 136901614297241) (lf 134701315194918) (lf 136901614297241) (lf 136901614297241)) (node (lf 12691900407449987383320) (lf 8781559987581718446100) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077)) (node (node (lf 117108257235077) (lf 8265006138411358617658) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624713411) (lf 1103496271069052996) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 747682206444732442) (lf 128108474425541) (lf 128108474425541)) (lf 3162439)) (node (node (lf 15033704600) (lf 138001058430984) (lf 15033704600) (lf 15033704600)) (node (lf 57729259986953) (lf 7453205256490795139080) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444022773874507946) (lf 909828290805055524) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 128653061865496)) (node (node (lf 97318390243469) (lf 16845045782) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 693631314334793740) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 8781560002974881234992) (lf 206716307161176) (lf 206716307161176)) (lf 123158187999296))) (node (node (node (lf 1188989885655097348) (lf 136353669906516) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9224227824150619963546) (lf 1130525563669954602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 696397) (lf 909817289648668694) (lf 696397) (lf 696397)) (lf 3277089)) (node (node (lf 18143619768329) (lf 8486529196882861523002) (lf 18143619768329) (lf 18143619768329)) (node (lf 97926681079912863791333380) (lf 1130534361642156102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1071941381092212762) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 1351717) (lf 1130531058946473992) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 7305676339897124077576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943847) (lf 882806693175001126) (lf 16040943847) (lf 16040943847)) (lf 9150539907251877609496)) (node (node (lf 1400999) (lf 137999044771866) (lf 1400999) (lf 1400999)) (node (lf 6510223433) (lf 792710506137124876) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 114361558040656) (lf 2007277) (lf 2007277)) (lf 136353133035596))) (node (node (node (lf 13691363460) (lf 8043618180232095678508) (lf 13691363460) (lf 13691363460)) (node (lf 12953575607) (lf 138000521166896) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738332016672) (lf 1071953475719790614) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178801)) (node (node (lf 1269787) (lf 8412670170690432434248) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 134706147213400) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 101165807894560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3285391)) (node (node (lf 161635054829607) (lf 1130512367516958732) (lf 161635054829607) (lf 161635054829607)) (node (lf 12175328513094859710530) (lf 101164197281800) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 2007251) (lf 1044926379995103270) (lf 2007251) (lf 2007251)) (lf 2031736)) (node (node (lf 450611) (lf 1130531060557086752) (lf 450611) (lf 450611)) (node (lf 14698569923) (lf 792714901499068436) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 8781587035567761784900) (lf 3227907) (lf 3227907)) (lf 128658296356966)))) (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 1130500274633703462) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 792714904183635988) (lf 66526963769429) (lf 66526963769429)) (lf 3260685)) (node (node (lf 1812111379) (lf 8265006136212335362102) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 1103492972131467326) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007331) (lf 1071967769371164694) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 6375858207) (lf 137997836271624) (lf 6375858207) (lf 6375858207)) (node (lf 15503777987) (lf 765686706262425608) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093896) (lf 7453250307880231714852) (lf 136355080093896) (lf 136355080093896)) (lf 3441023)) (node (node (lf 1417261) (lf 137999044263958) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 7010429357724455305228) (lf 130306155323595) (lf 130306155323595)) (node (lf 974951) (lf 101166881636400) (lf 974951) (lf 974951)) (lf 112162668904506))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 1116998273120780440) (lf 1103512761730449446) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6107521051) (lf 8781695095570539806740) (lf 6107521051) (lf 6107521051)) (lf 3227927)) (node (node (lf 116558232961156) (lf 8265042167208377647162) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 1130525565414785092) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 792718202718519322) (lf 128108474179749) (lf 128108474179749)) (lf 3293511)) (node (node (lf 2617548835) (lf 1130511267736879112) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 6272631650169745866760) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676941) (lf 8560145024297365651492) (lf 15906676941) (lf 15906676941)) (lf 8264916047727113371672)) (node (node (lf 103915460010125) (lf 1130491477735243802) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214727) (lf 7674584201973245181964) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360888) (lf 1044931877553242160) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 136352327729216))) (node (node (node (lf 109961364447364) (lf 128657491050586) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953559213) (lf 134702523875376) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 101166210138134) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162407)) (node (node (lf 48930482233365) (lf 7822338327135587500096) (lf 48930482233365) (lf 48930482233365)) (node (lf 112713432342723) (lf 1130525565817438282) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 828753601639006240) (lf 131407277777063) (lf 131407277777063)) (lf 3277151)) (node (node (lf 10773348923200854310916) (lf 1130484879725854732) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 828759097586614280) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 101166210547750) (lf 7449747505) (lf 7449747505)) (lf 1409068)) (node (node (lf 1958055) (lf 1103472079396962336) (lf 1958055) (lf 1958055)) (node (lf 14027423944) (lf 101164465717260) (lf 14027423944) (lf 14027423944)) (node (lf 7449862207) (lf 7453367415764194721854) (lf 7449862207) (lf 7449862207)) (lf 128657088397396))) (node (node (node (lf 253969) (lf 9150485875051465343020) (lf 253969) (lf 253969)) (node (lf 35738356162593) (lf 1103512762401538096) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668560) (lf 130854232637462) (lf 140752589668560) (lf 140752589668560)) (lf 3309873)) (node (node (lf 1270064576834289691) (lf 9150639012831959007304) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 7822338331541218279556) (lf 1103512766159634536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755045) (lf 882793493800976416) (lf 66527500755045) (lf 66527500755045)) (lf 3482023)) (node (node (lf 15503646887) (lf 1130525561656688652) (lf 15503646887) (lf 15503646887)) (node (lf 129206375243971) (lf 882780299661443080) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 909828291207708714) (lf 2023635) (lf 2023635)) (lf 112161729380396)) (node (node (lf 12550856883) (lf 1103475378200330276) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1071938082556788756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 8560226109981379395658) (lf 3293443) (lf 3293443)) (lf 105564659515436)))) (node (node (node (node (lf 872488965) (lf 119859250413626) (lf 872488965) (lf 872488965)) (node (lf 855785096552530086) (lf 1103489671985922086) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865689) (lf 7453340371076686266388) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 14161191059) (lf 8412670160794827784246) (lf 14161191059) (lf 14161191059)) (node (lf 9445602264933595480224) (lf 138001460691006) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876069) (lf 828750302701420570) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 53330676293649) (lf 1103472077786349576) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166964805) (lf 74772696449032) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 828759099465662500) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 105563317338136)) (node (node (lf 26941055082509) (lf 137999849668630) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 7674512144379207122956) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040055) (lf 7453367408067613327408) (lf 2040055) (lf 2040055)) (lf 125356808634426))) (node (node (node (lf 13221601413) (lf 136352864600136) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 138001058709546) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 999883785980035094) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162395)) (node (node (lf 1252017190694215698) (lf 8043735281518988918842) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1613893) (lf 1130514570432561222) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 855768597501820954) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293515)) (node (node (lf 11476967587) (lf 1130514566271811592) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 7453223270889304653832) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960551) (lf 1044925280483475492) (lf 7449960551) (lf 7449960551)) (lf 7822284261949826400280)) (node (node (lf 8707655931444491223180) (lf 1130500273828397082) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 7010510422517748121612) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 936853188446388286) (lf 2056411) (lf 2056411)) (lf 123158724870216))) (node (node (node (lf 1155085) (lf 136354743648356) (lf 1155085) (lf 1155085)) (node (lf 35738356244511) (lf 1130511270421233712) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338137) (lf 101166881308694) (lf 6510338137) (lf 6510338137)) (lf 3309863)) (node (node (lf 101715631349909) (lf 8412670166292385923136) (lf 101715631349909) (lf 101715631349909)) (node (lf 125907840311491) (lf 134704133767248) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 7453250305681208459296) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 125355869642914) (lf 1103472078054785036) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044945627757707400) (lf 7674638242969750470664) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317119488048) (lf 7453340380972290916390) (lf 202317119488048) (lf 202317119488048)) (lf 1638472)) (node (node (lf 35737416605713) (lf 1130507970812559392) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933443) (lf 7453376395475658784780) (lf 5704933443) (lf 5704933443)) (node (lf 210014103650366) (lf 909831584239665214) (lf 210014103650366) (lf 210014103650366)) (lf 126458467762266))) (node (node (node (lf 1140957193) (lf 9150539918246993887276) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421881) (lf 134703329247300) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589553824) (lf 936853181466918934) (lf 140752589553824) (lf 140752589553824)) (lf 3473717)) (node (node (lf 14631002258) (lf 9150566961834990714964) (lf 14631002258) (lf 14631002258)) (node (lf 8412670172896167501956) (lf 6272523563778688778248) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121032805) (lf 909815091565248544) (lf 8121032805) (lf 8121032805)) (lf 3408249)) (node (node (lf 58827831861283) (lf 1103472078591655956) (lf 58827831861283) (lf 58827831861283)) (node (lf 128657491853515) (lf 8191264170624869285896) (lf 128657491853515) (lf 128657491853515)) (node (lf 2056371) (lf 7453376411968333201450) (lf 2056371) (lf 2056371)) (lf 128654404042796)) (node (node (lf 12550824083) (lf 134702523777060) (lf 12550824083) (lf 12550824083)) (node (lf 134154714497172) (lf 720657310145576980) (lf 134154714497172) (lf 134154714497172)) (node (lf 3482023) (lf 1071967769371279434) (lf 3482023) (lf 3482023)) (lf 119858310889516))))))
set_option maxRecDepth 524288 in
private def p31574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c0f38f058c263c0e38686709dff3bfc03e4efb9df601f2780c6fb0c6d3bfe31b8efd8df6188277dc6231c9602f277cc07d0c423bde2f8863701893bd62ab89428cef17e433b4ef3821a04444d84ef1800a0c2a777c51d10ad3bb6048808912853bae01e815c9dd326fc08689a29dcf1c2c3194ee5806601b276fc0c700a921ee03e887b0c093ae637786449d6317040be854b10450cf61a282f882cf059c0e58a7882cf0cf40b385c70b8a0774755c1d10379385e75c8656867b3ac40638ea313aa3aac1068e170bd618cc4da833d1d87043405e4e179d62031c7558edf02ce06bc53c8ec312a6022470b89f10afe15cc30280490042265406f8ee383aa0892758ce1713e204b470b8eb09d57385c4f885c11d5609ca761ce1713e23b7c01e8e4115213a7e28481629c2f3b7c0b381af14f216fc74f808d1d86254c77180c71dca08344da8af1067a02f431985eb0c92048c22e84651c2d3b9676189531dc6031c76f8167035e29e40468e9f0b8209cc13a8121136a192419e8ec78bd618cc05f4ec39dbe059c0d48a5503aa28e409d81af14f21704761827304ea3b1a761cedf02ce06bc53c81a914aa04ec1068ec313693b8e76f803d00a93b8638586569dbf059c0e58eda9dbb1c343204edb8b8e171476cc1d103811abe38586ae9daf0ec40888ed580fa18842f886b306113b4e386861e9da319240914ecf81323b3603e86211d9717c431b80be82cf059c0e88a55039629e40cc819b142225f4764c03d00d93b1e76380cf13693b1e0468e9f0242192432685eb0be2187432b860900fa05b40288049098a0c1c1e48025159e2ba47178abc9d8705ac32b85eb0c0a022474f8ec3019e00040244ec581c20152761c0cf017a3b060b58ebf8c721bbc32e4ebd817a012475dc6331d731c2c3024eb78c963ad6386862a88130d342044eb3870a0db2758c9f11d570a1c5484e9b8e261be22fac39906fd0cf604980991d3505fe2fc865e82cf16f440385c10fea074452a817f067a200c24285bf0ffe059c2bf857304b617d4139820d03aa072c51c822514f205ac32d85f10c423aac03e8083011a02244be89f112a63abe0718ead80660152755c6f506d23aa62ef851f1d4f1c54375c70f0dd517d6548827502ce0a1c14289f10bea29e2752c65f00fa17e431241679d46275408689b482bf057c00881669d4717042df81009d3f041c4da4e95827605aa70bc45b15e92be60f3807d0cde21ee385861c8beb16fc04681e70cde19d42f585f50c3a193c03e86f515ea116c22e812490ef00ec03646f58b7e16f41de83b90b6f2b3c72f8adc867b0cf42bd857304b607544048e1909e613a427c8804867b170419e82730b6e21dc4a98a9104620a1c57889f101b61ca22dbc5b70a1a0cf42e08273152208c41438af113e21ca402d80db12a516de2e0833d04e617142e1857b0ae615ac25e84bb15f216dc022828502ba29e409e8a3909d220142658559159e38bc57445ff8bfe1bd243bc5c50af615ac01b80390981180e70b85aa867b17142e1857b0ae615ac5788e9510f6180c25e84bb0b6a2be40228877067a0d0c5748e2b12a5180e3018e9510f6141c3fc8af11d3e2ba41928331159e38b455e4e9f95e217142bd856b1d3e2b3c717831909823a86009801902b93a7e196831f12a62af4441c0391c55180e74a84f304b621ec2be85731106156c37886030e22177c74ec45108193a6e74b89d4910721dc5788331067e2af44a988818072016243dc5bf1d3221ec286887f088e220243dc5c50b8616fc2de857b0ae615ac25d85b505ca0b6c441888110f60e041b38adc9d3315f42b582e707f93a5e2e085bf02053a5674a85c50afa15ec2b9856b04b63a5c25d8af909d2103c7178ae90396156453c4e9789e638662c88e189d2b08745484e938afa15cc20746878b1a0b8c1fe46018c021a1a73ace750d11051e0a281470b0d3a462c4850b8a1616d2747ce7d1d0f3a1c3884e8d8b221772738ce710d113a2e37f8e898e1e19ea2fec7010bfa1a7413c4e878c061bf42d74e8583ba09e2741c0a7040d08b62d085890bc608b42dc4e818b2216ba73fc141003539f62cc85dc9cf7047413d4e7984f6085c34c86838e261a0a33ec67d04f617f434e4e778e2239d638986789ce707bc1034e718e261bf2737c5fd0d0a085a736c7030cf939ae00a8017093939a62c583fc9ccf166413182149ccb003c00b82f69cc702740584e61856a0dea72fc2b507053976058801502c5396e385866e84a3170412a82509cb317041284e578b3e16ea72ac2570ba9394e2d183189ca3037402b4e4f800a00041d88325061202fc726c6b51c971bbc31c4e498632136626884d90b0d05060a081430b0d102e2d183190815391e2de83829c8b167c2da4e438aea16042064e4181c6015271fc35700b138f623983da9c770d5402c4e3987a21abc38586c2882310442bb840a9c6f11d42ea447188e2175271ac93f0872252a719c5e50ba938c6206840b0b4638ba711c2af1c4538be1a28e2d855a0c62715c35300b138a6239845a9c4f0d3418c4e2586a6015a711c39506f538861a683da9c3f16b42538e1d8dfe1b8e38786e29c3715f42b7853b0ba938662d685db1c2f1bf470ac7130e21384e05180fe9c23075c2734e0f8b2a16ba1f3c3e507ce006a706c1e10abd382e0fa825d0485) (ReplayFast.packedGroup 6 0x413472f8383054a0abc7ba8ed6a09f0c8c81cd03900f93b5e0888ed714d62b0c5588089077a0c8c7924ed78222022c1d98ed720022892826c5bd15a628a404583b3209704ec824cf751d49401e0e98439200d411e0e58a66a08725c40e0903f83364012810c0090611401e81f8f5c9e5b3cb40ec902115413cb60788f2d20860f0c0e681d903a6401c5208ffd14b601fc00f819b1e56018a821cf2d0b7e17142de904306fe0e0c15282af075a017c0ec90071dae408a822c1991ead410e796843903b22a62810c23f03a6293a796c23f1e5a074c8105041898a3a92796c23f087203c42df85bd077a40fc1e181d3149240cc1bf807f003e0e14796503f887216fc2de903b07060a9476b903d83a6292a76bc08b06523b5a81dc1d3149140e63108f51009940de4bb85f515c540d64be85f515d1401e5508a9d12d610e48035033949e259452584390bea2922818c9b5154e026411f80f8a05f26944d4902da02240527efc5d71fbd189e313807ca05726c421c89a8a05326d41dd89a8a04f1bec31b901ca04b3d741dd8a548b6f16fc2de85b6a04716fc2de8a951542397c21c8a98a0433d7421c8a4ea03f0e141bf501d819e02fa80dc323009940664d89017813203ca7b4cf7b1ed2275280ac51d06e5404e7a886c6a02308fc004800b01f20dac0c3500f8bf20c3a806ce5f15ad402e21b88c69f4b033c7d245fb8bf62b3c1db8adca013187403e50078bea2a62802c277047e21a2801c9bd200304ec7524f0f8b7e16f41dc83bd1e1d29d653a84d514c53ffe11f88c29ffb16fc2de83b9077a2a647fdce5f15293c467888ad69d4b3a940b64fdb8b7e16f41dd83bf1fb53fe60b58ff78cbe1b6431d80c49feb09844054fdd84c63f727f9c5bf0b82225413388ac9fe3000405f48a38a86228a7f7c23f04d13fb67a886729fd721ec0284fe99d8e18127f3c339153d3f9619f8a9e9fc7008c0244fe1819e021c75e4fb994aa3ee45084fdf8a3a2b5a786c0250676012a75ecf0d0db2197c0b5800700063af2786c60d0c763c3237ac3c10de93bf677e816e9fbb16fc2e0826111113f6e4f28e5f13c53f6606780c29faf1bbc3494fd5877201f27e9ca5b0422268a7e8c1af03d53f3e04c810d047e08440798faf1f9b3c043214fcb9cb622c2769c00d00fa3b4c2f64fc98c4a06047e3c6d90cd53f167e289d49f7304fc7dc4fc5847e2952354c6fb0d513f0e09f81c08d731a5c35c4f2b9e5601f27e0c03d03523efe09f815c9f7b187c03e4fbb947a08fc52d4fb98b7a17040d081949f6f3d4c0904fb581be08ea7d9c07f00c6012c7d8cf510c293ebe04c80bc9f2308fc0c0470f9f2201f233dc70f0cf53eb613082789f57171c2e28fa9838a071c0e14fa78e2a1a2e387868a9f4b021c0838121017a3e8e780864c9f431bbc3344f9f8cd61b6430c4f9d835e3b227cdc1cb137d3e66095847e9f2f1c0434e4f9584c239d27c9c6d90bed26be7c789ae9f231bbc3114f8f9f1e266c06d89169f1f034c068891c935f26bc4f480cf128d3e362c885ac9f17060c7c4cecb0ccd3e1e23f845a9e873d0c50b47018e061c027c2c62500f93e0e0f882069f0307c41224f7b8b7a1db272dc2750b7a170444c8f7a8cc7198c72d81e69efb16f42e08f7c9eff04ec798cf311d293df6458889984ce16f413088989ef7098c4464f79830e199c37d865b1eef3c747bac4c50aa13dce0f882049ee32a641dd8aa69edf13dc70f4f6d83ea099c12247118e261c447464f6b8c561c343034f578b7a07647ab81669ed326f428e89ca9c6b38d448c4f678b7e17040808f3a9ecb038c7aa4e7583e239d279dcf3b132e04144cd4f6383063d8603e8ed30cc927e6385866292c327e44b089649ebf155c5694f5d8b7e16f45248e5f148917c603e86210be2196c2a28f1c9eb716fc2de837f12de0e1400f80649eb31bec32d4f578a82201a4fcc19f033627e27aac28702593d4e3268f518df618227a4c5bf0b7a24fc72f893a9e8707547a481670b7e267c7a18107022a27645198e290aae28b27a4c08d1e9227627a1c1d5133e3d0c0b38f4d0b8201f431085f10c6e3d444ec828704e6083477c4f519ea203445184f519e8602fa7a7c51d14513d362df85bd07760efc7a5ca291cbe28927a4c0890106249475789629e87024c04c8f429e8f024403e4e75840a39d412246898e261a227a2c08901063bb42fa89129e873a5c4dd496f8b7e16f472f837f12de0e645614f41811a022448e4f3f840a3cf674585ac9e77041c08689b692c306644b04e51806a394279cc021009119ee33d82049e6f28a42668abe9e0b3c1403346138e1a184a79ac5bf0b7a26ec4e584cd1cbe271a370ce150dc13a6e2b38e9b0dc13cce09d8f1d1e63060c32c8f2f8e1a199277ecefd0cb53cb603e80651e57187438586109de317042de854111a517ee1dd83bf157d17e635c807d0bf6189a2f5c6570cbe17ac2fc86050d6e3bc2794c5f11e4f188403e4f2580fa187431085eb0be218143598ef19de20132791c07d06161884790c6fb0d653c7e32f86d90d6d3c7609d816c8beb16fc2de85f49e37171c2e185c10afe15cc11282a304e53c6615583109e2f17041068273050e296278ac5bf0b7a0eec1df8f1394ce397c5314f119cbe2b22787c9c71cbe272a786c049000202f2785c0371c7d3c262ab8a889e0f)) (q (ReplayFast.packedGroup 6 0xc0451882a50556298c79b8a25061d298e2df8e4694630efc1848311065a133451849a78aae298a469c55714b522e62a28ef08e7b2adc2df857f0ae616f42e0825b0e7a021c044807f011641647d2823f117207244b788d31c5227944ec81cd0452266c4f882110a3a2232469c25b0afe15cc2de85c115a626b4516822904220734446851d15d122e655b873d010e01fc04589a7011241647d2823f008e16fc2bd85730b7a170418081c9039a234c81a84f10bea0dfc516839b099a2ad41ad88b8934f16fc4ba8e2912b9234e18085bf0af615cc2de85c1039a13c44d38e2913ca27c44ec851d11a5269e5698ae90a3a269a82cc5bf13ba38a45354fa58b7e3d6c71481c713b53d6e0e38a4a95ab071c52a49a7860215ec2b985bd0b824164516473d956e16fc2de89a7047e1cf41b28e5f15aa3d6c7d281c92092075c830854d0b6d41261da81d70b6d3e962df85bd07060abc72f8aab054a0dfc1c2817b0b8e17142e08fa5039a298c824896f00be066c0e08772a093009419a804d0c0e1c34353844705993e962de85bf1cbe0d942bd85730b6e13c48244f5b95aa2adc39e89a7047e0efc1d88f5b03ae2ac62df85bd07060abc152845b06fe08fc0bd825b0b8e170c2e285c1039a2ac42fa8e2907a6070414f8fa5156a21ac0f088a69f4b170452f83230f292ac65168ab102760094191804d0c0a1c2c2f4800d013226b27adc5bf0b7a2adc1c182af08b60dfc2e08abd15d20c8c1e9879495c30cd41e84ad58e7a16fc2de8ab707060abc72f845b06fe0e14152810f00fa187438586c30c421bec3598ad50c2211747ad8ac7067e0f4256ac309156b0cb41918ab48e7b043c55b85bf1f4a116c22e873d13522b5404c80d3017e18cc385864915c2075c56e83b515a638a44f2812704ee07245334ae19352415c514473d956e269c7d285bf08b6117411f810f008e0eec1d783690e7a075c7828ae90c6618e4714870b0dde27c44d786490cd20724093818503c229e239ec5bd0b8216fc22d825b0afe15cc39e81cd136a28e4108822911191cf612d85c70b7e15fc2b985c30b7a17041148e5b11620a7c0958e290e7a26b40698ae0a0c3096c2e385bf0b8616f42e08ac314c638a44f1829f20bf09dc458501b8b7e116c22e810f06020edc1d885fb144a2b4c71489e515aa073406d8a6704ee01447a981269f4b043c03e86210df618dc21b89a9013202fc0698ad49e0b26d404c80bf01a62bc2779c10f1de528961968ad4934f043c55b85bf0b7a17047d283651cbe0dfc1c1838500320abc4d38a2103a606540e38197144a16dc5318aab076a00944b78f0520bd28962de85bf1cbe0efc1d88abd206a406c0128fb100cd28862df85bd07060abc22d837f06ca096c2e385c31eba290c1df83b1064629545258e2907a607344ed829f147a09dc3d349a78b7e16f41c182af054a397c83081cf03a6071c03e861d0c421c2c37d86050d66406c51089a71449288618483110646133451050618b7e16f41c182a506ca3d742fc90629f4b043c55b85bf20ba3e9483083bf076a0eec8128ad3039e40a47148f4d04223f844f25061821e01f431086fb0c6e41840e78a4d9342026405f80d31499418e184832d14994186087807d0c421bec31b899f086e3bcc4d4499f933e026405f80d314613f4e7e98a6f1346034c06149a78c421bec32d861d0e1619bc2de85c114c6417c0cb8195026a05ac10889a6a0bf16fc0f382770aae278c7148ac2a06f043c81b4fa5956e417412d85bf0afe15cc52a8add039e28e482f83af06d22ba411489b51c52396c04c82111f4a27c282fca55039e28e40878ef313693ee631086fb0cb629540e78a391f7204dc0b58211136941760eb810f03a6284c52689a120b7034c82bc2111d79415608781d3206f284c77989a09e4b074c5224ef381323b5e1088ef8956f16fc2de8ed7086a415c72f8ac91e4a40dc55b8aa11de62bd482a83bf027613347524ab7a06e043c55b503780fe022c81b4ab795ea16f42df8e5f15920efc03e861d0e16184455b8a710aae2b8c2fa901f12ed2ade2de85bf1cbe2adc57a8ac9077e01f431086fb0d66072457a8ac9077e28cc266830e9e4b3b5c21a8af50b7a16fc82b8e5f15920efc52781cf1466133482d81d11542043c792505b886a293c04481c714e13c9655b85bd0b7e397c7928ac8956f16f42df8e5f15920c8c1948ab71c462b8a82cc4f111a713344695057886a10dc56b505583aa28ca828c187000e03ca80fc19b203e3de2824c5bd208f15042a287ee954f059c553501b959e2af4012901a9ef3007c0334f2d8112411a76bc5bf0b7a3cb476b8f791cbe074c1c18ac9149e0abc55b80250646412457185f512ee01fc0e681d714e228cc0cd813b0302413e026904d9ea2199a824c08b07620764550810f20713de676b8f2d0b7a2b5c0e681d703b2074c5388a331542293c044813b021e401c1b48f78a00f16f48244f29875e0aac194830a9daf3b5c1e181d303ae073421c81110b7e16f48268e5f06fe17d41ca8383054a413c82985bd0aa21314794900714493ca61de8f2920a1414e044807f12d14146359865b06160c8c78e8a20a09f10e408890331eba290c03f801f077a413a826c1d303ae07345248a6714520224803c13b0b7a154426284551d493b5e0eb81cd087204442df85bd200e) (ReplayFast.packedGroup 6 0x41240ec8a211cbe2a645148ac720b928861da83b1075e16dc78d85f10b7e170454a8abf03a63bf45104ac7845226a4529c23f042222224d3c5bf0b7a3c4a469ca53158e059c2ab88d31146294c5638167134e3ba40e88a3c9dd316f42df8e5f14ce17c47774ac7958e155c5298f25039e17c44698ac71f1e043c03e861f0e1a1aec33286410c3a1c2c30280ef1dd13c965618a53158e3e3c563855714a601f430e870b0c0a234c56385b714720014026833f15e1001603e861f0e1a1aec2f8801d000a000c00f836d1e4a25f41c2819700e93c9603e86210df6196c2f88af902d608347ee4ee98b6e29547e290111e9a0f341b64ac79146294c2f88a5b158e043c0e7807d142e188437d86371fa5294e0ec81d7158616f45298a1d03a6412c5204a5391a601f430f870d0d76190430e870b0c0a17c42df85bd0aa2294c11f8f4d01f2002400383cd20820db47a54a5391a616f42a881d31e4a3fc426a834114a5391e45185bd14b6043c0e981d7147a412c50b48d3914617c42df857b0ae616f41808e4711a607540b384f10aae242450b48d39146391c2f888d3039e2b1c7dc8e4711a6073c2f888a31e85234e4518e471dd201f408788d3154d3ba631086fb0d663ba2723c1d71ff6043c7234ffb8652418a79bc8a300fa188437d86b30c3e1c34320817b0be23eec79b4ff18b7a284c7ba906e9fbf074c51e4fb9821e3e3a7a1cac7065201f430e861f0e161c3430286411e863d3411f8f8f8aae2a9a7a6c5f101f200040264ac78b7e16f42e08fbb158e29e27a1ca3d0aae295277ec23f103d228e0e488a295d73e8c0934ac985564052563c541118d2b0e0878aab821a26924cdc10f02222a82451c1cb114522d677e807c914717c42df85bd1146266c0e68f71116a3fea4cdcaeb1146266c5509035020a01f431086fb134a18dc839499b914617c42df85bd02220734553807d0c3e1c3432086bb116a2a5472f8a99038e290480a800901e922d6553906d1439228e57585f10b7e15fc2b985bd021e266c564845b039a117445a85fb1cbe08a48148fdd15563d3410888a29557011c2df8ae91e0a2bc471486331f1e27c43858ff08bf716fc22d85f10b7a17ec561837f1c460f4c5558ac706721ef245ac5bf08b617c407785bd0b820c041df85fb15d20dfc71183d3038e2ad47e288b4959316fc2de81cd0dea2bd41df83bb201a2b224cdc10f00fa188437d8637133e3d0c575810f0be201f430e870b0c9216fc22d845d008e15fc2b98ef3135a38a4114899b135e3f740934f43839a3d0c51985d714713d0e08781cd00fa17c42df85bd0b823ee472f8f431fd608fc7ef88c69e87043c03e861f0e1a19047a14fb98be216fc2bd85730b7a13c45648fb9121313344844fb98c3e1c34320810f1e8717c47dc823f01ed2bae7a18aeb20d141b62df857b0ae616f418084cd09e224262a08908a0c31ac47f2c70d0d752bae5758f4387620ed41d781cd0b6d2bae0878aeb0be216fc2de81cd00fa187c310870d0df6190433286bb0c6e3d0c782899f1cbe3bcc81781c7206d3d0e2df81cd021e01f431086fb0d663ba430f870d0d76187438586c30c0a116c22e85bd159e2b1c19f83d1070a3d0c1bf8abe9e8717c48309015038e2912774c3291dd13cde81080f895d717c42df85bd1e6e3c6c5758aa1152a044472f8a99039a2a9c03e861d0c3e1c2c38686050d7641b47f290609e3716fc2de83b3075e3c42575cf37039a2b242de85bf1cbe043c03e861f0e1a1aec2f88f1b067e2bac838907515e12bae087807d0c3e1c3432085f1001203e411f8aeb1f713c6e2de85bf1cbe187c38686bb0c8218743858605021e17c47a19071047e03e4000804b018e3c6c83ad0151ffd3c6e78d8f3b152141c67f58fb895932b242eb8acea0df01f430e870b0c0a01340018ea4a0db405455b4fff8bae2b5a7f5c5d7038e293a575c5d715d53d0e30e870b0c0a418279dc29502593cde1d88329039a3cec55081111e6d3cee0e683290762043c79bc07d0c421bec3598ee89e370f0c2e1847d0be216fc2e08af513e23ee42338ffe9dd30c04184830f054a0aac5318f3715b92ade0e38a408e7b043c2f88009055603e411f903a8be32adc39e85f1010e02240459035039641622f8c5f103aa3faa2f8cee9146216fc55b845b08ba03bc02385bd0b8241b429e8feb20de41c47148e931cbe3cec78d89af1e8617c47ed902901323f8480e820d0c6609cc38582751fe3192409345f180fa1874310870b0df6181431b81d10be201247f889a0a0e7026480e50718b7e16f45168ac3135a397c0868ad3077617c40e88a4aa0df072c7f5506d8e7a2a9c0ec8feaa0d707645534feb956e1cf42df845b1dd211740238a9d153e40d47148f8f020a269404c901d1e2f18cc3858ed09dd30f0c2df8ab708b61cf42e18feb154e0ed483581cb08fe155c0778ee91346026478b8ef8a0d71cf4834c9a5153e026408680d31d993fae39e8a310b7e16f40ec8a951fd6397c1d78a989fd71cf44d28a9f021a034c19f8feaa0cf01f430e86210e161bec30286b320cb012c0028308a06b16fc81a506380fa1874310870b0df61814359830920c300140265035953a38a44ef4e4786520ec40ec81d31482287409d8e4706120a941558a631531391e2de86b70db2197c7ba816c94630c047494a25877e))) (q (q (ReplayFast.packedGroup 6 0x1432b81d11379195e4158005137616f42df873d1cbe271c1b2865700f601dc42b8f7b0af615cc469816709e23cd475888051e3a3b6c2f585f506522732469c1d910ad18be377862e8caf215c46981d51d461cf441585bd0b7e397c42b80051376271c32b8167077e13340e8900291a73a8c0448857000a3e6a39ecea310ae07440ec873c90af001442b8ea31385215e2de85bf10ae397c74946578b7a16fc72f800503a6298c00b82af1d2e27144df89c7137626f4012832301120134302870b0cae3dda42bc85711a6215c4158ea3000a27544df89cb13760eec4cf89978226265a4cfc089000a3dec4cb82110a7e22d2469c1cf1d461cf2462c27702411aee35d89b49147299c51e851d14f1215e0eb882b1d46215a3fac7f704c21fd242bc005137e26ec0448997139e044c82d482b800a16fc2de85c1146220ac72f8383138e005c081482b839a3a8c0e3873d800a3da235dc51d134117ee52a84cd142517c635786048b6f044c08b89b0800b16fc2de85f1000a022404585b70bf6414c53585f51e5a076478981668bf7072c2dbc6bb0be20014044807f011616dc2fd85bf0b7a1cf44b58aa70bea3bbc54c473d8b8216fc2f88efd0d770014044808b0b6e021c35d905914b629e42eb8a708d772adc002808701163e942db8feb15a917ee2df857b0ae616f42e08a6b153a2ba47ad823f118e14742a58ad3118a397c0e484f08b6f001404485f10b7e17040e68fdf1dfa296a002c5f1000a1aec0ec8005800a228c2f885c70b7e170c2de85c10b6e20ac37a873d10ae17ec11f88c70a9a2bd4714829f13e209dc45645fb800a20ac37a88d30b7e16f47b88aa71542397c1df85fa9057075c4d385b7000a01ec46980470b7e20ac5108ffd143a2a8454a90351c5226944d78099203a18cc31c870b0dde181432e80491e3a0094262899e944316dc11f85c10be216fc40f482b934e20ac2db80050be216fc2de83b7077a28845508a9908b6388c1bf83d3156a1ef2510c005077a0edc46988a30be208fc5108ab1203528860bd85c70b7e17142e08ad70bea07044bb89ad833621ba4d3c5b711a617c42df857f0ae6170454e81d7047e28b44d6821104522222415c1d71146296c4698a6b0b6e00142f885c70b7e15fc2b985c31056269c1dc8a711c520a7c4cac22912133f747f9482b800a234c45183b7077a299c5588a708b6f001446988a30be2171c2df857f0ae6170c2de85b70dea1cf442b882b077e0eec81281cf121238a42fd829f1fb6397c1148a9912df09dc7f949098b7e16f4788482b8b8e16fc2e18aa715ea38a414f89f104ee20aa42bc0050dea234c2df85bd15d22b8c1df83bb0bf6397c569473d9e2a29e22dbc1d320ba2902002c5f1000a16dc35dc1670b7e16f42a088568b6f0764002ca2111a617c42df85bd1e4a01f430f870d0c82199435d85b7000a242439e8aa7152a397c54c851d202a0dc400583850306065c0cd807312d51cf6792823f01f2001c04b80990302065c0cd819912de40bc39e4909800a16dc4698f25144201f430f870d0d76187438586110be216fc2de8909153a2a9c5648a990bea407c4b54909800a16dc4698f25144201f431086fb0d66187c38686650c8217c42df85bd0b8208fc46380f90012001c04b8181032e066c0cc873d0a960c4239ec99512fa2844020806c800b234c7928005039e01f431086fb0c6e29322dbc1d7000b234c7928a210be216fc2de873d00fa187c310870d0df6190433286bb0cb6242400285b7153a2a5450e8aa71cbe2a6478e9015098a0aa44cfce2f152516de2f888d31e4a16fc2de85c1047e231c07c80070302066c4b785b71e9e28e22dbc8d31e4a17c478e85452061001648488d31e4a1cf403e861d0e1618142f885bf0b7a001454e8a95143a397c54c85b71c5e2a4c0128fe7009916de03e861f0e1a1aec2bd8573098a13a4752834b1d6500164698f2500fa188437d8637133e24244698f250e7a28842f88f05206e2b1c2628545144201f430e870b0c0a16dc56780051c5e013455e833915e13c165258ae90a8a2b1e03e861d0e1619bc2de85c1116a3a9410681351fba0654512c19703cd27d6036897c9213234c39e8f2500fa188437d86b31212289451c490991a61cf479285730af60c0427885f10b7e16f4484807d0c421bec31b8f048e7b234c79285bd0e7a27d48258a1c93eb01f430f870d0cca190451085f1047e03e40038181032e066c0cc900713e91cf656388d31e4a1cf40e98f5d14263fc418d807d0c3e1c3435d85f10b7a15448208eb387ae002c7594f25821e041481a899a8e7b1cf451085f100fa187c38686410cca3c9450e823f01f2001c0c08197033606644fac9631d9227d2792c6210df6196c78dc5bd1eed1cf62f885bf158e074c520810f00fa3fc430f831b06461c3452186410d76388c39e903b06da391e1c283d6958f234c81e4a21914617c42df85bd14422b1c53c8e47134e3c4e0e88eef14793ba62c88f3c9c8f075450b906d14f12b1e510825b0a7a41aa510c8a30be2296c0878e4714f201f430f86210e1a1bec32086650d7618dc51089a7158e073c8168a3c958f296c0878fd3142d28864518a5b021e391c03e86210df61acc56381cf14412b1e5128a78944328f479b832d14dd234e2f885bf0afe15cc2de85c111a60ec41da83af0b6e) (ReplayFast.packedGroup 6 0x22ba1b5ca4914ce171c2e285c12085046e03085bf08fa046c714861d0c4a1c3c40f8033111203e611f85bf1c52043c21c8a3301f21c3432c868f06d6098c74a436b8b7e38a4087836a81f3190433288db01f1207e2df8e29000a38d411f85bf0b82207a387c23f00c2043c2e385bf0b8a16f42e081c10e1e27140cd808310de21c421c83691466226603e813b1f911c3e00285bf0b8238d44d689128c4b08fc2df8e29000a171c2e285c10afa24ac5388439113a038c45d81bd13fa21bc0ce8969006601c443b80571c4a1a1c4c28a5f14de0fdc45f461d8b7e38a40878005124e28f452783b9087222747578005124e038c2df8e29149e2594041807d0c461bbc36b812f08ba115a08dc061021e171c2df85c30b7a170414f811b1426285c4ec823f04ee023445888ad06d210e403e8a330c3a116c385845d0c92049208dc5c30b8e018414f847d0b7e189422d845d0e1e226411f813b02362564019899512ea27a44ae88e51152077c0c086670df6196c131816a915316f42e088b106ce22a41d083d313c215444538337063e27bc26a89e292eb16f42e0827711620d9c45483d300b1256600285bf0b7a170448e8f4104ee22c445683691de6245a08dc06108fa18942e185c7053e16fc22d845d0e1e226411f89dd14de26544ae895912ea046c7e789a292eb16f42e088b106ce22a41d083d314be15444538337063e29d24aec57f0ae616f42e08369116208a472d4959800a24ac472c13b047e043c47248998b7e116c22e85c30b8e0a7c2de85c1147a276c13b808d132a2264458836920a92266087857f0ae6049432786ef0c4601f41b4822911311c3e08785c70b8a16f42e081c10e1e08fc09d89b112ea25644ae819b010621c40c083691ec1256611f89750b7a170413b808d200a22c40cd836912b126c611f85bf0b7a17044ee896901021e8c3cd83691de6268a387c10f0b7e16f451e896513b6020c13b81250f6a1eb432783690e1d25be311807c8c4b170c2e38061053e043c2de85c10c4a25bc11f89b1136a10e44f58277011a22c41b4807d0c461bbc349836b86d63fba4dac5c30b8e0a7c4cac57f0ae626524d8c57f0ae629c44bbc439132925be02f85c30b8e0a7c1e1857f0ae628f44ed903312c708a44b746258b8e17142e081c10c4a08fc4b18975087227ac81f897692eb16fc2e088ad10de09dc0cd895c92c716fc2e089b514e118962df8a3d13b6293c13b84390f5911f603089b108fa284c11f862512c600cc7208a1a92c7285c5098a2d0b8e17142e081c10752258c1c4819b10d9189623e8a13047e018450b85c70b7e170c2e0829f13b209dc45684391f0e28ca23ec0611362043c23e89750066279c11f813b1dca065c4fa81811c8219ac36c8625151228c61d78f46944313b42a849f59c8229624f3ca3d149602444f349758b7e171c2e285bd0b8207041d489f5047e28845358975033621c4437836710d928861d78a2112d202444accef312b128861d7823f0b8202141c48ef310da066c4d149f5947a2594525808313cf0ebc82a49cf821e21e44f3823f0276273c57183af13e9273e43c8033139d27d6538809111cb239403e49e78066293c4e7c4391113390444e48798b8e16fc2e285c103820ea443c823f138a22245358ae3033610e443749c58b8e17140e085bf0b8225a44bb843910de258444e88bb806e390244ec5c70afe15cc2e18221053a2422444c5bf0b820e2443688bb033610e453848798b8e17140e085bf0afe15cc2e08a3d12ca293c5258439071221e445d896104ce00dc7208221113911f603089b10b8e16fc2e1829f11123e1c0878467047e04ec23e88e58c3e1c34332818111b7065c772447d88fa29ac4f38ae3011a3f5223ec3af00fa024404789dc88cf170c23e85bf147a276c5278a4b04ee10e423388e49113170c2e38061053e16fc2e283a91f0e16fc2e088db047e22244dac4390f35236e2e1847d147a25944ed8a4f14960e2413b846711b526c60878005124a250c493892b01220ebc11f813b00fa187c38686650302065c0cd819912263b2449049a98a3a3f2a4d3c00512a6234e2eb894a8e7b10e42eb873c911317044bb8ae307121e5a030c1c700c1215e1a780588bf73cac033406180c207345618f6880c300142e385bf0b8617142de81cd1ed217ec749806112662a64553851d14fa1aec42b845b08fe0d3402c80370066070c500896b033a1dfa42bc3010b7e16f481187e08d770a5431cc0e3025901862bf8573045216f42e0823f00c228a44d48add02760264108888d0a963fdc0b84061847e15fc2b982290b7e16f42e08061086e231c35d851d042228e21b5c439205608445194061847e16fc2de85c1111222341b486bb0a3a0dac04c8a3902763bcc06286390dde17cc334800d03020074030819713e917ee0e68f690afe15cc11480050b7e249c5208a491426268452a8211077617ec42b8ef311a638a41a689db010225944cfc03300b1234e00289270b8a292c0428965006622841d288c386920162450c03300dd215e2eb8a4e8bf716fc2bd8573148a13c42fd8437114120ae2bf8573045200142df85c1124a245c4998e3514a51cf657a85c308fa2ba42df85c1047e175c461846713e1195e002891d011e250a07cc181000e04ec07c8a29087228ca002c00503aa215a002cea310ae)) (q (ReplayFast.packedGroup 6 0x9d414e80e31176017402a81bd002200cc23e850b041a3fbc34a86930db21bbc32386bf0cd210dc53389610ee510de08785bf0c42404471485b7086e4054818450b8ad615cc2e182390a1605e2310c23f021e406421c85d72061187608d816100c2075c002892b0b7e254c30e88a888cf058403081cf023628fc0028927149228f42e385c501c622ec02a81bd006600e44b28961148611561d5838d0eed0d9e4388a848443006417e416180c2073c00285c70b8a16f408d816112662a6452d8a4103ae2a9c28e822106ce016401b8033037a25843bf4367954e296c002893306ae1892110c16100c2046c0eb822082c3170c2e3811b053e01840e785bd0b82058453389e5149209dc11f88b103ae150456e41618b86171c08d829f00c211542338621047e0d9c1b580610236170c2e3829f08aa11f42338621047e0d9c0b08455047e0d9c0e785c70ad615ec2e28e2b00b20d5c25d886b0c4704f40b141618b8e073c2e281c1047e15ac2bd85731c5601641ab84e70976058445c85c70b8a07042e08a7913e225848024161827a0582310c5c30b8e0a7c0e78a3d13b609dc2df881e8b6f0ebc1dd8ae888cf018408d85c30b8e0a7c0e7847d08ce16fc7c3446788ce1cf411f8a7113d609dc415447d83ae01821b3c5bf0b8a16f42e0803300720eac3cd87a306ce1e5a22ac1cf000a24ac0eb8454878b0c54207436980fa188c37786d708ad046e0e4806081f33d840c3406180c203e44e5811b06d211f47b489c1000a0f1448c447d937e16fc71489cd138611f44cb8a3088fb16fc71489cd075e188437d86b308f90da608d80f900c2270c1b489c1137e001448c85c70b8a170445d83c5137226f40de81990fe90da64e185b7137e274478780051232171c2e18275053a22ec4dc88791d5e256a08dc0f91376272c03089c3137e3dec2e385c30b7a170414f89b7021209dc046811b1ed227541dd8af9032e14fc0ca81351d49046e4e189bb1ef615fc2b9811b06d2258a08dc08d0212046a23ec5bd0ab215444e984c509aa3c644e3411b8b7a15440e984c5200503e603080f91532296c08d81190e1e2a9c23e855720691c3e08c8a1d14b60014499847d206a1c3c50088bb14f91c3e555813701220ebc803447d954210e423e8a7c8deb00e4712447d800a24cc45d83c514b628042e385bf0b8a29040de81990ffd046e07c80611532277c082811b1ee21bd452d89df011a287403e861f0e1a1994553800512660884387847d14811c3e0028933027614740c1819703363b944b546f5954e296c312c555154911f62e385c50b7a17041ab8f0b00b2004401981c5032908865538a5b0aae2a7208dc9df143a0014499811b044211f42298a01026e04142de8551098a2a7c0b689a50cbe026406886d90c7602fa229c03700b108862df85c31f0d046e4ef810515420ee40e98a5b011a01f431086fb0cb63c6c52040f980c216fc08d886701f238a41108a671ebe2b72110c11b00c216fc43380f91c521c3c11084531e12018408d88670b7e03e4714870f0dea088230ece290c49114e4378a588443018408d886701f216fc714861d0e1e15fc2b9845310da088451f88718b7a170411f89a890db16fc714870f0c721892387c10f14f228e457483af012201f430f870d0cca1c3c5488005078a254a387c00512a629547e2813b0302065c0cd8ee512f918762e185bf1c52043c2e3829d0c3a076c37ac86f0c4a038c75688bb01c6171c2e285bd0b8222fa312c0051de9187613a85bf1c5200144a98a7915d222ec1d7809111122be446d897c81f3046c07c8fff15b903e637a8867000a03e430e894b15160f162de85c101c622ec438805481f3018408d88670c4a1bd443685bf0b7a170445483c51466293c4e7823f0a3a1c3c07c88c6878b018421c83c5113918965388625087221bc44e486d8afe15cc4bb8af48deb219c08d8061021e00142e385c304ea0a74436893f14ce2b5c45d86f5140e21e4757897090db170c03085c7053a219c08d886d1146234c75788a891a7171c2e285bd0b8222a407188bb117f07140ca801100a922a600288d2914721bc13a810f000a254c57a80e311761bd44448ead12f9222650888798106067c57c486f800a16f42e0892b01c622ec4378871802200cc7d5819490df001402a892a90db170c03085c7078a0a72435c1bd1dc90f1608d8867078a3abc4d343c5878a219a312c0051256285c51e8625139d219e08d80610b8e15fc2b985c3053e219c5338add13ca09dc11485411ef9219e2e185c700c20a7c2bf8573045210dc484482b8b7e16f42e088ad116210e428e8af4903f10dc3d6461d8afe15cc4bb4455800a16f42e08953124e247428e823f20bd114e2df85bd0b82228c7dd900a8237074c08d43c580c20f14387882b0c4a21e21e2c5c70b8a07042bf8573045200142df8927147a284c52789a10872084444e8867117625821b5c34d00b1046e030810f000a046c49f8a29149204ec11f836b078a00cc7208a84878b29245338005127e171c2df85c50b8207044b8819b010621bc0c086650e1a187c03e845515ae38a456983a9076221b455f83c5072621ac1a48aac86d7292411f8005127e299c2e385bf0b860a7c4f2827706d600cc229845b08fe016423ec57b0ae616f41a683571441114e2df85c1115a170c56b845308f6) (ReplayFast.packedGroup 6 0x1bec36646538df6194a316c6fb0c591a8e38590088bd31c2c2f446a18d461a82340c6a30d011b7636f86dc8db71bdc37646d98dee1ba236bc6f70dc9159e38985668d2f1a5c36d46d38d2e1b4a364c6970d911ab634b86ac8cab1b6432a46cf8dde1b5a353c6ef0d9d193e377864e8bdb1c342f645f78e1a1a9a2b3c6f90acd00362fb800c8be717cc00645ef8bde00322f6c5ed001917a62f4800c91a7021c469495d847e043c134495b81323b0a45fc105117d25662ce8e9092a7010473144bd8b1612f2294c5bd0a5109362e0824c8b6b16242da43ff8b1a0ffa220c5bf088114b62de852c888716fc221443f8b7e10fa25dc58b0975130e2c584c2897f162c25f44c18b161302201c58d08050ff62c683fc88031634200452b8b7a14aa297c5bd0a5d149e2de85268b7716242dd45b98b1216e2127c5c1049d092e2e0824a929f0d9430e494b800a3d224a3c00512a5250e002894a927f00144a3493b800a250a49bc005127d24ce002893a925f001449b492b800a24aa493c005124d2496002892492430014490491d800a247248bc005122d244e00289129233001448c4909800a24ca331c005129d18ce0ec8d6b076a0efc319462b8cc6060a304c08d020a025c06a80211e72181c304870d0df618ac32680ab0896048a472c5370ba9234e7db8048918f065c0ae48bf812e03ca45cc499003522c606d8d829153036c6b348a381123ce243cc3a31c6d21b6037806d025a1a4c29d825703791a4e037806d025e04b429d81b71c6519c629d81bc886f10dc333466b811a09dc0f3466583061994386867103ce09d40964641833606645da461f821e08fc22ac69301e50c0e327864b0dde1c34334864120a10b06781866480fb0b041818d5f1b3632f46bc8c7d021a04ec22a8cf1011a21b45ec819b03061994335870d0db2187c30c807d00c6007401580271bae307c6de80e100b638941a48ddd0762376a436ccbd0132043446d80331dbe21ae09d8f8a88ab21ac5ec84550cdf34cc01b866e88ab04ec0cd81830cd61b6430c808308a921ae019866f9c8236f2181c303196a35246b8870f18cd0c0e181866f10da32c462d8bc5021e0264108808310f2345c4358cdf04ee222444ec0d11b05222608786b31f460482435c03710d521e609b8ff890db04ec4368c3b1752043c11f80830336061c33586d90c32191c031800101e521c613a823290df08cc676486d842204ec3878bad03363cc240fc81f006e3292387c21102261c3a337cd45195a31645e0810f047e02640cd81850cd61b6432380f28cb700d406e80548c6735941a68d62860700cc181865b1962316c76f80330d6618cc385866f10d6337c0468277144a3b92435ce411aed196e32d86378c6e30ea433c0331dbd18de1088113027600cc4158ca110ce1bec31b8cb890cf199c46d81828c6f18dc0b08ec517f120ae019881f9c8232e232dc13b047e061c33386650df61c3431b865b0c96207c046882b04223a52415c03318e23904621481f80663b7c08786b318e23abc4628c428d67043c1088fae86070c0c656469581323e22181c0331dbe316404c810f1a8a08fc7c4869485830b041818d5f1b3632f46bc8b7118fa1acc0698dde8d670434044813b0d651ffe04c810d0c0a1c2c319901c8feb0264086877381123fa479c46b38ee63ccc0c184c50cce199437d870d0c12187c024805100fa009418386b28ee7065c0cc8ec91a651cf604c810d01ea409c321430385820c0c6a28b49195a316411f810f01321cf434ac187030a04d409c81971dd63442181c2c1060618941088c3b18ce2c7462d8089047e04ec0c386670cca1bec38686090ce21a54621827703ce065c0cc8ec9189d1a56044869504ea04b406380df1e722fca34ac08903ce065c43b8bf31926036479c4639807602c2181c303165232d46588c3b011204ec0898e951d7a196c06586fb17f2199c43b819703050b0616086950c7235246a28b49195a31645e0823f021e02640cd81850e7b199c37d8637017e1b060698d668c73084431c8c3a8d2b1a54160810f060635246a28c59178208fc04c819b0d820612181c10f060635c4633870f847e04ec04c81870d833bdc3334303860608fc09d81870d23199c37d865b1d290c0e0878c5b0d222d42160cd5f1b3632f46bc8b7118fa2f6409d8089021a026400f819b03063ccc33386650cd6131437d870d0db217bc304861f0c320034026807d00ce0b0418186b38792375c6ed8e2f1bb91a566568cb5175a32c40cd8f7e8d2718fc0c3469181123af432fc0d31b05191622d83e9088518fe7d086448c73043c1088c67163a316c5d48089047e04ec00f819b030e199c332866b0df61c3436c86090c3e1864026807d00ce0c6c1e4838507ae3242150c10f1fde3a5432d86fb0d210a6e15085cd053518966a98621842231c230ec1cb00c116de34b86c08a1700dc02a447d8e1618fa233c083033e11560148062886f1bec329865b02ae13d40b64367801a3e4c32f4161812a032405e411b800a24ba030cea3023601840e781d71ed1046e08d8a7d023601840b081c914b6001449981cf14822a642e385c501c622ec02a8a01037a00cc01c819912d61154549411b88ce0584030857f0ae6187408d86390446075c1b38a908237058430e8467047e01840e7811b021e171c2e185c50b82)))) (q (q (q (ReplayFast.packedGroup 6 0x18cc09d807d139a274406380df17aa066c00f89a493a304ec33289d113ab2ea40698be293a304ec3328bd5050e2ea40f182c2939b0e8c0df8633139a031c437819b173a1fd45d4486f82763ccc0c184c50cce3d4443749cd874606fc319813b0cca2e744e6820d1d2a05fc30688a301962ea24e6c633027606fc03e8665074627345ea46658112066c33243a3874606fc4e889d39886034c67f49d1874606fc31983df19a600f40448c43021a026467f886b032e310c0388099021a274467e83a119ea00944ba49d18132043419f84379fd201421d1c1bf011218cc09d807d086e031c1d189c310ee065c33249c3983a03646e64731809a385c74a45478a8e032c06c8c928a8f2fcc0698c2a886f022409d84370a8e00f44e1873113a221dc0cb89bb030609d43338f5100a200145418dcd10f20cfc6e549d1886e1cc42a3803d027630744e888a28407080c05547318a8e00f4044813b01be274c32c817f1e5e18340c188a300a21cc40cb8c2b067e01c41d08c2893a704ec78e84c510de274630289f9139f060c470c19700d921be04488a300a21cc4615833f065a30a47178c268a8f0f7c69783df01be300c3fa8c4e886f3d542a384368e6302244518049004a308a349c537096e0e922a3c03d000a2a0c34944379eaa34bc1efc089033226a211bc589046d077e09d81df0332300c04b88a3004218143038ee113f217a475a816b1e3a061c24480ab0b360904101cf7307be159c33c41df811204ec4d481831806199c7a888a2837f18cc09d807d037e031c21b81df1762066c04181830c56199c13a8f5902d6083443741df818e077c0418b0317aa04ec14388bb0c82060c3338f590405077e063813b0a8e2c0c0cd81de8a8f031c7b2850b0c822f544d08d2e886f06fc21b8867165d10de0df807d10ce2dac1d1c0c71ea9080e0b581e3841a08ca0efc1830c56199c13a8f5902d608341198b6a837f01f40df808303be2ec458181e311762f520f2c2a70615078e04181bb0c822f5414380e303ca1cc20efc1bf012201dc31981df165e33f41018cd30746078c79943a39e1634042658546840704ec0cc81830cce33b47808ead01c22ff41018c4283bf0244319807d086e24dc49e8b7b13a200f44e189cf032e077c43b807107460e842ea828d16ea2c345be840307ee23840ec852a939f18cc21b80770276060c3338f01139e2daa43cc06f10f204c24e7c93d126e1c344e78b0c93a324f449b813b13a22c343868b6a93a32cfc0cc81830cce3c0403b89cf812e02fc58e49cd850e08ca21bc07d012200cc21b8e5101ba01bc7b2812f07a6372a21bc1e3086e18ca4e5c3a300e110de09d81830cce3c0403b8ead01c630746388203812e02fa0dfc633027601f4101843717622cbc0cd81830c56199c7e382751eb218640b5820d037e272c43741bf976206fc5fe4437827610dc581819b0306199c7808b1d136f04344d1c099017d10de32d843711762f540cd813b134510de7b2813b086e07844d1c1830cce3c044db4437934618ac0cd8bb4837f009c03141bb837e174c0dd42038c66080c21b8b2f1d5a272e0708cec886f04ec43b81970c5609d409680dd01be2daa101c63300fa080c59784371dc9271e0ae81430a5910de09d81971e66060c7e384368a8f33e41a68452886f10dc7c2810d188510de2a381d91a05003609d81991e6600340c142038c66080c21b49c5855a0d1c17d49c3807a06dc0364437961a10dc0cb819913833b2459f49bf9c9602fa4bec5330ba910de04b813b0306199c780897d1639003609d86671eb205ac2cd86530c5a3f1c01684370019080e46d820285873a5475f895a840718cc09d81830cce3c0475789b6801b00b400681570156122410182c3094a0f7c74d49bd985a15642658c29069a309a4dbcc1d18e2025c4bec10d017d22a604c88a892ef0a244be48a99e021ba2319c97719b602343198b49136e2f040cd801f00c618547a888a9009126ee0f3862b0ce6000c7a880489373041401088d2936f02343048c09007631640678d67136e065c0cc8d110ffe01240288025068635846b484b702bd26de06789a91a2226dc302804900a2009418d8343067e0cb46b08d691aca358c25b83a1055a0be24dbc099136b3b9c37449b1867e359a4d6c2ad05f521c6438862a935304e401189a583064134024463392ee336c03e86331349269e0cd8f07000618aa4d2ccdb18b21c6c0688d668c67031c046810518b202644d28d1108a618cc76649a5833204e47c549a3833204e4315497780fa25dc5e0819b0106268c5a4801f1aa63d540638c59021a02640318ecb0c29268e32d8c09004e018c30889f9030604e468888bb1aa526860148139132f060c7e3861900c5265615982b10b0d26160248ebb12b525f62d9823492ef354c4b58b49011228a4513897718121c3606f870c92ef31640108097021a032c4bacfe9009125c6341867892d73abc6a94969806a01524b2c0830052067c7834963869e114a4b0c44900c921b6067895a8e270f6c43c83d68e1b00ec436470b8b4e08a2347c1871e5e1a3a113c0970c3d087e10f8579044d1c0e78f830a8df70264062440b8816103237cc2b51c911bde0458ae08ddf162472b46ed808239720b0c10702c11ba6083901c8dcb041c7f046df8b123912342c7030d0917be37d85ee8d9b) (ReplayFast.packedGroup 6 0x67c0dd8756801b003406383c9041e2ea21e4c0d1018e2f8c107c08d033604ec0c186671eb2269c0f1ce9504ea078a006c13b011a00341e4801d163a083c31780e10e3518be317802717510f26006813b04262ea2006c13b011a003400e86410792083e762801d1c7e083c349819b004e3ccc4de845318051a4e5ce802f11062f72320c099020a0234581819b0306115411e869287930074161820d027602341e480e10e5e06ec32087288e5f038439743c982760414046862f004e00bc5f08bdd17c611b4727812317be19241a486a307921d7a317c105011a2e74614819b030619a4797864f117e3ef2107c199134200b45ce400d8586083404c813b011a084c58189c7041e2e740068bb508a6220c1a68bdd17c62f7c1fb862e938f04ec01a80e113c62ed4397c2330e5e09d43158197138d278e0a7819903761ca2109c08d13b1083e1618213041e026409d8105011a11544ec8be1173a00345f1846d13c527660cd89968ccb0c1c0ef807d13b232c45d68ca10276066c04181830cce3d447b28b29003e0124063866493b3077c03e81bf178a337c7b28b5113b2197c62d49d99eca2d440418c5b003e1dce024870d8c0a18ce77389b6860f32b43198d4483bf01f44ec893703be352465a8d7116ba1c3467189e70ee60c1c6d449fd85f200640b149ef9d8e04863248121040a3a2434d8278860f279c0438105060e27a66338975813225d2183c13b003a00946cf83a100e2065c0c18f330cce3cbc2628f511f7a38bc02883071b49279e0678c668ee7021c082877318cd273e236812290e305040b1477381323b1c302877300a11c3665a8a650e1a319c60980cb004221c24e6c0bf12b7392c2f94871821a21c404c895b12ef3fa4027495b92ee00fc4ad497780de0e844adcdab0672367a438cda9011621c4025860513d21a8a438cda90ee70cfc6d541df93b224dc03e81df1a8a291c6588b5101121dcc605803b18b6043404c870d19be033c372820d12b6345c4bb88711b0925de62d80891fd201441a18d8292b7033c470cfe91fc51dce658809718b60434065877290e325dc036886f837206dc2ea46938cce2734780820d12b5077e34989e713b227bc0ef8b29139e2fe401d8c3b019e21ba0efc69313de279c43881df142200ec437c8e1011a04ec0c186671ea23c0402480510002009418d83d707421ba464441df93fa21bc0ef49ef940e27ba500c2890ba926d64da8604938f057c29889c69377006417c46939376031c4f3813b13b2281c0468693165233144e78bf9007630ec0838a1c8d2726ec50380c713ce21c4349803b007a077a349c0c71152065c0388a1714021a4c0af4a01940232442ac8c94940302345128a0106820cfc6fe4a25811a37dc6fa87ff14270d0c02848a9820a023409d81831426199c4548c90944302643744a1d91c2284a503c0c713ce27640df8b2919420f7c06f8ca510df21bc01e88e09377279c09d89d913de02344dd8b29198a273c5fc803b1876033c08383df142632940cb8071140e1cba4e7c13b01aa228c1ef8605194a27e401e89ce937727bc4f38871137600ec01e89fd03bd26ee4dd8a1181b6033c64949bb820a285c3978a11011a04ec4dd8a1304ea3244119820d0dc9285e1ef808d1a72313c3ff8051067e34ea509c1830cce3cbc7a88fbd07920142508c19700e2281e29989c694031ffc02849fd81aa036c61549ef80fa06fc7aa8ca093b300cc4ec89ef1a9232d46b8813b1d5a031c0708c131b56025c44180591b3e0d3401783f70c5e36924fac5f7070a0b3a4f7c9d9006601f44f78cb11eca337c0828055018e03846058d8318b6025c02c89dd86a627746be49f182da198435c830c93df00cc4f3813b13de3abc6508055018e03845fc88db187602540c181071f1127be023887093d70fdc017862e93cf18cc65649d980fa276465a8da913d23ab406380e319c636ac082808f13cd27a61da81d91b5d276603e89d91962360404889df1d5a031c0718cdf1b0604144f3c46d13cb1a8c76849df876a07646c349d9806627646568cc5027601647208ca11876041c46d809103063cbc2ac8fbd19920ec41a78cc293b300cc03e8633037e04ec0468ead018e03844e781050cce19a47978f010c9e27647de49d187ee02aa45fc3cb024521c603e8633037e22fc08289db10e2031c58e809900762384435487180fa18cc0df88bf13b62c7443880d116f921c603e8633037e22fc4ed813b13a200ec046806d032e21c24edc03b1d8922fe45f80c7020a04ec4ed8b0d13a2025c22a800d047a2cfc01e89de93c7048c326862d1eb217bc78e84890405278605f8fcd01e9273608289cc93bf02344e789cd8cd2193c4e6812093b7031c09d803313b6273a4eec02f07ee02ac763862893b7023408286670cd23cbc7808f590c9e3ef478e89d913b6025c00681d9017e313c64b8f0b099232524edc9a317e5276608289d9012e048c0ec89db076a11b46ff49db817e32424eccc29076a076461749d1841a0b0c58e48bf917e3ab44e0cb0d01ae2df245fc13b117e060c0cc89c08c5f0a9c055862f0be527060cb8ead138122fe04681050276199c3348f591d72193c0b5820d1d5a2c3445f8121047a273613a8272934b031c09643a381be04b20dfc633027606fc04483a3134a2ec40cd801f132d26961d181bf0112)) (q (ReplayFast.packedGroup 6 0x3403486211aed050e01b821f0286205a310c621039a1db4295853503d518866588275052a337c4448c5a81f300340e580f883630d1c18c40f9836232f407c8113187503e607c81b100d232f482b8c3a8bd30a3c2ea459b9f62019222ac2271805078e1138bf2836303e403481b10019077e299852c836304ec0d88c7d047e061c3338f511fc60124627801f0b3506c60d88ebd0422078c67881df17b2007c02485e90e79077e0d88ebd042202644708d3303be3f420f1c1b11d7a08446de809911c234cc10681df1fa22f640f18c1f01be08ca0efc2750276115463e823f0542061c3108667052a3d446218fe303be313c2cdcf9d1751115613a8ebd042236f414a8cf11372307c0ef8bd910ee065c0d789a91a6503e600681cb01f10c0e24684ba848300d476240f980d203e465e8b2918760c0c5d682411942084422a8bf9004e058404a86350c263ad4032844f015511561088303175a0904650810908aa329428580e11971115609d819d0306199c78080c286070904650813b1dca065c0c186671e0230ec108816117f2276c65c424190562eb461d82110226090432d8bf8848304ec04a80bd0c6a3cbc0c1819d103d03e6034813b001a03e4337886704822dc4597823f0c3e166c18180010c221902120c1dd10d61224433813b18fa026422a824118fa0264678886713dd21ae244813b044e3f3c5f98c4f0a160384638469599e208fc0c386671e021acc621466f8d2a1224337813b044e3f3c32d8bf28d2b2dc47e78b1c879736f409d861f012e30720d8c10f021a31f207cc0690276003407c81b1049f2dc411f81870cce3c043598b1c836304ec0d8824f0e262f62127c867039a3b943498197036606d47108183049e14ac7978fbd104a08fc6f083bf1bb506c60e6813b03621a545f041b190ce073409d8ee5032e06cc0da8183049e14ac3338f2f1e023ef43ff81b10795219e087810519e10f2e1da8de1047e0f2c46547ff9bba1cbe3598c908e2708fc0c38ba9030b199c78086b281f300340e6813b0e2604c40c284730e5e2dc45c08b7f047e043c1e080f88e5f00340e6813108e61a4c5ec8be917ca2ea41e08ef28d2700cc02c83d300dd06160968131001a07340c2869503622dc43498b80836311740e68ee50066065c0da805900de060c18d83850cda0e94364834907a20ed41d88df0830b00346ee8b7b17c2061411f80e3036606d410f8625049e06c2389c1e9052a2f547728b6a8d2b2f645f48693847e043c1da80f8830b2dec7728be080d300340e58069169235146af8185178201fc00f8cad0b361814025861100ca26c46b2831b1c8d199623981308c3309d414a862512b911d609881eb08ea06cc0da85d4830b00340348b49195a061466d861900463e746884619810e01243028ee7144231622cdc23f08fa27e42cd8007030d166e11f810f01e506166a9800d195a01a45a48f9d1a22008c62c810d01321dcc0458d6512ee0c6c5148a27052a07ac0d9871280d332b400680690cca336c6a98bc10102351430c8185091230242cd8d108ccb19946a94185812e08fc087822701e604d409c86471a223f1c01b88c70309199632d8c091a8a22ec688862b8272089c30c4069801a32b46a2896b19b6354c03486198396357a0d8c52b1119050e0d8852d028612340b1460987c21a1a1e3c46d07a10c1e153830880d308fc0828ead00660384604809708aa04d409c8d11035e0572006c00d00d2364a109c12300ca080e309864a80d300340348d7683bf007c46941bf891a14b203ec62d0c2901a60068cb900d2031c183813b00fa066c0c18fc7010600340df810504263e14101801d00562dac6e086f51b960ec46e1834900b501a60068cb9060e04ec03e819b03063f1c30c86690c9e020c00681bf020a084c0918f85040601a4015845d070a0f1c6e08b6b1b960d4c1ea407d801a32e40068bd5037e0c1c006807d16d6077c06d8dcc83bf077c638420f9ea6048a0efcdcd0132077c01d8105011a21ac0cb80710ffe01240288025067e37041d08dca83bf182460e407d90ce01f2090cdff078237ea03ec00d18e20c1c0df88db020a04ec34a8182801b01f40ef800d196a35c45e6820f19c60414040812116ba279c00f89e88bd30204303861312c104865e68ce30102122469281210b3703842854121979a32d467180810912304c09080d71b5504866a481050276025c22a824104b6048477380bf18cd12260ce89a0841f32d45e68f6516ba01fc00f8c67021a25d40698daa8407007c03f899683c7025c00f807f0276012430286071dc227e42f48eb51d2a3c740c181870b3612240ce8241040500360ef807d060e1994046800d19622eb409d819b0306199c7a88c3b03c62ca400f80cf0091078e6588bad0276083c5fc819b0306199c7ac808d01c2078c315420f811a009c4ec400d801a083c5e288b1003e041404680490c0e182c309864f0c830194226812287bf07c4121420f8276083c00f8212841f02345d48099019e0f7c5da820f004a2f7432084b702be065c4548f3306a213142894641811a2ea40678be70ffe01441a18be2841f033c4da8048801b0034107889d18b518be60580d71b05083e006820f18b50f261c98064841f00345e28b51011a1c6c0708c0b1b06083c68b8453013204144ee8d8108da277c4f2420f829e) (ReplayFast.packedGroup 6 0xdea30fc3b10652187c18749ef88720db24f4c19b13d127ae02080b493d3018c7cf818093cf14741b749e3821a405a4efcfb100c5274601789d093bb397c73089db8a6614a24ecc33907ee012c7b580aa93ab0aa42f6860693a7011425b816293970434765864301e52726022801a938f04e40ce8180938712542d285868583079c16081809383130429b853900e926f609c8199030526e61df84c7061526d60838eff018526c6736869c935309ac0fb824a934f099c74749a58906129a05cc5e30ba902ce05c800f016526862a085da932f0b8c20149778bc21b7a4bac3fd0b0212ea4b5c3e30d0d0bfe15a831885eb0bd400982fe92c300fc1cd82af05ed25761f1840091cb0f8c1ff48e18b4e104a46dc2e70805234e0f78263042d0ac62c084bd0976011415882f6918f0f841ff48bf86f2110a45cc2ed098122c61bc81be91531a347368f82913b169c111488d83220942291c5410a4521e6246852690d70de421f48678b4e1032415c58b11c9207e1f183fc902f1244247801a8fff0f8c21f473d87d21102397c2550ba91c4e7cb827a8e1f0b9c1fe46c18ada14a235dc19104951ace38085ae8d2b003c0ae4691807e01ba347c37f07060abc1d6465f8082058a31bc65f021a18da32fc65f18720454660465f8226043c08b8c3e8c6f04440878c828c5f184c358462b85560cbc312c30b0c3f17c40264619804e020403181611dce18422a3c58b02c511d601280890676013222ac4930a4d0f2e012832306160d9e2f8804a856f14ec1d542378876384a101c0630406048a113c0391c75078e0898211017906fe1f48459087d06d604d80fc81f30214015839300cd01a629881be801b003403480f91a8a316c0da865f16a106d60da8cdf1aee090431741b5818e078c6c081b5010a3ab45e241e3818e32c46bb850b1a2e1bd46be8031026e0904605805d012e0d5c1a68d851afe132c153836702d906d66588d811aee3abc7208bc50396007401c8d791afa043c1c980650c221a8c1da81cd1b0d03e6034800d01f2078c1138087011601fc0da8ca118861c3c0e58cf0836b0adc11b8005018e0f2c5ea845510ee00ec0da81b3026602e42c68e368797270c11bc0050a8e275409d8877032e06d40d981830c6e08da15bcc9101a637d2113c1e300d2031c15b8227165232840408ead1759089e15b81e301f201a400683cb08ea2dac113806888eb090458e82410e1e11d21e5c13b0796031c75681cb0e790e8e011804c83c70e8c034861903c5138624d88b889bb137427085868c3328444e943a383c601a41d18c3b01a6331a1d1c00d00d203e44d2813b05160e8a244c49d0b0d0e8e14a83a31b79115643b803b036a02e42c6829283c703e400682b703c62ca422a847583962dc222ac70f16390f2e4e08b2e83c7003403480f903c6089e063896883c7078c6508bf9019230ea0f1c13b018e142c75681e30396089a15bc00d01f204ec03480c7056e196c594812d05162dc41d1c23f0d1e186215bc00d00d20adc65c800d00d203e415b80c707960a2c09642b7818e3cea113cbd9091234ca0f1c61f08aa025c2448b9c82870ae415b858681f301a407c8b490d82316207cc0f90482354a07cc00d00d2031c2858d11181218ac6564069801a01a407c81e302862d4403f8bc51962089c7ce8d16844f072c11342999c2e05b2113c1371af2316c1088ec10d65050e0f180f900ee050c66f8081011e2f146c08227048235da113ccb11816025c019805918b627746c14143801a072c0f18cb100d2003462d8d7904221acc31d817f02d604d409b8d17117600dc0a1815c83c703e403b8069001a089c0028087011601fc0f189c9194233145d6829917f200ec43b824f03660a4c43c4299839632f461d8211012a3a5475f80bc83c703e4113807f010e01a400682991762078c23a8bd917aa0a2c1d1447582761c4a182c20d1d29078e0f181cb17b10a6600681cb053203e4113808b010e0014034813b001a1a5409d8877032e06d40d981830cce3c047ac8e95041a1ffc11b86251b7908de14a80df026608dc71b4299801a072c07c8227010e01a409d829919e22ff411f80970042061c3338f511eb217bc152804f1e3a0c6c18284c5063233e214cc0f9044e01a40068475183a025c01086911b790a4e14c82930ba91a4609d823f030e199c7a88f590bde013c78e82a506360c1426283191b8518de106869088eb022c31b86bb012e00843978295000a2a5c23a472f827608fc0c386671ea23c047ac85ef009e1acc78e82a506360c142628319191d1aee60f8fcf17e518de09d8ddd047e061c3338f010e5d089e07c8069001a089c5948637039632f231bc637175a02140408cc5194232e445d80e300ba32941a68357033a330c66484cb1e65089e00681cb044d19be1f083fc849f06d44e5422781f201a4113866f049e205c35d8b0301022cba35dc2410d75093e1138069049e276c6de86bb9f9e31c2337c22700d219bc32d8b6a8cdf0904127422780d204ec07c82270cde1aec39ec73d012e187c40bcbd9010233c239ecbfd01022e7235dc13b006601640f18c1f19e2377c04b808f1bba220c1a68dd713d6376a0f1c13b1f9e078a337c069079601a409d800d0d76089e5b882271619093e09d824e8c8311741ed4621826e3f8c70b816a81f300340e580f91af2))) (q (q (ReplayFast.packedGroup 6 0x242e4838445121520260aa88089bfb1fa422287e29bf739640e8824c9beb11143b24df183ee2a5a6f0c3fd057e165a6eec04305f128860538e728417082c5104ddb8b4631f2138c1f704e2092a6ebc7cf089a1fa26e5c08d1845340e1318e0f1a061bf42308e151cf937163f2844d0f95370e05388e49b8311343d44dbd808a01042004da982aa212a514c7d1088a1f4a2fec5fd0b59165e5148a8a890f121c75385968fef05543fb47db888e112c3ed45d9808a0bea2cbc54b0b2e17626d2c5690ada139a6cfc1ef189e08126cdc17b1351364e24185931edd361e12d8e848417293c10548e187d22382522c5a71489361604a8c089aef164c6bb4075807a01d26c0c12b08f535fe0f782048f8b35fc3e2844d0fa535fe227844b0f9135f601e806e9af3293c104467d84c619f26bbc4f70b5935c615a837c9ad7122c359c5a30b0d1a3634685910d6502e612b80b89a07098c6814d69802e004c05a4d658b1217842ea4d6387d6006a6b0c59904c6176a6afc5e51a2135262d184f09a8b09847c68e7107bd34e67748f8299fb33f438b4a6785ca299a33ec67d1ce50af615e83828de71bac379855a95bb165c56e4d3387da161a697c581014934962818ba89a2f004c0b140b98b1202e2388c7110b5d34461e984769a071c4c70742f185e234060ad84c099fb1c047c64a2d8a8a28b267cc415082e1f0a67ac5a30a2d33c609f8162841f021c10749a78b32269a101c081040521b6043886c953b13dc54e4acf81162b3a30fc08b0c3d30fe29a8c3e97c7025c5f14bcd80522f3254bc58d152d0f2604283c8939702644e54ac9876e2b22661c01f1f6505160a28cc286db0ebc1b64be5804e2f92541c5351505269627a89a499db098c73e4ce380fe3de243cc53110f1337e2f085b899b70dfc1be83e3055e1002669c4cd0bd5332628385b4998b005400781629987086c0bc4cc1852a04c265ec13d02f132e624685310979281e5038528996b157c50b85b0996302242f54cad8b0a0892186c2a7061918960cc866a8bd718942f54ca5827605c2650c041016d32462238c90919f13fc27c88ce9923113c3e3490d8a02324227dc50109f6141448648f58a8a150447a4c9789f220ea64ac8391923141442f483585960b2441a4c5b803e316a21dc0a30875323e75f80c2991300cc71f4c8387c6110263ec587132a31c624b801a8c07164430185d886db0aa41c3836c98cf135418c4c5b80fe277c024486d821a033c78b886c98b310f422d4c4f8eae05543b44c438b46139a61fc191037930ee1988393005602141d882a7157e1ac479085f70d8e0b3420c83d0987302640868ed2985f00e41aa8056985b04bc549812c953b164c2418a9d0b5930ae266816c984f3a1c2ec4c23826e3a9260ec5fd0b61304e21e80fe9813041c6044c0b9ec20602604c08d1d99300e08380be97fb041c5fcc095017d2fce1ca8e2311ca0bda5f4c8c705ed2f9e0df80fe97cb02040324be3804e02aa5f0c62d0c852f7e013808100f92f762c0840097b3285c2ad4bd584221b92107c0cf041e0122209c5a308252f360cf80668bd3115c34b863c852f0a5c2f44bc5826e05aa5e0c54504c628b25dac5ad1d16081a5d8c33f1b8912b652784ac975b044c82b4ba98e223e325c0c4591c452dfe33780b696f7066c0cf8b3696eb06745a54b718056066c2fd4b6ba08a249a5aec94f126d2d4618d85189693122c25e4b2f8b0215d420744ef8a32145c24584c089d713bc2ba84ea965316442ec4b1d86f2149a586c2611d192c0e155836c95eb0434767407d80ca01f405546258016000c3124af18bee181a574c6050d5e0c22317c62f00c90f2e15383ca95c70f842074ae18bee0b32397c5c10e5d2b762a285d895af098c73e827915ab1a8438c4ad3891613b2567c60b0d6a0ca483241439c4e169c0a145eb8bd605b2563c10d021e39e2561c5810b0a053255fc2a7063e0c2255ec13702d92ade0198056956b1aa435e4ab187362ab6157837a93d3025c07a443b8876040a323c23f0336191c0798001000e27a2323c6471d723f1c30b8f910006018a37dc10d0df50af61f582bd0b0d2aae04e801101612a9608980c493c3043404c80c913c12a86179804109812a7e38985b09353094c4d44a9d8dfe1b8c2524a998b82094c2ea4a9787c22a562d385869527179472a4a91806a016a545c48509492a260ec81668b5716442d54a8586f20eaa533c48b14cd2a0e246818b0a51121e29f84870a3d29f616d82eb003529e6131827a94eb2d1c6a783231aa129c66a18d530a3a3572537c48b14d70c542764a678a1212ea1e6c3cd0ab5297e1e9847e94b738542ed4a598a7a176a52ac2070d021c242d74a538b1614e42ea4a4f8dae19fa1e2c5a3078929361338e1894971bfc7448f72949312142534a47803e0122315c3b70c5529162458586948739bc38b4a4187d2110a51fc01f00963ec47bc49718b2a07d41038971042d16e62cf85b8947b167c2f185b890830cec2518838906f00fc03842c7909621041638836829705240a5858686e70edc155831120c20dca0d8c2ad036128e61dd82ab099a0c42519c0890116349a518c24901f928b62cb85da8e231c4437e4a299c3a16b2512c3eb080e0ae42c34a21890a12aa50ec55d142f17fc382436786ce0c22508cba101a62e1a503c52f0a66) (ReplayFast.packedGroup 6 0x2c8a4d1cb1f165a041c4d14b818086026c719810296f31d7c218cb5904ea117404081290c9a1b347a88f210232179423f8f5307e60c6c1738351068a3e245c0876909fe13d42188b791f162df25c0c42917092d662f2811908f62e0423f4b359d6e02c2593c1410cbd222604081cf1f7e22240b68b351a26343c1968f88911302042338fa316b22c9c58c888916893e8e014804896eb00a42338b7500c53e860cd81e690fb12dc43e4f9f9fda079a588cb11165a033c61e428185023e4a7cdc48b1c5d3cce0a38f32851f0a3c7c94ea39d4624627c9c5d51f1f0e7c1eb4f8b85560edc1854f89803e012a588c0db01a22c427bec00f1ef909160fa82449f0f12cc43e4f7d802e0be2762c019002e3b12575c10715d602f27a9c1190bca3a96441847e8c371ab430d4e3b806e058c0ae85390975273e04789ce8017002c75243c7864a0f1a110c5311ea50596022822102c921f602281648e6f125418b84ec8e6b21f439b84170e6921f6212841f10f92ff670c8e3b04b62ff236dc1170db52be61f6840e8db702441d98af88a43121436b86db0a42129a782c5411e0a0a7c0ee8e3a8de71bcc28f4f7987320f627bbc5e10b692cae04480911655371e26684c91b8d290e2cc8a431cf93dc629d81ea8be70aa401885f29edf101c202814a9ed704545fc4f69877a2afa7b0c3b1157d3d7e1db82ab06113d7604b810501e9276601089d885070a3414185d49eb704540624f57854e0c7c1fb82cc9eab0e64037801306f53d4e24685289e933d2434d4f4f819e31427a6c089009939de45482449c9f07c472747079cee3e0a36ecced15aa3b92237c7090d421c1c36e811f08de024413e4f4b877e04dc3814f498d163e0250bc0ef1ed9159e50b85ac87bb3a240f883dd0acd3d1e0fa825d04291486290814f02f606f235dc2550d752ff60ee829c959f0ec45674a2981922ff23edc7db14510bc629d82f0917314dc45c4c3f84aa30fa5e6c08317992a162998a849e870d2c1eb41598a720562765c0cd1d952b1e0828ac680fb009c03e4cc98b3a332277fc3f705a130ae0d38eff02ca074c43c4703899a1c0c6154f3b866a00940254f398cba182c024800302d90d9e0678acf0652392c374800900020d9a79bc04305ed1c4e38985ac936326c47724f358072016a799cb2d197e32bc82b8c3c9e630c642074f2d91da240a46ec585113902962bb85790149236624782e10975235e46b88d9089e2372323c0830c8d3cae2d3840e9e3f160c2ba82229e37114423d4f198b4a13b20acc49102b212f273cc5a71cf13c5622c873c91af111c22488d69bb70f846ed4f1392563c0c4894f1183e22daa699c5a31a653c262df8f089e1f3c3c6b98bcf033a34a2787cf0f0332067c5e34f0f9772066c68d486384c609844314b6b84c20912490c92b00c22dac4904f0991da2a561f48a949e0f071c0e685289e0b096c70c4f0383a23d5c0cd8926879300ac1e44eff827e065234ac0150d293bf6157801a87030e0424782af09812c3e77e8bff161e033c5fa4efd81962c7c06a8c46819703240658b3096d707445b54ef58a3a060a779ca6300c10aee15d837a9ddf32dc13b8ca29dd734245c28c9b0dca35ba469c59911a53b96130827a9dbf0df42214c09813230226c2c3bb1b093b4e011861e9da31694476858688333b0420c4ecf84c222126c6c0210095309e04a81071d9922ce4598ff51019240e2d38d3291db07e40fd801a9167098c13388188e8b1d143a1842511d91d1620f84170e89226e6c68de9047e3332211c591184d106645982671135105620c84150846240a310c08b0c4129f653e8ec98b4e0fb40fd85869d8f1144594488f8b4e08922edcd61111e176a762c20113293b0e455826711253b06131888f84c2223a75bc09d013e161a67ec1f103de222a525ca4b1f192f665ec85ac965333f45944eb38a6a16f4549468f8d1e0ea26f0c3e11bc121d627f88749d63150443ac2631c311cce43a841b083e1cca43ac875084e1cd2757c5a309d13a9e0cf8c5a9d37121428f4e9388a233b2748c1551c253a3e2d284e8943b098c13c45ab8a8228742d548e7888e239a47fc587081e2894268831891f72b542ed46c59fca1b1247cc8fb088e112447c48fb91fe113c47d42dd85ba0ff2745c5a30b0e31c624a8c7094b713fc67e8e448e23164438846f194b61bc2428c44910a13a1e7de8fe506d93a166768e771afd14862428520949f35fc5278a489cf739ec4d8c9b1040d3a0e15f866e91e3116c2064423884623c273cc3eb0b0d39c62a08e3a9cdf0d9415f83a48db329f425d44cf8e0a1b642674a6b8b4629aa736c1d71885398e18a83609cbb122c25f4e5b862a310a522c01100320bda479c58b1489106620c84148ea7105c20d841f0e89106620c841d11e51d3e2a08e188e9307bc2ca8214882b1d4c3a484150e9d39660fe824a849b33d42c341ff849a07f60fe81ff0035395e0558eb702453956157837c9c9f164452a4e458a822ca2301c541084e14143014e358c120f6a2b2c5070b750f761ee85651c6938ee50e8f8c94cf14dc5334e359d061002719c5c1003607f463e4e2b8bc62a62712c15509fe384e2c88e128fcf1f9c22687cc9c430bb41fe4e1f855e0e0270ec2ed0cdd384e7c68e1f0dfe158c33d4df18b8237c2707c1551001125e2d284970b0d)) (q (ReplayFast.packedGroup 6 0x103c4cc899f12be25e457289b301020f5404a838500f926661a7834d15c9257e2c585890a31245656a85c908ba11fc48a895f13da3c2c4eb495f8e56031c4cc8453133e01644af801d010219d44ce49158b9211fc22e872b15aa162c2c4802d122a26644cf8519018e25e404086751365266639580c715aa0c6c1ab84290d963b9c51489b2922b162c2c489ed06ae1462395c72b019a035c4cc872b15aa17442e789151d5a142c601812d187607a40e24c3b8b16313a615c58d1091300e02e8c03185530de18a8510922b1cac06c80cd122930ae02a850b0072280a601cead0a16257c5068357069e282461d8a048e5716341fa872a97cf17c47af4b8187320f5a5bdc6a505a12de655c804516352dd63098be496b31abc3524b559c723d7a5a7c39b05f92d361d08690967f0d141a58ab88c5f02147af83890c5d2cf60898bf8964b022c79d47138b2a1c4a591c03913592c6e2c5858d13592c5e2c4858d0fb12c5605487d895ab2b542c58b1189fe1da256ac5890edd2ad62c5858900c52aae0178f5694f316941144a319d5e352418a851893fb14d44ddc4930a5126be04d8c128a4307742904965836a110a128c18d04a1254e00889ba91ff14e425e48899e5a006a43ec5c70b8a06f44904873945a21ca43cc3b1076a369a430c08912dd217613b896490133e7c7f1472587c23caa36bc5bf0ba919d604a81071cad1946154836f156a0b3a325c03300e1189e77982af00c1185e1f088668c2316442cb4567918e149e02183fc8a2b099c0fa824289f714dc26144ab873200ec0384467877e334a218c07f00990ace084808f0c4d0a6e56a8a78851f132c2668c368493004c02c420f97322e3c5cd83bf026e0a9c18f870280c7018c42f84f510c104a6404885e824b159c2af406389fe13e442e40058046012a000cf53118e000408c89af018e09d422e858d000a065c549853900c61bb414d40f38c9e19d2031c0810052018c308861713f2193c0928109020a041c588809b036a08f44e380f301b631741248c8081e72c6c5188b16800b3d4c000800501e60a6a002c45d04ea02047a98001025200a4147819d000a083c06780d1038e2d4a107c20f038e2c5a107c27501b631d4142804d1902182c084820e851f020403181cb0c2e193c0928109020e2c6c06d8c80825300047a98275050203cc4b2829a81e7231c00080c700861a54058400582323d4c46380010bca11fc1fd827508ba1634218800502520a0418d82ad1ca604644d780c712ca03cc14d42818502036c0678c6a85030acc58c40f392a605047c38586800b0c6c08c89af018e010c04082751f260a3c1408253016206d40498b11020a04943258edd01e600140e38b4d047e2d9a218c11901023d4c4638001018e179423d847f008609d422e8e23086610f45888105024a02c432580931dba03d2094c4310636179408c847f010209d422e8129073e27f414d84670c2e193c09281051622026c5f3429b8536036c7a7420f8c9e0492094c31b023226bc0638043010209d454c85d5036a02c45888015002e0414092864b0ca21924309867708ce083c7d0812888632c9406782b381a22d82107c1951856074c28a887900ca0e1417c41298252007c06d820f18b90a6e5a080d1162904a659b887d0565001600f80db041e31d2000c1190bca231c23f80811ea6017c13a845d025219343258f010c262d642188b7915562dd4000800500c224ac76d8f02800b0a6c555858d1526179408c80811ea6231c13a845d02521934780864b0c262d642188b79000a11fc3248a99036a2dd400084ab09f6018c00f8515020a2c8a27dc05f1e1e13ec59c832d1a4513ee0cd8b7b065a3452255c52702bd0ace5a98b4f06562d5214dcaab0b1a2a4c2f285d5023202047a988c704ea1174094864d1e02192c3098b5908622de4002847f1ea22a640da8b7500023d6402182bf053609fc25580ad04623efc1598019026a2224262808109f6149e17683d68a2b007c3518b3d076e2cfa27dc2f90a2a0e1403284fb11fd0ace00d8195056612b60e98526895702c438e80151ee6065433f81d310f2149c36b8725090212aa14dc1d10535082600a80b08003179423f858d1532029c15f83d7070a0bb4032800117020a5c075871d0e4a07c4104850109592e067b380bf122d2dd60148e4700c92aae218811915552c966358b19065a31924fec043097227f2555c5e51f1e11fa4d1c01f00c523fe00f80291685150e224877a800b163447f800508620ab408c85e5118e11fc7298e2f0086020413a845d0252192c309801f00ca0e1417c848b1d6e02c42c688ff000a10c415681190bca231c23f847b1ca60fec7178043010209d422e81290c96184c00f8065070a0be42458eb700c611645bc8b591ea6017c075828f0a86006c7b781411e1d150e2c68005055a0e1417c827502521934366864908a20fcc1a1842b00363dbc0348b291752042422486a30a861f8247fc5e50232231c23d847f0862116471782ad1ca62de413a845d010204a432586130c9a1b3478083fb1ea616341f98b81134610ac5558093015a027460189170b0e23fc2458b210a061c92555c119055a394c021808100362aac0838b2495570ab4021801b1c5e394c48b8c7d1ede05045558b1501d60a3c5ba4b25817e000404c80631d463dbc0a08b25033a) (q (ReplayFast.packedGroup 6 0xc6435b8b8f09c6136c5d38ba50aa62e7c5d2888308a6073c0e48e5d166e3fb235bcc8f0d6e2e7c1078b8b063213145c3810702de2e5c80690011fdd323e35b8b9f041e2e2c5c38107063213141da902282df0844647816e8d6f083c5c58b87020e0c6426286b720472e9c0ec8b970422030c0e9863b172240860bf8ca48d6f083c5c58b87020e1ada806c08b011e403280fc31d060d4076063805ca0370e541eb50198c0a405e5088050a0230234044900d9716083c57d500b81123f8a804c0d11741401e31e86b9061d40160459038a007044c7934fff875e0aa41b74ffd87621b1c7908abe98730d341248e26841f083c7fe8c39174d3ff60eb820e9fd3154c5cf4c3998722e940e48fd58aaa2e4a4f8c6610d720c32107cc39174a27c45d38fd50a16017402a8b8d00722e842a9820f1fb70d345cf49f1971e30e45d281cd172627c45cd8fd500ba0d347e9c559173d27c67ea8c39174a2e847e98b9f11062e64153832b0996142c5c6813713e130e67ed8b9b1fd22e9c7fd8c39170d3f6e1a78fda9ff707345c94007822608447938ef91eb2001c0b84e17898a0c6c18a900f173526fe5d383b5077e0f041dd8b9f17362e8c5ce8317062a385c24989bf140d385e18a8e5f137f11641ed47f9837606643fc48a9827205b23a5ce1700991ade4df86b717361d2c7fd84c50992389c4548ba48e97196432e8f2f1c96030c05f821101322e5c22981d1171a2e440e5874b17253fee55e845317191ade4df84cd077e1adc51c875306222e745cc82a5072a2fa601c8be88d6f1ad435b8e4b02fe02fc003816c937f0c6c1a6835317362e6415383bf0ea61c0c35a8007137d3fe60b58e1700a127264ca89c89fef15645d24ff380463f727f8c3b5174d3fb65c88b8d172606ec0cc880298733fb45c7822717422e641538b9501c622ec720805d171a00741ab8137173e0ec40488f6118721ac435b8f2f02fe05ac1088b970e963fbe0e88b909fdb3fa47f5c1d7174d3fa65c38feb17263f547f44feb9faa089c5cc83bf17422afc35b817f0a162e340e48b8f099a04dc0b8821103962e5a7f4c05d06ae3f9e2ab8b9e9fc30d5c02e4fdf852a2e527eec08b00993f4e279830107863f4c1ac8fdb80ba3f560718b949fa700e47208b949fa3044c5c34fcf877e0c3a7e6c2ab05522e6c5cc8fcb869222027e4c55517493f16048832908cd39561ca8e549f7710f472f4fb9899241ba7dbc117021e2e8c21e8b889f672e2c0848faf83b22e5a7c0cb871422415a71fc277172d278e57d8901865a2e82457c557174d22a60098e3e90cb15540e58b928ea7133415383bf06211d2e09c8199030222a47c046fb8df63f344f14745868e319a20ac4150e8a1d4c21384210e95109620f84251201218e431886504ce21a244bc89704ce22ba7d5c0d301b2036c5f54fa591da2272614cfa518520e345cf4fa587260e1c5ce4fa39c9617ca4dcc2a713713e8649a8b4f1279188e2c586229f27004c18c49b5811e0ed44da4f8f8c6a3cbc7c84f87820e030a51fc07f147d3dbe01d80b6969f00fc2c5858d169d3d9e063823a9eaf010c05b4b4f855e2d3a4c3c5890476261a7a9c07d15d93d3e11d889c9e930e646b84f3d8b1208d45464f2d807e2c6a781cecd0bf24082742ce850e35222e130826311153b3e22587629d0b1d9c08e875c9caf028407e48ef894623ba71cc2631d9d1fde3fb882e8d670f843594e0f85ce25d214dc29b19d92d2e173866e936307c44d84aff9e423d7a57ecaff16962bf40cc8b009697066c0ce8b38966f2e342518b9895ff2bfc59b819f169536a629b84ba9b4f02b40744bdd85da2f7445c4d0f8f3a112c3cc4d01802e0fbc660c0fd088530de51687b296f31f6422587e88fab112c3ea41ff8f36111c3cc418d831a396207dc01b01f607fa5a8c44d0f392c5e29c82f31a012b560c8825511f701bc0e1489f84c223ec77247fd84c23d247724563929a158c572472b9f62338a33dc329066a2de4565456386522b2a03ec72b15aa029c2b4856f162e01f40748999151901f63fe807d1982227a254c6e30cf6158c254489f913e2c5c2c585690b1215bc61b840e9497022c0448a68913f01f439580e3113e031c56a8589129a26cc5398021012a02245254b1780fa1cac56a88c101c6257c4a6802115aa1cac03e85890ffa230444f80c7136602541ed8ae50116292e02586051dce2cf40608aa3041a0a1c11a489f8ffa01f43958ad506362304071889f129a0cfc1ed8ae4920b025406048df826e05c2460c58b0b121464546489f8b1616245a847fd8ad215bc206845100fa1cac0958ad50b1615c42e885890b1a0fd43fe8b17120a237c5258e851752230444f825b1a1d2c5e56a872b00fa04ac2b4856f081a11441fa87fd1c260fd458b47fd8b12163442787fd0ae217442c688291752096c130881d0312092a68ac5951e7a35fa687c229039e092a67cc39b0d21334e2f8830e98fb383c42c4c2b8ac6081203ec72b014e01f407247fd985616343fe4c3b8b1616242884c2b8b1616346d44c038696146248ac29f046901f656a85690b9215bc03e83f7133a2ae4441847f122a275e1a4840e933b15a42b7895f13330d3c20749158b1233e43f4841b0f7d01f656a858b0ad216242b7807d13da103c1a7851880fb2454615846d0e56031c56a85690ade) (ReplayFast.packedGroup 6 0x2e941078b8b03ae074c0ec8b8f17222e5c09d8413098a05b47ac86730c4a2e342ac8fdb08a5104e0c08ba7039a2e4c1248ba518723f4a0c0c249174a060426284c7173630e47f442a19f2601620c0c181171e104c1248fc8830306045d182a10bae2e5a150c24910ca2e920c0c249174a083c5c58181021221945cb418184922e947ea81c71722072c5cb818104d308445c341819e3a19747eb86591fca09a413a8f1d0cb23cbc09d82610302065c0f5426980060a841348b89047a040c219843d173a0eec7e69014849309245d385f917360d3c35b8c668bf319045cf900d041e2e2c5c38ba109d70ec408380d1064a3c0a124c249172619047f34249839a2e9c1138b9909d640742fc8249173517e63208b9f17420cc41da900d041e2e2c5c38107054e3b52275c2270c822e7c1a7885683cb0ec418e81e489a70ce45d04467a0223d4480b4437970e044c7c04373865a0ce42728b9a851f123426041e380464044026860513f226f42338b91039e2e3a0b7cba1174a07345c9864115f605bc5c5901101b6078c028860b0c9e40440ec8b97021209dc234812682df2e8480881d3051e2e44302816f03ae2e3a147c20f15f6405c0f1c339065a2e640b58b9a82df3b8474a8b8704223eba0b5c2ad0e8903167ef8b8a814b2bec5c38a1120222e4c0e48b8f03962e5c0e68ba7099201dc0b7400782062e22001c017170e000c5cd80a51712001c1df83bd076e0ec45d38ba3173a2e7c21e837b1c5231645c583d31742075c0ec80d1171e2e5c1478bd515f5001e0f18b8f00062e6c5c3816b018a0dcc5d384cd000e2e5c0e581d117262e442ab8f1d173e198435c8a390ea62e747118b98818b078c5c7800317362e1c049807720222e4c21b81cd038e03145d38b910c761334810437383c62e3c5c3809306e505ae0f18b8f170e024c269816b174e0dce0ec8b9702263b5a0b5c4d3014a2e240b58ba3087a2e7421981e3171e000c5cd8b87099a001c1b98b970a3a3fba269c16b17462e1c049807720222e4c21b81cd038e03145d38b910c6a3f9427541e38bf22e2c1078afb09a613145c381c9172640440ea8b9702263c9c79080a51712028c05080031736255c4aa830f0b460cbc0f145f989a607245c99011170e07545cb81131e4e3c04049800f1d9a1ba40638afb1c2e016a275c0a51712000c5cd8433087a2b245ce44d383922e4c8088b8703aa2e5c0898ef883c7161c2698ba482d7024c5c381e31eb63c040b58b8f022a3c9c808841383922e4a0f1c16b171e08340018451014a2e240518015082605e20b5c16b1726000c5cd81e3174e13345c38093038e072c5c88b9704223ecc7ad41e39ff605ae5c38115012640440b58afb041e2e2c8048ecc80171334005416ba0222e1c08a81e2801717e40058310814b03bc0528af900073bdc57d816b098a000c5c3801712ae25542758b8f04222e5c5528077021a02ec5c480a1014607445c8813b02da3b843028f6100a12a965c3800309d62e3c1088b97154a05ac26281cb03a22e4c5c89011200113ae0b584e309b607242754ef782d60c540078058954b3bdc5528b969def05ac0018b8704222e3c27181cf137d2a960b581d103b226fa41dcfef172d10de5528b8682d72e1c0498017063210dc5cf834d15f6284441d807b00f202fc75d816a9077000c5c3883b17262a960e58b97039208445c7483b802e0c6421b8b9f069a2bec1a58ba5170e404441d8113172e07644328ba6886f2e1c21b8113172e284e0e58b930aae1fe60ec8ba6886f005c3fc8afb1422403418c831b170e024c21b47f9802e2e8418c820f069e2e2c5d28553174e07343fc8b9290772e1c0f1c09314223b32001c00f0006078c02c8afa83c7078c5c99011002e000c18c84c51742284477b8e4b0c163ce45c784db14262e920f1c01700060c640f181cd038e26fa001c31b154a392c305883b15f6000c5c781c917262844808805082d70d2c1a28a11174a3c345cc400390762bec5528e4b0c1618ec0bf831b02d6000c5c9807903c520ee552863d041e0d341a48b8b173e2e8441d8b9303c607347f840038636000c026416b9e9a000e001816a954b2e1c55281071716083c57d8ef7970e024c50880c0954b2e1c04980c483c72e1c0498017039a07240e581c7174e2e3c5cb8b9102263bdc793900d173e2a941a58ba5099232940bf834d0c762bec50881e2954b0c642628aa51f673afc6524ef98126005477c820d02f13d8618d8e49174a3d2e1a18ba09e7741bc81c8fb9098a00945d284e583622e6226fc4df09ca161a71fc3b51e4d323e30286a3166f3f445cb485797322e6c15383b1063640340e68ba710ae2e2c0e481cb171e2e5c26681091e45215e1e1820f06b520ee35c8b990ff23d845cd47f99fee22bc2368119201a0d3c26a81b115f62e6406d8f3b0c16193c7d981d91c7e049a320c35700ba031c147432b810e036c025428f974209245cd820f17161fe45d2832b051e2e4c04684eb03b2075c0e98b97171e2e44084827709963c7432e864f0c82049a275cb93174a15545d3428f973607240e68b8f051e13ac41d47f984922e6c7858b8d0ff22e4c1138b9903920a9c18f81cd171e3d2c5d347f991063c2c1248b9b17320a9c18f820f171602340ee8b8d170e041c76a83bf174e074c3fc8b908d6f004c42b42498492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba641a82c68d6f179454c465d8946013c57882d08cab025c4ec4651877227ba0c2c13b030a3e4231fc09f1ac517ae18985a707c216341748349068e23b43318da7111e051c00d45d7807601ba297c52d1562070a272c5331639134e24d8180892b00dc02d44758a6a064412a81c288cf16842dd445587d60c5c2074437892a0c5c27343db808200dc0744397843605d40ea8627120627221b9c1cf14f10dc600b801301610ae605487d0817b02f45e88bbb03322f2214bc1d70a5109a629c84c0841f15dc38741e38a2a3db40c1863f01e9061e29a81910a5906061bc81de82df16342ea40f18736387a062c09b01fd02f605e8d75033a34aa05ec19f0336347205dc2a913cd02962998454801702f475d8fe28007002c5cb800314262e7a005cfd100162e440018b9f014a074c457400b80062e7c0f1800b173602940628b8f03022bec80890011e4e13147a8800717320ab418c818115f6029418d8466800f009419a8fdc8007078c0058b9b014a03145c7818115f64044001816f03a62e440038f2720023d4426284751c5e2e62003c00303b22cda001c00b1736060457d80a5018a2e3c8088269166e07445c88003098a38bc5cc8025000e1af47a88f59009202ec74a4007852e002c5cd8003098a0c64152820f173a2e9c1348b3703a22e4428e81e31c8e0dba001c20f173a2e9c14b8269166e07445c8851d018a2e3c09d81e300063c7432c8f2f1fca061c11e83d7070a0dc421980f1000d09a60f180a5018a2e3c80882b9200209a441d42b9814a03145c7901103022bec0f18ba700162e6c79d82b9174a13141b98ba084d3078c05280c5171e404413488b485732e9c2aa80a4852f2e9c0058b9b014a0d2c7e4420f974e02940628b8f03022bec808820f086e2e5a107c00b1736060457d80a5018a2e3c0e8886517222e941a582ff098a1ba478e8b991dc2009430284d31e99078e0058b9b014a03145c7818115f6404421b8a11172e07445c88297173e078c1078ba71c5e0eec5cc8b9d004a0bfc024834b0c0a2e9477084c91e390a5e05280c5171e40440c08afb086e2e5c1da87f8841f078c05280c5171e40440c08afb086e2e5c0e889be83c702940628b8f2022060457d84371f5d002e0f1807b0015078e0628b8f03c62e7c10780a503022bec80889010bd502ee05d8b86841f1334265816f174d002e05280c5171e40441078ba7077e002a107c1e3173e02940628b8f03022bec808816f09960cbc0e98b911e3a3b8480c41e3818a2e3c0c08afb014a3f145d38faf0762060457d8329014a40447e89062818b02940eb8ba71fce0294062831b03ae2e9c808818115f615545d2834b06a22e6c5cc83bf054e0094574804c818b075c5d380a51f92073c5c881d7174e02944ab895503c62e6c26d831905fe0ae45ce852f0a3a031465e8e79028a2e52062cb9103ba03120f1c1cf172207545cb81d7174e029480883bf041e078c5ce8e55055e0e54711851b04420be47db80451f0a2e347e389bc83c7073c5c881d7174e147410780a503022bec14b8b8d0cba078a14bc13d13a5083e0c08afb17320c8c01281d7174e0efc0ea8b97014a40440c08afb1fa240e2062cb8d0376066440340a59726083c5c981c7014a2e7c5c984e517223c747ac900d039a072c5d38b371c7d02965c980a5174a03140e48b8f052e071c5c8813b06960f6c0b78ba71e8613940f58f710396065c5cb83970cb23cbc77a8f91173a2e2417f8ba713fa3eec2eb8ba2872f07ac4ab88a9194a2e3410681ad172a359411a4297814a2e94062816f174e071c5c88f43070a139409d81cb052e2e5c1cb839f173a2e641dd851d05520dbc35e86bf1eb23f1c6528267030d031627280a5174a2e6c328816f174e195406283d70d6e0e141df818115f6071c5c88297072e0e7c5ce8b990a3a0c8c1b7906106151ade15582a7173a1ba45cc40c586a22e64153818115f60d445cc802517420c6c1df830b0d72183c0624655841e02945d286511736060457d86b7173a1ba45cc8323173602945d286510d6e2e743748b99054e05bc32a8ba68dd30d4480d46b797360294328816f174e0efc27282ab0cba0c2c3588f2f03d6071c0cb8b9102763bd232ac3bf0e0604ec32a465d8302278a32ac1c7172119465cd8b9f0762060457d8329201a13940e58b37201d0a5e4ab8955052e2e52272c1c9171e13140528ba50caa07345d384cd1736197417f84e5173e3d0c71782b703d513960e380a5174a07345d381c9171e13345cd84c50cba0bfc5ce818115f62e44272851d07860eec01283351852194424f85128cbb0c6c0528ba5039a2e9c1a583471732060457d8025173e40341da81cb1422323c025465583922e3c26280a5174a060457d81cd174e072c0e384cd173606c45cc80250caa144c17f80690cba2e7c7a18537075519760c08afb066a23d232ac0a5174a060457d831b06962e7c5d0900d076a323c062c32b018919065f3804c8c4b04dc0118fdd02ae195430640a5841e029426486248827237c124c0230e9502960c08afb03922e3c0e38b91014a3c747708605202e06047a58afa841f07245c74181841e2e6c1248ba508262e3c2658181174e19045c98559173e220c5cc81d306422e444f88f1c8c830604312c1cd174d17e601c8054882706047f5420f83022e9c0e68b930492) (ReplayFast.packedGroup 6 0x13f61308ced1e223b945b9886d19010a063c9828119e6328c27e8c4685030a045b980cf19010a0613b826305021e0c2c7c5a70573072411440d58166163c0ff80b3079e098415c8c21084203544bb8fe116e5163e6798bff03fe0984387454d8b8e17442e98c2c89fb098c37d446f89a206c2234c3e11c620ff2220c7230e3a11a44bb844107c219bc4638ba5163a0dc41a380b1013a3922234c71f0e4e255c5cd846182323c6a22fc7230883111c39044218fc6111c3ec42b983fe16442d786ff1d123e0c3468b9b086a0ae21e7c7ad088e1eaa08ec5d10b8e17342e98c2d08f503de12b8255079e03dc08e85cd1e2a11640df83e90ba62eec20684771c86104407e8d710b4638c400782ff03163c1c037834b037612ec0a787b70f66364c3d84265962a1c9a08ec5cd04aa03dc22c81bf079e0fa42e98bbb081a219c23b847b1c8610446b8858f0b460f0c718811905fe062c1a58529097614f408e8ec1113e1bc446a84f511a1047644f87a109f2118207bc25704aa0f3c1f480f70b46169c08e84210ece099422087830f42098c5a8845f0f2e13f43048794888311a441c42658ece095c12a83cf01ee169c08e84210f261e141328a16884310cc20c8421119a23a44528cfd0ff2114439e88c701de029c73b44218f6e10cc21088350f4904761e7825704aa1d9c5bc844b0f3220ec3d540f78f3a0f3c12b80f7023a1eda210c7a50ff21e4208eca4107d204742e385d104aa0f3c22084510f4a0ff415788e5014e09842198dd70c121fa40f887f91cf61e445d38726823b0f3c5bc40f784ae03dc5f080f704ae09543c98dc3023a03dc12b8e4f04cb10846e086090f4d047612b87af01ef0fa43ce844108a229041e7825704aa10cc2e885c70c061134225883b0f321e5c1ba83790c121e8c3ca84210ea6108c681871108de15343c1826512de2e9c75c81330e3a03dc08e823b193d180e1f4879d088211443018b0d03e22e6c38a8e89040e029c1fa88e50fa5180e1f4879d0882114412a8d0f16a222f430488b70c06222c6928e211191180e12a83e90f3a11042288a4116a222f41bc88cb1a1e182445b83750ba2171c5d386030e751e7612a80ef173211440da8b9f04ae09545ea879d0f5e2c347d38f1097ab2f544728be097ab20ec4728d0e973f09540da83cf11ca2de25ccc3e9081922fe0e881ba879f0f3c416c59f104f0fa422c840c879f0f3c2e687c50b3e0fa433786df173e2e9442b831503610f3e2cf85cd079e16d2410c82119ca155468348218ab2154c67543cf84ae09541e744878b06088a1e7c48706ea167c1f485d10b8e17345ea8507104222fc1f4859f06ea102c4108a4106ca2eec22883ce9043395c5cc43cf89e620843da87b1090a209c1e7882c904313cc3b4876d090a2084242875f079f15041e786f29043208413085411d512f5624383750b3e0fa479844878b3e0fa42e689590dbe2f645ea83651d3a25643b684870ed52f561f48bd497c31eac22587ae97b30fa41bc8bd5881e2f462e981b106960e925e4c0830bf52e8e3da8ba30f651a363468f1092af255c7404a178b32099c38885af08a21bfc39e868b142d1fe612e81f50ff233b25ddc37508b211dc1e9840a974f0fa44638ba10e4a259424b82fe974b167c2074ba38a96108a5d0cb95118d102e1f4840a8af315e42074b9f96960fa42cf866f0dbe0b842838f30973b086413947078e0e2c325cdc2610e212e66724840e972f091412189b71d7e3c725cac0ad015e006a54cc105153101d66d4807489d7023c2754b9381a23e1a5c8c1071fb11ace2c686b286eb0dd46804647821e191a581c3b716052e3e1c38ffe971b0d047f94b8b8bca3602233c22f08cd2e261d8901e886f168c21b4b879db63c4a5b5c07f1f1110c600f84308e6f168c39b4b37819a3daa181c53106052c761f0856695f716f42b9857b0aa213b42df8e5f03b20182578c58d1bb52b4e04a8eca819703340654a958b7e2a5224bc1f9092d2b264f48be117c510fe1f0843f01fd2a960208e7e953302040914a5982f2083477d4a3981c22a424d1c19b134526e601f82af07360be22bbc43d07050c8619089b8897f15dc656433d89e6157a0dcc2ad067901d625f84bb037201d2509c49f0a21284605782e9080127c611b840e93df122c7088ad293cf05d40a649e38dc6120425249e185b20ff24e9c48b117126fe3508a1c8e5f14ec39748a987c222a41fe49579f2e3b924aac3d708ed243e23f888301c9240e54e82bf1aee1bfc1ee86fc920315042a2890e91c7168c20748df81c6017245acce70cca36c2256c4ad0a591bc6378855a915f0f8c22c81bf055e102a454ce3108ed21962c48e2a84473b8c111485787c2231c1fe804305f20ab4207428f8a620a3a230c59317b1117e5d4845f08c22a7a30dc02b059a186c03244a782aa1b8c7448c2b094d1586240856114b214a20c0c1810b0222fa41cc2611d021c443848461107111a61ff80a708d226c241dc2610b2220d42ee87110e3211a441cc6a11dc91fe652187150e323a2434586a10ff23e0a41ac45108c21cf407787fc8ff33b944f08b6a8e7f238c3a5873e8ea71084740474b845e16e21b3c3b106cd1d1606b89ce8e1f02a43d5470387c60de44b284008dd30b9427d42c789ee164c79f40bb877602ea162c6e910860b1c37482c51071)) (q (ReplayFast.packedGroup 6 0x32fc10e8caf0dca328c75e8665022a332a079c25501ee0354080800b003e30f410680c704ae044c77780c30cca3c0466584111c860b0c0798cc6803f035412a80f70202002c65b80c708ba095c1398cbf1976007c777866501be038c66584111c8618dc5fd8c3d165a0b0c5fc80890243331c78080f387723c9a00fc197018e003465180df01c62fec61e8b2d11463aec59e400d821203ca005c1b7001a03542e6800b018e117407b81970822390c161801f034606cc0d6818502420d3444182b712a906161918dde824303bc31b83050bd204e409089b719322eac58f807f0309048631a863d1e5e1a5c7c881211bcd06de00680d50016031c22e80f70822390c16181cb003f36d46d581b718d5003606a85cd001611ec07780c708ba03dc12a8257003e104472184390586324c0e889b71b0618ec0bf8273041a07540ec8d67001a37fc2a58ca4887310e464c811107720484367886108ad10e6063810d136e18f47258697024210e44308b8301c6374221cc3bb03b2381a182cd8b18ba06de0888438803f03542e6800b08f6031c22e80f7032e007c7aa81ab036e0c1408783230bd216bc6c5843918b917a669e8c51087310e41dc85e9136d16be06381391f22199c7a88f01201626dc22bcb1f01c631d2191cd831a76324c09c8f8f136d0c166f38ddf022210e41dc84570daa3c044db8c80803f035400580c708ba03dc00f8de7022232042088e43136e0b0c31e8ddf0d2e048621c83b908ad007e06a85cd001611ec063801f010604841828c7515ea0ee46e843058242002c07b84111c863734161c5cd0ba60c8a090c083021e03542e6800b08f6031c22e80f70ba6038c2088e4302420b0c0c2830506470ad47308e5f1a22062c294854f06310c166498b7d175a359a161cc9917062eb46b641218106043c0e781d713ba04840c286471b15061621c83b906d10486649812115e9007e0638bd701be038c0018bab0fea2c12005c01f00162f5c06a8473001617342d780ea81e702340f380f3024d002e00f8473030a035406380f7064617cc0058bb317fe3d540d581b703663dbc5a68cff19c23354673809319ee04e401189d52015002e22e80d5003e0c8c0638105010e002c5d589b70c763c04725817f0c9a182c09382c3179e06b47f18bb88587095412b900b04ee2ee45ed81a703aa09cc5e383051785002e23980d50646011c22e80e5010e04140c280c701ee095412b85cd0ba6065c7aa81ab036e06cc2eb8f6f169a297c049870f0de21c7c13981d5041a1d2c27784fb1dd6002c68d8c510586344a005c00b1082322a38fcc811bbe35ec69a8dd9136e0aa409c802312b51c3e6b98d291b56368463581391f4626da378c087020a09dc09388090c9a3144334cf01136d17ce02380a701c91536130854c8647007c23980d5018e11742f983231c9626dc33445f381aa11cc00f80c70c9a3c044db85cd163e16bc5d5432388ba0354239801f0646031c2f98669988e0414091808d175606cc63545f38cd2029c00f847301aa031c22e85cd021a03942f985af032e2ecc091808d179e068c5e38f9103962f6a2f9c10d018e11742f98bb3024602345e781a3035a2f1c09c8bb88be7029c07285cd0b5f228452f899e8647031c07b86f1136e3c04725864d064616bc0708b05035606dc5a98139168116be00181ab036e303409c8c0486470c8c378810d0132031c2d780e117fe023409145af960a3d540db8b4d16fa2d042f98b7686470c8c07080030366305a191cb0503662d8200fc473030a0354063845d01ee065c2d78323020a2a64101864d004e007c78089b70de32fd40708b1e864711cc0638c47136e18d47258edd0c263ad430586f101c22cc46718b6b070a0c6c37d8cf7071a0c8c67f8e6119f51bee7328f568de3311c0868099018e2ffc07a844717c516be06385ae8d1b169c7718fa4830b035412a8257032e19bc2e688a908e6231c0da8b1d08ba06140708cbb0cde117458e88c70b9a22a4239818501c22d345eb85cd118e03844548473018e11742d7cc75136e3c043268a9919dd15361338784830b2d341f085d10b8e03ac2d781850a99180e03f8a46830b02b41f084071c5e0ab474580eb018e2e745ca81470296180c5d58bdb178e06145e146038882180c58f8c47003e080a301c9b71e02193454c8cf319c2061466e45af81d62d340da80ad07c230f46518baf020e02042d784071c5e0ab43018b9d018e17442e38f331729180e1f085d10b8e3a2a2d7c3e10a9b2e94392823489fb0f8435984d111c51106087810d19010a066518c3d198e32dc66780c91b09082e096847a81ab03dc12a82570ba2171c2e68441023a114406a825b025a11fc10587110f4a0a0427e420b8b9a047412b82550b8e174407b812d08fe1144220820b17360a04463842109fb25dc7f08b0e8503173412b82550b8e174406a812d08fe072c13985a703a202cc1b883e107fa2c744768b4d0b0e06ec25986ec8417173412b82550b8e174407b80d5025a11fc0ec81cb04e607442e983cf07c20ff458e88c7057e388c5a680a7016214ac0dd8ec90f6a053c259820b0f61035612a80f7023a040422885cd0b8e174412b844108ba153423f80d507c20ff458e88c70dea029c058809d05023e0c33c86811d12385434487090d363a0427e87b70b3e25dc5d2846f1d6d) (ReplayFast.packedGroup 6 0x385434d847f0bbe3eb437a85551641050e2e885c70b9a050c005805301aa1c6c05989770ec6173405489b10232036c068847f1fc22c1a029c0f704aa17442e385cd00a607fc0a1c74b12ee0f8458e88c70cde2e941b8834711da3922029c2550f4a014c12a81db0b9a097c23f84510ba2171c0d580e5121e086415e81730b062cbc245814282e709542e6847f057a174c13485a71e16114c71d84bb069a05cc27682808433173423f85a701ee174c0c582231e0e14b47aa82190376297c22942238ba2171c2c18b2f0926050a0d5c05303b6173412f847f08a2171c1d48223163a19bc39281ab092638ba111c5c70ba2173412f847f03b6014c22883a9060a169c07b85d3067a088c1f68ec903f63314207849306320f4c1bd85d703160f6c295422383b6097c02985c70ba2173423f845107520c1419e80f70ba63dbc65082230b062cbc24983db06320f4c1bd818b0a55088e22880f70646088c29e806316510f6e0e681d703760744385432381ee0c8a1dcc4ff19290c8e2a78222860b12341828ec90646328414743a981ee09542e382bd060a07fa19ec017002602da191c5a71eae0fb47648f9b081d0c1658e866f015a205c0d542bd8f3e296c412405384ae08ec02942bb8b0634ba140c8cf165215143d0425f84ae095407b812d040607fa111c18b140d076e12a80f70b9a11dc23481fe80a7014c2d381db163a231c1b888ed0445076e029800b04aa1c743cc841f0f4906b62d3828080a7169c2e381db04be16140fd840f057606b402980e88577039c0758035016d097e44e81d5111d076e2d38b1d0cde121c0d5ca9703b623b206ac5cd0b8e174412b825501ee03540d588c7014e1edc3c9825f0f5a11243d486091c3a1e9c28187b084bf34e43db421b86322cba0edc2ad0e4906ae33788c7014e2c741f0859f12ee337c5d2816b068e0ab418c84db09a213f475b81ed173a02c43a580df040211fc0a583c303b60774103867f0bfe0cf20d3c81702b6130a090c1590db1035607b8257079d007e334864c8017095412b81210f26174c12b825501ee035400585cd08ee11fc00f874b0242114408080c704060c140d387110846096c29e825f057606ac3478a83031627f41dc41ab884614f4388825b0b4e03dc2e885c7035606cc0ed821b02ee0af454183b88577108c29e871104b6095c2e983a9035606cc0ed852b02ee2e8a12fc0f704ae235a10cce610576103a0d3c8e70e7d048600f80d502420c142e6800b08fe038c12a80f70202080c0d6820d018e069c0e8826107b5069e06a80c70016173423b845108fe046400f874b0242095c12a80f7040606b418280e30646069c2e982190366072c0e6870b0b0627741d4895711f108662e6847f01c60404101820d018e08640ec83db04be110422b823f181a31745a984391b11115e61e8b2d195e2cac75e4441996e08fc6b943db997e378c6108c8108722dca10cc5cd08ee101423f80e30e96169c106811908a2031c2e885c703b6096c10c827b144a161c34c8e1507b6110445a8cb718d636e45b08d4b076a043404583411f7111062aa85de87b72a7c1ed8b85199a326c6198e010873022c010898487b717442e38e4909a214441108e5f17a223e20d3c0f704aa04040ea8261034e3082191c01f01aa04842e6874b0b4e095407b81010ba2171c597840f1d9216141f583230e16073c0b981c902ee006c1dc815b037600fc13443b980c6144444d432381aa007c2d3840f07d617442e38b2f1d92048418285cd001611fc071874b041a0464063825b039607440ea81d91a9209ec34d8e890772006c1918ac28773174c19181bb007e0d6c13484ef00c62e1469f8d6f0c423802191c14f1ee50c1606a85cd001611fc00f8203035a169c07480530503103c46e81d5097d014e029801306260162029c1b707b6014c019831902ee087c0e588be84072c74463866f0e4a037c101412181aa007c2e6800b08fe048406f81ad163a19bc3928203855a06de476868c835b037c0d681cb03a2075444781fb1ede32840dd41ad81be17442e38f1f043e3b240e78f6f1942068e0e481ba824303dc12a80f3918e07fa00fc0d50b9a002c23f811908ee114412a80f70202031c12b8273003e337c06f80e3118e048407984510346069e1308ee5197e378c6408b730d32025c220808b1c2a177c1da8ecc834715346104121820204840d18895088e224a0d1c267197e378c6108b730042022c13381f50ee6290a0c2c045096e2712090c8ab088e22b200fc5cd08fe046423b8451003e1e4c079c29b0f05007e08c801f0dba007c5cd8790803f1e144d387b68017095407b8101001632ec00f825501ee035408081b3001606b40cb8121039603ca090cc3d175e329c01480c708ba328c083820281e7002c06a825501ee040400f8cbf03662ebc06382570cca037c0718ccb17f630f42088e430c6e2cb459e82c300fe048200fc25501ee0354080800b003e30f42e6820d196e031c22e82570ba2171c0cb8cbb01e6061459680891012329c43781a703462ebc6598113018618d430989a2834739d440c4185818e038c0708ca317f6023404a8aea81e7095407b80d50202002c00f8c3d041a065c0798b2d01c603846518eef17f6186465f8baf1eaa076414040f384aa03dc06a81010016007c61e820d196e031c12b808901e6))) (q (q (ReplayFast.packedGroup 6 0x17dc1ed800d05a215646ce8ceb1b5e044c04783af14b10b466f78c311bf200bc1fb82a905a100367028d0b1bda36ec236800c87b724041ed83f10aae34146fb8de5011a0eec21043f19aea36cc6d68da30a3a2e3a1edc4f908ad0a862d382a080eb04f413b8cbd006e188c2d380750543103c597857d0b0a0fc203ac07504ee32f401b813d00aa058c0ae8539018e08340ea81c9024e10ac4b1834d0886069c45d809301823c0415085551b6226d467342a19c020ed41ed407583ae07246dc807512c60d3470485591c0501d609e82770392073c01b805502c6057429c800b0382031c093842b05422cbc78580748543075c0ea8e031b7237ac61a8df307620244089809514b106b609e8277197a00dc02a81d5085608ac22182a1035910e615383ee87e339e44444277827a00dc74f8440824f049c285842b027a0fc465e81d504ee03842214277824e142c1f88cbd027a075c0ea81c9085600dc0b18303088622ec1158e3b0b02100423084b1097e10e45f78bf104ee2faa25fcc49190a09dc63644398856049c1f8813d0392142c65e803702c60754221822b1c76160420081d71176118424f8555063631ac63183f7005e12fc6328439054e1ac42fb82d0897f0d342a98c68896320c429f883288c332746468c4b190e31bc5fb827707ee20a222bc8311f2a208a221cf1f1c750fc6093844087df0efc791412787e232f42d38126828b2e542004127824e117409e83f1197a0a8401b862302c612c422181ad028a0fbc22d444385421042093c50b006e04f42218163093e075c0ea81c905420d5c063842b063611840ae819709de12fc0068c7f08ae0234355864f024e155c0848c8689df31a46328c6118d62fbc6318879011e042401782a707ee1a8c5bd44bf84ee31fc2ab8c8688c3075c0e4835708c222ec6228c410aae312a230cc7318be155c63b445f87ee00bc168445797e231ec6408c79005e0a9c77f444387e232f4285843b854203840d643f1806e10ea1f7c5bf0b0e0fc41f7801a888310ac09e803702c6122c71d443b827a3a7a21ccc6f18ca0c84631443185ce058a090c13d03aa073c01b812102b910ae1aa81d7006e188c09e842b03aa189c0b184b314f910ae09e8cbd069200dc0b184b31885108e1df90068843044c77d43db9b6e37a404890028753027c4798162824304f401b82551cb2058c00b848f0a72048402c433d807a058a191c44d0ecd0c1609d8182801b09dc00642c38a6a126c0c78528857b0134218802100050a861a784db05410a6e1948cb0851b34645db819b1a4d0a0e1c3851e8503167c2884181889e1eea05ec0ef1e2a03bc098828d03a2060445081d9044207540e58f65050214d414185b914621444031815f017a200422687fa850316fc14042838b021494221428183b20744360828284bf09cc0fe8dfa84bb39344db4223960641847af4219887606d41ff40f785ca145a005c0f70eca002c222876683770f840dd42078b2a2ed20ddc3fd1c5a1c920d8c3e1118e1c945ca82ad07f9068e13081a281e7145c65c40d585ca0a3a029c23501cd002e07b800b01aa06c40dd80f300a6029c463820704320fd43e8421984ba088c3458245012e3a246bf802d03ea0fd410c8435053508662e6811901ae11ec05584510c52290c7738a28840f029c46385cd04ca031c10387fd053610d43f1420784ba07d422e811908f6114456b8a43011a041c78b8a2880a706ec06a80f304ba07d412a800b00a606c410c82070cf23a2470a86830d121a6c12285991362176c67688d31f5a0f040688c08843306ec06a80f30432002a111c5cd0d361c5413d8461161908662ca825d03ea25c41038bb50cf23a2434186890d361d2413d80d109f22e5a079c1bb0b9a0354079867d1ce6046433c847b1c2a3a4a079c25501ee029c07941bb81aa014c12a800b036206ec3c1420b8aaa3e320ddc20b08a206ec38387908417173423d8119136206ee05388c7043106c666f85a900a60354005845d01ee095412b85cd032e09cc0d8845108f622a410584110232031c06f8e4305861d64131827b0d361a7434c868b0d0a38546b081ff0b32098c0fa8f471c163db410b813b136e18d431e8f2f0da63bd421583f5183d06c612a805304ae09cc66f89770b3e16a406a800b08ba17442e385cd04460fcc1f088c70cde103c0da83471d8a06c426d8e49098a141c04e820104662c9c09a814b018e037c215847f0da21b345a6817f0c9a06ec0ee8ad702e23fd466c8cab15322efa111c25501aa002c22e822304c633b42cc829b15ae1c54046868b0eb607d47b68a43158e034478b89b68447014c07b81db83b6204210cc3f50f15076e223878a823b034458340538b9a0474029866f0e4a076c7178203840611fa0edc11d00a61c9433782ad118e02b458e83e10ba2171c0d5c4970035014e029800b07ea1d8a0d1c27b02e73e5c7c64143839e068a029c0d500a604740b98142834f069c25d41738b9a05cc228870682e71d2c3b741438b9a014c06a847b023226c208ec0f700160354029814302e606ac132811d08a2098474687190d423b9406b845e8357014c06a825701ee002c0a181730b9a06ac228820a83571c1c21041738b4e17442e385cd07c22c74463866f014e02c47648ae3081a114423782610e0e1c9c7c189b10cf23a2408c80db01a2) (ReplayFast.packedGroup 6 0x12fe3908427097d1b7622688508db71a640ac45438a861dda36cc79708921e6a34bc6970f511b563b286d1888e1d8a367c6e30dd62a2c7378e9a8357270c0d546c18a821bca34ec69d0eb1099e1338a2c8d3b1a743b646b3933e071234ec75d02ba3ac234dc14f1a291a6630488af0cdd1a5e22487ac8d1f16a428b468d87c63b7a0f1c59503c616b2344c48b0d65078e0f186fe8d0f1b6c2ad46858f1211243c64445888a1f1a10dc48b043519fe2df897c8cf701fc4d145df863619ea1e3c08f078d0d9e0438366891f14242ef4245891e091233ec59f10ad1976011865c8cab036432a467b868219ea33ac53515a90f1e1d883c68cd303644ec437386fa0dca296c587132a0fec79b44f9862e13c21d4c1e1137d0d8e3f084490f9906be0d780708543207c4b5844b05b20df20aec3a90b5213e433a84f309f20a841d4815d0a5a13fc3b483630cd119d65a580628cd3163446d848b1d32083c59a43639c1e236c17385cb06c6037423f44f98cd213e43b5466987522c4453382b08c4f17947cc44918bca04ac52f42a189220a845a583a889230ea415084ff092118665a584918c123712150c3a90c4e1f120aecb11075219a417284f31b52124437485370542057430c466996220ea4332cb4b0561191e3238760888b11143e4464788921d9231bc7d7089e1f322d7c5e50a450a861d48637054213cc29c8e0f0b5d18de1d484f909fe18641f0866f068a238c3f5461987520a842d7c3d305610a861d484f30b5e18645a582a08b5f0ea42d7860907b1189e2d78a67054116be27f85ae8c4317c47c54619862a122c73685de8b0b0ffc4f08b948a0735c472a835e82bb140c0ae4425884a16122f9c5a3062a2b8a2f4c7ab089e1ea2191c3230ec1085612982148bbf168c53745af8faa1f9221ac4351d9e2122291c459115114862d781bc899f39142918451099d112e1b988e482df14ec0b744378fba11243e5440b88b2102a21ac44b0ecd0fae5c3862687cf16540f780a9083e2952122c2df1b5106fe648876282ef0fb42dc417585c20f9a0acc1bf1ae20faa01bc037048a162c27985a716960f8458e81591c420ff424582e11e123b442de8e1f00c205d4290821d086905d627981b103b205d201bc177006e169c41384f9109a111c42a441586fa06fa0bbc177075314143af42b18ec6113c3b04037848a00dc0ac8b4b05610e5e27c8830856300dc150c4f902b7216c225884c82b3141464b4037848a00dc2d284f3062a27ba01bc037048a13cc24588ff02b614e42d2858b02b20f8446c8f0911e1056601b824509e6122c47f815b0a7212ec0ac858b0b520a8421b8415056224fc16f8888854300dc12284f3091623fc0ad8539097605642c582a1062e006c4768397075208740ec8eae8a5309fc5004037848a14a401b84b90cde177a1f3c48b05e60f9a01bc4f3048a39742d28037055a27ba01bc2450a5213cc72e85c50916162c76485e9006e23b457845e9848a13cc72e82f30bbf14a412285370f8914a612284f31692122c25d858b0a523a8402282f71e12176e22d86168a5309142c584f3091612ec5a4804505be3c2417687da8a07003c179852909e623642c584bb0b0215ec2ba85028a7f14fc03045cd8b1616f42468ec8852f073c14b43a98b4a089400680e902360ea22dcc5a71e6116be6be81c08b3323b454b452989e6130c25e82f3102d10de24a8f350985086e247821a872f169444e839704510ac617b82b10e6e14a421b45858ea2105c3a6456181ce0aec075437387c62592135c1f704d60dcc4d4454d8b1a16fc1f185868a7f2d745c343e78b1a0f9c768452d85d20d8c01a84028a5706f419e81c08a53138c47145218b1a0ffc2b38a9102363b4228fcb1d05f219ba281caa50801133e1b287fe848b13fc2d480630b52069c2d3831515c609141f58853088e212a21acafb09d10fae22c88e082ef13cc1e283150b0205dc78c424590b216a40d3844b089a212c3048842842f0fac7454181899e0604475421584da39620fac0c90ce9078e7448a21118d026604c87c281df099c70a86891cfa114412280ef190502660d387950f821e1c13381f50b2a3e345d486ff0dfa1a2c70a86830a2a3db410b82150222026409d8ba9048a16544d084351c4a078a27ec17b0ac112c62a084b0897f12fc3dd44f583c22872277ce39112238e413388a68907120c2c9890289c314640d38aec899f113c3dc40b98a7602e225fc4470f7912c62ff85210ab911de1798aa108011186270858688af14d42ea44438bae02c4059809f0d0d05d60ba8e8e88830a9c166443b9dc218147a6420783de081a215c53b0389108e03b804a88431c345b543f18906133a1edc48309ea12921dcc50d05ce16d42e5897485070a0c2ad42d18b1a3adc1fd8aa4857700d402c42778b9211da0d6ca8d034f0ee4486883e824f0754030403785f60bdc29b8b48801b00dc006805881870e4c015831d054e07945ac82ce80eb108c061400d80ea00dc09e8e9f0019048680380be801b142c03a8cbd0876003203ac00d0a160384215813d088232f40ea844280ab39345c9400d80ea06b409e827703ae073c65e803700aa058c110849f018e08340ea81c9024e10ac18d8623029e05740cb85390542258c1a6812108ce110c71d81a711760aec721809301de3eec06086351fca)) (q (ReplayFast.packedGroup 6 0x1e642c88d4504c2068c2fe8183175238640468f2f0782042c7de424382ea078a110c0ef0eb9078e27f82b103c61d6210fcd1503de21d44698a1d04c633b47338549022a372c389420f9d221dda0bbc01702ed077e24c81de84030f9416e41f1841e0ee20eec5bf0b7a397c30e41db8bd61c920cac03b0885061e1d8829a82fb0cec32e415783de07c440540ef82ba03ba095c2bf07b903de33a84470e7e003c009895d01ee160c07f888c81df03bc19140f786f6061a077c0f7032e09d4034812b02ae0ac42c68eb301de05f421b40ef87c60a8407787490441055e07b819704ea01a4158858d1d66055c0bec17d1f1a1bf470a87050bfe164442289a11ce2296c2a0868682fb3e3438285ff0dfe1bac2c8876d090a06542cb41578b1a3acc12b8f8d0dfa385437f86eb086e1fb40be8d9b099d04ae2f28f8d0e0a17fc07b825702562e2c313845107862ea412d8157053d06fe2c68eb2832b150414140f782b203dc0bac0371d221d5a0acc0690ed103de0ae80f6829313fc40140f780d23e3437f80f7094e1d5a07bcf8d0dfe3a246cf878e81e7162c2df83e3103e125c0ba406983b603cc07b82b1091601a430b8df10292114446380a70db21c1c34b40f381e62d2c100414587c20512079c0f300d21f140ac81be81e70a3c07982eb00d20b6c476848d0a62162c54a873281ef199407b418187c20b842dc41498896239440f82af06e503de0ed814901ee01a40c0821b1be105260a485e500d20f5c23f81c905160a5410f41818e4a176c6b8844a81ef1f1403481db01ee06540ac84bf03010656115824281ef07740348201091605240e3819501ee19bc49f817483bb076c0a481dd02ba16ac31b41498402122c0a4853904ae0714348826882930c8c15881490cdd0886077895c829301a410082210bca0ac40ed826b106e090c02e81490b8e1c420a4c069091605240ca8174848704ac2b0422180d2076c100826b056208840a4866f00d2122c0ca85c502e90886115848b09820b841798f35048609fc1488220848717942c585d50dae0e0449042218bca0a7c2e38598832b07e44f3414983a2073c0ca814914f1080603481bb056107b646383e106e216e2079c5a901e5076e14782b100d216f424682f305c21662034c069056105f62f285a91e0a1504095823917f9055e0ee855e80d301a419140f780ba220402c80af080501a65a580f700d20f5c3134069969601a43af84270e3501a65a580f70b1601a40ab82570a722a4c36b83810afa15ec23b826900b61a4449b894f0389055e0ae85a90472374c07b858b02ae1adc25a866e82af01a40ae85b10dfe1a2c0ed85430db20d8c0be815683b716bc07b40ef86e20dca034c15d0b621c142ff86ff0d161bf42c580f70a621adc14782e10ebe076c11080690a7a0f341bd880f01de206a0edc58b0a621adc2f2817b0a46055e34285150db103de24f85a90d3a12341478cb90a62076c0cb8201070a0bb417282350996089c0f6837701ee09cc39d8d2d1a9a2d9c09b802302ae194c30a8ce317a62d346df833f0c4907b6005858b1162179c33f40f78d3a076c100828f0a62002c24682f105da05742c583770a5e1e1c0bd80f70e6e07b42d886ff07521a2c12181fe81ef1a7465c85a901ee0a3a1d4c69d091a0a3c29881db11660dde12a81910a5d093639586028403076c0cb869d0a6232e4147848d0b16127c2d4844704e609341d48235099608041a3835106aa1bcc1bb84170e7a104422c8732840308d42238273032e291437d8e650e76080428b8737007200fc60d8bd316ce036462d43a983b6002c34e828f0a6232e424685a9162e0b8447d818f00360b9c367424d8d3a0a3c0ed8447197212342de858b0b520ea427a83e90a1229147328201049914260ed800b0b521a741d4828f0a6232e424685bd0b162c5c17088fb031e142400d44f58d3a0a3c0ed8447091a14c4005852f02f605742d886ff0d1613d2367c58b0b7a1234284c8c719ea3ada223c675007e11d21d4c19719720a3c24f831b06a20d5411a84cb1a62355c6e7862516dd076e34e8531091a0ea41e782b107521a7414782e103b632e4284840b06450ea60ed83a913a61b521d4c15d1f1a1c2434286970752150a0edc69d0a6212340ae875303b61d4c15841db879e16442d687090d42076c22344f58d9e1a121e7c3790959076e1e784f503b51d4e34e8cb9051e16a43a946f396ce35346df8d2d0de6189239dc73b09dd1b5e2f286d688c316f42304787831e14ba3bcc4d1165d1dce01c8e411d4912260a08488835f00f40d747558fc611243e7475385ce145a3a8cc5301a62d0a3a4ccdb1efa330231fc63f08191cfe33a803b08e91b3e36c8e0b0d2d156e2ad83c30d9d111e3bc84470ef51cf644588968a8b15143aa473b8832106c1bbcec304c2098c44341df86ee077a39cc107122d12fe20d84be8e6f16f424982179a66085c00d4733955a12b2393c1d110f91c8e399887f083a1ce2390c0e7156d0eae29983aa8997073c0eb82208993355c0698c56898f131c26484cb1b91131e6a884c71ab91c7e6848b85019e326a38ec1c903aa0a7a38cc04305f51c566868bbd033a350a388cb8705391c3e49d892f063a24ca379c6f316da0c945b446f3865a2ec2378cdc91aba132c6ea46e992ee0f842cf866f068e103a372c5a7104d) (q (ReplayFast.packedGroup 6 0x74c6a141a1820e315a0b3c991131e1752078c57b05e214e4078824511fe12ec17281671f3a0e844cf892b12761564331416780b216fc2de83830a7d03c61c28539032e059c07881a1096e06a40e881d3056e0eb41b283c31e16252c4978ea31256244c4a383bf00563c945e440f182ce171c2bf857b0ae615f429c82a505be089c07881c514c62d72078c5bd0b7e03c41d081a500c224ec495855703b2251a0b3c57b05e2171c2df85bd0a72059c0e189c10ce203c41138b5c82cf171c2df857b0ae616f429c84b702ce070415b83ad039a397c7858947126607247518927039624942788909099a08fc7784167896e16fc1c2819705160e942fa8f0b1c5201844978ea3124e24dc4a181d903aa0aa43288167124a1afc28e81f6874b0a2c7ce8539096e15ec17885c7032e0e941dc83db079a3904544829d07bd0f361b28ea3124e24ac49d894b1dda24944a383b102760764484823f021e302a145cf9d0b8e15fc2b985bd079e0a7c14583cd133e00341148a670a1a0f7c34e89008517171c7ce8539032e0a2c1e7829f096e0e941b283b907b60f741efc57f0ae616f42e0899f0452299c286869d0aa2106455343dd9d46249c484893b0cae252c492823f076222621edc1d7001a251a1e7c1d90772059a1e6c73912390ee62a08f7a85173e742fa8f0b00c23a8c493892b123a24dc0ec8105011a251c0ea851d07760a2c49243ab839a14821bfc51100c63752152c58b098217142c34211887a0dea104c59307e235da0bcc0110411049e0af81291419006600980590236049c00980590b7a005c00c8179054a154457d81d909aa01844998efd04210a96093801300b2005c00c837f16ba253c152437f802601640bc8925128e049c2e0892b06fe018449b827303a20a1c1dd892710fa24747a0813b0a3a3a8439c81971ec50dfe009801700320d94152cefd12960846497831f127d05e6093801300b216fc2de80170032073c0e481d5124e24ac484806103ae3d141b28e5f1dfa3a5c1bf894712961c3c4978919070a0efc5c0810f16e2244a093c01300b2171c2df85c30b820a9400b8019075608440bc81d70392075426d84c5128e24ac09389091266155c7a284ef1d2e24ec1f7871d123238a44cd42118b82005c49283b903b2074c48489271d2e246411f88850422245a1dcc57b0ae616f44a384f911e90eae2bd85730b7a198c1d58afb128e13a447a43ab839224ac0eb8555128d0ea62ce8564874f19bc1708f3083c3078441742b98aea160c15c431d87260b3e18e86150d523c8415381e5059e1314509439181a2034c599428385062b721c5c5e510550db620384050281047606b86c506d9035e1d783870ded032e5878fab023a032c06b8b12823b3eac08e8b0887030bb427d43779aa20ef46ac4375806e38621b9c51100c6198a0f0c1e110050d8e4108d051a16155c674428b82763d8a12bc25705161482182c99f074d02e62df80b88547169c15140f3903e03cc0c042dd85ba06ea175cdfd12d6375a16ec3e1092e06c216dc1550e510a8e0fd8224853735e44d2428f8b96174c15142838dc20f6a13fc14b11f509ae36e844484d3153c4ed425b96b21102121c5bd04fd08862de8456843f15042ad420f8a322bb20bdc0191a2d056e0af80ee82b30dd422c8d5f081503ee27f817b02b603ec34e81591a2a053c10781df84aa064461f847503be01ac0e58e58841f3a442ca85ad0e121a8437e86831c2a087c3ba415b82f603ec748869d02b21e143b881911f1a384c0ef8709029e1a840ad417b841e03ec2ca85ad0e121a8437e86831c2a056434e88b3043e16542d686fd1c2a1e4c0bd8c36841f083c0cb82210dfe3e32110cf8d0e121a843458e89044203ec34e851b11661e0c13d8279175238641ef8f73011a042c2a481511ec5088607d8784841f03ec34e81590b2216b437e87091c2a1a0c3508e9110c61dc4107821f9782087a107c86910e605ee249817a83ef3f1c182415b88ea088403581fc81f713fc7c680fb02b6095c38281590a7612c207dc0fb0ed9056e07d8f8d0dfe1b8c24f8c4f14923a443bf40fb83ee03ec6fa876681f705641bc80fb0a9e029207dc15906f207dc2998f8d0dfa385437f86e30b220f3c2c084810932126c43584510bba096c0ad84a5057e1c0c1d5840104a600ec07d415b9f1a1bf470a8add02b507de0ac85bd0a6607dc549856d0bca095c70d820f037e1b52107c4e510d614f4763417b9f1a1bfc3458a4d0a2a14f40bd89da83ef127c7488771189e34520acc4ff01ee053c70940f781ee05620f1c00b04b104ae2eb8fa881ef0ac40fb81e3006e03dc2c88de10f9903de0fb82b103c600dc7c686fd1c2a1bfc371859101de1ea410780f70a6a1e5c135812b0949088635d8d87187d07de0f1822103ee00dc22482b11d22090c54e8269051e1844141428f8c220d8a141c0370fde3e342d286ff13c61532134c1f701ee1dec3be85a509261532121c1e3006e384c7488449057e0e2c1c884a1048603dc40f86c106c5090e40f877a844308840f1803701de090c74186110fce1b6c1b14243806e17a422786370f3209843a7422183c600dc1108e1302a2090c0cb851b0892113c134875b09060a0c3ef8d4504c205ec70c853d13f90a0e3ad81e3006e0f8c1ff80a71a7109fe2498ed084d7351413084fc84d3) (ReplayFast.packedGroup 6 0x404c06b400198ae00046a780cd006a026c6548047000a2d1c012870d07b5001601a800512d2037466b8d55013632a40868d57019a26dc780864d139d00160028035013e011c04e8017001e005400f8d511432286c1a68e271c92101c66f888f0e6e085c26e8d5b177a3d240ae88f7091629c443b81890131011e04f809d002e007c6a880011a9e355c50c8a1b06360cdc20040358002353c6ab803506360ce4136403580020314654811d008e2d1c01a8b7e808f335c0008d4f1aae001422e80cd008e06a4075860b0c9e2a6431c8bbc823b03146548d57000a117406689b70c7a392c369860b08520fcc08e865b168d04760668b6b1ede2ef2062c11d1ab204540f181b50002031440f80b301ba2d1c11e8433016e001422e80cd007601045de8d0d16d601fc302836913f20f044e381a51ab9078e08e8d57003e35440008d4f000a11740668cd708f2078c5a380eb0352182c353842907e602ca0f1c03506d5047600f8d510002353c6098237018a354c1fe84330166047466b80eb020e00d402c834d1aaa0ebc0478e86823b00046a7800508ba11cc06e8d55023a2d1a0d4c0250655007e00f80010cdd007e62b81e3003e2ef443b853b060200046a78005019a286450d841108b2002c0628471195209746aa401f8602001422e80cd0352355462b841108b211cc0628cd7003e32a20f1cc5703c6354c1db85d7177a00046a7838d1aae0c7c066830704461ad421983b883c7175c5de81a91aaa0c04002845d019a315c0f1837708e6335c00f89af1951007e00f8a9883c7355c0008d4f063e001422e80cd060e1ad472586a7136e10bc65480f7013632820d4cd570002353c18f800508ba0ec415280851ffa0f42000c1a91aaa00046a88d5711062d1c19681a91aaa220c5a38b4d177a010c0668b6b0c0a182c77386a703c60fcc05b809b04b5078e6ab800508ba033421441a9800235446ab80cd07620c940d486c70d863d440f18d5305762ef45b58b4712d2037462b8cd7020e0c2215dc39b0bad06a60008d5103520aec6ab832507620f0c021800508ba033416b8b47011611041e88bbd070a2dac79b82fd0c160d8435384b701ee10ba16bc0011aa2355c4b480dd079a315a15dcd57064a0ec41578d691aa6078c36382bb168e220406e82d719ae1a441c183c68577001422e808b08820e0c1e841e39aae0c9457f41a99aa2355c19283b1000a11740d482af0402354c3488bbd010a0d920d4c3f31aa2355c19283b1000a117406684290d961b3435786c71ebe354c208845906f62ac41c28bbd010a0f42000cd57000a1174066841703522d1c1a48e511eae0fcc62b80011aaa11e41e784290d9611641ac400183522d1c1a48c57082e3d5c0028421177a394466b8001019a286450d83e308d20e7c34c847103c6031411e89cb195106a620b8005035235541a28cdf1eae0fec1f18e21057506a62108bbd055a00140d483850712354c73082f11aba154c6ad834708150bc60b58d5b0ab207360e68d46835303346ab833f16d6183c364807f000a11741e883b51aba06a41788d468843355c0668b4d1aaa109c5a3808b067e108422044278086230a20bc00508ba0334049809b18ae32a40868417177a175c5a68d55084e02fc31e86c9088222045a34441969a35542eb8d57000a1174045833f056d109e066831b06922d1c04582b708431b1c7a88050882f315c04d8ca9055a0334203831b069210845a3440798ae026c654810d013e02740498d57000a11740668a19143602fc7808e4b0c9a182c54c8cd71ca22d1c5b58343080339246ad43f18672355a1f7c883168d0fa61968d56856f0e141cd82b707a10f966a1867b1a8d0f8e1a283d687bf35545a3833f1aad0f765b5807f0b350f6e5a380cd009d0e0e1c48bbc86131abc7738309001202fa12ec25d17110a961c2839305490aee28c81a71ab50016002843484db0aec5a3402b94e21d1a002c3831aaa355c01583cf0f7e09b46a883dd055a0fec1c18d5507b62d1c0458d570056315c1e780cd1432286c236846319ae356418c8e5307be32a44db8e4b0c160014686836d174204ba1efc043013638cc0da43dd87b62d1c1c18d5518ae03346a7881f164a18141accee706b10f6e01582ba879f0cc419f8d4f168e010c02c43cd89d6335a1dcce4b06b326dc0628ca884db355c1c18d55064a0ec401580cd18ae13ac66b8e51168e022c8338af5022632a46a681b504da04c2015c38306b20ee46a886090636355c6aa83f3019a175c5de802b1a9e0b641aa8b47159e034472586a71aa610a42318d590422096e65489b718ad00ae5c4802b0726096a1dcc3470cdd0d6618d8d57070635541f980cd077218242eb8bbd06b20c4c5ca83cd0d4e182c5b58b47069219ba1e6c0cd1432286c214842d08c603dc1b68d5886b31bbc1f08d5b06b20b9c1e2806287730e0c33782e70772398c37780631ab50ee62fc866e874b2c941c382a915c2181a1c1ce3507b10a962eb8bbc81a30cb415583b715d22daa066c2a501a2335c066865b180d03366ab80cd18ad0d961c48b5485170a2c35242f1876a07346ae42e58726186a16fcfb101f103460688d56856f0ebc6a942a589922d1a068c0d118ad0a2e3578b88848b15646ad423f9e423f3a113c5571a8d07de19c8343065a353c6ad816b1aa106a651f819b034b))))) (q (q (q (ReplayFast.packedGroup 6 0xcb46aa8d5107420f8a04bcb470042021c43d832a80e701946a7803d1a9a355c039807b969a3552039c08f08da0acc36482b70d2101b61c68bde80cb00246a98d57007a35340848065168e0004603806d00de2ef4040838d16ea3ef2037c31b133d01b66ab803d1a9a04240328b470002301c1fb82bf00da023c040808d1aaa2ef46a380331912093c6ad806f0d4a1abc1908d51069a114c68684c3080623ba037c0091aa60aa40008c0707ee00bc22f82cd09460e140d78d0c80db00246a9810900ca2d1c1548001180e0fdc0178f270d520b341c2838d11422ef2032c339010e21ec0d4403d9aae01946a7803d168e0ce404381a91ea20684793403d807a07646ae403d80ca00f40e881cb0012354c6a1851d1a9e351c03683571e1634344de866d0b6e391c05d406d9a8e15546ad4065807a0fbc0008c07019a021c6138c56807b35540ec8d5d0396089a01cc00106361c82013c99f177900260008c07004e32a404b8009177a355c01e8399073635546a78039168e022c3344039807a00245de839b1a9e0e646aa83851aae0004603806500723542032c03d00122ef40008c071aae0e6c6a783f7005e0e646aa833108060e140138ca9012e03340328d0d13a21eec318834f0d5a356c25182d480cb00f40048bbd073235547ce8963048a351a01ec009177a01cc0008c0700da353c01780271952025c0048bbd1aae03340cb806f002600cc01e837d168e343428d83390316350c09c81830cce3d442f78b2500960a9c6aa80651aa101be004806f177901b60048cf91779011e23983d880730a2c555402780122ef40138d59087a304c0808015001e005c050806f00da15dc35d839d031209540ec81cb150614aa013c009177a009c6aa80391aae000460388a10736353c20183f70ec500e65a3808b0071009e0048bbd1432286c1cc80271ab222840378073168e00e40098089010e0df46a38cd70a6a0a4c0d98e370261009e21e8f548013355c0008c07004e011c66b8081021e00246ac807b195210f47118d4f07ee315c0fa845d18b101ee0238cd7001202646ab40479aae000460380cd008e2d1c03f807b1aa20cb45b580a31952195407a8009013e353a051c047168e03346ab807b1aa20cb45b5860b0d4e181c2fb86050d5e04346ac8001180e10f40048e231a9e0fdc1538abf061a10b422f83bf09ee082203dc047021a35645a38d5700020ad403d8ca9087a3eec07f8101001e064c0748215025901ee15a807f0002301c32a8217034a353a023cd570002301c0668a1900f60ad47e58d4f07ee00241a68e2707ae02f462b80a31952011c5f140a39cbe124c05182690326040a051c2b51ca60bfc00a800f0146028420687371f7501ee000807b1a9e0314004407b9aa2355c03d8c570002301c091800902cb38f46ac407b9aae000418d8009018a0d5c6a78d5b18ae35441538001180e0fdc01380cd012a059455f830d00f6131c5fc89cd03a618d431e81f31a8617dc369813908be0b1c216416587ee009c35886b50bee1a9c166844d0851048e59b8e4d1ed1043e0868001180e009c6ab80cd0102042c23282130012048c1c280c50c9a353c7908f691aa20d341eb40bd8002301c6ab83d7072a353c1fb82b51ca602f45cc410d968e01fc01c40bd8866000460380cd087a315c654810d159101966ab8001180e0e647a48e6111ca2e041a2834b069a353c6ad8303168e0fdc0448d47035e3434251884a8073355c0008c07168e008406680490c0a3b9c59b8c56801300046038009012a315a004c0090002301c01380cd04460abc0d28039168e0f745b58cc3070a181c0cb8eb501560fcc05e8065008a059417b84b706c102f60008c07004e03340048223034a00e45a38b6b0c0e3ad405583f31986065c1ee83851ae201940228165096602f46a3819b1f7e350a05ec5311e0d019602f81e3038e1c5201cc0091f9635540048d57044606940008c07004e03340328385007202ac314863108fa1b4c05e8d5908c610a205ec2af0002301c1088aad06fa32a42198f5d13d2335c08780bd1a9900e66aa822300120abc032838500720fcc17b8355010b356c2a98559039a3572032cd551aa20ec40048223034a02140008c07004e033403286151e4218b405583f3061e06d41aa8d5b0ab2073426342239aae00246aa8001180e009c0668d530712088c5a382370636220211bc009019a000460380271aaa355c6a9838904462d1c3178fcb1aa1088e19f83dc801335546a780090662355a004cd551a9e03340008c071aae0f2430a862d010a0fdc4e8800905c9085e0008c07004e03345b583dd070a3984108843301ea32a20f1cb471a1a03347538d46836b25845de8085036a0abc6a883b11aa2033462b8411165e3c0c57a81131952353421e857703a2076450341b59aa20c946ab41a586360abc0d281b5203635520dac3c3063600045f483de834b0c6c1ca888107bd04760008c07019a025408a8ecc81eb000460380970c0a181c23e861301ea043c6a681d103960f92082cc570002301c51486350c260e3c5f240d79452315a062c2af00720d4c5f94099820a0004603809718ae02645a3808715a619543218d4f01ea027e2198e228133046400080e718ae301c04b80cd0dea353c4e880478c6618a201ac08d1189007e1c2838905ee00fc5de4005964a) (ReplayFast.packedGroup 6 0xae06a8068804f02244de8023209d007e36a8f150869004e130837480131dbc0048013189e384a009c76f0012057c0f581e1003e144428c84c5002600b4063802b046a08340138cd11f6a038c6008c4d16720254010831b120a392c305804b00ee01e451981210696348a013c76f0012004c0f08026805707840af81eb005500b60af823b0057347c013c7f702e609f2009c01f0a32004c0f0876f03d6009c11d872d083e036c4258b5706aa19ba013c01f0a32144400981e100121dbc0af81eb004e00b40178b390066313418d802b065500ce0128d2106a20d1c6938d2306ce3132017c7f7005e054c401402f82320394017808f0102021c08f8b5f160231f401d83d300e100be18d84c5005e00cc58c8b6509ae2e4c5a2863b026e05fc0b84033898a0cac20986051dce00cc26b8b9318dd00ce5c98c54805f0c6c06384c5005e2c640838075062a2d6a017c0c70636131419584130c0a3b9c01780350066136c5c88c54806b0efc5c983cb18c500ce19586051dce00ca017cee706360d1c017803397223192017c6af098a3f3a016c119041a08d407680a7040d009e00f85190636144426281e102be07ac1aa8357069e00b411a820d004d00b668f8d8f1b2a364401880c303ca0a9c5e586b113ea192a013c01f0a320d5400981e103d603840138bef18c60fdc201884a804f07ac00f8519069e0784070835706aa1444262801302be009c0b0863d0d7200b46908d2703ca348a016c1610c6a3ad404a80c7002600b40174027981e304460a805503c9007e00981e100121dbc0f58d99047608d400f8026805f0fd4055401f841a36640af8d2b1006054c0178b6301c230646368161020e3c043268591003d00be10680c7010e0124636802b8c0a3b9c5c8402783d600240f08d99046a083411d80c702be34ac3fb827d19d21a7c7da80e30bfe30646368b63005a02540608e4b0c16200c024808b1c19007e3a28124802707840f580130476365a009c1e10ede002400987f7018e16c438486a104fa307408487050bfe32d42ae846b076a023c4f2401383c2057c0f58d2880131dbc01b823503d613fc0f0815f189e347a002cdc70de1000600280350002353c1a28d55068e0212000c005063600046038027168e0084004860707b500260008c071aae0fdc0668027168e00246a982a9006a0014010831b074a35541a58d5b02fa34342fb82cd070a0e346be8bbc800b009c5a380051a9e0fc40028d4f004e000460380cd1aae100c1fb80e90e8500160178d550012354c01a801302d635741dd8027168e355c19f801f1ab2118c002401f805e35540138b471aae0cfc0158035055a00246a98001019a1014074874107fe007a015c027168e00bc6aa8009006a004c0b58d5d055a00040668d57067e155c6a3831901d2071c052802a805f315c01a802f177a00246a9801302d635741dd8033007a3562019c027168e01fc08e4013804e2d1c01a8d5b010a35547178c57005e2ef40198001180e02540138b470026335c00480cd16d6181477380bf167a04546a68d5903b2015c03280a5107900be1d083d6804f00d47e58d57004e355401a80091aa6000460380cd1a9e00bc1548331070e0fdc16686ab0d4e00e41a78d5b02ba10b201cc001180e353c0048d53004e35541c38d5707ee0cc401c830511d500e60008402804f220c62b8d571a9e00d41a684531a1a009c0008c07012a00246a982a9005e004c66b806d0bda18d401c406d8012354c154838d0002301c1fb802f00da0544169406d8002301c0098cd70d4a3b9c01ccb3702c900160048d530002301c0668021011600140258d4f0c1e1b241e8838507121a445de40359aa200246a982ab076e315c01a806d062200e431a8fe506de146c7ba8d510012354c15583b718ae00d40368311007218d47f2836f0a96357201cc0091aa6354462b803500da3d7c18d82ab076e00e40008c07012a033459e8d4d08a63434016806506de1af42f7813903a2350a032c1d900120192036c001180e00246a982ab076e033435886b51fca392c1b78b3d1a9a0764032c1d114e100e662b8d510012354c0008c07019a2d1c010806500723d7a032cb4707d2354201ec0131c7a335a01ac001180e315c0048d531aa20edc0668385006a353c1c68bbd11422d1c53a802f060e00e635a86b91c96183c2118bf8806b00d46aa83851aa2004c66b8039177a00f45a383530822015e23983d4807b00246a980cd01a2355a01cc07b006b0e140048d5307120e1c5de86911a9d00ce1a18d56802704640048d530002301c6ab8033076e0ebc1dd8d511aaa35740098035168e008419586051dce035a01ac1190012354c01983b71aa20ebc6aa8001069a00d46a78001180e355c1fb81190012354c0668c5701ce025455b806d1779004e6ab8001063607dc5a380351a9e0cdc6ad8c670026015a01ac0e70de900ce01c8d5d1aae00cc0fb8b470012354c0378105177900ce01e8d4d0212355c0008c07012e00d46ab81190002301c066808f010202346aa8bbd1a8e00cc644824f1ab63e7407388830d2634342618ab71a9e0f64251899707ee1d3201ac0391aba00f46a681090d46192408480cd006a073201cc001180e00e45de8081007a35340848d571e4e2b4c62b405781ce015a01cc0651a9e355c08c8073013200e45a34099867e)) (q (ReplayFast.packedGroup 6 0xb645d080050a6a1824005818f07560b0a002c00505b20f84508800b003e063446382a10c12005c07b82e7057e002c1f083c50072103c206812b068e11442e586df013100e630482a101ee167c3aa401f85b22e8200bc00505b20b9c1f08a110016005c6788e58802f005c17383e114221634438859f0c120a8400782e70eaa03ec21b4015803607f412840058c12007c1f083c5118e02b400282d905ce005c1f0858d05022a92002c8c700721bbc00a82e707c22844304800f001607540b1813f007a037445081d903960704147869d000900f600a80390c120d84208804701d500e600a83e1118e15e416c82e7002e16341f084890b3e0054304800f01c20d8411a82890c8e148c1ec401580720b9c30483e1142206e46b882d9002e003c005858d007a00541b6843f0ffe097c313826a807b0f842c240398c12007e0e58691117d005e00785c10b7a18242df866f1c3e0184139803f0ae60f8474c83c515c60d241b9400f87c20ff41f0800f1b7a005c02a88c6802f003c01c801f07c21c9430b801703760c5c01e85c30b7e0774779845b07fa3b6c28f83a1040500f639283170b4e0f842c68141198a27240a240178e4a003c01c801f002e169c1f0858d0c120f14189848903ba3bcc03b83fe801f00e403c83e10cde02041e28063002e01e4039800f01ee1c9433782ad07c202041e288c70b1a169c00f803906920d141a3800b0cc6076c54b80df007a172c23f8dd68103003c039803912a606c2007c3e10c1214ec33783ff05de002c00f85a707c2103c1568319001e07747558ef2801f0f842c6800f035501be0218054807300e403785bf002e0f8446383fd1c3e018479581dd00ef175c76d40398cde007c1f0803900ed01e600f85a707c21634039874b045e08942e18147036101ce46383e10ace19bc02ac00f016100f624e8489002209fa00bc017003f07e40fd8b1d07c2006c33782ad1e55005e46380170b4e0f842c6852708c1005e337800f87da07ec2d3801f007a2be41e28349068e003c4bb801701660b8c5a585d7198a03bc137822903ae050c09480631a8234fc3a88544802f00f42d38af9068e003c4bb801f03f6169c02a8f4e801f00f40078015003e005c21880b2802f005c01e801f01660b8c74280f7007e375a00bc03d0b4e2be41a38349068a0fb41e2840d003e026c059858d05ce01cc00b80871d92169c57c80790101021e08d808f123902060fd8e6b0102021c11481d7025e0d8a043c57b0a5214943224079802e003c0ee8ec9036e0a1415c4073826601cc0ec81cb06c501ce2c68133123a3b242d381fb04520ae40eb8362807b01cc1f681fb001e169c57c8177163600f40ee8078807b01cc0bb85a7001e005431f8af91636021c00f80b303f600f40e88cc50d2a12e417680f30d12002c12b8ed908b6170c5a6847e810f0fb40fd80170b4e3bcc03cc039164d00f600f80730b4e2be40bb800f163602cc1f68079156e02ac662803d047501e6039801f016601e4007801707da169c57c8b1b02ee090c0fd8d7105f21a2424a853e80f3003c00a82ed02c501ce00f8017001e00542d3805b00f21c6457c80730b8a171c0ee8ef314c60744295892080e7003c02d858d0b4e2be40f680ab07da07ec26f822900e6169c0fd858d15f20fb40f684d9001e016c38d80b9010d01ce1438fb500e604ca05cc75f0a021da2043c71f0722021a055c3ed03f60a8c08d84de80f317342c5801f001e016c0fd80170b4e02cc1768af9043635c4296807911fe0774490401f802a005c5ca809b003d029e2d18454813f0c7407c409d827a0cf2047c2871de5021e59080db189100fe51e85e30b3e16d401f850704621c6c043822d011e231c04a85370eb21dac73986791c2a2194133875a807f28f4118871b010e178c2cf85b5011e231c04a803f0ec61da404f875f12b202743b5409f883a0b24612409d947a08b43ac81ef0ed2021c11885e30b3e16d404788c70e36025414d8c4f01721b5201fc03f147a08c42f1859f0b6a021c04788c7013a0d1c289409d8156007a01fc087147a08c42f1859f0b6a023c463895908aa176438d8095185e027406585d9052a0a4401f8c4e811f167c2c48371016605e405383e10c120ff41778e1d013e197c04784d100f102a622e8322811f02a405340878bc6167c2da8a3d046202ec28682b10b3e162433788c7010e023a05dc32301761ba415840bb8cfa0ac2052c6e90c120c8a04ecb0b014a301203cc3e10162027475b807903ba1c9c779403f85ea0bec01f842a815727c420840a986e20c62053cae30165029606980d917d9028e756850b0389028666289ea80330064779409f985e2a4420140998fe20a0c47e8449120d025e2ca870102ba16b204ac0a90ec5023e0218371016237742578eb6810f15f42df83fd07fe2ab479a85d70a7d00f62ce803c810b053c0538bdd00d102062ba848680f70ce40d44079856a298c37c407785ce060203ac31b0e4501ce2d08f7707c22a5c337846f081d01c62e182dc80cb1654131806480df170c078406d804610ec5e2406582ba17f202bc0371f19015611d8ee2809701fc4ef82bc809322e4034403d8b1a141c1d4848b0b6a39a42e185e305e60b8476882328073162c6b540358fe6055440a403385b61cb2017c5d50ae2092a016c07d1415001600080050fe1) (ReplayFast.packedGroup 6 0xc6c7a6804e80f71abc770807b13e63c744fb407b957a01ec1868a1e80870754014403b863600bc5398a0d06be2b2c0448023009a18143578f8b15b239540e8808e804f006c0558075063600a401e802f06960d145398a0d0062022402686050c0e3b843098abd146a074452880270a36075c01d8af70a3a2b6201dc02f069629cc2818f49070a2f344bc401b80ea0c6c01e8043068a00c4055834b141a00bc5398089009a183433b86070c262cfc014856d0ae217442e485cf062601f40b380bb007602c40ea8ad9146a0aa409b85ed0126006c0e8814c817728340178a730b1617442c485cf038a25e4004812902b60e145e640b1805e29cc04481d5146a01b41068f3d04ea079c03c8197095625e2021c0ab00ea0c6c01e802f0ba217242e780b114e628341af8acb0112008c03e864102ce2b6402180c08163131461d40ab8b12162c4a68511017601d601e858b0b1214644a68a0d15da02ac03a407b957a288a014c029017601ea03fc02306361314017804f0c0a1abc770830b157a0efc50a84d714ed013e18d802f009a013c03f80c701b206544c14083863613140178aed128a29b4562835100460224559804d054e18143578ee106160efc57784d7157a28ba014c0b1007a162c2c4875f017a083c3af803d005e162c2c68075125224c449c831f126a0bd41ca83a1070a24f448883b70052020c0cf85fb0212045c48d8e3d129101d63af802f0b1617442c4858d0b9e0ce41968aa914c20bd41d08385038a25b40cf824d018e01d205ec91f140a0cb450540b180f602c42c58589180502c64a68aed062a02ae2e885c90b9e1d7c05580bd0086021e03e816680f701ec01e8c3b15e62a8c08b894d141a008c0178a7301122bb40588acb1c5e02ac04381d30aa2023e0478a5081630cb41de9038811f146c0134087805e25345398a0d15462bcc57b80890046045c1e0903880ff00bc044807f12cd01ee01e802f016200c461d8ab9129a29cc506808900f638f423983d906360e1402686070c2617dc5e689791ef22b6415482cd005e17442e485cf15da0fdc0b381950262037c14e407b805e30ec539894d007a022455180b1157200c42c585d10b9216244f6829f00f6183433b866b032e002203dc04d00f6023a018c087126a00c448f40b18b16162471780b106a2143a058c03d005e25345398a0d15462b2c0448023016238f4239831b07b201341c283a10c0e25e43098bcc81632534011802f14e627b408480b1076e2b645a7885d12f102c64a6802f14e6022405f9038807b00f405840bf865a2bb2058c0b10b16162403180b1018a0c54279835e8163031418d80b1005e17442e485cf01920d2c59f894d14e62bb401280cd02ce3d3430280bf1366034c38d40bf9dce26cc06f89ed018e041c2c680bf01263282066c0c501920d2c7a940c9818a03241af40cb8a56057a064c5890b16144405d80c592be1d7c061894d0156023a061c58b0b12069a060c58b0b1a0abc1ca82fc816302c401e8a7e817b162c2c68345135900f6022802f0b1617442c685cf02be05ec2a382fd074200f2058c02f0b16162452b892d004a02c454685190a220d2c18d84c515023d3430286af061902c62c4858b034e163404c83d302ba217c42782cb108d02ae1a183391571023e559833b15d9021e0128023140500ce2768062805f023c019802f010e15a42b88225050a29e2047c0870ade023c26d88e2811f00cc017808f052a08ac06089ed13661c6c2e885c90b9e033c064894d0482059a047c0870066162c2c4856f151a02ac0d340338066162c05e815f005e021c2c4858d018202c4094815b01f6212c04784910869030604381c90171023e2c585890ebe14640d3808e8067162c05e815f0b1200ca05ec1e9005d02ee2b783c48173162c2b6858909e629ac0d340b18b1616242b78a0d078a1462017c1cb0162173c043856d1e0e162411a8a7b0b1615b42e8856b0b92173c34e8419005e073c0e98a30816315c40e5858e81570c5479540878b16162428880868137162c2c684251c4a1cd2043c58b0b12018c04d808703d2162c2c48126813716242c580631e7a021c2b685710b9e026c14b81cb0e15026e2c4855112022bda04cc58d0869023e20d8aec810f15b404385cf1e0d021e0ae8551208e2bda042c12912fd00d6572894d010a1d7a019c58d047227fc0948035006603ec1f3884a810b158c71683351571020668a8085040d011e02380fa80ef2f0403b40798106067c0f340779ac233b41e0826303de1a84340860104f209ec6bf8e67011a042c611407389760b4425e40618ab22a1a02ac055033a067c51d405593ee066c4fd4047801e10d201cc0b30b1a2cd200fc98d1306155c4c94017855a3772002c00b02de0014529867c800b17cc304800f002e007c01c80fb000a06fc6eb4005802e003c01c80fb0cde0b9c00289010aa208e41bf4039803e00e40df8618807300e4463403d9f86071201cc66f002e0b9c01e860905d20b6400280b101361a3401c890a807b182433782e705b2105421b401f807a007c00b88c7000a19bc17480b101363c5400780fb0c121d5201ec01f118e001433782e90162026c78a82e70c1210da01cc6ed01ed007e00b800f0016163400f869d0bce088200fc2eb002f19bc002800f07c200fc2cf840f068e08cc2dd40058cde))) (q (q (ReplayFast.packedGroup 6 0x7200fc009005e17442e48589006e076448a401d83b20a7c029401b8002163407080b2802302642e4847a801300042c5858d00122a1c008875f00360ccc1938a7f16462a0200dc8c1002300040088a8d069e15a42b7840e802300bc52b8061001300042c5856d0ad216240038357069a2a340eb8032800f162c2c485190b12162c0d640018012006c017858b0b1200942628007000224a451d8a1514963c74770860500220c6c486851914e50046017858b0b1a0e8c026805113f6007401080c7198a02d44c140018b12001c01284c50012006c017858b0ba2173c011815f198a065c2958011026a00a45258001145605b47ac8ee10ce618140f3827500620c6c486851915c900060178a4b0b9e17442c5815f0a5600440cb8cc5098a17242c68559006a000413a8f9f009a014401080c7016a26040b3801f030e13544c54001806a1d7c2c485590b9e00bc2e8858b02be14ac09a80110382331426280310c0a3b840b680011ece009a01ac58b0b120c6c28c85de8063163402680510042031c05a89868053001c2e7802f0ba2162c011815f0a5604d40e08589004a1314004801b1282248c2ac855702da25344a886610a32135435c831b0061009e18d8a35098a009c50f8b250c0a1abc0f283151445009e2c68185169e288c5138f29016e1ae44c0860f1b19001e0138fc1003604fc2a38045008200742c5815f032e009400485890052001c4a08911126a15642ab80f9072625344a882cf09aa24e2003c5cf075a162c2c6800712e62abc162831b0095001e26285590aae001c55c8a1f1576061c26a8aa8800f131400386050c0e1abc30981e501f225e44bd84d512d900a60178a691252259c52e82df000d009e0128009005e008c01380b914e5009e017802313f6002450a81371252006c5258589004a13142c5851906360a641d140238b12002401284c5003600bc2c585d10b9e00a40118941124615642ab8abd129a25443308519004e135435c831b038a00c649c8f8b03ca3e82011c0250b12002401484c5003600bc2c585d10b9e292c0118a2b0ab2155c51a8a370a32009c26a831b038a288c1d186050d5e3ca40f28a27169e287a011c0250b1200a401184c50036162c55e86591dc2184c3028f4d06362434021851915ca02ec0038f2d157100a626280090036247c4f98a09030e15642ab8a05141a13545074027804a13142c585890a320c6c0148009003600bc018892913f6009c50a403189e613142ab8031123e27cc507818709aa2812018c0910b1616240948e1916520ecc08b8c231246008c80240298012006c017894114562824013ca4b04922af2012c009003600bc2c585890a22018c4a68a7315ca28d42ab8af7006a0c6c0e985890b16018c2888ae5005e29cc2ab8af7149617442e4858d0b9e2944012813b004e053c01487f110be26943738681006208343988ff90042031c0508166806300bc5398f3d04ea3dcc16040298b12162c288806314a200942a8851b1a2a3dfa013c025005e29cc2c585d10b12173c50681bd0c4a04a4036820d01f5002600d802f0b1617442c485cf02d200242888063039e29cc5728025004e28340de8129100a200c2ab8208804f00bc2c585d10b9e04f406540258b16065c0af802f14e628340cc8a50801300a4013801b0076009c01e8043004a00a400d80090061010e00d858b0b120c6c28c85628013162c0af84c50012135c5728acb1da62832004c5890b16002413a815f098a010c2ab8a0f0046187c5664043958228240118f4d0c0a183435786771f1601e45688b4f12e500c62c4858b007a00940af8029004e131400d804309ae1464018831b009e2b02021c56306ba1d7a018c031098a162c2b685690b12139c28c831b0aae2b3402f8aba807b00a4013801b09b6138c572855715ed009601480270036009401dc94d09ae25442ab8940804b00a4013801b004a2b0456584d70aae2b32012c029004e131400d802f0ba2173c01284d715ca158c3af835d007607145068b4f00463d3401e8ad8804b00a4262801b0b1615b42b4858909ce146418d8043009e015455d802500bf079435c860f1e9901562ab8028809f00bc525858915ce2abc1df83cb0872031c5438239043a2a6c08989aa808700bc2e885cf007607145a7804314122b4401186211e99010e2ab8a0f15b6008c7a6803d8be23ca2014c02f00361314013892914e6136c53084d714ee29a401e8967005227ec00d802f14d224a453083290ebe0d6c5368b4f14ca0aac03f403d805e29cc534808b005227ec01183290b1617442c485cf00be0714004812901de0e1401e81cf00a900f6033823f0c2900a6017858b0b1200ec311809d02be297400e8967032e027a013c02f004e24a400d8a6906821d7c27984c50aa629dc2718a6106ba0d04017803b13f62e341d88cd2804f13cc262801b004e15542ac8ae709c62b04197875f06ba00a401dc0450c4500a60178a4b0b1617442c485cf1412008c3158ad1169e25cc0e2819f029204a2013c01b0ab2250200dc03b004e006c279835f062a00a2013c01b00760d1401384f30ada15a40eb84e7156900ee061801a80532ad400d4027803613cc2c5856d0ad21624019401b80ea00f42c5858900362bb4505834b0106144200dc0ab00ea0c6c014803d0036009c01d83510062010c0e8807b0c0a) (ReplayFast.packedGroup 5 0x6f2007c0fb001e03dc0a7803a801f00d407d802f093e00c400980fb006e015c37f814f09520afc0078033150a01ac0b1400f81f6004c0a780570dfe3a247b98031001e07fa009c0410062077c011851b007a1d7c07d80570dfe00dc018819700860b24254875d00261d6a021c829103a03ec02b86ff1d1200dc018819700263dca020c031001e03ea011c0310b7a008c023403d8c1203ec02b86ff1d121b8c01b80310a7600d4017803d06f212b42408763094a0fe47c1875a807b182436a402f80620644017403b806e384a01ac0fb00ae1c142ff86ff006e00c429d821f0ed900ce0c784d2806305d407d401382a2004a017c25504e1008e29d8022805b20b43b24029812a1c6a000c00100e1009e0008b26804b0004719402380022a4a010c0010295007e0008e48803b00042ea401b800e006c246804900d210d445880070036123402486d48037001c034801b13a61a3c1c0401b8002001c03485370d3a10d435b81590da90026004878e8007123c29881d70005004e7c687090d421bf470a86ff0d163c446a281a3161a3eb40098111011a0f047b1401180021cba006c15d01010026106800781f61da2001c1cf13750006003800d0b1617442e485890b1a173c2b78003016600041e2801a800326740004003800e00042b4856f1332000400480e10006001c2c5856d0b12004472d80628013001c00180010b16162400e8357069a3694004401d800600bc5478a570aae2a1a00dc063010d001e2c5858912be069c00380011472004600685d10b92173c043400d8b161624270800315de00bc5368001001a0d5c2ab8ade801b000c577802f14da1554576400980c62a32001c0010012000c28580e1117600342b4857103b208a400e4003800601f4008802f0b1617442c485cf1416008c0944003800600042b4856f1332163400d80b30b9e00bc2e8801f038a00442c585890109007e00d8ead0001006e0018011001200042c585690ba217242c485cf0ade03844bf816710be128c4eb89888007000401785d10b9e006c35980028037114c00040038002267c000800900360384008801f000600b4008858b0b1204a2001c02f12fe260c0cf8002803f16243c0401b80220024000802f0b1617442c4858d0b9e125455b81c504ca006c04240118012000400880e3005e162c2e885890b9e007c010815d01463ab42fc823b02b60eb41ab8aec8043002400088df0021007e00f800900020044071802500420172012c0090002004445d80e3005e17442e7809b0047074c0de4021800215a42b7840904ed007e29e845102ba2ca2008c53d0022114400f8b28803b00bc2e885c90b12)) (q (ReplayFast.packedGroup 4 0x3c0af80ad015e0f84052859f007e000400686ef01c2103c33782ad1c5a009413988b3189e34dc59d80091a69003605780a500b2003400e803f026203aa006c00f014a0f84289866f003a02b4057859f10ae1034053800d004a0e6c07e8006801b003c05283e10a26029c00e859f081a103c5ca866f02d61de442b85b309e6057c00083eb003e005c01089db189e006c0068f0e803b02b405783e1014a003c2cf803f0bc23ddc66f866f0cfa21dc3b980df040211fc28983eb073e35940128258802f0294007803f002e0e541cf801d000e091c12c400d95fa0034146401b90061fcc5278806801f003c2cf8cc90a0e122c05385cb0b8601cc463400f87c207c42cf83a68003231c001866f00de1d2c3928467068e0002006c33f0ebd00261a1875e800f290422d40038ede000c22e8435000e02a4001c7670006002400184350dca1b52004c0070ec211243728764800f3874007400380060024011800702ae006c00686090051006e3af801b0a0a053c7748204805312442c8815d00522ed2007c00f0ed10026001800f0046002412985c1071600363ac800d0561008e007802310b1000e00380030eb2025c38b806500ee3584384820a8047204c006843480072034001875f0036141434d40038d3a00ac0a78d1500060e5a009c5351e0e) (q (ReplayFast.packedGroup 2 0x1c2f0867d002200141398018800f0f8400688e3001a02b405783e10b3e0c5c206800704320094337400787c2167c206803f001e00240068317172a02b40578c7100160294000801504e63bcc01380210026001c6b8866f0a7626e40e1400d87c202942cf800d04023cc2006c0a5001e19f2004c03f03d6) (ReplayFast.packedGroup 1 0x400286d1005a000a002c4350003000c46380010b3e001457180a5001e00fc1f085670466016c08d86ef0a26134401c4005814a003c01f80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31574 : (runProg 6 (evenMask 217) (s31574,get4 s31574 0) p31574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h56 h64 h75 h78 h84 h87 h90 h107 h108 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4049 u14 14) u20 20) u78 78) u84 84)
  have u5 := (R (R (R (R Z4051 u14 14) u20 20) u78 78) u84 84)
  have u26 := (R (R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84) u90 90)
  have u63 := (R (R (R (R (R Z4920 u14 14) u20 20) u78 78) u84 84) u127 127)
  have good : Claims4 f s31574 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5066 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1282 u90 90),Z6368,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2187 u110 110),Z7084,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3339,(R Z7844 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z336 7),Z5290,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1634,(R Z6542 u28 28),Z1634,Z1634⟩,⟨Z2507,(R (R Z7261 u75 75) u108 108),Z2507,Z2507⟩,Z3570⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5768,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1765,Z6720,Z1765,Z1765⟩,⟨(R u56 Z2678 56),Z7477,(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3860⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6118,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z1922 u69 69),Z6873,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2961 121),Z7673,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5108 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,Z6420,Z1389,Z1389⟩,⟨Z2259,(R Z7141 u108 108),Z2259,Z2259⟩,Z3385⟩,⟨⟨(R u65 Z430 65),Z5483,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1657,Z6592,Z1657,Z1657⟩,⟨Z2570,Z7301,Z2570,Z2570⟩,Z3619⟩,⟨⟨(R Z779 u14 14),Z5976,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1821,(R Z6762 u75 75),Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),Z7514,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z6188 u75 75),Z1103,Z1103⟩,⟨Z1963,(R Z6897 u108 108),Z1963,Z1963⟩,⟨(R u121 Z3048 121),(R Z7708 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5138 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1464,Z6460,Z1464,Z1464⟩,⟨(R Z2344 u110 110),(R Z7191 u75 75),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3443⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z5545,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1713,Z6634,Z1713,Z1713⟩,⟨Z2611,Z7367,Z2611,Z2611⟩,Z3670⟩,⟨⟨(R u65 Z845 65),Z6010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z6802 u108 108),Z1837,Z1837⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7566,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4838⟩,⟨⟨Z1126,(R Z6256 u28 28),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6965,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4996 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,(R (R Z5185 u20 20) u84 84),Z259,Z259⟩,⟨(R u63 Z1557 63),Z6506,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2458 46),(R Z7239 u75 75),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3506⟩,⟨⟨Z586,Z5613,Z586,Z586⟩,⟨Z1746,(R Z6676 u108 108),Z1746,Z1746⟩,⟨Z2656,(R Z7430 u108 108),Z2656,Z2656⟩,Z3775⟩,⟨⟨(R Z913 u84 84),Z6048,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u108 108),(R Z6835 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2939 57),Z7606,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R (R Z4910 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u56 Z1197 56),Z6320,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7022,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3302 126),Z7786,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z5032 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5071 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6382,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7101,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3353,(R Z7851 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),Z5423,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1639,(R Z6552 u28 28),Z1639,Z1639⟩,⟨(R u57 Z2521 57),(R Z7266 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨(R u7 Z713 7),Z5828,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6733,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2695,(R Z7484 u108 108),Z2695,Z2695⟩,Z3864⟩,⟨⟨(R u87 Z1051 87),Z6138,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1928,Z6885,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7678 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4955 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5117 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1393 u75 75),Z6428,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2264 u43 43),Z7158,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3412⟩,⟨⟨(R u26 Z456 26),Z5510,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1666 1),Z6602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),(R Z7322 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3635⟩,⟨⟨(R Z784 u14 14),Z5986,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1825,Z6773,Z1825,Z1825⟩,⟨Z2767,(R Z7518 u108 108),Z2767,Z2767⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6212 u75 75),Z1108,Z1108⟩,⟨(R Z1974 u110 110),(R Z6911 u75 75),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,Z7718,Z3071,Z3071⟩,(R (R Z4980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5150 u20 20) u84 84),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z1487,Z6472,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7200 u75 75),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3469⟩,⟨⟨Z547,Z5566,Z547,Z547⟩,⟨Z1726,Z6644,Z1726,Z1726⟩,⟨Z2620,Z7386,Z2620,Z2620⟩,Z3696⟩,⟨⟨(R u65 Z854 65),Z6018,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z6812,Z1848,Z1848⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7582,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4847⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6270,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u56 Z2036 56),Z6980,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3200 126),(R Z7753 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R Z5005 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z5222,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,⟨(R Z1574 u23 23),Z6514,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u46 Z2467 46),(R Z7243 u75 75),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3522⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5636,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1753,Z6688,Z1753,Z1753⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3789⟩,⟨⟨Z917,Z6060,Z917,Z917⟩,⟨Z1885,(R Z6841 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z7621,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R (R Z4915 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u87 Z1210 87),(R Z6336 u108 108),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,(R Z7792 u108 108),Z3317,Z3317⟩,(R (R Z5040 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5094 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,Z6400,Z1358,Z1358⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z7121,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3372⟩,⟨⟨(R u7 Z344 7),Z5431,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1644,(R Z6568 u28 28),Z1644,Z1644⟩,⟨(R u121 Z2542 121),(R Z7278 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩,⟨⟨(R u7 Z720 7),Z5954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z6748 u75 75),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7495,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3880⟩,⟨⟨Z1058,Z6164,Z1058,Z1058⟩,⟨(R u46 Z1935 46),Z6889,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7690 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4964 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5122 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1439,(R Z6436 u108 108),Z1439,Z1439⟩,⟨Z2268,Z7166,Z2268,Z2268⟩,Z3420⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5517,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1694 65),Z6612,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z7337,Z2590,Z2590⟩,Z3644⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u79 79),Z5994,(R (R (R Z808 u72 72) u78 78) u79 79),(R (R (R Z808 u72 72) u78 78) u79 79)⟩,⟨Z1829,(R Z6789 u108 108),Z1829,Z1829⟩,⟨(R u126 Z2803 126),(R (R Z7527 u28 28) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4771⟩,⟨⟨Z1115,(R Z6224 u75 75),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z6940,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7723 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4985 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u20 20),(R (R Z5165 u20 20) u84 84),(R (R Z166 u3 3) u20 20),(R (R Z166 u3 3) u20 20)⟩,⟨Z1498,Z6486,Z1498,Z1498⟩,⟨Z2401,(R (R Z7211 u75 75) u108 108),Z2401,Z2401⟩,Z3473⟩,⟨⟨Z553,Z5575,Z553,Z553⟩,⟨Z1736,Z6654,Z1736,Z1736⟩,⟨Z2642,Z7400,Z2642,Z2642⟩,Z3730⟩,⟨⟨(R u26 Z873 26),Z6026,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1856,Z6823,Z1856,Z1856⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),(R Z7590 u28 28),(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4883⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6284,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2052,Z6990,Z2052,Z2052⟩,⟨(R u126 Z3206 126),(R (R Z7763 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z5013 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5231,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u87 Z1590 87),Z6524,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2488,(R (R Z7251 u28 28) u75 75),Z2488,Z2488⟩,Z3546⟩,⟨⟨Z615,Z5670,Z615,Z615⟩,⟨Z1757,(R Z6700 u108 108),Z1757,Z1757⟩,⟨Z2665,Z7455,Z2665,Z2665⟩,Z3826⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6080,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1895 u5 5),Z6850,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z2953 121),Z7637,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4922 u14 14) u78 78)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6348,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2128 121),(R Z7044 u75 75),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7822,Z3322,Z3322⟩,(R (R Z5049 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5102 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1368,(R Z6410 u28 28),Z1368,Z1368⟩,⟨Z2255,Z7126,Z2255,Z2255⟩,Z3378⟩,⟨⟨(R u1 Z398 1),Z5439,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1652,Z6580,Z1652,Z1652⟩,⟨(R u121 Z2550 121),(R (R Z7287 u75 75) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3614⟩,⟨⟨Z758,Z5968,Z758,Z758⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6753 u75 75),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7507,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3886⟩,⟨⟨Z1077,(R Z6174 u75 75),Z1077,Z1077⟩,⟨Z1954,Z6893,Z1954,Z1954⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7695 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4969 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5132 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6448,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2310,(R Z7179 u75 75),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5527,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),Z6622,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,(R Z7356 u28 28),Z2605,Z2605⟩,Z3651⟩,⟨⟨(R u1 Z817 1),Z6002,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6795,Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z7552,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4782⟩,⟨⟨Z1121,Z6240,Z1121,Z1121⟩,⟨(R u7 Z1992 7),(R Z6955 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u108 108),(R Z7729 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4991 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5172 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6496 u28 28),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u107 Z2428 107),(R Z7221 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3500⟩,⟨⟨Z561,Z5600,Z561,Z561⟩,⟨Z1740,Z6666,Z1740,Z1740⟩,⟨Z2647,Z7414,Z2647,Z2647⟩,Z3756⟩,⟨⟨Z897,(R Z6036 u75 75),Z897,Z897⟩,⟨(R Z1865 u108 108),Z6830,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2897 56),(R Z7594 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R (R (R Z4906 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z6300,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z7003,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7772 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z5019 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5260,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6532,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7257 u75 75),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3563⟩,⟨⟨(R Z625 u5 5),Z5715,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1761,Z6712,Z1761,Z1761⟩,⟨(R u56 Z2671 56),Z7468,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3833⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6094,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1905,(R Z6865 u108 108),Z1905,Z1905⟩,⟨(R u121 Z2957 121),Z7654,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4927 u14 14) u78 78)⟩,⟨⟨(R u121 Z1276 121),Z6356,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2154 46),Z7062,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3326,Z7836,Z3326,Z3326⟩,(R (R Z5061 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5067 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z1296 26),Z6370,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2188 u108 108) u110 110),Z7089,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3341,(R Z7845 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z337 7),Z5308,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1635,(R Z6546 u28 28),Z1635,Z1635⟩,⟨(R u57 Z2509 57),(R Z7262 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5772,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1766,Z6725,Z1766,Z1766⟩,⟨Z2680,Z7478,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6126,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6878 u108 108),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2962 121),(R Z7674 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4952 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5110 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1390 u75 75),Z6422,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2260,Z7146,Z2260,Z2260⟩,Z3386⟩,⟨⟨(R u65 Z431 65),Z5484,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1658,Z6594,Z1658,Z1658⟩,⟨Z2576,(R Z7303 u108 108),Z2576,Z2576⟩,Z3620⟩,⟨⟨(R Z780 u14 14),Z5978,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1822,Z6765,Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z7515,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z6192 u75 75),Z1104,Z1104⟩,⟨Z1966,Z6898,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7710,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4975 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5142 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6464,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z7196 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3445⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z5559,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1720,Z6636,Z1720,Z1720⟩,⟨Z2612,Z7377,Z2612,Z2612⟩,Z3689⟩,⟨⟨(R u65 Z847 65),Z6012,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z6804,Z1838,Z1838⟩,⟨(R u56 Z2828 56),(R Z7568 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4839⟩,⟨⟨Z1127,Z6260,Z1127,Z1127⟩,⟨Z2030,(R Z6967 u108 108),Z2030,Z2030⟩,⟨(R u126 Z3195 126),(R Z7748 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z5000 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z5208,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,⟨(R u63 Z1560 63),Z6508,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,(R Z7240 u75 75),Z2459,Z2459⟩,Z3517⟩,⟨⟨Z589,Z5615,Z589,Z589⟩,⟨Z1749,Z6680,Z1749,Z1749⟩,⟨Z2658,Z7438,Z2658,Z2658⟩,Z3776⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6052,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u108 108),Z6837,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z2946 57),Z7612,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R (R Z4911 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u56 Z1198 56),Z6324,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2115 121),(R Z7023 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R Z7787 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z5034 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5088 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6386 u108 108),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z7112,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3355⟩,⟨⟨(R u7 Z341 7),Z5424,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1640,(R Z6560 u28 28),Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R (R Z7268 u75 75) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3591⟩,⟨⟨(R u7 Z714 7),Z5841,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1788 u3 3),Z6734,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2700,Z7488,Z2700,Z2700⟩,Z3866⟩,⟨⟨(R u87 Z1053 87),Z6142,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u46 Z1929 46),Z6886,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7682 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4956 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5119 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1426,Z6430,Z1426,Z1426⟩,⟨(R Z2265 u43 43),(R Z7159 u108 108),(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3413⟩,⟨⟨(R Z462 u14 14),Z5511,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1672 1),Z6604,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7323,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3637⟩,⟨⟨Z803,Z5988,Z803,Z803⟩,⟨Z1826,Z6774,Z1826,Z1826⟩,⟨Z2769,Z7520,Z2769,Z2769⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z1110,(R Z6214 u75 75),Z1110,Z1110⟩,⟨(R Z1975 u110 110),(R (R Z6913 u75 75) u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7719 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4981 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z5151 u20 20) u84 84),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1495,Z6476,Z1495,Z1495⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7201 u75 75),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3470⟩,⟨⟨Z548,Z5568,Z548,Z548⟩,⟨Z1729,Z6646,Z1729,Z1729⟩,⟨Z2623,(R Z7392 u108 108),Z2623,Z2623⟩,Z3725⟩,⟨⟨(R u65 Z856 65),Z6020,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1850,Z6818,Z1850,Z1850⟩,⟨(R u63 Z2836 63),(R Z7584 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4861⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6272,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u56 Z2038 56),(R Z6982 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3201 126),(R Z7754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z5006 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,Z5223,Z292,Z292⟩,⟨Z1580,Z6516,Z1580,Z1580⟩,⟨(R u46 Z2469 46),(R (R Z7244 u75 75) u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3524⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5653,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨Z1754,(R Z6692 u108 108),Z1754,Z1754⟩,⟨Z2662,Z7443,Z2662,Z2662⟩,Z3803⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z6068,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1888,(R Z6842 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z7622,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R (R Z4916 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6340,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7038 u75 75),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R Z7793 u108 108),Z3318,Z3318⟩,(R (R Z5042 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5095 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1361,Z6404,Z1361,Z1361⟩,⟨(R u107 (R Z2241 u75 75) 107),Z7122,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3373⟩,⟨⟨Z387,Z5433,Z387,Z387⟩,⟨Z1646,Z6572,Z1646,Z1646⟩,⟨(R u121 Z2544 121),(R (R Z7279 u75 75) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5956,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1793 107),(R Z6749 u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7497 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3881⟩,⟨⟨(R u87 Z1064 87),Z6166,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1937,Z6890,Z1937,Z1937⟩,⟨(R u57 Z3020 57),(R Z7691 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4966 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6440,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2295,(R Z7168 u108 108),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5519,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z6614 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z7339 u108 108),Z2596,Z2596⟩,Z3645⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5996,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1830,Z6791,Z1830,Z1830⟩,⟨(R u126 Z2806 126),Z7533,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4772⟩,⟨⟨Z1116,(R Z6226 u75 75),Z1116,Z1116⟩,⟨(R u7 Z1986 7),(R Z6942 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,Z7725,Z3115,Z3115⟩,(R (R Z4986 u14 14) u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z5166 u20 20) u84 84),Z182,Z182⟩,⟨(R u126 Z1530 126),Z6488,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2404 63),(R Z7213 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3491⟩,⟨⟨Z555,Z5577,Z555,Z555⟩,⟨Z1737,Z6656,Z1737,Z1737⟩,⟨Z2643,Z7405,Z2643,Z2643⟩,Z3732⟩,⟨⟨(R u26 Z881 26),Z6028,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1857,(R Z6825 u108 108),Z1857,Z1857⟩,⟨(R u56 Z2884 56),(R Z7591 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4887⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6288,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2067,(R Z6992 u28 28),Z2067,Z2067⟩,⟨(R u126 Z3208 126),(R (R Z7764 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z5014 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),Z5242,(R (R (R Z297 u69 69) u72 72) u78 78),(R (R (R Z297 u69 69) u72 72) u78 78)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6526,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2489,(R (R Z7252 u28 28) u75 75),Z2489,Z2489⟩,Z3547⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z5691,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,⟨Z1758,Z6702,Z1758,Z1758⟩,⟨Z2666,(R Z7457 u108 108),Z2666,Z2666⟩,Z3827⟩,⟨⟨(R u87 Z954 87),Z6082,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1897 u5 5),(R Z6852 u108 108),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2954 121),(R Z7639 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),Z6350,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2136,(R Z7047 u75 75),Z2136,Z2136⟩,⟨Z3323,(R Z7829 u108 108),Z3323,Z3323⟩,(R (R Z5058 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5104 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1369,(R Z6412 u28 28),Z1369,Z1369⟩,⟨Z2256,(R Z7128 u28 28),Z2256,Z2256⟩,Z3380⟩,⟨⟨(R u65 Z418 65),Z5441,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1653,Z6582,Z1653,Z1653⟩,⟨(R u121 Z2551 121),(R (R Z7288 u75 75) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨Z775,Z5970,Z775,Z775⟩,⟨Z1818,(R Z6755 u75 75),Z1818,Z1818⟩,⟨Z2719,(R Z7508 u108 108),Z2719,Z2719⟩,(R (R (R (R Z4733 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1079,(R Z6176 u75 75),Z1079,Z1079⟩,⟨Z1957,Z6894,Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z7699,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4971 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5133 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6450,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2334,(R Z7182 u75 75),Z2334,Z2334⟩,Z3428⟩,⟨⟨Z499,Z5534,Z499,Z499⟩,⟨(R u65 Z1703 65),Z6626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,(R (R Z7358 u28 28) u108 108),Z2607,Z2607⟩,Z3663⟩,⟨⟨(R u1 Z823 1),Z6004,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6797,Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z7553 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4819⟩,⟨⟨Z1123,Z6244,Z1123,Z1123⟩,⟨(R u7 Z1993 7),Z6957,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u108 108),Z7732,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R Z4992 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5173 u20 20) u84 84),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1553,Z6500,Z1553,Z1553⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z7232 u75 75),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3501⟩,⟨⟨Z564,Z5601,Z564,Z564⟩,⟨Z1741,Z6670,Z1741,Z1741⟩,⟨Z2649,Z7417,Z2649,Z2649⟩,Z3757⟩,⟨⟨Z909,Z6040,Z909,Z909⟩,⟨(R Z1866 u108 108),Z6832,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7595 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R (R (R (R Z4907 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u87 Z1177 87),Z6304,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7005 u108 108),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7776,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z5029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5266,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7258 u75 75),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3564⟩,⟨⟨Z644,Z5730,Z644,Z644⟩,⟨Z1762,Z6713,Z1762,Z1762⟩,⟨(R u56 Z2672 56),(R Z7470 u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3854⟩,⟨⟨Z1023,Z6098,Z1023,Z1023⟩,⟨(R (R Z1919 u69 69) u103 103),Z6869,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2958 121),(R Z7656 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4929 u14 14) u78 78)⟩,⟨⟨(R u121 Z1277 121),Z6358,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,(R Z7064 u108 108),Z2171,Z2171⟩,⟨Z3328,(R Z7837 u108 108),Z3328,Z3328⟩,(R (R Z5062 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5068 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6374,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2226 107),(R Z7091 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,Z7848,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z338 7),Z5419,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,(R Z6548 u28 28),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z7263 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨(R u7 Z707 7),Z5777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R Z6727 u108 108),Z1768,Z1768⟩,⟨(R u56 Z2683 56),Z7481,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3862⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z6128,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1924,(R Z6879 u108 108),Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z7676,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4953 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5111 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1391 u75 75),Z6424,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2261,(R Z7148 u108 108),Z2261,Z2261⟩,Z3388⟩,⟨⟨(R Z436 u75 75),Z5492,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1659,Z6596,Z1659,Z1659⟩,⟨(R (R Z2581 u54 54) u58 58),Z7314,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R Z782 u14 14),Z5980,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1823,Z6767,Z1823,Z1823⟩,⟨Z2751,Z7516,Z2751,Z2751⟩,(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z6200 u75 75),Z1105,Z1105⟩,⟨(R Z1971 u110 110),Z6899,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),Z7712,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5144 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6468,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7197 u75 75),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3446⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z5561,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1723,(R Z6638 u108 108),Z1723,Z1723⟩,⟨Z2613,Z7383,Z2613,Z2613⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R Z6014 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,Z6807,Z1845,Z1845⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7572,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4842⟩,⟨⟨Z1128,Z6264,Z1128,Z1128⟩,⟨Z2031,Z6976,Z2031,Z2031⟩,⟨(R u126 Z3197 126),(R Z7749 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z5002 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z5209,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,⟨(R u63 Z1563 63),Z6510,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2461,(R Z7241 u75 75),Z2461,Z2461⟩,Z3519⟩,⟨⟨(R (R Z594 u75 75) u108 108),Z5625,(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1750,Z6682,Z1750,Z1750⟩,⟨Z2659,Z7439,Z2659,Z2659⟩,Z3780⟩,⟨⟨(R Z915 u90 90),Z6056,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6838,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z7618,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R (R Z4913 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u56 Z1202 56),Z6328,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2117 121),Z7024,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z7789,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z5036 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5089 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1341,Z6394,Z1341,Z1341⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7114 u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3357⟩,⟨⟨(R u7 Z342 7),Z5427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1642,(R Z6562 u28 28),Z1642,Z1642⟩,⟨(R u121 Z2538 121),(R Z7271 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3593⟩,⟨⟨(R u7 Z716 7),Z5855,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6742,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩,Z3868⟩,⟨⟨Z1054,Z6150,Z1054,Z1054⟩,⟨Z1931,Z6887,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7683 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4958 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5120 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1427,Z6432,Z1427,Z1427⟩,⟨(R Z2266 u43 43),Z7161,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3415⟩,⟨⟨Z470,Z5513,Z470,Z470⟩,⟨(R u65 Z1689 65),Z6608,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7326,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3641⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z5990 u28 28),(R (R (R Z805 u72 72) u78 78) u79 79),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1827,(R Z6775 u108 108),Z1827,Z1827⟩,⟨Z2770,(R Z7522 u28 28),Z2770,Z2770⟩,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨Z1113,(R Z6216 u75 75),Z1113,Z1113⟩,⟨(R Z1976 u110 110),Z6926,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7721,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4983 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5152 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1496,(R Z6480 u108 108),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7204 u75 75),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3471⟩,⟨⟨Z550,Z5570,Z550,Z550⟩,⟨Z1734,Z6650,Z1734,Z1734⟩,⟨Z2632,(R Z7393 u108 108),Z2632,Z2632⟩,Z3727⟩,⟨⟨Z859,Z6022,Z859,Z859⟩,⟨Z1851,(R Z6819 u28 28),Z1851,Z1851⟩,⟨(R u63 Z2839 63),(R Z7588 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4862⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),Z6276,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u56 Z2042 56),Z6986,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3203 126),(R (R Z7755 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z5008 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),Z5224,(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨(R u87 Z1581 87),(R Z6518 u108 108),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2472,(R Z7246 u75 75),Z2472,Z2472⟩,Z3525⟩,⟨⟨(R Z598 u108 108),Z5665,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1755,(R Z6694 u108 108),Z1755,Z1755⟩,⟨Z2663,(R Z7447 u28 28),Z2663,Z2663⟩,Z3806⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z6074,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1893 u5 5),(R Z6843 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u121 Z2951 121),(R Z7627 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R (R Z4917 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1235,Z6342,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7039 u75 75),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,Z7796,Z3319,Z3319⟩,(R (R Z5043 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5096 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),Z6406,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z7123,Z2253,Z2253⟩,Z3375⟩,⟨⟨(R u1 Z389 1),Z5435,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1649,Z6576,Z1649,Z1649⟩,⟨(R u121 Z2547 121),(R Z7281 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨(R u7 Z723 7),(R Z5962 u75 75),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),(R Z6750 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2716 u84 84),Z7505,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3882⟩,⟨⟨(R Z1074 u69 69),Z6168,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1951,(R Z6891 u28 28),Z1951,Z1951⟩,⟨(R u57 Z3022 57),(R Z7692 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4967 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5127 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6442,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u46 Z2299 46),(R Z7169 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3424⟩,⟨⟨(R Z490 u90 90),Z5524,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1698 65),(R Z6616 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z7347,Z2598,Z2598⟩,Z3647⟩,⟨⟨Z811,Z5998,Z811,Z811⟩,⟨Z1831,Z6793,Z1831,Z1831⟩,⟨(R u126 Z2807 126),(R Z7535 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4774⟩,⟨⟨Z1118,(R Z6232 u75 75),Z1118,Z1118⟩,⟨(R u7 Z1987 7),Z6953,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u108 108),(R Z7727 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4987 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5167 u20 20) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u126 Z1535 126),Z6492,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2415 63),(R Z7216 u75 75),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3495⟩,⟨⟨Z557,Z5579,Z557,Z557⟩,⟨Z1738,(R Z6660 u108 108),Z1738,Z1738⟩,⟨Z2645,(R Z7407 u108 108),Z2645,Z2645⟩,Z3753⟩,⟨⟨(R u26 Z882 26),Z6030,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1860,Z6827,Z1860,Z1860⟩,⟨(R u56 Z2885 56),(R Z7592 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4896⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z6292,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6995 u28 28),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7768 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z5015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z5248,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z1606,Z6528,Z1606,Z1606⟩,⟨Z2500,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2500,Z2500⟩,Z3548⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z5698,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,⟨Z1759,Z6708,Z1759,Z1759⟩,⟨(R u56 Z2667 56),Z7462,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3829⟩,⟨⟨Z958,Z6084,Z958,Z958⟩,⟨Z1902,Z6857,Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z7641,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4924 u14 14) u78 78)⟩,⟨⟨(R u57 Z1248 57),Z6352,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),(R (R Z7049 u75 75) u108 108),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3324,(R Z7833 u108 108),Z3324,Z3324⟩,(R (R Z5059 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5105 u20 20) u84 84),Z35,Z35⟩,⟨Z1372,Z6416,Z1372,Z1372⟩,⟨Z2257,(R Z7131 u28 28),Z2257,Z2257⟩,Z3382⟩,⟨⟨(R u65 Z421 65),Z5456,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1654,Z6584,Z1654,Z1654⟩,⟨Z2556,(R (R Z7289 u75 75) u108 108),Z2556,Z2556⟩,Z3616⟩,⟨⟨Z777,Z5972,Z777,Z777⟩,⟨Z1819,(R Z6758 u75 75),Z1819,Z1819⟩,⟨Z2735,Z7510,Z2735,Z2735⟩,(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1082,(R Z6178 u75 75),Z1082,Z1082⟩,⟨Z1960,Z6895,Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z7704,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4972 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5134 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1447,Z6452,Z1447,Z1447⟩,⟨Z2336,(R (R Z7184 u75 75) u108 108),Z2336,Z2336⟩,Z3430⟩,⟨⟨(R Z514 u3 3),Z5535,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1704 65),Z6628,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,Z7364,Z2608,Z2608⟩,Z3665⟩,⟨⟨(R u65 Z840 65),Z6006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,Z6799,Z1835,Z1835⟩,⟨Z2825,(R Z7561 u108 108),Z2825,Z2825⟩,Z4822⟩,⟨⟨Z1124,Z6248,Z1124,Z1124⟩,⟨(R u7 Z1995 7),(R Z6961 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7735 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),(R (R Z5178 u20 20) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1554,Z6502,Z1554,Z1554⟩,⟨Z2454,(R (R Z7234 u75 75) u108 108),Z2454,Z2454⟩,Z3503⟩,⟨⟨Z583,Z5609,Z583,Z583⟩,⟨Z1743,Z6672,Z1743,Z1743⟩,⟨Z2651,(R Z7419 u108 108),Z2651,Z2651⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6044,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7596 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,(R (R (R (R Z4908 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1182,Z6308,Z1182,Z1182⟩,⟨Z2083,Z7010,Z2083,Z2083⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7782,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z5030 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z5270,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6536 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R Z7259 u75 75),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3566⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),Z5741,(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1763,Z6717,Z1763,Z1763⟩,⟨Z2674,Z7474,Z2674,Z2674⟩,Z3858⟩,⟨⟨Z1032,Z6100,Z1032,Z1032⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6870 u108 108),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2959 121),Z7661,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4932 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),Z6360,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u108 108) u110 110),Z7076,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3333,(R Z7838 u108 108),Z3333,Z3333⟩,(R (R Z5063 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5069 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6380,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2232 107),(R Z7097 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3352,(R Z7850 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),Z5421,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,(R Z6550 u28 28),Z1638,Z1638⟩,⟨(R u57 Z2518 57),(R Z7264 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R u7 Z710 7),Z5826,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z6731 u75 75),Z1771,Z1771⟩,⟨Z2694,Z7482,Z2694,Z2694⟩,Z3863⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z6130 u28 28),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1925,(R Z6884 u75 75),Z1925,Z1925⟩,⟨(R u121 Z2964 121),Z7677,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4954 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5115 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1392 u75 75),Z6426,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2262,Z7152,Z2262,Z2262⟩,Z3390⟩,⟨⟨Z440,Z5509,Z440,Z440⟩,⟨(R u1 Z1663 1),Z6600,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7316 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3633⟩,⟨⟨Z783,Z5984,Z783,Z783⟩,⟨Z1824,Z6768,Z1824,Z1824⟩,⟨Z2766,Z7517,Z2766,Z2766⟩,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z6208 u75 75),Z1107,Z1107⟩,⟨(R Z1972 u110 110),Z6900,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7717,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4979 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5146 u20 20) u84 84),Z141,Z141⟩,⟨Z1479,Z6470,Z1479,Z1479⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z7198 u75 75) u108 108),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3447⟩,⟨⟨Z546,Z5562,Z546,Z546⟩,⟨Z1724,(R Z6640 u108 108),Z1724,Z1724⟩,⟨Z2619,(R Z7384 u108 108),Z2619,Z2619⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z6016 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1847,(R Z6808 u28 28),Z1847,Z1847⟩,⟨(R u56 Z2831 56),(R Z7578 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4845⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6268,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2032,(R Z6978 u108 108),Z2032,Z2032⟩,⟨(R u126 Z3199 126),(R Z7752 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z5004 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5214,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u63 Z1566 63),Z6512,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2463,(R Z7242 u75 75),Z2463,Z2463⟩,Z3521⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5630,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1752,Z6686,Z1752,Z1752⟩,⟨Z2660,(R Z7440 u108 108),Z2660,Z2660⟩,Z3783⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6058,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R Z6839 u28 28),Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7619 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R (R Z4914 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R (R Z1203 u20 20) u23 23),Z6332,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2119 121),Z7025,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7791 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z5038 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5091 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1355,Z6398,Z1355,Z1355⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z7120,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),Z5429,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1643,(R Z6566 u28 28),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z7272 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3608⟩,⟨⟨(R u7 Z719 7),Z5864,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z6744 u108 108),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R Z2713 u120 120),Z7494,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3875⟩,⟨⟨Z1056,Z6162,Z1056,Z1056⟩,⟨(R u46 Z1933 46),Z6888,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3018,(R Z7689 u28 28),Z3018,Z3018⟩,(R (R Z4960 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5121 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1430,(R Z6434 u108 108),Z1430,Z1430⟩,⟨(R Z2267 u43 43),Z7162,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3417⟩,⟨⟨Z481,Z5514,Z481,Z481⟩,⟨(R u65 Z1692 65),Z6610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,(R Z7328 u108 108),Z2589,Z2589⟩,Z3642⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5992 u28 28),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨Z1828,Z6787,Z1828,Z1828⟩,⟨Z2771,(R Z7525 u28 28),Z2771,Z2771⟩,(R (R Z4764 u20 20) u84 84)⟩,⟨⟨Z1114,(R (R Z6220 u75 75) u108 108),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6928 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7722,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R (R Z5155 u20 20) u84 84),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1497,Z6484,Z1497,Z1497⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7209 u75 75),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3472⟩,⟨⟨Z551,Z5572,Z551,Z551⟩,⟨Z1735,Z6652,Z1735,Z1735⟩,⟨Z2635,(R Z7394 u108 108),Z2635,Z2635⟩,Z3729⟩,⟨⟨Z864,Z6024,Z864,Z864⟩,⟨Z1854,Z6822,Z1854,Z1854⟩,⟨(R u87 Z2864 87),(R Z7589 u28 28),(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z4866⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z6280 u108 108),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u56 Z2047 56),(R Z6988 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3204 126),(R (R Z7759 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z5010 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),Z5227,(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨(R u87 Z1584 87),(R Z6520 u108 108),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R Z2479 u64 64),(R Z7247 u75 75),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3545⟩,⟨⟨Z599,Z5666,Z599,Z599⟩,⟨Z1756,(R Z6698 u108 108),Z1756,Z1756⟩,⟨Z2664,(R (R Z7449 u28 28) u108 108),Z2664,Z2664⟩,Z3823⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z6076,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z1894 u5 5),(R (R Z6844 u28 28) u108 108),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2952 121),(R Z7628 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R (R Z4919 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6344,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2126 121),(R Z7042 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7811,Z3321,Z3321⟩,(R (R Z5047 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5098 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u28 28),Z6408,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z7124 u108 108),Z2254,Z2254⟩,Z3376⟩,⟨⟨(R u1 Z392 1),Z5436,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,Z6578,Z1650,Z1650⟩,⟨(R u121 Z2548 121),(R Z7282 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z5964 u75 75),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),(R Z6752 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7506,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3883⟩,⟨⟨Z1076,(R Z6172 u75 75),Z1076,Z1076⟩,⟨Z1953,Z6892,Z1953,Z1953⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7693 u28 28) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4968 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5128 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1443 u90 90),Z6446,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2304 46),Z7172,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3425⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5525,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),Z6620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z7349 u108 108),Z2602,Z2602⟩,Z3649⟩,⟨⟨(R u1 Z814 1),Z6000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6794,Z1832,Z1832⟩,⟨(R u126 Z2815 126),Z7537,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4777⟩,⟨⟨Z1119,Z6236,Z1119,Z1119⟩,⟨(R u7 Z1990 7),Z6954,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3119,(R Z7728 u108 108),Z3119,Z3119⟩,(R (R Z4989 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z5168 u20 20) u84 84),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u126 Z1541 126),(R Z6494 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u43 43),(R (R Z7217 u28 28) u75 75),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3498⟩,⟨⟨Z559,Z5598,Z559,Z559⟩,⟨Z1739,Z6664,Z1739,Z1739⟩,⟨Z2646,(R Z7413 u28 28),Z2646,Z2646⟩,Z3754⟩,⟨⟨(R Z887 u20 20),Z6032,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1863,(R Z6829 u28 28),Z1863,Z1863⟩,⟨(R u56 Z2888 56),(R (R Z7593 u28 28) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R (R (R Z4904 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),Z6294,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6997 u28 28) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u63 Z3231 63),Z7770,(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z5017 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5256,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1614,Z6530,Z1614,Z1614⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7256 u28 28) u75 75),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3550⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z5703,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,⟨Z1760,Z6710,Z1760,Z1760⟩,⟨Z2668,(R Z7464 u108 108),Z2668,Z2668⟩,Z3830⟩,⟨⟨(R u87 Z961 87),Z6092,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1903,(R Z6859 u108 108),Z1903,Z1903⟩,⟨(R u121 Z2956 121),(R Z7646 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R u121 Z1274 121),Z6354,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z7052 u75 75),Z2151,Z2151⟩,⟨Z3325,Z7835,Z3325,Z3325⟩,(R (R Z5060 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5107 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1388 u75 75),Z6418,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2258,Z7139,Z2258,Z2258⟩,Z3384⟩,⟨⟨(R u65 Z422 65),Z5467,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1656,(R Z6588 u108 108),Z1656,Z1656⟩,⟨Z2560,(R Z7297 u28 28),Z2560,Z2560⟩,Z3617⟩,⟨⟨Z778,Z5974,Z778,Z778⟩,⟨Z1820,(R (R Z6760 u75 75) u108 108),Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7512 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4738 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z6184 u75 75),Z1088,Z1088⟩,⟨Z1962,Z6896,Z1962,Z1962⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7706,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4973 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5136 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,(R Z6456 u28 28),Z1461,Z1461⟩,⟨(R Z2342 u110 110),(R Z7185 u75 75),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3441⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5543,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1712,Z6632,Z1712,Z1712⟩,⟨Z2610,(R Z7366 u108 108),Z2610,Z2610⟩,Z3668⟩,⟨⟨(R u65 Z843 65),Z6008,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z6800,Z1836,Z1836⟩,⟨(R u56 Z2826 56),(R Z7562 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4828⟩,⟨⟨Z1125,Z6252,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z6962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7736 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4995 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,(R (R Z5181 u20 20) u84 84),Z247,Z247⟩,⟨Z1556,Z6504,Z1556,Z1556⟩,⟨(R u46 Z2455 46),(R (R Z7238 u28 28) u75 75),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3505⟩,⟨⟨Z584,Z5611,Z584,Z584⟩,⟨Z1744,(R Z6674 u108 108),Z1744,Z1744⟩,⟨Z2655,Z7428,Z2655,Z2655⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6046,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1868 u108 108),Z6834,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7599,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,(R (R (R (R Z4909 u14 14) u20 20) u78 78) u84 84)⟩,⟨⟨Z1196,Z6316,Z1196,Z1196⟩,⟨(R u57 Z2091 57),Z7016,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7783 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R Z5031 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5275,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1633,(R Z6538 u28 28),Z1633,Z1633⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7260 u75 75),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3568⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),Z5766,(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1764,Z6719,Z1764,Z1764⟩,⟨(R u56 Z2677 56),(R Z7475 u108 108),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3859⟩,⟨⟨Z1041,Z6114,Z1041,Z1041⟩,⟨(R (R Z1921 u69 69) u103 103),Z6871,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2960 121),Z7667,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4933 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),(R Z6362 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7078 u108 108),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3335,(R Z7839 u108 108),Z3335,Z3335⟩,(R (R Z5065 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31574 ok31574)
