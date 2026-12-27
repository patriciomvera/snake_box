import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s10449 : Store4 := (node (node (node (node (node (lf 155653) (lf 107598678076773038304034852) (lf 12885524544) (lf 155653)) (node (lf 1269787) (lf 3318163) (lf 6845890612) (lf 1269787)) (node (lf 12550824083) (lf 3285391) (lf 125351037239380) (lf 12550824083)) (node (lf 57729796874309) (lf 109957203165195) (lf 972885278631592004) (lf 57729796874309))) (node (node (lf 13221568645) (lf 7315497005) (lf 737356) (lf 13221568645)) (node (lf 10625612834976808763408) (lf 3326231) (lf 900822186901176378) (lf 10625612834976808763408)) (node (lf 11585104751532957909034) (lf 3441021) (lf 7305604282303086018568) (lf 11585104751532957909034)) (node (lf 53331750395977) (lf 688152) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 106507) (lf 991349) (lf 835680) (lf 106507)) (node (lf 125905692565667) (lf 3391803) (lf 1026926274868363328) (lf 125905692565667)) (node (lf 175926223028256) (lf 6442647563) (lf 7453376393276635529224) (lf 175926223028256)) (node (lf 53332287332425) (lf 11543347244) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 5435957257) (lf 1693419988264583256) (lf 94564443177004) (lf 5435957257)) (node (lf 11611185293) (lf 3539285) (lf 109959619280968) (lf 11611185293)) (node (lf 125357748953282) (lf 1106022) (lf 891797395594592282) (lf 125357748953282)) (node (lf 1585320401457315872) (lf 102266795671606) (lf 1585320401457315872) (lf 1585320401457315872)))) (node (node (node (lf 77978150488493595035746308) (lf 15369535652) (lf 125357211287616) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 3260681) (lf 900819987877920822) (lf 1302559)) (node (lf 1387172460461588500) (lf 3252619) (lf 136347898544212) (lf 1387172460461588500)) (node (lf 48933703852041) (lf 125351037141003) (lf 118754235842640) (lf 48933703852041))) (node (node (lf 73735) (lf 974899) (lf 737364) (lf 73735)) (node (lf 2886000675) (lf 3277089) (lf 1026922976333529146) (lf 2886000675)) (node (lf 104466155389082) (lf 3359103) (lf 720650714149552136) (lf 104466155389082)) (node (lf 48933972254741) (lf 835608) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1155211) (lf 8523817079) (lf 15301853284) (lf 1155211)) (node (lf 125355869642884) (lf 3408193) (lf 105561572819008) (lf 125355869642884)) (node (lf 14161584323) (lf 12214255627) (lf 909801896888844296) (lf 14161584323)) (node (lf 66526426865689) (lf 11543560236) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1319057) (lf 1040507) (lf 102260621656116) (lf 1319057)) (node (lf 1581229) (lf 3473755) (lf 6040485964) (lf 1581229)) (node (lf 56629748359235) (lf 16644137080) (lf 87967910199328) (lf 56629748359235)) (node (lf 6913024035) (lf 12214550582) (lf 6913024035) (lf 6913024035)))) (node (node (node (lf 1597573) (lf 66527500755045) (lf 13422461000) (lf 1597573)) (node (lf 14966595743) (lf 3260685) (lf 100062001201206) (lf 14966595743)) (node (lf 101717107957927) (lf 3449251) (lf 136347898544224) (lf 101717107957927)) (node (lf 13624688778) (lf 125351037190155) (lf 13624688778) (lf 13624688778))) (node (node (lf 1122439) (lf 811091) (lf 16643981396) (lf 1122439)) (node (lf 15235063971) (lf 3375413) (lf 105558754033728) (lf 15235063971)) (node (lf 69823350956091) (lf 3506559) (lf 7305676339897124077576) (lf 69823350956091)) (node (lf 12544308436063486509076) (lf 109956800512024) (lf 12544308436063486509076) (lf 12544308436063486509076))) (node (node (lf 11611021453) (lf 8523800631) (lf 1116987273641361452) (lf 11611021453)) (node (lf 100066766635142) (lf 3342663) (lf 109958008504392) (lf 100066766635142)) (node (lf 15235375299) (lf 622603) (lf 76972793921548) (lf 15235375299)) (node (lf 12765696389844703002650) (lf 622644) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 46732801155093) (lf 958573) (lf 109957203165236) (lf 46732801155093)) (node (lf 1466419) (lf 3490145) (lf 6845890636) (lf 1466419)) (node (lf 57729259987013) (lf 5100699659) (lf 91266445082662) (lf 57729259987013)) (node (lf 1859779) (lf 109963645616186) (lf 1859779) (lf 1859779)))) (node (node (node (lf 7158066364012550996100) (lf 1663147) (lf 13422608456) (lf 7158066364012550996100)) (node (lf 12819095703) (lf 3211543) (lf 100062404018230) (lf 12819095703)) (node (lf 136902151184567) (lf 3219847) (lf 666607518621007880) (lf 136902151184567)) (node (lf 5436465227) (lf 426008) (lf 5436465227) (lf 5436465227))) (node (node (lf 9739988966106397196292) (lf 2023603) (lf 835674) (lf 9739988966106397196292)) (node (lf 1351717) (lf 3506485) (lf 105561572606016) (lf 1351717)) (node (lf 105015911309471) (lf 9060319256) (lf 855758702970912776) (lf 105015911309471)) (node (lf 14967054487) (lf 6845792280) (lf 14967054487) (lf 14967054487))) (node (node (lf 1187975) (lf 2023607) (lf 1116987273641558060) (lf 1187975)) (node (lf 837764100167843978) (lf 3391829) (lf 1026930672914874440) (lf 837764100167843978)) (node (lf 55531042054213) (lf 786443) (lf 81370840432660) (lf 55531042054213)) (node (lf 69825498701915) (lf 15301640244) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 18143619768341) (lf 14093884496544902398014) (lf 136347495596084) (lf 18143619768341)) (node (lf 3959873587) (lf 3457381) (lf 8456552524) (lf 3959873587)) (node (lf 44535120453641) (lf 136348770959412) (lf 891820483728162884) (lf 44535120453641)) (node (lf 107598678076773038304280644) (lf 125356808634426) (lf 107598678076773038304280644) (lf 107598678076773038304280644))))) (node (node (node (node (lf 286725) (lf 15369781444) (lf 12885590080) (lf 286725)) (node (lf 10404224882845061103626) (lf 3449251) (lf 1117018059967332404) (lf 10404224882845061103626)) (node (lf 1387172460461703204) (lf 3482023) (lf 6845890644) (lf 1387172460461703204)) (node (lf 44535120437257) (lf 5637767179) (lf 972886377069412422) (lf 44535120437257))) (node (node (lf 13221601413) (lf 1007735) (lf 15301640268) (lf 13221601413)) (node (lf 10625756950164884619280) (lf 3162395) (lf 102260621803578) (lf 10625756950164884619280)) (node (lf 11585104749883086422042) (lf 3473789) (lf 693629114774667272) (lf 11585104749883086422042)) (node (lf 6107603027) (lf 737304) (lf 6107603027) (lf 6107603027))) (node (node (lf 221195) (lf 958565) (lf 1032288) (lf 221195)) (node (lf 125905692565637) (lf 3440955) (lf 105559962157120) (lf 125905692565637)) (node (lf 106115691389089) (lf 136347495104523) (lf 891787498379329544) (lf 106115691389089)) (node (lf 66526963769429) (lf 11543412780) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 5436088337) (lf 1693419988130267224) (lf 1026915279752085548) (lf 5436088337)) (node (lf 95119165653132) (lf 3359067) (lf 1026930673049174088) (lf 95119165653132)) (node (lf 109964384813188) (lf 835595) (lf 84669375315994) (lf 109964384813188)) (node (lf 1859683) (lf 109963377180726) (lf 1859683) (lf 1859683)))) (node (node (node (lf 1106053) (lf 57731273252903) (lf 12885737536) (lf 1106053)) (node (lf 2214846487) (lf 3293449) (lf 900819989488533558) (lf 2214846487)) (node (lf 1499191) (lf 3375481) (lf 125351037239386) (lf 1499191)) (node (lf 57729796874249) (lf 136347495596043) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 188423) (lf 1007715) (lf 786516) (lf 188423)) (node (lf 11208532131) (lf 3309861) (lf 1116994970625966138) (lf 11208532131)) (node (lf 102816283967642) (lf 3383707) (lf 7305658325498614562824) (lf 102816283967642)) (node (lf 12544308436063486623812) (lf 16643981336) (lf 12544308436063486623812) (lf 12544308436063486623812))) (node (node (lf 1400971) (lf 8121147495) (lf 16643981414) (lf 1400971)) (node (lf 10846928735012479320070) (lf 3440961) (lf 109957203198024) (lf 10846928735012479320070)) (node (lf 15235326147) (lf 12885426187) (lf 972852292208951304) (lf 15235326147)) (node (lf 66526963769369) (lf 136350985551916) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 1543675923) (lf 1007707) (lf 1116994970222805044) (lf 1543675923)) (node (lf 1417361) (lf 3490139) (lf 125351037141068) (lf 1417361)) (node (lf 12027736546106338197510) (lf 1032203) (lf 90166933454884) (lf 12027736546106338197510)) (node (lf 1876195) (lf 12214599734) (lf 1876195) (lf 1876195)))) (node (node (node (lf 1204359) (lf 57731273498697) (lf 13422510152) (lf 1204359)) (node (lf 10671579287) (lf 3244303) (lf 1026920777310175286) (lf 10671579287)) (node (lf 101717107957911) (lf 3506553) (lf 12349038696) (lf 101717107957911)) (node (lf 44535388921925) (lf 136347495645195) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 1237127) (lf 811059) (lf 1032276) (lf 1237127)) (node (lf 11476983971) (lf 3391797) (lf 105559156686912) (lf 11476983971)) (node (lf 69823350956087) (lf 1105944) (lf 765686708812726280) (lf 69823350956087)) (node (lf 14967054547) (lf 109957203165208) (lf 14967054547) (lf 14967054547))) (node (node (lf 11610988677) (lf 7986798647) (lf 94563637755948) (lf 11610988677)) (node (lf 12215181446) (lf 3391821) (lf 109959619117128) (lf 12215181446)) (node (lf 1613893) (lf 1106004) (lf 720657311219318804) (lf 1613893)) (node (lf 12765696389844702937114) (lf 688180) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 10000416900) (lf 208915397509228) (lf 136347495530548) (lf 10000416900)) (node (lf 3691421747) (lf 3514795) (lf 136347495694412) (lf 3691421747)) (node (lf 40136939708425) (lf 5637570571) (lf 891817185193279550) (lf 40136939708425)) (node (lf 1859747) (lf 12482936890) (lf 1859747) (lf 1859747)))) (node (node (node (lf 872488965) (lf 15168258218) (lf 136352864600136) (lf 872488965)) (node (lf 14966579351) (lf 3227927) (lf 1116992771199860790) (lf 14966579351)) (node (lf 12886417590) (lf 3375485) (lf 7305586267904576503816) (lf 12886417590)) (node (lf 5436465223) (lf 12482723864) (lf 5436465223) (lf 5436465223))) (node (node (lf 900799099506311300) (lf 1859763) (lf 16643981402) (lf 900799099506311300)) (node (lf 55528894341157) (lf 3522869) (lf 105559962058816) (lf 55528894341157)) (node (lf 105565935550622) (lf 5100470283) (lf 7305793433487435923464) (lf 105565935550622)) (node (lf 16577716423) (lf 125351037190168) (lf 16577716423) (lf 16577716423))) (node (node (lf 1302663) (lf 2039929) (lf 94564040474668) (lf 1302663)) (node (lf 1417261) (lf 3424597) (lf 109958008619080) (lf 1417261)) (node (lf 55531042086981) (lf 15301640199) (lf 891795194960723990) (lf 55531042086981)) (node (lf 1826974) (lf 835636) (lf 1826974) (lf 1826974))) (node (node (lf 13745439023113) (lf 1720444884831944766) (lf 8456405044) (lf 13745439023113)) (node (lf 12550856883) (lf 3506533) (lf 136347898544204) (lf 12550856883)) (node (lf 57730333745223) (lf 8456142859) (lf 891820485338775620) (lf 57730333745223)) (node (lf 107598678076773038304280612) (lf 12483084346) (lf 107598678076773038304280612) (lf 107598678076773038304280612))))) (node (node (node (node (lf 286739) (lf 15369781412) (lf 12885639232) (lf 286739)) (node (lf 12550660251) (lf 3383707) (lf 8456552500) (lf 12550660251)) (node (lf 1387172460461703188) (lf 3391859) (lf 136347495694420) (lf 1387172460461703188)) (node (lf 57729259970569) (lf 6040420363) (lf 108858631127110) (lf 57729259970569))) (node (node (lf 13221666949) (lf 974947) (lf 16643981388) (lf 13221666949)) (node (lf 105563922088080) (lf 3195163) (lf 1116994970222952506) (lf 105563922088080)) (node (lf 104466155454634) (lf 3506557) (lf 693629116385280008) (lf 104466155454634)) (node (lf 1728707) (lf 786456) (lf 1728707) (lf 1728707))) (node (node (lf 352267) (lf 958549) (lf 15301656676) (lf 352267)) (node (lf 94569074278532) (lf 3350935) (lf 1116998268757999680) (lf 94569074278532)) (node (lf 13356277955) (lf 1105972) (lf 7969885227341442498568) (lf 13356277955)) (node (lf 53332287332377) (lf 11543511084) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1187981) (lf 16712122584) (lf 9150611975841031946284) (lf 1187981)) (node (lf 3154468903) (lf 3391835) (lf 1026930674659786824) (lf 3154468903)) (node (lf 1026930679425286276) (lf 1138790) (lf 891800692518862880) (lf 1026930679425286276)) (node (lf 6913040483) (lf 12214435894) (lf 6913040483) (lf 6913040483)))) (node (node (node (lf 1138821) (lf 13208400238713586335814) (lf 136352327729216) (lf 1138821)) (node (lf 2080595991) (lf 3178765) (lf 100061195894838) (lf 2080595991)) (node (lf 34638307581975) (lf 3408249) (lf 136347898544218) (lf 34638307581975)) (node (lf 57730333745161) (lf 8456405003) (lf 57730333745161) (lf 57730333745161))) (node (node (lf 319495) (lf 1007699) (lf 15301640276) (lf 319495)) (node (lf 11476967587) (lf 3309863) (lf 900825485436059712) (lf 11476967587)) (node (lf 1564735) (lf 3408255) (lf 747672310303211528) (lf 1564735)) (node (lf 12544308436063486623764) (lf 1032216) (lf 12544308436063486623764) (lf 12544308436063486623764))) (node (node (lf 1663115) (lf 8121147447) (lf 1032294) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 3522881) (lf 109957605851208) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 13422878792) (lf 74773770665992) (lf 13624729795)) (node (lf 16711885001) (lf 11543756844) (lf 16711885001) (lf 16711885001))) (node (node (lf 1812127763) (lf 1007675) (lf 1116998268757737524) (lf 1812127763)) (node (lf 1581201) (lf 3318163) (lf 6845792332) (lf 1581201)) (node (lf 44535120453701) (lf 94563637493771) (lf 891803991053746214) (lf 44535120453701)) (node (lf 15369789635) (lf 125356540198966) (lf 15369789635) (lf 15369789635)))) (node (node (node (lf 1597579) (lf 66527500755017) (lf 13422559304) (lf 1597579)) (node (lf 12819095707) (lf 3260687) (lf 1026920777310224438) (lf 12819095707)) (node (lf 135802102669479) (lf 3539321) (lf 630578721601978376) (lf 135802102669479)) (node (lf 12248998395249496195084) (lf 136347495694347) (lf 12248998395249496195084) (lf 12248998395249496195084))) (node (node (lf 1368199) (lf 679987) (lf 786522) (lf 1368199)) (node (lf 12013854883) (lf 3424565) (lf 105559559340096) (lf 12013854883)) (node (lf 69823216705591) (lf 109960223064088) (lf 7305766411889671651336) (lf 69823216705591)) (node (lf 14967054535) (lf 109958008471576) (lf 14967054535) (lf 14967054535))) (node (node (lf 774698310208405636) (lf 2040055) (lf 94564040409132) (lf 774698310208405636)) (node (lf 1400875) (lf 3457357) (lf 109958008569928) (lf 1400875)) (node (lf 46734412161093) (lf 688139) (lf 855765300040679444) (lf 46734412161093)) (node (lf 12765696388194831515674) (lf 737332) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 84022336846697872777953286) (lf 1720444884832141406) (lf 8456339508) (lf 84022336846697872777953286)) (node (lf 3959857203) (lf 3391845) (lf 8456503372) (lf 3959857203)) (node (lf 48933703852103) (lf 6040223755) (lf 891817186803892286) (lf 48933703852103)) (node (lf 1876069) (lf 12482986042) (lf 1876069) (lf 1876069)))) (node (node (node (lf 2483101701) (lf 7315693645) (lf 13422805064) (lf 2483101701)) (node (lf 14966841503) (lf 3277079) (lf 100064014680118) (lf 14966841503)) (node (lf 16644571321) (lf 3391869) (lf 675614716265152520) (lf 16644571321)) (node (lf 5302214727) (lf 13422362648) (lf 5302214727) (lf 5302214727))) (node (node (lf 109960357789828) (lf 1728691) (lf 1032282) (lf 109960357789828)) (node (lf 55528894275589) (lf 3359031) (lf 105561572671552) (lf 55528894275589)) (node (lf 1581121) (lf 6039994379) (lf 882780299124572168) (lf 1581121)) (node (lf 1108007568218308758) (lf 6845890584) (lf 1108007568218308758) (lf 1108007568218308758))) (node (node (lf 86871083401350) (lf 13872496543863466164312) (lf 1026915279752036396) (lf 86871083401350)) (node (lf 11068532857727317475340) (lf 3473749) (lf 109959619231816) (lf 11068532857727317475340)) (node (lf 125907571876035) (lf 15301640203) (lf 891795196571336726) (lf 125907571876035)) (node (lf 53332690018337) (lf 16643981364) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 18143619768329) (lf 3252619) (lf 125351037190196) (lf 18143619768329)) (node (lf 12282388643) (lf 3539301) (lf 125351037190228) (lf 12282388643)) (node (lf 48933166964745) (lf 102260219002891) (lf 972885277557784644) (lf 48933166964745)) (node (lf 107598678058756990325784612) (lf 136351925076026) (lf 107598678058756990325784612) (lf 107598678058756990325784612))))) (node (node (node (node (lf 548899) (lf 125909249589412) (lf 12885688384) (lf 548899)) (node (lf 12550627475) (lf 3178761) (lf 136347898544180) (lf 12550627475)) (node (lf 11363716796102272647188) (lf 3424627) (lf 8456552532) (lf 11363716796102272647188)) (node (lf 57730333810761) (lf 6040485899) (lf 972886378143219782) (lf 57730333810761))) (node (node (lf 13221798021) (lf 974931) (lf 1032268) (lf 13221798021)) (node (lf 2617548835) (lf 3244321) (lf 1026922976333479994) (lf 2617548835)) (node (lf 104466155454618) (lf 3539325) (lf 7305631303900850290696) (lf 104466155454618)) (node (lf 1728659) (lf 15301640216) (lf 1728659) (lf 1728659))) (node (node (lf 614411) (lf 958517) (lf 136354743648356) (lf 614411)) (node (lf 125355869642914) (lf 3375425) (lf 105561572769856) (lf 125355869642914)) (node (lf 13624713411) (lf 12214919222) (lf 891787499989942280) (lf 13624713411)) (node (lf 48933972287513) (lf 125355869110316) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 1187977) (lf 16712122552) (lf 1116992771199516724) (lf 1187977)) (node (lf 4228243495) (lf 3440987) (lf 109959619330120) (lf 4228243495)) (node (lf 125357748953220) (lf 16644104312) (lf 891800694129475616) (lf 125357748953220)) (node (lf 6913024067) (lf 12214501430) (lf 6913024067) (lf 6913024067)))) (node (node (node (lf 1335429) (lf 13208400238713586335782) (lf 13422395464) (lf 1335429)) (node (lf 4228112411) (lf 3244301) (lf 100061598548022) (lf 4228112411)) (node (lf 11437512784544503578646) (lf 3424633) (lf 8456552544) (lf 11437512784544503578646)) (node (lf 1663051) (lf 6443188235) (lf 1663051) (lf 1663051))) (node (node (lf 581639) (lf 1007667) (lf 835668) (lf 581639)) (node (lf 12013838499) (lf 3391789) (lf 900825487046672448) (lf 12013838499)) (node (lf 35738356244535) (lf 3441023) (lf 747672311913824264) (lf 35738356244535)) (node (lf 12544308434414017740820) (lf 109956263641112) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 9887652990688889487364) (lf 8523800679) (lf 16644030584) (lf 9887652990688889487364)) (node (lf 11208507526) (lf 3547567) (lf 1026930672914759752) (lf 11208507526)) (node (lf 14161633475) (lf 13422911560) (lf 972852293282758664) (lf 14161633475)) (node (lf 12765696389844703002698) (lf 13422362676) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 46732801122323) (lf 1007725) (lf 109956263641140) (lf 46732801122323)) (node (lf 12886311056) (lf 3408225) (lf 136347495596108) (lf 12886311056)) (node (lf 48933166964805) (lf 109955995041803) (lf 891803992664358950) (lf 48933166964805)) (node (lf 15369789603) (lf 12214648886) (lf 15369789603) (lf 15369789603)))) (node (node (node (lf 1597603) (lf 66527500738633) (lf 125357748158536) (lf 1597603)) (node (lf 14966579355) (lf 3162391) (lf 1026920777310273590) (lf 14966579355)) (node (lf 9076653868811560468630) (lf 3187075) (lf 7305577260705321746440) (lf 9076653868811560468630)) (node (lf 12249124496039062568972) (lf 11543085080) (lf 12249124496039062568972) (lf 12249124496039062568972))) (node (node (lf 1630343) (lf 111830139851395718072385586) (lf 15301640282) (lf 1630343)) (node (lf 15235080355) (lf 3473717) (lf 1116998268757835840) (lf 15235080355)) (node (lf 106115691405495) (lf 109955994812427) (lf 855758701360300040) (lf 106115691405495)) (node (lf 16577716441) (lf 109959619084312) (lf 16577716441) (lf 16577716441))) (node (node (lf 81605370723245044590002182) (lf 16712130743) (lf 94564443062316) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 3375445) (lf 109959619182664) (lf 12550774955)) (node (lf 55530505183301) (lf 1106016) (lf 891794095449096212) (lf 55530505183301)) (node (lf 1826911) (lf 786484) (lf 1826911) (lf 1826911))) (node (node (lf 10256632915856606773254) (lf 1720444884832141374) (lf 6845792308) (lf 10256632915856606773254)) (node (lf 3557187603) (lf 3424613) (lf 1117018059967332428) (lf 3557187603)) (node (lf 57729796874311) (lf 136347495333899) (lf 104460584615998) (lf 57729796874311)) (node (lf 57731139018789) (lf 12483035194) (lf 57731139018789) (lf 57731139018789)))) (node (node (node (lf 2483200005) (lf 7315693613) (lf 688204) (lf 2483200005)) (node (lf 53330676293657) (lf 3293463) (lf 1116992771602710582) (lf 53330676293657)) (node (lf 34638576050203) (lf 3416479) (lf 675614717875765256) (lf 34638576050203)) (node (lf 53331750412361) (lf 622616) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 109960827576454) (lf 135255098540210) (lf 15301640288) (lf 109960827576454)) (node (lf 10773348923200854310916) (lf 3359035) (lf 105559559454784) (lf 10773348923200854310916)) (node (lf 21475369022) (lf 9060483096) (lf 882780300735184904) (lf 21475369022)) (node (lf 1777753) (lf 109962706092076) (lf 1777753) (lf 1777753))) (node (node (lf 2214731785) (lf 1693419988264583272) (lf 94564845781036) (lf 2214731785)) (node (lf 11611234469) (lf 3490133) (lf 1026930672914923592) (lf 11611234469)) (node (lf 125907571875973) (lf 15301959780) (lf 82470352060438) (lf 125907571875973)) (node (lf 1585320401457315920) (lf 1032244) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 48930482233367) (lf 3293443) (lf 125351037239348) (lf 48930482233367)) (node (lf 12282388627) (lf 3457383) (lf 8456454228) (lf 12282388627)) (node (lf 57729259986953) (lf 109956800512011) (lf 107759119499332) (lf 57729259986953)) (node (lf 107598678076771388835266596) (lf 109964048269376) (lf 107598678076771388835266596) (lf 107598678076771388835266596))))))
set_option maxRecDepth 524288 in
private def p10449 : Prog := (q (q (ReplayFast.packedGroup 6 0x8440c1403582fe00d2088c241057d02d605a811080d700ac035412380860114091411182220342000c07d0001039604e81da815302a40724037806e151202dc0370a9a061c2a7403780b600da0c4c15b02b2103a065c0a701ce032a0c2c21d03f1060e12581e50b7e097a0bec1a30355050e14182628213031410340a3854e028a05fc2a9017d02960528183030a1612052c579031615ea01ac177006901e615d810880e708f411c81bc80b705f40bc817f0b110166142830e806f00dc0c4818b0b0d00de2c1818d0b0900d60b8853c8003039c0004033849209d2018c30d00270acc081400b806a16641a38143039a016c02c80a5006e00c4009800b00e60d3419c8335006601e428c81770a2d00ce01b80330062147c0bb851a867300dc019818b02f2157403e8566866b00dc018852902ee149a0a1c347066a050c19f4335866a166201ac599006a0ce419ac1cd06690ce601a833f068e050e0d08338806b16640e6803480f7095c08c8266806b0d1c018801300160d342da803502f205dc1a2807302860d4a01ac035006200dc009800b068a01cc1a980710a2d00d601b80350066062c2b7807b0ab90d8603881b0856f0adc08143478b3207341a3834d068a0ccc01b801300160d4c03980710aae05fc2ac4347806e00d401885430a9a14b41058360828701c428c407b82320d1c1998013001601f403d810d00e6154c0a185548b8303ec093408d828e064203bc08d00ed039607280cc8b7f0c3417a81f88b7b08cc08345bb844e08a419341cf849209720b1c2050406009c0b1415f83b2073a0aec15d02be00622dcc27f0b6f152c08145b584aa099a2d9c2d103550ade15582b68b5f03cc08245a986be08441b24593861a0acc11b432b838a068c0d64327835a0c9608282bb05c10126024804b01c50c8e14082ab03f10c0e175832e81b30c0c13f40b38166033a055c0ab019d01a6034809100b902b606f80ad01b10a16142830a8643164c12f431f826e03ec09241938326077a18ec1e503f5059e16d832e82c30584008816682c7051c0b1431985a20a5a18bc1d903c108c616c82f503f208c40d5419782b6065a188c153023d0c1e06b812a83a707640e943058086011c0ea81a305ce0c0e16d81ac8603092413041ed83de07b400c42ff83d6081217cc0d70249048e07a812283e70c6413041d5834607520f8c1f303e1047e0f58202811f047c047808285ef027402e414982920592179c1eb043507fe07a8120828b05140b1414b8b3607fa0a4c14b029208fa178c259022d01de036807684f309a413c403981ce00e2149c26905250afe13482be80d7022c03542ed84d216a20c3c189030d074e13581d2839f09ac0e741fd848607f20ffc24303fd020e0218082819700b4065404f8082013a0b5c02f02d5033601680cc80ef00ac03b4107848e041a082c247020904261238108836309140d841af848a06ba0d6c2450359040e123810284bf090412f427584d209d2090c26d0241075613581d483a309ac0e8412384da048a131c24104c506ae12281aa84ef09a413b427b84d209ea100c243040107e612181f883f7090c0fd42eb86220c1a169c31105ed0a2e18f828a859f0c7c16942af863e0aba166c2cf05990aee16782ba85bf0bcc17842d585e60baa168c2f305bd0b2e18182fe855b0c0c16a42ab86060be2154c2ed05550a8e18082a884e70c9c1394297864a09ca145c31d04e50a06191827284ff0c84139400984fe002213ec06d00560a5a11bc24705950156024805481a300d406840cf806a033a069c03501a5036602580d8807f00c401f403b806200ea0f8c1f1003104f60e68598825f023c016810d0b5d03be18b82a280eb002419582ac80d701ac03c8074814303ac02e4039811e010c01c4001821a000201cc06d021a09f2014c13d01dd007609780a0800b0c7c1828236800700a400e8038800300a400082ed055a032c002800305010006014828b053e0002162c2c505a116c605680c48b5701f42d545af80da01d2187c241061d16b6098813e85830c7c16045ab8052017c04580a100ea0a6c15340e180ca0384077432b85da09fa194c25f063309cc186831f06390c3e124825e85cb0c7c172430986220c3a16cc31f05b10b2e07a8102854b08442ca428586560ca4165427d805609f213cc28504f10a4e12082850595015e1498056800300e40008074852b0a5402b429b86120a6a14ac295053a01d213ec057052609f414d8076852f023403a428786320a92140c07500720a5c18b828681930a0415640c7818e003c064403d806200f22c8c277050b0ca4142831b863609ca15fc2490b210ad615a82be816f02d405b823e859709242d042b3863e0aca141c30f05060b2c09f45a984a209e22d3c09f02810af619582bc8b4b077c2d1c2d9063e0bba2d0c26904f1167e19482b586560ac2058c10504e602c415a426184820982183c307046d0b6e18882da8b3b0b5c171c32b05c5152e18882b481db03b402e414d829a06422a2c59d0a9605dc2a2459d830e15340bd8542830f061c0ba8546853b0c0414e459b84e60bdc058c311064102be05780b1047d166612a8264832301340c8459784e604fc18e831f05911656120825f03f6164e18682f5863e0bd22c8c25f04ee163e185858d86560ca22c5c241049a098212ec24104b9) (q (ReplayFast.packedGroup 6 0x164c180402b848e0ce2014c1f10435009e11d80ff01fa160a012c27f045607e2011c0d701c5008617a82b30b7a07ea00ec2470b2d006e0ad8184802f08ac2ca401582ae081a007c0d7043500360e481cb0a01001e219813107e5000e11080dc80031664007811f037e00040eb8255036606e413380e5016e10440018007001a134c0ad84e4801b00540ad800d075d005626c84cf09c6093c13a832d06620b9416f819302bd00360ac815b09a2093c13a832d05b215ec2374007899a137a001c003000e10740068274801f054c0df800103ae09540ed80e50136003c001800d083a09d40038410801b003427084d709ba139c0be825305b2122c177807b03c2027c257400d849e094426a84db091205f403d811701f60b8425682e30941001e19682d902fa06c4038847080070ed41d883b70766093c13a816702f9000600b803d0056000400b8003001a05fc0bb81db013a025c29b8523001e14b410580e7021a01dc14f82a101920b1405480cd0a66001c10c816b033a1522001c01500560004001817f02ee1472001c0150056000400181790a3d0056015800103720082006c00b005600040108017001a000c0bc80150a72009c17b4015805600040018179002e0054086800f0a5d005601580010042002c00b800d00d2000c0bc85290116018c0cd802f001e14bc07380390a4a025c02e80a100ca145400a8041004a015c28c829b00d5000e0058017001a01a42a6856900be00d402e82f70112026c04b85770abe158c03e803704fa0a74144801b0aa2008c01f80e1000615aa00dc06d00fa017c00d801d009e036c01485aa806f042c08680d30ae10076036828f051a0a4414d80ef054609f400e8082806b00ac0008021002e009e0758026802f00ac0008017006a00dc2bf81730a9900de0bc816d0a7d008601b80670076008402a817b02e205dc2be405580aa15fc0b7858880ab05b40ba8580805706d40dd8264800300040058017006e151c052800d00560284013c015004e0bfc0b0401582c20bfc05780c4801b003400a804b02c900ae0008585002e151c052809b013a024404b855d0ac2003c2b78061011215d42b3807d00da010c073810d025e00ac14d819f014500fe07480548003000400bc067007d0006005804d00d200042a18527030214ec03181db01ca026c04b85350a361484007806d0a56005c086819900ee150414c8219050e023c298401783b6039404d80970a6a146c01c85208003002c0268069014a062c2b2805f001e15b40ed80e50112026c2b980010ab5003e05582ff016a0344007801702c902d612b8267019e02d40078148809b012c02642e3859a16b2026c5a900960d941b4835f042604f41a7404b8096013417942b788f2056c2394013843a004a119c3c5087d08c61198102826b087c09a42298096013410d42078a06072c1dc4157838607241de41358176004a02dc231040d006602d80188243092410f82b68067076401940f9826a03e4090411583b21634171859f04e9032e0ab8184816f034c0678115016d004e00982250451004e009825e814f0c0c2d04075814e01d40654295848e0d32015c02b052907be121855282c7091418c403d804200f202dc5bf00b503060f780c10409037e17f816301be0cfa0d2c2590349058e0f581630b6307ac10281cf0b85061e1208221030d0a9e074801183d60bfc00885b1039f009c10141918482073a008c1eb043600440c8414f829e06420dbc247054d02be0d981b7015d016e12c805a8b8707ac10d85b1040916fe07e80ff0031069e12c81a701fe08fa2ddc131024107fe11b813103fd0cfe0f5833e8b73164c187459d8b3a0b522d9c1eb01ae0cfe10d833f03210ade05d82b6899702ec1e1432f865e0b520acc15b02b2132a114c22903f50bae079825105d50bb60ec82ed05ad0d1e1a3817c8b4b084422044cd82b60564266459f844e074219cc1c500e209fc05882db067101e603880788b3b167c084457980e215e22cdc58f04ed161e1208186834b069411f41c182aa06840e085a502f9160e0ae820284f70a2c196827a8af701c4195457981e602c20c6c1c90319043e079810e8ab30ab416e449d84920934125849c8163091c05842b7861e004e2ca830d0466004a114c229056d0f1605d83c483bf06840ef455784760492176c58d05d91556123828a85070a0c12f4553843e0a2a17dc5b305f506b603881ac8a9f0aec1148102831b01c40c644978386125a240c2470b710c9619281b0854b079412582a4888b070c24042b9825a04fa0f9c269049207ca0f1c1e301720812130c4450b1500c6018826082a3092c15c414781760426079810280f301e41394011802e0044084412781f604dc093410982a2051c0844545838606362dd818c8573084412f41af85720aec1688273045a06ba29ec21d030507ce12381f286330c640d845178b3607ea222c0f30061085610a84448907089c2d0434d8482090c24142d584a204cc13b42b585aa0cc413a41ff856a07fa1a3c2d105f50cfe0a38202831b098418682b305b2063219cc23503590cd60df8326850b09a414242bf863206ba0afc1a302bd016e0d3823e806f00dc02d42a9834607542ce81aa854f09041228478850b0a2c186830e839f09a4145830d039d081e186825c831b06b411a8104830f09a412481f28307) (ReplayFast.packedGroup 6 0x874063803b021a0f5c134801c80770fbc10e81330076020c23b408f802e031c04784c7097a015c10884c8811f031c04784bb0422031c066408f802e0874063815b0306028c2614017818e005c25c84b50962070c180805981b212ca00bc017084e023c276848d042204cc02c81d909d1023e0e18301061616340418033091d020e0e18082802f13d4248813309e20844088400d843e07d404782a5002e11340068586811f02ec10f83d7012e0844052808e812f015404e407f816203d41fe406180e2018203dc23707ed01d600a825e80d7152c04b810880cf076413d406380c6019c06e83aa80c7018c033c13d074a004c1d083ad073e01ac1d14063875600f41d3839f043a161c1d6405b817201d201ec3ad023e054c02d81bf074200f40be83a2807b0b64177803d074a016c09e8013037e0e7c0ef81d90745016e2cc803d875603741d683ab05fe02e41cf803d072e0e6401785b3073500f60c383aa800b09b4002401b838a006c0ad834680270e7400983ff082a027c20e8413082a0f3c20880ff00cd004e01e807b002500f61f1803d00b60efa01ec03d01d20ffa02dc39d00b60884207405b879e026c2bc8410807b018c1ce8411007a105420983cf002615ec170807b059a169c1ff403d88220f3c1f18415083a104c176857a8027004c05c82ff082e026420d841d02420ffc01e8117062a0b3402d85ad07e1016e20d841d024200f408b8315059a02841ff403d8836004c05c82ff083a092409083ff00c6016c1414013879e106c207809b00fe004c20b803d04420efc2d9812507e101fe20d801507c6042413082b105660af4164841b002a04841ff806308360f8c126812107fe043c0a0807f073904962dc841c807b090401e41218242031c20d412181be105a08bc015061d043624c850f0266130a061c0c303d6002a083c1cf04090416110827e80730c7417e82bb020608bc01c40ff882a071420840eb849603aa07ec0810b8103be136801c80c3091403040ed81aa02e40ff406380c60f8a075c253049e127a01ec2730a9e00f2073c2b305b2041411a81ac81cb04b414140e1881a0ff4098844e81bb03740e581c9085503761d081c307490366185858d0065024e121809280cf019c2bd4035817600d2069c0fb05f1034627d815b0a11021e043812a818f03a406340b7816e13e2063c1f5018b031c01040b78a1e015c28340a181f60ae417c4025843a056c1208025044a088c191409d88f6015c23a408f8b0e1212045c0f301ea0f82010c0e9004101de10e8554804300840458077011e005409a83cc811f01dc1ef4017802e027401e408b85fe112403bc021002a0bfc03b402185fe0904010804f001a09a4180830d00f20a2a010c49d05fe02dc04783210142008404581c3016610cc09083c28043080418e80a5015e0c3c1868121004206a422f40b7893a0bfc12e830d0566031403b83cd0892051c1ef40a180aa1122047c0a104be070c186808b016e0acc047810908fd033e096814280f301e40674077849209a4187803d061a033c0f78076819f0f1c1108422818b03141f640cd8802101c02b8402818b0f9c1f583e5018a0fba065c50502b613ca064c24302950276112809c818b084402b40b7843a087c22b40b584d209ac2864095824a04ec092809502550286050821d043e114a050c45d044213aa04ec2430a2d006611c823d013a0062005c2290015023e24b8492804b097c186830905ea009203ac0490141015e0e1805680b7016c04740178446005a012c243004900b60168074814f09a4053401784de005a059c3d703860f4a057c5070386143a052c44508ed028e0e1858680c704cc20e404d83d6069a00ac015014601340138259009a07ac0d38063047e053c2d840a381be0052049c21d05150056049843f001a0e9c00a8409013e013c01b831305be0c5c21b4093809e003400a82110b4a0ea4205809f006e0c4c16f83170871005602680a5002a04dc18f80b301f6049c04982f0809f028c224401581d20034027844906020c3418582b30b1a00540198436809f028c1348211014602bc21783db07f60ea4038804e815f084410f83c88147084422640158116169423f82370951003600a8211001a0e9a02dc05b0146016c20b405d82720172055c2690b21013e120819104fe058c2a581f7009d02a60ec827881330f3c05d83be803302640de400b80160062032c00b00c9018e00580628053002c01440278016009a050c00b0141029600580ec80bb002c02e405782b6015c112822705f60612051c2110831026e134841c801f035c2ab800e8017002c1a9835706660d9c1a280710a89025e05c82fe812309ac13f4057843a015a047c41b088e084c225406180c204141178235057d001607a82b3046e078c002408b84660f5a00cc1a500310226134826d0955020e2c5858f05a9019603280c102b901f603e84f70442119203ec21f043a116203cc21f00ef08741e0406d84260794065406b83b20702034c24f03b21682033c5a3062d019610181ed01860822031c0c10b05017e134805e80c309140d7405f848e0baa02dc2170429015e0ad81c300b501561208284809f03d4083403f848a036201ec241065100ee123826905160a4c0f982c903ba050201cc247050209cc15582bb046207ea01bc1cb060100d61238078805f))) (q (q (ReplayFast.packedGroup 6 0x4002401980f200fa00ac5b500090046002801907b607941e9801107ae0e64006801b07a10046002813d00020f6400b83da801704f4002c021005a011c0db800500160224008829705a20f5c035806306560032008c0930016001403f400381ee000a007c06100c50016002801100f90016074801d000a087400a81eb00160814101808d015a0bca002c01d00f6015c013800f00160144098800d0116068c03b8271000a027a00ec1b7003a002c04e805d005209e200ec00d04d601740ec807700160fdc012808f026200741eb4025811e087400a82ff067e03b41eb400f802a003c10e8032801f003c0168045001e027407780248017002c008800f80c60034010826b002a003c01a802c801f00bc005c00d009a0204025803100ee0764005800f01a6027c0c780eb056a074a018c5b3002a0874074800b009609a4069803100920454020404b80960032026c00b01ae04a2025c5b3002a09ac06b8057043a002c17c812901e2021402d80a080930154047802300b1004e0b480128087071c009403187ae0034074807500620a540258269004e019c18d812d026604c408a806d01fa01ca018c5b3001a01cc0258027036e03a403a83d7026202a4014c24f013d009e0138029002a08740414029809601d404880df07ae020c1108031067e16cc03280d500e6027c098800d00d20cb416080f9009a01b2013c0e900620884041401980020f62005c0d7004e038c02480e9010e002c0298029012a04ec0a68018804f04b42d980e90126027c00a81e5012e087403d807700ae022c127800d009e07640788043004d025e04f801503ca02e404b809b0191025e04f80150172025c0f280990191025e04f81e501720104064858d012e01a400640a18902012a043c101010d00161278069000a0cb200ac015088d01fe00a807e813f0054225409d802a038204dc01501a1026600a82b6812f00540654093802a02d2044c015011101f600a807c812300541bc408f802a1312045c01509dd020e00a847280f7005425b4077802a13ca03ac01508d901ce00a846a80db0054233406b802a11e202ec015089d016600a849a80af005427d4055802a1442028c0150949012e00a8486808b00541fe4033802a1092018c01508a100be00a83ca805b00541ee4025802a1032010c0150861005e1098012802b00540088016802b00542d98017802e1124006802106020c2c2c6803300490086012801703960e9a00ac015002e112401683f9004a10b40e1802f01720c0401080510811005606e82ff017200b400a8263061a0acc16c823707e6040c11a83110355005617f80b9005a0054045849d006100b61ef80b30602009406c800c804b012c00b843f004a00b418682b305fe02e42d98044804b012c0748407004a0bfc22183d707d602e42ce404b8022009621f8017804a005a023c07100c5009600a8047004a0e7c0c683d0808f096c063811d005a0c3400a85130126107a021c0fb060e0034040813f05920b1c172858d09060742020c247063500ae265842c804f035c04a400d801a0f52011c269048e011a006c00d086a018c21e8269085200ac10e84208017002c011400d801a000421b400d887a009c00680db002210da006c02708760154006804109821254285808309f9010602080430b660fd2020c04b00820f52025c0550809010e013801108c5010600683e9004e10dc07a833f00d6035416185ba804f10ec00b800d804e10ec00880410086003423e818d0775010e00884630876118400a805708a9009e013843b002a00b402a80430982100c25f805700b1010e0218027087600b418682690096017423480770945017621d801504920394069404b8876005427e850b094e070c06780d28087009c21d804300aa10ec02584c1043a12ca025c02d049204c42cd402781be012c17f80c1004e030a02ac2a7087603a4062405185c60c5201ac21f0069013e12281d90346029a023c28b065a0b52005c05100ba034a004c1e903ce02fc0044001802207ac10180e9020e030409e81450b6a046c0058001022601ca022c07b07ad00fe0588235007d010e016830d002a0904145805504d610f2016c07504960054131830f015d000e001802c8013000c004404188b6003427e403d80e2039a01bc2470b6e0412001c04f00060c3401e834900060cb401b82d506d5000e1a8804300da013c001818d00c5000e16082af07120bfc05c800306da0dcc09185b306f9000e02080450005010e167804706a900de1a58037009e031c1ae403d822e0daa01bc043009e0d6401e803706d5010e1a582a70085011e0238041043a065a021c30d05ca013c0638043008e0e440ea838880db0f5c1728043008e0dec0e98374809f023c0278343011e013c1c98377071601c40e28304809f013c0488047008601b40e9838c80db011c02082e705d20b4c1568363027a0dfc1c181a1032a01b40a9811f0711024604883710b3206fc0238043055205540e6836e8123011c02181d505ce0b6c2cc81bf055215ec19d8155039a0cda027c599037e0dd419e81cd070e0e040388385008e0104027408f872a0e3c2cc81bf07ae10ac1a080710609013e0d08155036215640ca403b813e0c5a00bc0170076087412081510a7a0c240ad804f012213fa027c21100a900ee047801703ea00ec02780b68077) (ReplayFast.packedGroup 3 0x10cc001c01100c6003c013800b00e2093c0f280170312010c1b082dd05ae0aac165858d03fa083410780bd00260c9400182768057017c1974029807e08b41178326804f042c00a400584ae001200cc0190811009600c840280430064205401d837e099400240158032046c00a400f8866006c224842702b60f7c10e800e80030014000842c800f00640968403000e034c1f34019800a004403180010032108c20f8071003a00d407483c0803303a400280210022018c038801d000216640df80188043001400a8001023210cc134801107ce03cc0748021006e0f0a010c02b00210076002822f045a004419a85988037)) (q (ReplayFast.packedGroup 2 0x6c00483ed000a018c00e801b0032003401e82ef007610fa004c01b06b6006406d82d50b3a0cb415985af003e01bc0068009034600aa003c011000200540028063003a01c400d807900510006000800380060094009824f0022091c20f821d002e132c0558023000d005e013800b002d009e10e80388027) (ReplayFast.packedGroup 1 0xb000210bc031800d0022010c0018001007a003c177803b0881000e0108001800e000c0088001001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10449 : (runProg 5 (evenMask 217) (s10449,get4 s10449 0) p10449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u78 Z2384 78) 110) 126)
  have u112 := (R u126 (R u110 (R u78 Z2390 78) 110) 126)
  have u106 := (R u126 (R u110 (R u78 Z2393 78) 110) 126)
  have u102 := (R u126 (R u110 (R u78 Z2394 78) 110) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have good : Claims4 f s10449 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2586,(R (R (R Z5116 u20 20) u84 84) u102 102),(R u1 Z5 1)⟩,⟨Z599,Z3326,(R (R (R Z5398 u90 90) u112 112) u115 115),Z599⟩,⟨(R u121 Z1280 121),Z3823,(R (R Z5768 u106 106) u112 112),(R u121 Z1280 121)⟩,⟨Z1830,(R Z4483 u109 109),(R Z7813 u116 116),Z1830⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z2792 62),(R (R (R (R Z5140 u20 20) u84 84) u102 102) u109 109),(R u65 Z65 65)⟩,⟨(R Z779 u14 14),Z3430,(R Z5527 u115 115),(R Z779 u14 14)⟩,⟨(R Z1469 u30 30),Z3876,Z6772,(R Z1469 u30 30)⟩,⟨Z2041,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z2041,Z2041⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5173 u20 20) u84 84) u112 112) u115 115),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,Z3591,(R Z5626 u109 109),Z897⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z4023 u76 76) u112 112),Z6863,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2253,(R (R (R Z5062 u20 20) u84 84) u102 102),Z2253,Z2253⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3094 u28 28) u64 64),(R (R Z5285 u109 109) u112 112),(R u7 Z341 7)⟩,⟨(R u88 Z1114 88),Z3715,(R (R Z5692 u112 112) u127 127),(R u88 Z1114 88)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z4170 u20 20) u84 84) u115 115),(R Z7381 u116 116),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5088 u20 20) u84 84),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z5121 u20 20) u84 84),(R u1 Z18 1)⟩,⟨Z705,Z3355,(R Z5449 u115 115),Z705⟩,⟨(R (R Z1314 u28 28) u30 30),Z3854,(R (R Z5788 u106 106) u127 127),(R (R Z1314 u28 28) u30 30)⟩,⟨Z1836,(R Z4567 u106 106),(R (R Z7844 u104 104) u116 116),Z1836⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2941 57),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z3472,(R Z5566 u112 112),(R u1 Z823 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z3880,(R Z6791 u116 116),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2151,(R (R (R (R Z4763 u20 20) u76 76) u84 84) u115 115),Z2151,Z2151⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u57 Z3019 57),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),Z3615,(R (R Z5646 u115 115) u127 127),(R (R Z916 u84 84) u90 90)⟩,⟨(R u65 Z1694 65),(R (R Z4131 u20 20) u84 84),(R Z6869 u104 104),(R u65 Z1694 65)⟩,⟨Z2258,(R (R (R Z5068 u20 20) u84 84) u115 115),Z2258,Z2258⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R u62 (R u57 Z3125 57) 62),(R (R Z5332 u90 90) u109 109),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u120 (R u88 Z1223 88) 120),Z3738,(R (R (R Z5709 u102 102) u106 106) u109 109),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z1768,(R (R Z4184 u20 20) u84 84),(R (R Z7481 u104 104) u116 116),Z1768⟩,⟨(R u57 Z2522 57),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2668,(R (R (R Z5128 u20 20) u84 84) u106 106),(R u65 Z23 65)⟩,⟨(R u71 Z740 71),Z3376,(R (R Z5457 u102 102) u112 112),(R u71 Z740 71)⟩,⟨Z1369,Z3861,(R (R Z5852 u112 112) u127 127),Z1369⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z4627 u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2945 57),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),Z3563,(R (R Z5598 u102 102) u106 106),(R u65 Z847 65)⟩,⟨Z1557,Z3885,Z6822,Z1557⟩,⟨(R Z2162 u46 46),(R (R Z4839 u76 76) u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z3031 57),(R Z5206 u90 90),(R u78 Z287 78)⟩,⟨(R (R Z967 u84 84) u115 115),Z3651,(R (R Z5658 u102 102) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u65 Z1704 65),(R (R (R Z4147 u20 20) u84 84) u102 102),(R (R Z7029 u104 104) u116 116),(R u65 Z1704 65)⟩,⟨(R Z2318 u46 46),(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z456,(R u62 Z3188 62),(R (R Z5355 u90 90) u109 109),Z456⟩,⟨Z1235,Z3762,(R (R (R Z5733 u102 102) u112 112) u115 115),Z1235⟩,⟨Z1821,(R (R Z4271 u90 90) u102 102),(R (R Z7625 u104 104) u116 116),Z1821⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5103 u20 20) u84 84),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u119 (R u117 Z2761 117) 119),(R (R (R Z5133 u20 20) u84 84) u115 115),(R u65 Z34 65)⟩,⟨(R u71 Z748 71),Z3424,(R (R Z5489 u112 112) u115 115),(R u71 Z748 71)⟩,⟨Z1427,Z3868,(R Z6746 u116 116),Z1427⟩,⟨(R u7 Z1981 7),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z2957 121),(R (R (R (R Z5167 u20 20) u84 84) u109 109) u115 115),(R Z162 u20 20)⟩,⟨Z864,Z3569,(R (R Z5607 u102 102) u127 127),Z864⟩,⟨Z1591,(R (R Z4006 u76 76) u102 102),(R Z6854 u116 116),Z1591⟩,⟨(R u107 Z2222 107),(R (R (R Z4863 u76 76) u106 106) u115 115),(R u107 Z2222 107),(R u107 Z2222 107)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 (R u107 Z3060 107) 121),(R Z5266 u102 102),(R u71 Z319 71)⟩,⟨(R Z1070 u87 87),Z3708,(R Z5681 u109 109),(R Z1070 u87 87)⟩,⟨Z1726,(R (R (R Z4163 u20 20) u84 84) u112 112),(R (R Z7165 u104 104) u116 116),Z1726⟩,⟨Z2404,(R (R (R Z5082 u20 20) u84 84) u90 90),Z2404,Z2404⟩⟩,⟨⟨Z547,(R Z3234 u64 64),(R (R Z5380 u90 90) u106 106),Z547⟩,⟨(R u57 Z1248 57),Z3780,(R (R (R Z5746 u102 102) u115 115) u127 127),(R u57 Z1248 57)⟩,⟨Z1825,(R Z4308 u90 90),(R Z7798 u104 104),Z1825⟩,⟨Z2581,(R (R Z5109 u20 20) u84 84),Z2581,Z2581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u1 Z6 1)⟩,⟨(R Z620 u14 14),Z3333,(R Z5406 u90 90),(R Z620 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3830,(R (R (R Z5769 u106 106) u112 112) u115 115),(R (R Z1310 u28 28) u30 30)⟩,⟨Z1831,(R (R Z4515 u102 102) u106 106),(R Z7823 u104 104),Z1831⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z2938 57),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u65 Z68 65)⟩,⟨(R Z780 u14 14),Z3441,(R (R Z5534 u102 102) u109 109),(R Z780 u14 14)⟩,⟨(R Z1472 u30 30),Z3877,(R Z6774 u104 104),(R Z1472 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),(R u7 (R u1 Z205 1) 7)⟩,⟨Z909,Z3593,(R (R Z5633 u112 112) u115 115),Z909⟩,⟨Z1638,(R Z4043 u76 76),(R Z6864 u104 104),Z1638⟩,⟨Z2254,(R (R (R Z5063 u20 20) u84 84) u106 106),Z2254,Z2254⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3097 u28 28) u64 64),(R Z5286 u109 109),(R u7 Z343 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3733,(R Z5693 u115 115),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z4171 u20 20) u84 84) u115 115),(R (R Z7390 u104 104) u116 116),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2507,(R (R Z5090 u20 20) u84 84),Z2507,Z2507⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2623,(R (R (R Z5122 u20 20) u84 84) u115 115),(R u65 Z19 65)⟩,⟨(R u7 Z710 7),Z3357,(R Z5453 u127 127),(R u7 Z710 7)⟩,⟨Z1341,Z3858,(R (R Z5817 u109 109) u112 112),Z1341⟩,⟨Z1837,(R Z4583 u106 106),Z1837,Z1837⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2942 57),(R (R (R (R Z5150 u20 20) u84 84) u106 106) u112 112),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),Z3495,(R Z5586 u127 127),(R u65 Z840 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3881,Z6811,(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2157 u46 46),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z2157 u46 46),(R Z2157 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 Z3020 57),(R (R (R Z5185 u20 20) u84 84) u115 115),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z3616,(R (R Z5655 u102 102) u109 109),(R Z938 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z4139 u20 20) u84 84),(R Z6874 u104 104),(R u65 Z1695 65)⟩,⟨Z2261,(R (R Z5071 u20 20) u84 84),Z2261,Z2261⟩⟩,⟨⟨(R u1 Z389 1),(R u62 (R u57 Z3130 57) 62),(R Z5338 u90 90),(R u1 Z389 1)⟩,⟨(R u120 (R u88 Z1224 88) 120),Z3739,(R (R Z5711 u102 102) u106 106),(R u120 (R u88 Z1224 88) 120)⟩,⟨(R Z1791 u43 43),(R (R (R Z4187 u20 20) u84 84) u127 127),(R (R Z7559 u104 104) u116 116),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z5095 u20 20) u84 84) u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2669,(R (R (R Z5130 u20 20) u84 84) u109 109),(R u65 Z25 65)⟩,⟨(R u71 Z742 71),Z3385,(R Z5467 u106 106),(R u71 Z742 71)⟩,⟨Z1370,Z3863,(R (R Z6563 u28 28) u116 116),Z1370⟩,⟨Z1925,(R Z4643 u109 109),Z1925,Z1925⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2946 57),(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),Z3564,(R (R Z5600 u102 102) u109 109),(R u65 Z849 65)⟩,⟨Z1560,(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z6824 u104 104),Z1560⟩,⟨(R u107 Z2216 107),(R (R Z4841 u76 76) u109 109),(R u107 Z2216 107),(R u107 Z2216 107)⟩⟩,⟨⟨(R u78 Z290 78),(R u57 Z3033 57),(R (R Z5258 u102 102) u106 106),(R u78 Z290 78)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z3672,(R (R Z5662 u102 102) u127 127),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,⟨Z1712,(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7080 u116 116),Z1712⟩,⟨(R Z2319 u46 46),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5371 u90 90) u102 102),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u57 Z1239 57),Z3763,(R (R Z5736 u102 102) u112 112),(R u57 Z1239 57)⟩,⟨Z1822,(R (R Z4275 u90 90) u106 106),(R Z7777 u104 104),Z1822⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5136 u20 20) u84 84),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),Z3425,(R Z5492 u112 112),(R u71 Z749 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z3873,Z6757,(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R Z190 u84 84),(R u121 Z2962 121),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z190 u84 84)⟩,⟨Z882,Z3570,(R (R Z5612 u106 106) u115 115),Z882⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z4007 u76 76) u102 102),Z6856,(R (R Z1604 u87 87) u127 127)⟩,⟨(R u107 Z2232 107),(R (R Z4877 u76 76) u109 109),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R u71 Z327 71),Z3071,(R (R Z5269 u106 106) u109 109),(R u71 Z327 71)⟩,⟨Z1076,Z3710,(R (R Z5682 u109 109) u115 115),Z1076⟩,⟨Z1729,(R (R Z4165 u20 20) u84 84),(R Z7273 u104 104),Z1729⟩,⟨(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z5083 u20 20) u84 84) u90 90) u115 115),(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127)⟩⟩,⟨⟨Z548,(R (R Z3235 u55 55) u64 64),(R (R (R Z5381 u90 90) u106 106) u127 127),Z548⟩,⟨(R u121 Z1274 121),Z3782,(R (R Z5752 u102 102) u127 127),(R u121 Z1274 121)⟩,⟨Z1826,(R (R Z4311 u90 90) u127 127),(R Z7801 u116 116),Z1826⟩,⟨Z2582,(R (R (R Z5110 u20 20) u84 84) u115 115),Z2582,Z2582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u1 Z15 1)⟩,⟨(R u78 Z628 78),Z3341,(R (R (R Z5411 u90 90) u115 115) u127 127),(R u78 Z628 78)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3835,(R (R Z5772 u106 106) u112 112),(R (R Z1311 u28 28) u30 30)⟩,⟨Z1834,(R (R Z4523 u102 102) u109 109),(R (R Z7825 u104 104) u116 116),Z1834⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z2939 57),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u65 Z70 65)⟩,⟨(R (R Z809 u76 76) u112 112),Z3443,(R Z5540 u102 102),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3878,(R Z6777 u116 116),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R (R Z4761 u20 20) u76 76) u84 84) u112 112),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5178 u20 20) u84 84) u115 115),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z3613,(R Z5636 u112 112),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1689 65),(R (R (R Z4126 u20 20) u84 84) u90 90),Z6865,(R u65 Z1689 65)⟩,⟨Z2255,(R (R (R Z5066 u20 20) u84 84) u112 112),Z2255,Z2255⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R Z3118 u116 116) u122 122) u128 128),Z5301,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u7 Z1141 7),Z3735,(R Z5697 u127 127),(R u7 Z1141 7)⟩,⟨(R Z1762 u106 106),(R (R (R Z4172 u20 20) u84 84) u115 115),(R Z7469 u104 104),(R Z1762 u106 106)⟩,⟨(R u57 Z2509 57),(R (R (R Z5091 u20 20) u84 84) u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z2634 u55 55),(R (R Z5125 u20 20) u84 84),(R u65 Z20 65)⟩,⟨(R u7 Z716 7),Z3372,(R (R Z5454 u102 102) u106 106),(R u7 Z716 7)⟩,⟨Z1358,Z3859,(R (R Z5837 u109 109) u127 127),Z1358⟩,⟨Z1838,(R (R Z4587 u106 106) u127 127),Z1838,Z1838⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2943 57),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),Z3505,(R Z5593 u115 115),(R u65 Z843 65)⟩,⟨Z1553,Z3882,(R Z6813 u104 104),Z1553⟩,⟨(R Z2159 u46 46),(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z3022 57),(R (R (R (R Z5186 u20 20) u84 84) u115 115) u127 127),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,Z3619,(R (R Z5656 u102 102) u112 112),Z943⟩,⟨(R u65 Z1698 65),(R (R Z4142 u20 20) u84 84),(R (R Z6876 u104 104) u116 116),(R u65 Z1698 65)⟩,⟨(R u107 Z2276 107),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u1 Z398 1),(R u62 (R u57 Z3131 57) 62),(R Z5350 u90 90),(R u1 Z398 1)⟩,⟨(R u120 (R u88 Z1228 88) 120),Z3756,(R (R (R Z5712 u102 102) u106 106) u115 115),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z1819,(R Z4215 u106 106),(R Z7613 u104 104),Z1819⟩,⟨(R u121 Z2541 121),(R (R Z5096 u20 20) u84 84),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2674,(R (R (R Z5131 u20 20) u84 84) u112 112),(R u65 Z30 65)⟩,⟨(R u71 Z745 71),Z3386,(R Z5482 u109 109),(R u71 Z745 71)⟩,⟨Z1376,Z3864,(R Z6729 u116 116),Z1376⟩,⟨(R Z1946 u46 46),(R Z4667 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2947 57),(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z3566,(R (R Z5601 u102 102) u112 112),(R u65 Z851 65)⟩,⟨Z1566,(R Z4002 u76 76),Z6849,Z1566⟩,⟨(R u107 Z2220 107),(R (R Z4844 u76 76) u115 115),(R u107 Z2220 107),(R u107 Z2220 107)⟩⟩,⟨⟨(R Z296 u102 102),(R u121 (R u107 Z3047 107) 121),(R (R Z5260 u102 102) u109 109),(R Z296 u102 102)⟩,⟨Z1023,Z3675,(R (R Z5667 u106 106) u115 115),Z1023⟩,⟨Z1723,(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7143 u116 116),Z1723⟩,⟨(R Z2320 u46 46),(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z514,(R (R Z3232 u55 55) u64 64),(R (R (R Z5372 u90 90) u102 102) u127 127),Z514⟩,⟨(R u57 Z1242 57),Z3776,(R (R (R Z5737 u102 102) u112 112) u127 127),(R u57 Z1242 57)⟩,⟨Z1823,(R (R Z4283 u90 90) u109 109),(R Z7780 u116 116),Z1823⟩,⟨Z2560,(R (R (R Z5107 u20 20) u84 84) u109 109),Z2560,Z2560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z2789 62),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),Z3427,(R (R Z5502 u115 115) u127 127),(R u71 Z751 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3874,(R Z6759 u104 104),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u121 Z2963 121),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R (R Z191 u76 76) u84 84)⟩,⟨Z884,Z3572,(R (R Z5616 u106 106) u127 127),Z884⟩,⟨Z1606,(R (R Z4019 u76 76) u109 109),(R Z6858 u104 104),Z1606⟩,⟨(R u107 Z2241 107),(R (R (R Z4884 u76 76) u112 112) u115 115),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z3092 u64 64),(R Z5271 u106 106),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1101 u30 30),Z3712,(R (R Z5686 u109 109) u127 127),(R Z1101 u30 30)⟩,⟨Z1741,(R (R Z4167 u20 20) u84 84),(R Z7276 u116 116),Z1741⟩,⟨Z2461,(R (R (R Z5086 u20 20) u84 84) u90 90),Z2461,Z2461⟩⟩,⟨⟨Z551,Z3322,(R (R Z5391 u90 90) u109 109),Z551⟩,⟨(R u121 Z1276 121),Z3783,(R (R Z5762 u106 106) u109 109),(R u121 Z1276 121)⟩,⟨Z1827,(R Z4383 u106 106),(R Z7808 u104 104),Z1827⟩,⟨Z2584,(R (R Z5113 u20 20) u84 84),Z2584,Z2584⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2611 u118 118) u122 122),(R (R (R Z5120 u20 20) u84 84) u112 112),(R u1 Z17 1)⟩,⟨(R u78 Z631 78),Z3351,(R (R Z5417 u90 90) u127 127),(R u78 Z631 78)⟩,⟨(R Z1312 u28 28),Z3837,(R (R (R Z5782 u106 106) u115 115) u127 127),(R Z1312 u28 28)⟩,⟨Z1835,(R (R Z4559 u106 106) u109 109),(R Z7828 u116 116),Z1835⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z2940 57),(R (R (R (R Z5147 u20 20) u84 84) u102 102) u127 127),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),Z3471,(R Z5560 u109 109),(R u1 Z814 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3879,Z6786,(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u62 (R u57 Z2972 57) 62),(R (R Z5181 u20 20) u84 84),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),Z3614,(R (R Z5637 u112 112) u127 127),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1692 65),(R (R Z4130 u20 20) u84 84),(R Z6867 u116 116),(R u65 Z1692 65)⟩,⟨Z2257,(R (R Z5067 u20 20) u84 84),Z2257,Z2257⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5325 u90 90),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u7 Z1146 7),Z3737,(R (R Z5701 u115 115) u127 127),(R u7 Z1146 7)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z4182 u20 20) u84 84),(R Z7472 u116 116),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u57 Z2521 57),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z2635 u55 55),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z3375,(R (R Z5456 u102 102) u109 109),(R u7 Z719 7)⟩,⟨(R Z1364 u28 28),Z3860,(R (R (R Z5846 u112 112) u115 115) u127 127),(R Z1364 u28 28)⟩,⟨Z1871,(R (R Z4623 u109 109) u112 112),Z1871,Z1871⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2944 57),(R (R (R (R Z5152 u20 20) u84 84) u106 106) u115 115),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),Z3528,(R Z5597 u127 127),(R u65 Z845 65)⟩,⟨Z1554,Z3883,(R Z6816 u116 116),Z1554⟩,⟨(R Z2161 u46 46),(R (R Z4838 u76 76) u102 102),(R Z2161 u46 46),(R Z2161 u46 46)⟩⟩,⟨⟨(R Z268 u14 14),(R u57 Z3029 57),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z268 u14 14)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z3620,(R Z5657 u102 102),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,⟨(R u65 Z1703 65),(R (R Z4144 u20 20) u84 84),(R Z6879 u116 116),(R u65 Z1703 65)⟩,⟨(R Z2316 u46 46),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z450,(R u62 Z3181 62),(R (R Z5352 u90 90) u102 102),Z450⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),Z3759,(R (R Z5715 u102 102) u106 106),(R u88 (R (R Z1229 u84 84) u87 87) 88)⟩,⟨Z1820,(R Z4267 u90 90),(R Z7616 u116 116),Z1820⟩,⟨(R u121 Z2542 121),(R (R (R Z5097 u20 20) u84 84) u115 115),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2680,(R (R Z5132 u20 20) u84 84),(R u65 Z33 65)⟩,⟨(R u71 Z746 71),Z3422,(R Z5488 u112 112),(R u71 Z746 71)⟩,⟨Z1393,Z3866,Z6741,Z1393⟩,⟨(R Z1949 u46 46),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z1949 u46 46),(R Z1949 u46 46)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2948 57),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z3568,(R Z5606 u102 102),(R u65 Z853 65)⟩,⟨Z1580,(R Z4003 u76 76),(R Z6851 u104 104),Z1580⟩,⟨(R u107 Z2221 107),(R (R Z4848 u76 76) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩⟩,⟨⟨(R u7 Z317 7),(R u121 Z3048 121),(R (R Z5261 u102 102) u112 112),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),Z3707,(R (R Z5671 u106 106) u127 127),(R u117 Z1058 117)⟩,⟨Z1724,(R (R (R Z4162 u20 20) u84 84) u112 112),(R Z7153 u104 104),Z1724⟩,⟨Z2401,(R (R (R (R Z5081 u20 20) u84 84) u90 90) u112 112),Z2401,Z2401⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z3233 u55 55) u64 64),(R (R (R Z5377 u90 90) u106 106) u115 115),(R Z519 u43 43)⟩,⟨(R u57 Z1245 57),Z3778,(R Z5741 u102 102),(R u57 Z1245 57)⟩,⟨Z1824,(R Z4307 u90 90),(R (R Z7789 u104 104) u116 116),Z1824⟩,⟨Z2576,(R (R (R Z5108 u20 20) u84 84) u112 112),Z2576,Z2576⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z2790 62),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R u1 Z43 1)⟩,⟨Z777,Z3428,(R Z5508 u127 127),Z777⟩,⟨Z1461,Z3875,(R Z6762 u116 116),Z1461⟩,⟨Z2035,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),Z2035,Z2035⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5172 u20 20) u84 84) u112 112),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z887 u20 20),Z3589,(R (R Z5625 u109 109) u112 112),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z4022 u76 76) u112 112),(R Z6861 u116 116),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2242,(R (R Z5061 u20 20) u84 84),Z2242,Z2242⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3093 u28 28) u64 64),(R (R Z5272 u106 106) u115 115),(R u7 Z339 7)⟩,⟨(R u88 Z1103 88),Z3713,(R Z5687 u112 112),(R u88 Z1103 88)⟩,⟨Z1754,(R (R Z4168 u20 20) u84 84),(R (R Z7285 u104 104) u116 116),Z1754⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z553,Z3325,(R (R Z5397 u90 90) u112 112),Z553⟩,⟨(R u121 Z1277 121),Z3789,(R (R (R Z5767 u106 106) u109 109) u127 127),(R u121 Z1277 121)⟩,⟨Z1828,(R Z4475 u106 106),(R (R Z7810 u104 104) u116 116),Z1828⟩,⟨Z2585,(R (R Z5115 u20 20) u84 84),Z2585,Z2585⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10449 ok10449)
