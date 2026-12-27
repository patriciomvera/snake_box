import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s32441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035940071326973963) (lf 90117) (lf 90117)) (node (lf 125355869642884) (lf 12886310952) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 1008923970718351446) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 6272559594774731063308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9740061028098951421958) (lf 125352782102539) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12819226795) (lf 126452293746728) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509781) (lf 9150621013826612281444) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162411) (lf 7453250302382673575962) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 12885934104) (lf 10134659219) (lf 10134659219)) (node (lf 106115624272048) (lf 11543756906) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1103478675795738646) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 1071965570348154950) (lf 3457381) (lf 3457381))) (node (node (lf 990879889489035404) (lf 136349911810088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979623499) (lf 8265105227498765598796) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574827) (lf 134702925938750) (lf 69826572574827) (lf 69826572574827)) (lf 116558702665812))) (node (node (node (lf 1204359) (lf 1117009264881107028) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 126456722931752) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307530389) (lf 9150611998930776129622) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260675) (lf 828753600296828940) (lf 3260675) (lf 3260675))) (node (node (lf 112710479093893) (lf 136348502573176) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607917) (lf 136352328155256) (lf 132504104607917) (lf 132504104607917)) (node (lf 12765570287405265141786) (lf 136347898544234) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244351) (lf 7453250307880231714852) (lf 3244351) (lf 3244351))) (node (node (lf 116558702747794) (lf 1080980466318344216) (lf 116558702747794) (lf 116558702747794)) (node (lf 1613893) (lf 1026937276158738516) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103486373048336416) (lf 1892455) (lf 1892455)) (lf 3342703)) (node (node (lf 10671579287) (lf 12886179930) (lf 10671579287) (lf 10671579287)) (node (lf 14832738507) (lf 8855464088253328293964) (lf 14832738507) (lf 14832738507)) (node (lf 1080995317645164718) (lf 1103512765085892696) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 9060565032))) (node (node (node (lf 2483134469) (lf 123154362794074) (lf 2483134469) (lf 2483134469)) (node (lf 783720904639398026) (lf 116555346772008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311441748119) (lf 1117015860944044122) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 7969714097152671875092) (lf 3293453) (lf 3293453))) (node (node (lf 1695889) (lf 12885229592) (lf 1695889) (lf 1695889)) (node (lf 12416508055) (lf 116559776301140) (lf 12416508055) (lf 12416508055)) (node (lf 123710025162959) (lf 1103500665089097736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 882806693175001126) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768341) (lf 136347495645208) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295801989) (lf 126456722931802) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 1103503965503078436) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3187075)) (node (node (lf 106113677893777) (lf 1117009266290393172) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449731143) (lf 8486466160781729382484) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 7969714090555602108424) (lf 679987) (lf 679987)) (lf 126455380754443))) (node (node (node (lf 1105927) (lf 1035951066443415563) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 136347495645224) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 8486529217773582450784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 8191075027137100775446) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 11543461912) (lf 3288473609) (lf 3288473609)) (node (lf 12752076954) (lf 1026943871886327904) (lf 12752076954) (lf 12752076954)) (node (lf 15101321433) (lf 134699570495500) (lf 15101321433) (lf 15101321433)) (node (lf 3342681) (lf 101166881767472) (lf 3342681) (lf 3342681))) (node (node (lf 10671579283) (lf 126452293746712) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 1080990367291932774) (lf 15503843527) (lf 15503843527)) (node (lf 13282196226605860028456) (lf 1103492971191943216) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 12885098507)) (node (node (lf 15235063971) (lf 123155772162144) (lf 15235063971) (lf 15235063971)) (node (lf 1974479) (lf 1008922873220038740) (lf 1974479) (lf 1974479)) (node (lf 8523800679) (lf 8781442887394336833544) (lf 8523800679) (lf 8523800679)) (lf 125357211574372)))) (node (node (node (node (lf 155659) (lf 112158642372619) (lf 155659) (lf 155659)) (node (lf 10846892702916925472774) (lf 123156845821992) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14295916691) (lf 1080981565830021206) (lf 14295916691) (lf 14295916691)) (node (lf 2007261) (lf 7231790286609372577804) (lf 2007261) (lf 2007261))) (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 1117024657037197352) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930391) (lf 125352782151780) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 14161207443) (lf 1026932871938015256) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 963882483328925772) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1103500666028621846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424615) (lf 1071978764487688286) (lf 3424615) (lf 3424615))) (node (node (lf 4228128799) (lf 117659288174678) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 8855401037858544992332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574799) (lf 134703328591940) (lf 69826572574799) (lf 69826572574799)) (lf 136349911810059))) (node (node (node (lf 1335435) (lf 116556688949259) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 12885934120) (lf 57727649128485) (lf 57727649128485)) (node (lf 9003002018649834406084) (lf 9150621006130030886998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3482023) (lf 7969903243938975268876) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 12886179864) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080969475564880044) (lf 1008918478260535372) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804045) (lf 1103464381204840456) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8781442902787499622436) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 1008923970718318616) (lf 1237015) (lf 1237015)) (node (lf 55530505150469) (lf 1117009268706312276) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 1103500666699710496) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 14966579351) (lf 12886179946) (lf 14966579351) (lf 14966579351)) (node (lf 121509793849485) (lf 8855473095452583051340) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723713640) (lf 5534689829625983565832) (lf 202317723713640) (lf 202317723713640)) (lf 136347495235595))) (node (node (node (lf 4630814725) (lf 126452897726554) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1008923970718318632) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441649815) (lf 1117018059967332442) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687))) (node (node (lf 1302663) (lf 6040125464) (lf 1302663) (lf 1302663)) (node (lf 104465954029718) (lf 1035945573582946390) (lf 104465954029718) (lf 104465954029718)) (node (lf 123160269340830) (lf 1103463281961631756) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457357) (lf 999900283486847014) (lf 3457357) (lf 3457357))) (node (node (lf 48930482233367) (lf 123152416636952) (lf 48930482233367) (lf 48930482233367)) (node (lf 125908377182341) (lf 12885934170) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 134702523793446) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 864779649745649808) (lf 1026938373254447190) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1827023) (lf 963886876946251860) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251)) (lf 136350985551883))) (node (node (node (lf 581639) (lf 1080987063388209163) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 123152416636968) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603545) (lf 1026943868799320160) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178785) (lf 8191102048734865047574) (lf 3178785) (lf 3178785))) (node (node (lf 11879456909) (lf 131952938975256) (lf 11879456909) (lf 11879456909)) (node (lf 1432213954964602910) (lf 1117015864433901664) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15101304993) (lf 1103472078591655956) (lf 15101304993) (lf 15101304993)) (node (lf 3473755) (lf 999907981276201030) (lf 3473755) (lf 3473755))) (node (node (lf 121506840682651) (lf 131949851967512) (lf 121506840682651) (lf 121506840682651)) (node (lf 14564253893) (lf 136352327729258) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 134702926594110) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 123154362794008)) (node (node (lf 1017906985415508131) (lf 1117018062383415396) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1679505) (lf 9150611997831264501844) (lf 1679505) (lf 1679505)) (node (lf 16712130775) (lf 1071957875511640072) (lf 16712130775) (lf 16712130775)) (lf 12885770251)))) (node (node (node (node (lf 548883) (lf 1008922873824018516) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 131952938975272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 8486511197877514797142) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 8191020978444014092300) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1155211) (lf 131948912394251) (lf 1155211) (lf 1155211)) (node (lf 1369121227842846736) (lf 116561118855252) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711885013) (lf 1080990361923174502) (lf 16711885013) (lf 16711885013)) (node (lf 3260721) (lf 882793494874718240) (lf 3260721) (lf 3260721))) (node (node (lf 1677893651) (lf 1117004865827602456) (lf 1677893651) (lf 1677893651)) (node (lf 13624713411) (lf 1035940077366984780) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 1103489671180615706) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 6375596059) (lf 126455381196902) (lf 6375596059) (lf 6375596059)) (node (lf 113263322349706) (lf 1026932871938129996) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 1103503967784779846) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12885229579))) (node (node (node (lf 1597603) (lf 1035945568885194763) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1080976068271767592) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 117656200757334) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 123155772080152) (lf 647185) (lf 647185)) (node (lf 417811) (lf 963886880033259604) (lf 417811) (lf 417811)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3342661) (lf 999889284209819684) (lf 3342661) (lf 3342661))) (node (node (lf 84023517438318590189256710) (lf 1080981565829988376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11953940565910645915652) (lf 1026938375670366294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 1103475378200330276) (lf 131407143526567) (lf 131407143526567)) (lf 3424627)) (node (node (lf 53328528744465) (lf 954875281658249292) (lf 53328528744465) (lf 53328528744465)) (node (lf 14832738445) (lf 1117004865827848268) (lf 14832738445) (lf 14832738445)) (node (lf 16175194349) (lf 7969660047360073564168) (lf 16175194349) (lf 16175194349)) (lf 12886310923))) (node (node (node (lf 13221568645) (lf 131948912263179) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 1080981565829988392) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 1117019159478976602) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 8191264177221939052564) (lf 3227925) (lf 3227925))) (node (node (lf 1695903) (lf 7113867288) (lf 1695903) (lf 1695903)) (node (lf 135252682260630) (lf 117659287928918) (lf 135252682260630) (lf 135252682260630)) (node (lf 1843297) (lf 1103475376589717516) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 8191327237512327004198) (lf 3424597) (lf 3424597))) (node (node (lf 48929945329673) (lf 1035953265466703896) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 1080987068757049440) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500754985) (lf 134701315325990) (lf 66527500754985) (lf 66527500754985)) (lf 3506559)) (node (node (lf 1008911880453062800) (lf 117658214187094) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 16040714443) (lf 1080980466318393428) (lf 16040714443) (lf 16040714443)) (node (lf 135256306630866) (lf 6494001586253917896712) (lf 135256306630866) (lf 135256306630866)) (lf 112163072041036))) (node (node (node (lf 1630343) (lf 123154363039840) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 1035953265466703912) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 1080987063388291168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 882787997316579350) (lf 3227941) (lf 3227941))) (node (node (lf 1187977) (lf 116561118134296) (lf 1187977) (lf 1187977)) (node (lf 12953575599) (lf 1117018063457157220) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 111063023288394) (lf 3375457) (lf 3375457))) (node (node (lf 88521223348365) (lf 112160655638568) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253833) (lf 136352327778424) (lf 14564253833) (lf 14564253833)) (node (lf 16175177933) (lf 134704671424600) (lf 16175177933) (lf 16175177933)) (lf 136348502523928)) (node (node (lf 10773348921001831055364) (lf 1117019161895043174) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1843345) (lf 9150621005030519259220) (lf 1843345) (lf 1843345)) (node (lf 2023639) (lf 972852293282758664) (lf 2023639) (lf 2023639)) (lf 136352327729163)))) (node (node (node (node (lf 1138821) (lf 1026937272601968724) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 116561118134312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531272257522516036) (lf 1008923972731666518) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 8456585227) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 125357211877476) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275530) (lf 1080990362862747750) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473717) (lf 828753601907441700) (lf 3473717) (lf 3473717))) (node (node (lf 117108525670547) (lf 1008922871206674456) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161600707) (lf 112163071967308) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 1103473178908606496) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3506539)) (node (node (lf 10805829787) (lf 11544002686) (lf 10805829787) (lf 10805829787)) (node (lf 182524098199564) (lf 1008918473831350348) (lf 182524098199564) (lf 182524098199564)) (node (lf 131957436235982) (lf 134703731245130) (lf 131957436235982) (lf 131957436235982)) (lf 123154362794024))) (node (node (node (lf 1409359877) (lf 1117010364392734806) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 116554273030184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106488855) (lf 1026943867054456922) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8191029990041315360788) (lf 3178765) (lf 3178765))) (node (node (lf 1187979) (lf 131951865233432) (lf 1187979) (lf 1187979)) (node (lf 169328146415636) (lf 1035944474071318612) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701903) (lf 1103486371437723656) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260743) (lf 828759099599880230) (lf 3260743) (lf 3260743))) (node (node (lf 10671546515) (lf 125351037190168) (lf 10671546515) (lf 10671546515)) (node (lf 125907840311491) (lf 1117010368217940054) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1103489671851704356) (lf 131407143297191) (lf 131407143297191)) (lf 3424633)) (node (node (lf 10625756950164884619280) (lf 1026937273742819412) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302214727) (lf 1117004866230616140) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7969669054559328321544) (lf 974931) (lf 974931)) (lf 116559776407636))) (node (node (node (lf 11074183301) (lf 8456454155) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 125351037190184) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8191327264458147414166) (lf 8456585306) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 8781650059574266019860) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 12886310936) (lf 1140957193) (lf 1140957193)) (node (lf 1556650) (lf 11543593050) (lf 1556650) (lf 1556650)) (node (lf 193520556818464) (lf 1103489670241091596) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424599) (lf 1071947978162110502) (lf 3424599) (lf 3424599))) (node (node (lf 10404368998033136959498) (lf 125352782102552) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736550504854511622) (lf 1080989267780304996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642281) (lf 134702523875376) (lf 66528037642281) (lf 66528037642281)) (lf 9060024344)) (node (node (lf 2886000675) (lf 10469851226) (lf 2886000675) (lf 2886000675)) (node (lf 1695949) (lf 8486511196778003169364) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543)) (lf 117660630179926))) (node (node (node (lf 79790579942186610048679940) (lf 1080989262411497483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702695) (lf 125352782102568) (lf 11879702695) (lf 11879702695)) (node (lf 12691792317210438565912) (lf 1080987064327864416) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260711) (lf 999881587628425238) (lf 3260711) (lf 3260711))) (node (node (lf 1204243) (lf 125357211287576) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 1117019162968784998) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 134700107366420) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 130854232637544) (lf 3514795) (lf 3514795))) (node (node (lf 720662262378037388) (lf 125354795368488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777801) (lf 954875278302806092) (lf 1777801) (lf 1777801)) (node (lf 15906480301) (lf 1103489673596534846) (lf 15906480301) (lf 15906480301)) (lf 8455913483)) (node (node (lf 125355869642914) (lf 10470015082) (lf 125355869642914) (lf 125355869642914)) (node (lf 1728595) (lf 116556689129556) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 5682263784414951669772) (lf 206716307161176) (lf 206716307161176)) (lf 112156226453515))))) (node (node (node (node (node (lf 155653) (lf 112157300195339) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 112161729380392) (lf 1368103) (lf 1368103)) (node (lf 6107586579) (lf 1026938369496268886) (lf 6107586579) (lf 6107586579)) (node (lf 1121531563521802424) (lf 6493920523659648335884) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731907717) (lf 126452897759334) (lf 9731907717) (lf 9731907717)) (node (lf 16040452267) (lf 131948912394280) (lf 16040452267) (lf 16040452267)) (node (lf 14564384981) (lf 1035953267077333092) (lf 14564384981) (lf 14564384981)) (node (lf 3195179) (lf 972878684917268506) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 954875276826345496) (lf 10403094675) (lf 10403094675)) (node (lf 106115624272032) (lf 1117024660526923888) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 999910174930747466) (lf 3506533) (lf 3506533))) (node (node (lf 1302559) (lf 10470015016) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 8412679180088710447180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929871) (lf 1103490773510832196) (lf 62129856929871) (lf 62129856929871)) (lf 126454307012619))) (node (node (node (lf 1335431) (lf 1117009263874179083) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 12885770280) (lf 57727649128487) (lf 57727649128487)) (node (lf 117112149942421) (lf 1026938371241181270) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 112711552966797) (lf 136347898544139) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833297) (lf 12886311038) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 1117024657439916144) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 828759099465662500) (lf 3277119) (lf 3277119))) (node (node (lf 116558232961156) (lf 1117009263874179096) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505150531) (lf 1035944475413495892) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616135) (lf 1103489671583268896) (lf 61029942616135) (lf 61029942616135)) (lf 3375473)) (node (node (lf 12819095707) (lf 123158188490848) (lf 12819095707) (lf 12819095707)) (node (lf 15906480331) (lf 9150611993433217990732) (lf 15906480331) (lf 15906480331)) (node (lf 131407076245678) (lf 134705073422430) (lf 131407076245678) (lf 131407076245678)) (lf 131950455947304))) (node (node (node (lf 4630618117) (lf 123151745499147) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 1080980466318344232) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881991) (lf 123153758814298) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383))) (node (node (lf 1302667) (lf 112155286634520) (lf 1302667) (lf 1302667)) (node (lf 16577405095) (lf 117659287634006) (lf 16577405095) (lf 16577405095)) (node (lf 123710025162911) (lf 1103503963624030216) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 891813892429758502) (lf 3293515) (lf 3293515))) (node (node (lf 13745439023113) (lf 8456454168) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543813) (lf 12885770330) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 134701181108260) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3219847)) (node (node (lf 123705863938193) (lf 116558702559316) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 963886875604074580) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 8191075019440519381000) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 11543830634))) (node (node (node (lf 73735) (lf 123154362876000) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8456454184) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1026943867457142880) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 720658410730946582) (lf 3244315) (lf 3244315))) (node (node (lf 3288604689) (lf 123156845821976) (lf 3288604689) (lf 3288604689)) (node (lf 1564735) (lf 1035951071141085280) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1103512759985618956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359067) (lf 8191327243009885143088) (lf 3359067) (lf 3359067))) (node (node (lf 711654513434574986) (lf 136347495776280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15503909063) (lf 1117019164310962278) (lf 15503909063) (lf 15503909063)) (node (lf 61030076801067) (lf 1103500667773452336) (lf 61030076801067) (lf 61030076801067)) (lf 117653515730951)) (node (node (lf 11476983971) (lf 123155772325984) (lf 11476983971) (lf 11476983971)) (node (lf 16175079631) (lf 8486529211176512684116) (lf 16175079631) (lf 16175079631)) (node (lf 8523800663) (lf 972878683709308936) (lf 8523800663) (lf 8523800663)) (lf 125357211287563)))) (node (node (node (node (lf 286731) (lf 112159515197516) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 125355869110312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 1117010363385856086) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 7305577262904345001996) (lf 1941725) (lf 1941725))) (node (node (lf 221195) (lf 1117019159478976523) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 131949851967528) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 9150666049822886068324) (lf 16711885015) (lf 16711885015)) (node (lf 3178801) (lf 8191102054232423186464) (lf 3178801) (lf 3178801))) (node (node (lf 14161240211) (lf 1035940071326973976) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 112163071672396) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 134700241584150) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457383)) (node (node (lf 6375612447) (lf 11544002650) (lf 6375612447) (lf 6375612447)) (node (lf 927853687049044106) (lf 9150548943038434689100) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826572574767) (lf 1103512763743715396) (lf 69826572574767) (lf 69826572574767)) (lf 136349911965816))) (node (node (node (lf 1597579) (lf 117656804606038) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 112156226453544) (lf 57727112224777) (lf 57727112224777)) (node (lf 9003002018649834406036) (lf 1035945570495938646) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980976582794) (lf 116558702215192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1080961229026328720) (lf 1080976072298594380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14832803997) (lf 1103466580228128776) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 101166076461092) (lf 3178821) (lf 3178821))) (node (node (lf 47830433718291) (lf 1026938369496236056) (lf 47830433718291) (lf 47830433718291)) (node (lf 55531042021381) (lf 116561118478420) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798918) (lf 134700912672800) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 14966841503) (lf 131954281513072) (lf 14966841503) (lf 14966841503)) (node (lf 130305886871693) (lf 9150621000632472748108) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662138928) (lf 5903624711100845686792) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8456044551))) (node (node (node (lf 9463472261) (lf 126450683035659) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 1026938369496236072) (lf 130303739125925) (lf 130303739125925)) (node (lf 135804250415255) (lf 125352782102618) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293455) (lf 882806691967041556) (lf 3293455) (lf 3293455))) (node (node (lf 1433735) (lf 123151745089560) (lf 1433735) (lf 1433735)) (node (lf 135252682408102) (lf 117659287765078) (lf 135252682408102) (lf 135252682408102)) (node (lf 123160269275294) (lf 1103466580496564236) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490125) (lf 101166210678822) (lf 3490125) (lf 3490125))) (node (node (lf 48929945346057) (lf 1080987063388209176) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670172895966150788) (lf 1026943873228505184) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1103489671985922086) (lf 57731273498665) (lf 57731273498665)) (lf 3408255)) (node (node (lf 1008894837821505680) (lf 1035945572509204566) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1958095) (lf 1008922871206723668) (lf 1958095) (lf 1958095)) (node (lf 2023651) (lf 828752500516749320) (lf 2023651) (lf 2023651)) (lf 136350985707640))) (node (node (node (lf 1122439) (lf 1117015861950873696) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1080987063388209192) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 8855473106447699329120) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 972878684648833046) (lf 3211553) (lf 3211553))) (node (node (lf 1187981) (lf 136350985551896) (lf 1187981) (lf 1187981)) (node (lf 1581247) (lf 123156846067808) (lf 1581247) (lf 1581247)) (node (lf 15101272225) (lf 1103473178103300116) (lf 15101272225) (lf 15101272225)) (node (lf 3490139) (lf 108864000032838) (lf 3490139) (lf 3490139))) (node (node (lf 86322065875085) (lf 136347898544152) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277897) (lf 12885934186) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545428901930) (lf 134703329247300) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 123154631229464)) (node (node (lf 1351717) (lf 125354795581540) (lf 1351717) (lf 1351717)) (node (lf 15101173905) (lf 1026937271729553492) (lf 15101173905) (lf 15101173905)) (node (lf 2040055) (lf 882780300735184904) (lf 2040055) (lf 2040055)) (lf 131954281341040)))) (node (node (node (node (lf 548899) (lf 1008922874092453972) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 136350985551912) (lf 11745419427) (lf 11745419427)) (node (lf 48933972369477) (lf 1008923971389489238) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640382) (lf 666609717644263436) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269899) (lf 136347495776263) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795094032) (lf 117660630483030) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16711950553) (lf 1117019159479009382) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 8191327234213792120864) (lf 3309873) (lf 3309873))) (node (node (lf 1677893637) (lf 112158642372632) (lf 1677893637) (lf 1677893637)) (node (lf 14161584323) (lf 112163071803468) (lf 14161584323) (lf 14161584323)) (node (lf 130307497681093) (lf 1103500666297057306) (lf 130307497681093) (lf 130307497681093)) (lf 3391851)) (node (node (lf 4228112407) (lf 11544002666) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 112157300310092) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 134703462809670) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 112155286634507))) (node (node (node (lf 7158066364012550996100) (lf 1035945571368353878) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 1117004865827602472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681))) (node (node (lf 647199) (lf 125354795368472) (lf 647199) (lf 647199)) (node (lf 417829) (lf 116559776006228) (lf 417829) (lf 417829)) (node (lf 53332690034775) (lf 1103475376321282056) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162439) (lf 1071946878650482724) (lf 3162439) (lf 3162439))) (node (node (lf 10256777027746147745798) (lf 1117010363385823256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14295802051) (lf 1035945574925123670) (lf 14295802051) (lf 14295802051)) (node (lf 127008828350631) (lf 1103478676735262756) (lf 127008828350631) (lf 127008828350631)) (lf 3252619)) (node (node (lf 1297054836638023696) (lf 112160656048204) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15906480269) (lf 112158642618444) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 8191020976244990836744) (lf 16175194289) (lf 16175194289)) (lf 112161729380363))) (node (node (node (lf 10000375941) (lf 136347495645195) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1117010363385823272) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976533143) (lf 126452293746778) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326229) (lf 8191327227616722354196) (lf 3326229) (lf 3326229))) (node (node (lf 1695919) (lf 131948911853592) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 123156845822042) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 1103478675124649996) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473749) (lf 8781623047872106397734) (lf 3473749) (lf 3473749))) (node (node (lf 48930482233353) (lf 125351439925272) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027664488512300269574) (lf 123158188245088) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 1103512761730449446) (lf 66528037642341) (lf 66528037642341)) (lf 10470121479)) (node (node (lf 1335331) (lf 123155772080218) (lf 1335331) (lf 1335331)) (node (lf 14966972615) (lf 1117009263874228308) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053)) (lf 116561118552148))) (node (node (node (lf 1122313) (lf 123153758814219) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 125351439925288) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 1117015860944126048) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162407) (lf 8191246163922941165590) (lf 3162407) (lf 3162407))) (node (node (lf 11879587985) (lf 117660629778456) (lf 11879587985) (lf 11879587985)) (node (lf 12953575583) (lf 125355869323364) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 1103490770289606676) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 999917876880851032) (lf 3408225) (lf 3408225))) (node (node (lf 121506840682645) (lf 116558702215208) (lf 121506840682645) (lf 121506840682645)) (node (lf 1777861) (lf 7896161338824648720460) (lf 1777861) (lf 1777861)) (node (lf 16175177901) (lf 134705074077790) (lf 16175177901) (lf 16175177901)) (lf 136347495104523)) (node (node (lf 125905692565667) (lf 126454307209318) (lf 125905692565667) (lf 125905692565667)) (node (lf 1974417) (lf 1035944470984310868) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 8781650052977196253192) (lf 2039929) (lf 2039929)) (lf 12885934087)))) (node (node (node (node (lf 1204357) (lf 1035944469373550603) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 117660629778472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531272257522515988) (lf 8486529212276024311894) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 1206973497100812292) (lf 9329164394) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030849709) (lf 126456723505254) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 1117019159881777254) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506485) (lf 8191102056431446442020) (lf 3506485) (lf 3506485))) (node (node (lf 117108525670533) (lf 1026937269984591896) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 963886881375436884) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1103475377931894816) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244399)) (node (node (lf 10805829783) (lf 112163072213068) (lf 10805829783) (lf 10805829783)) (node (lf 1495237412451287052) (lf 8855446073854818779212) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235950) (lf 1103512764146368586) (lf 131957436235950) (lf 131957436235950)) (lf 125353386082344))) (node (node (node (lf 2483101701) (lf 1117010364661170262) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 1008922871206674472) (lf 11745468587) (lf 11745468587)) (node (lf 52232641372183) (lf 1035951066443415642) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 675621314945531924) (lf 3195149) (lf 3195149))) (node (node (lf 1187975) (lf 136349911810072) (lf 1187975) (lf 1187975)) (node (lf 12819308711) (lf 116559776137300) (lf 12819308711) (lf 12819308711)) (node (lf 69825498701855) (lf 1103489669972656136) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293511) (lf 8191147093527231856678) (lf 3293511) (lf 3293511))) (node (node (lf 14429642899) (lf 126450683035672) (lf 14429642899) (lf 14429642899)) (node (lf 14295867589) (lf 117660630106198) (lf 14295867589) (lf 14295867589)) (node (lf 135805189808295) (lf 1103490771363348516) (lf 135805189808295) (lf 135805189808295)) (lf 3449251)) (node (node (lf 106113677910173) (lf 1035944472997576788) (lf 106113677910173) (lf 106113677910173)) (node (lf 6375989323) (lf 963886874530332756) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 8191029983444245594120) (lf 974899) (lf 974899)) (lf 11543461899))) (node (node (node (lf 13221666949) (lf 9329164378) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 126450683035688) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571222) (lf 1117024657037197402) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 1071938082557460500) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 112161729380376) (lf 2214731789) (lf 2214731789)) (node (lf 1556634) (lf 131952938975322) (lf 1556634) (lf 1556634)) (node (lf 1585320401457315872) (lf 1103490769752735756) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490135) (lf 101166479114282) (lf 3490135) (lf 3490135))) (node (node (lf 87421711769747) (lf 126450951569432) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 1117018064799334500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040680) (lf 1103486374122078256) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 9328459800)) (node (node (lf 3422904355) (lf 136349911810138) (lf 3422904355) (lf 3422904355)) (node (lf 15101190349) (lf 1008922871877861460) (lf 15101190349) (lf 15101190349)) (node (lf 8523817079) (lf 828759097586614280) (lf 8523817079) (lf 8523817079)) (lf 12886007898))) (node (node (node (lf 9739988966106397196292) (lf 1117018059967332363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819243183) (lf 126450951569448) (lf 12819243183) (lf 12819243183)) (node (lf 12691900403601495457816) (lf 1117015861346893920) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3309863) (lf 8781650060673777647638) (lf 3309863) (lf 3309863))) (node (node (lf 1543675923) (lf 12885770264) (lf 1543675923) (lf 1543675923)) (node (lf 106115691389089) (lf 126455380951142) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1103512760522489876) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 8781623065464292442182) (lf 3375461) (lf 3375461))) (node (node (lf 990879889489084564) (lf 126454307012648) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760544960648) (lf 8855392030659290234956) (lf 118760544960648) (lf 118760544960648)) (node (lf 1080994217999302828) (lf 1103490773108179006) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 10470088744)) (node (node (lf 1026915284114751620) (lf 1117024659453182064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 9150666041026793046100) (lf 5839167571) (lf 5839167571)) (node (lf 206716307046488) (lf 5903624713299868942348) (lf 206716307046488) (lf 206716307046488)) (lf 1008918475777507404))))) (node (node (node (node (node (lf 286725) (lf 1080976068271767563) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 116559775957032) (lf 56627600613411) (lf 56627600613411)) (node (lf 14430150867) (lf 1035945568885227606) (lf 14430150867) (lf 14430150867)) (node (lf 136905573990584) (lf 828743704692031500) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 79174032212100) (lf 126450951569419) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819226791) (lf 136347495776296) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043093) (lf 1080989262411546724) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244331) (lf 101165405372442) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 112156226453528) (lf 14161191059) (lf 14161191059)) (node (lf 106115624206496) (lf 136350985601144) (lf 106115624206496) (lf 106115624206496)) (node (lf 1035953273856082082) (lf 1103489670912180246) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539301) (lf 999917871512141912) (lf 3539301) (lf 3539301))) (node (node (lf 2214846491) (lf 12886311068) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 8486466156383682871372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 1103500669115629636) (lf 62129856929839) (lf 62129856929839)) (lf 10469851147))) (node (node (node (lf 1597575) (lf 1117009265149542484) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 131954281152552) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307415701) (lf 1035945569153761366) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326211) (lf 101164465848332) (lf 3326211) (lf 3326211))) (node (node (lf 6346382602072256233604) (lf 10469310488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607889) (lf 954875282731991116) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305037) (lf 1103458883646619656) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 8191147092427720228900) (lf 3309887) (lf 3309887))) (node (node (lf 954848892909928580) (lf 116556688949272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042021443) (lf 116561118314580) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616103) (lf 1103490771094913056) (lf 61029942616103) (lf 61029942616103)) (lf 3408241)) (node (node (lf 14966579355) (lf 125357211746404) (lf 14966579355) (lf 14966579355)) (node (lf 13758980237) (lf 1026932873683042380) (lf 13758980237) (lf 13758980237)) (node (lf 1974385) (lf 134706147213416) (lf 1974385) (lf 1974385)) (lf 131948911853579))) (node (node (node (lf 2483200005) (lf 123154631229530) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1117009263874179112) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 125351439925338) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211535) (lf 720657311219318804) (lf 3211535) (lf 3211535))) (node (node (lf 1433739) (lf 116553870016536) (lf 1433739) (lf 1433739)) (node (lf 12819161239) (lf 1008923975818674262) (lf 12819161239) (lf 12819161239)) (node (lf 123160269340878) (lf 134699302060040) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375437) (lf 909828290939273254) (lf 3375437) (lf 3375437))) (node (node (lf 48929945346069) (lf 1026943867054456856) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377247941) (lf 131954281152602) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 1103512761596231716) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479)) (node (node (lf 123708011454621) (lf 117658213892182) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695947) (lf 8855401042256591503444) (lf 1695947) (lf 1695947)) (node (lf 2023669) (lf 720650714149552136) (lf 2023669) (lf 2023669)) (lf 11543592971))) (node (node (node (lf 188423) (lf 123152416636939) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 8855464099248444571744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 738672809240461334) (lf 3277083) (lf 3277083))) (node (node (lf 9731940489) (lf 125355869110296) (lf 9731940489) (lf 9731940489)) (node (lf 174826577051678) (lf 123156845903968) (lf 174826577051678) (lf 174826577051678)) (node (lf 15101321377) (lf 1103464382010146836) (lf 15101321377) (lf 15101321377)) (node (lf 3391835) (lf 1071953475720249392) (lf 3391835) (lf 3391835))) (node (node (lf 88521223397525) (lf 8456585240) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489704943750) (lf 126456723128422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076604459) (lf 1103503966308384816) (lf 61030076604459) (lf 61030076604459)) (lf 117656804573208)) (node (node (lf 15235080355) (lf 125354795417700) (lf 15235080355) (lf 15235080355)) (node (lf 1843405) (lf 1026937270387376212) (lf 1843405) (lf 1843405)) (node (lf 7986798679) (lf 999900281473581064) (lf 7986798679) (lf 7986798679)) (lf 126456723202150)))) (node (node (node (node (lf 548875) (lf 963886877550231636) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 126455380754472) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430134419) (lf 117656200626262) (lf 14430134419) (lf 14430134419)) (node (lf 16376496348) (lf 7453151215494289850380) (lf 16376496348) (lf 16376496348))) (node (node (lf 352267) (lf 1117019160754192486) (lf 352267) (lf 352267)) (node (lf 62125695688745) (lf 136347898544168) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101272277) (lf 1080989263351119972) (lf 15101272277) (lf 15101272277)) (node (lf 3211569) (lf 972878685319921696) (lf 3211569) (lf 3211569))) (node (node (lf 945840594210685075) (lf 112157300195352) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 5033730115) (lf 1008918479602712652) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 1103478676064174106) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3309929)) (node (node (lf 2080595991) (lf 123156846313568) (lf 2080595991) (lf 2080595991)) (node (lf 113263389532298) (lf 963882478899740748) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826438324327) (lf 1103492972668338246) (lf 69826438324327) (lf 69826438324327)) (lf 11543052299))) (node (node (node (lf 1335443) (lf 1008923973335646294) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1035940071326973992) (lf 57727649128457) (lf 57727649128457)) (node (lf 9002984002601856041108) (lf 1080981565830152278) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178761) (lf 909804097522712588) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 117658213859352) (lf 253969) (lf 253969)) (node (lf 1080969475564880016) (lf 1117004869317623884) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832738461) (lf 1103469878763061256) (lf 14832738461) (lf 14832738461)) (node (lf 3195205) (lf 8191264186018032074788) (lf 3195205) (lf 3195205))) (node (node (lf 47830836387863) (lf 1035945568885194776) (lf 47830836387863) (lf 47830836387863)) (node (lf 11953868503918561476612) (lf 117660629811286) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 1103512761327796256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359091)) (node (node (lf 1318945) (lf 136352328024184) (lf 1318945) (lf 1318945)) (node (lf 15906480325) (lf 1035940072937799756) (lf 15906480325) (lf 15906480325)) (node (lf 202317723713584) (lf 828743704423596040) (lf 202317723713584) (lf 202317723713584)) (lf 9060728872))) (node (node (node (lf 10000343173) (lf 7114276875) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1035945568885194792) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976631495) (lf 126450951569498) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 972878684514615316) (lf 3326223) (lf 3326223))) (node (node (lf 1695879) (lf 125351036780568) (lf 1695879) (lf 1695879)) (node (lf 135252682408086) (lf 1080981569856733270) (lf 135252682408086) (lf 135252682408086)) (node (lf 1008928926440472734) (lf 1103469879031496716) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 1071957877524906022) (lf 3375445) (lf 3375445))) (node (node (lf 18143619751945) (lf 1117015860944044056) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 1035951072483262560) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1103490771497566246) (lf 66528037642343) (lf 66528037642343)) (lf 3441023)) (node (node (lf 1008911880453079196) (lf 117658214023254) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893198023) (lf 1026937269984641108) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 738665112659066888) (lf 2023635) (lf 2023635)) (lf 11543756811))) (node (node (node (lf 1237127) (lf 1117015860944044043) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348761) (lf 9150621011627589025888) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321))) (node (node (lf 10805715081) (lf 11543756824) (lf 10805715081) (lf 10805715081)) (node (lf 12953575599) (lf 1035953270164340836) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764448) (lf 1103478675661520916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277151) (lf 1071965575314260038) (lf 3277151) (lf 3277151))) (node (node (lf 121506572230805) (lf 11544002600) (lf 121506572230805) (lf 121506572230805)) (node (lf 1777863) (lf 1117024661869101168) (lf 1777863) (lf 1777863)) (node (lf 1630361895557480490) (lf 134703463465030) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126450682494987)) (node (node (lf 2751766563) (lf 126454307045478) (lf 2751766563) (lf 2751766563)) (node (lf 16174915729) (lf 1035944469642133588) (lf 16174915729) (lf 16174915729)) (node (lf 16577781975) (lf 8191246156226359771144) (lf 16577781975) (lf 16577781975)) (lf 131954281152523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026937272333533268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 11543756840) (lf 15503515811) (lf 15503515811)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563509310) (lf 8781316788803793485836) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1400971) (lf 136347495776267) (lf 1400971) (lf 1400971)) (node (lf 1369155862660497424) (lf 12886311002) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1117015867454570708) (lf 126452293779558) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3375413) (lf 972865487422292000) (lf 3375413) (lf 3375413))) (node (node (lf 5704458261) (lf 963886874261880856) (lf 5704458261) (lf 5704458261)) (node (lf 15235326147) (lf 1080976073640771660) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 134700510019610) (lf 130307497435301) (lf 130307497435301)) (lf 3441003)) (node (node (lf 6375596055) (lf 131952939335792) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1117004865827717196) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 1103512763877933126) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 116557292929064))) (node (node (node (lf 1089541) (lf 117654858416139) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 112158642372648) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775721031) (lf 1080981566769725526) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 647215) (lf 126454307012632) (lf 647215) (lf 647215)) (node (lf 417813) (lf 1008922876307046484) (lf 417813) (lf 417813)) (node (lf 69825498701915) (lf 1103478674856214536) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 828755801064947750) (lf 3211591) (lf 3211591))) (node (node (lf 10256777031044749778950) (lf 117656200593432) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 15369543875) (lf 117660629942358) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 134702523777060) (lf 135805726941383) (lf 135805726941383)) (lf 3375481)) (node (node (lf 10625756950164884619280) (lf 963886878959517780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8707854107422429315212) (lf 9150666036628746534988) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124990128) (lf 666607518621007880) (lf 132507124990128) (lf 132507124990128)) (lf 116559776374868))) (node (node (node (lf 11074117765) (lf 136348770959450) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 117656200593448) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116066455) (lf 131948912394330) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 972858890352525332) (lf 3162391) (lf 3162391))) (node (node (lf 7600842271574581133446) (lf 136347495235608) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644571321) (lf 125355869110362) (lf 16644571321) (lf 16644571321)) (node (lf 193520556818520) (lf 134702523580428) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490133) (lf 999890383721447462) (lf 3490133) (lf 3490133))) (node (node (lf 1269787) (lf 1080989262411497496) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 1035953271506518116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 134702523826218) (lf 62129454227497) (lf 62129454227497)) (lf 136348502523915)) (node (node (lf 2617548835) (lf 125354795368538) (lf 2617548835) (lf 2617548835)) (node (lf 16040714439) (lf 116556688998484) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269)) (lf 116561118134283))) (node (node (node (lf 22541666164741) (lf 1035953265466703883) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449600047) (lf 1080989262411497512) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865689) (lf 123153758896224) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211559) (lf 8191327228716233981974) (lf 3211559) (lf 3211559))) (node (node (lf 1319057) (lf 12885639192) (lf 1319057) (lf 1319057)) (node (lf 1564847) (lf 126455380787302) (lf 1564847) (lf 1564847)) (node (lf 6778806339) (lf 1103500665894404116) (lf 6778806339) (lf 6778806339)) (node (lf 3440993) (lf 118759604682840) (lf 3440993) (lf 3440993))) (node (node (lf 121506840682637) (lf 10469720104) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613961) (lf 8265096220299510841420) (lf 1613961) (lf 1613961)) (node (lf 15906676941) (lf 16443179112) (lf 15906676941) (lf 15906676941)) (lf 136348770959384)) (node (node (lf 125905692565637) (lf 131951865233514) (lf 125905692565637) (lf 125905692565637)) (node (lf 16175079569) (lf 1080980466318524500) (lf 16175079569) (lf 16175079569)) (node (lf 1693419988264484952) (lf 1071931485487693832) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 12886007934)))) (node (node (node (node (lf 1335429) (lf 116555346771975) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 123158187999272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 1026938369899003990) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907))) (node (node (lf 9887797105876965343236) (lf 1117024657037197323) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607919) (lf 12886311018) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224209946) (lf 1117024657037197418) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522869) (lf 747687705076613156) (lf 3522869) (lf 3522869))) (node (node (lf 85771907383428) (lf 1035944469373550616) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161633475) (lf 116561118183508) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1103478676466827296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3285391)) (node (node (lf 12819112095) (lf 116561118724180) (lf 12819112095) (lf 12819112095)) (node (lf 182524098150412) (lf 9150593979034708475980) (lf 182524098150412) (lf 182524098150412)) (node (lf 1080995317645164718) (lf 1103503968992739416) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126452897726504))) (node (node (node (lf 4630585349) (lf 117656804900950) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 1026937269984591912) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 123152416637018) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 6125039689778361270292) (lf 3244301) (lf 3244301))) (node (node (lf 1302673) (lf 10470015000) (lf 1302673) (lf 1302673)) (node (lf 12819308695) (lf 1080980470345105492) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451415) (lf 1103490769484300296) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 792724800862027814) (lf 3342663) (lf 3342663))) (node (node (lf 14429708439) (lf 7114276888) (lf 14429708439) (lf 14429708439)) (node (lf 15369609413) (lf 123158187999322) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 1103492970386636836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473785)) (node (node (lf 123705863954589) (lf 116558702395476) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449731147) (lf 8265105231896812109908) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 675614717875765256) (lf 811091) (lf 811091)) (lf 123156846141536))) (node (node (node (lf 13221798021) (lf 1026943869403299936) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 7114276904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 131949851967578) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 828750302432985110) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 116559775957016) (lf 3288473613) (lf 3288473613)) (node (lf 12752076954) (lf 136350985551962) (lf 12752076954) (lf 12752076954)) (node (lf 193520556769312) (lf 1103492968776024076) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178841) (lf 909820590197129258) (lf 3178841) (lf 3178841))) (node (node (lf 10671595675) (lf 1080990361923141656) (lf 10671595675) (lf 10671595675)) (node (lf 15503777987) (lf 125357211500644) (lf 15503777987) (lf 15503777987)) (node (lf 13282196222757368004648) (lf 1103489672657010736) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 11543830552)) (node (node (lf 11208532131) (lf 10470015066) (lf 11208532131) (lf 11208532131)) (node (lf 16174932173) (lf 8855446078252865290324) (lf 16174932173) (lf 16174932173)) (node (lf 8121147495) (lf 8191147077034557440008) (lf 8121147495) (lf 8121147495)) (lf 12885639179))) (node (node (node (lf 9740061023700435124228) (lf 1117018061242564708) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040468655) (lf 1080990361923141672) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449987498008) (lf 1035953265735155812) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3326247) (lf 1071939182069088278) (lf 3326247) (lf 3326247))) (node (node (lf 1812111379) (lf 131954281152536) (lf 1812111379) (lf 1812111379)) (node (lf 106115691323553) (lf 131952938975338) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 1103469879702585366) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 999907975907491910) (lf 3391845) (lf 3391845))) (node (node (lf 990879889489084556) (lf 10469851176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1103500668712976446) (lf 1957999) (lf 1957999)) (lf 12886179975)) (node (node (lf 125355399856260) (lf 131951865348208) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 1080980467258097748) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 6051198665889813790732) (lf 136905708437720) (lf 136905708437720)) (lf 1008918473160097803))))) (node (node (node (node (node (lf 548869) (lf 1117004867103031372) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 11543461928) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295916739) (lf 117654858448982) (lf 14295916739) (lf 14295916739)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 1138699) (lf 1080990361923141643) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 8456585256) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 1117018059967381604) (lf 15101272279) (lf 15101272279)) (node (lf 3260715) (lf 738678306798600224) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 1008918473160097816) (lf 10403111059) (lf 10403111059)) (node (lf 106115221553312) (lf 954875284074168396) (lf 106115221553312) (lf 106115221553312)) (node (lf 1876069) (lf 1103490770423824406) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 1071975465952804952) (lf 3408231) (lf 3408231))) (node (node (lf 2214846487) (lf 116559776546900) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 963882477557563468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 1103503967650562116) (lf 69826572574823) (lf 69826572574823)) (lf 131951865233419))) (node (node (node (lf 1204363) (lf 116556688949255) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 136352327729192) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330671253) (lf 8855473100950141190230) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935))) (node (node (lf 7526974222789667537028) (lf 11544002584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 112161729495116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 1103463281693196296) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 792723701350400036) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 117653784674328) (lf 116558702747780) (lf 116558702747780)) (node (lf 55531042086981) (lf 1080980471687282772) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1103492970118201376) (lf 57731273252903) (lf 57731273252903)) (lf 3441009)) (node (node (lf 12819095703) (lf 126456723374182) (lf 12819095703) (lf 12819095703)) (node (lf 112713566560397) (lf 1035940071595622476) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 5460866824533992112136) (lf 62129856913457) (lf 62129856913457)) (lf 136348502523944))) (node (node (node (lf 4630683653) (lf 125351037190155) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 116556688949288) (lf 130304007577771) (lf 130304007577771)) (node (lf 135804250415303) (lf 1080989262411497562) (lf 135804250415303) (lf 135804250415303)) (node (lf 3244303) (lf 828752501322055700) (lf 3244303) (lf 3244303))) (node (node (lf 1695883) (lf 117653515862040) (lf 1695883) (lf 1695883)) (node (lf 16577454231) (lf 1026938374328189014) (lf 16577454231) (lf 16577454231)) (node (lf 1008928926440472734) (lf 1103512759717183496) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391821) (lf 972878685722574886) (lf 3391821) (lf 3391821))) (node (node (lf 18143619768329) (lf 1035951066443415576) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840311429) (lf 136352327729242) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 1103478676869480486) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 123708011454609) (lf 1008923974744932438) (lf 123708011454609) (lf 123708011454609)) (node (lf 1695943) (lf 9150548947436481200212) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 6125057697579801018376) (lf 2007267) (lf 2007267)) (lf 131952938975243))) (node (node (node (lf 319495) (lf 1080987064931844192) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 66526426882133) (lf 9150612004428334268512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 828753600967917590) (lf 3293467) (lf 3293467))) (node (node (lf 10805715085) (lf 126455380754456) (lf 10805715085) (lf 10805715085)) (node (lf 174830805049390) (lf 1080987067414872160) (lf 174830805049390) (lf 174830805049390)) (node (lf 123709890961569) (lf 1103469879568367636) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440987) (lf 107764488405060) (lf 3440987) (lf 3440987))) (node (node (lf 88521223397517) (lf 1117024657037197336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630405) (lf 131954281152618) (lf 1630405) (lf 1630405)) (node (lf 1630363545429098570) (lf 134701986414640) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117653515730955)) (node (node (lf 15235113123) (lf 1080989265364385892) (lf 15235113123) (lf 15235113123)) (node (lf 1974477) (lf 8855464092651374805076) (lf 1974477) (lf 1974477)) (node (lf 16712130791) (lf 101164197412872) (lf 16712130791) (lf 16712130791)) (lf 126456722931723)))) (node (node (node (node (lf 286739) (lf 963886877818667092) (lf 286739) (lf 286739)) (node (lf 10847144907794660253702) (lf 11543593000) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 963886882651390098) (lf 8412724221582542372950) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 69826438225983) (lf 7969660049559096819724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 614411) (lf 126452293746699) (lf 614411) (lf 614411)) (node (lf 62125695639569) (lf 112163072344140) (lf 62125695639569) (lf 62125695639569)) (node (lf 136904298930389) (lf 1117018060370149476) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244337) (lf 101165808025632) (lf 3244337) (lf 3244337))) (node (node (lf 1220629) (lf 1080976068271767576) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1026932878112227404) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 134702523695130) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342697)) (node (node (lf 4228112411) (lf 125355869569124) (lf 4228112411) (lf 4228112411)) (node (lf 112163810721930) (lf 1008918473160212556) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076833839) (lf 1103500669249847366) (lf 61030076833839) (lf 61030076833839)) (lf 12886007848))) (node (node (node (lf 1597587) (lf 1008923973604081750) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331929608) (lf 112157300195368) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 9003002017000365523092) (lf 1117010363385987158) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 10469720088) (lf 385041) (lf 385041)) (node (lf 1080969475564863632) (lf 112161729790028) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1008927826794610844) (lf 1103472077786349576) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227973) (lf 8191327236412815376420) (lf 3227973) (lf 3227973))) (node (node (lf 10256524826167014998022) (lf 117654858416152) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11953940561512599404548) (lf 1008923977160851542) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 1103473179177041956) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 53328528793625) (lf 12886179966) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931085) (lf 1080976068272013388) (lf 13758931085) (lf 13758931085)) (node (lf 202317723664432) (lf 7305577260705321746440) (lf 202317723664432) (lf 202317723664432)) (lf 8456044555))) (node (node (node (lf 11074084997) (lf 9329000538) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 117654858416168) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976631447) (lf 1080990361923141722) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195157) (lf 101165002719252) (lf 3195157) (lf 3195157))) (node (node (lf 1433759) (lf 126450682626072) (lf 1433759) (lf 1433759)) (node (lf 135252279607446) (lf 1117010366875762774) (lf 135252279607446) (lf 135252279607446)) (node (lf 122609909481630) (lf 1103472078054785036) (lf 122609909481630) (lf 122609909481630)) (node (lf 3391829) (lf 8191246172719034187814) (lf 3391829) (lf 3391829))) (node (node (lf 48930482233365) (lf 123153758814232) (lf 48930482233365) (lf 48930482233365)) (node (lf 56630687883331) (lf 123158188081248) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454243881) (lf 1103500667102363686) (lf 62129454243881) (lf 62129454243881)) (lf 3473791)) (node (node (lf 1008911880453079184) (lf 1117010365802020950) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14966972619) (lf 116555346821204) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 8781388844198808289288) (lf 1859795) (lf 1859795)) (lf 11543863422))) (node (node (node (lf 1368199) (lf 1117015862219309152) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 123153758814248) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 1035951068054077536) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 101165136936982) (lf 3277089) (lf 3277089))) (node (node (lf 11879456905) (lf 112163071557656) (lf 11879456905) (lf 11879456905)) (node (lf 12953575583) (lf 1080989266438127716) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 12886179880) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630345) (lf 131954281267312) (lf 1630345) (lf 1630345)) (node (lf 16175177957) (lf 134703731900490) (lf 16175177957) (lf 16175177957)) (lf 7113736203)) (node (node (lf 6778331173) (lf 1080990364876013670) (lf 6778331173) (lf 6778331173)) (node (lf 1974497) (lf 8855473099850629562452) (lf 1974497) (lf 1974497)) (node (lf 2023655) (lf 8191327221019652587528) (lf 2023655) (lf 2023655)) (lf 136352327852152)))) (node (node (node (node (lf 1106053) (lf 1026937269984591883) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 112163071557672) (lf 15503581351) (lf 15503581351)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 7453160222693544607756) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1663115) (lf 8456585223) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795094032) (lf 123158188621920) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 9150666050922397696102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391797) (lf 6494001601647080685604) (lf 3391797) (lf 3391797))) (node (node (lf 10182981044251920580612) (lf 116554273030168) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 1117004870659801164) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 1103472079396962336) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457387)) (node (node (lf 6375858207) (lf 136350985846904) (lf 6375858207) (lf 6375858207)) (node (lf 182524098199620) (lf 8412724216084984234060) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507192058031) (lf 1103500669518282826) (lf 132507192058031) (lf 132507192058031)) (lf 116557561364520))) (node (node (node (lf 872488965) (lf 1080981565829988363) (lf 872488965) (lf 872488965)) (node (lf 1342130966160039946) (lf 963886874261880872) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 52232775720983) (lf 1117010363788755030) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7969669061156398088212) (lf 3326217) (lf 3326217))) (node (node (lf 81605370723245044590002182) (lf 10469851160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 303125) (lf 1026937274816561236) (lf 303125) (lf 303125)) (node (lf 69825498701911) (lf 134702523547656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 8781415882289246978086) (lf 3227975) (lf 3227975))) (node (node (lf 10256777031044682629126) (lf 123151745499160) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 117111747289283) (lf 1080981571198910550) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1103486373316771876) (lf 135805726941351) (lf 135805726941351)) (lf 3408249)) (node (node (lf 1297089471455674384) (lf 1008922875233304660) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1695823) (lf 1080976069211586636) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947)) (lf 116559775957003))) (node (node (node (lf 13221601413) (lf 9060728922) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 123151745499176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798002144061571270) (lf 136347495776346) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 8781623037976501747732) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 8456044568) (lf 1187857) (lf 1187857)) (node (lf 12819194011) (lf 126455380754522) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457315872) (lf 1103486371706159116) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 8781650069469870669862) (lf 3359063) (lf 3359063))) (node (node (lf 1270031589404983306) (lf 1117018059967332376) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12027736550504384708614) (lf 125357211336804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738601) (lf 134701583761450) (lf 66527500738601) (lf 66527500738601)) (lf 10470121496)) (node (node (lf 2885984291) (lf 126454307012698) (lf 2885984291) (lf 2885984291)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 747672311913824264) (lf 2007253) (lf 2007253)) (lf 116561118584916))) (node (node (node (lf 22541666230281) (lf 125351439925259) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702699) (lf 1117018059967332392) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769369) (lf 9150666047623862812768) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 972859989864153110) (lf 3227943) (lf 3227943))) (node (node (lf 1450129) (lf 123158187999256) (lf 1450129) (lf 1450129)) (node (lf 1564831) (lf 1080990365949755494) (lf 1564831) (lf 1564831)) (node (lf 6778806307) (lf 1103503964429336596) (lf 6778806307) (lf 6778806307)) (node (lf 3490145) (lf 1071975470918910040) (lf 3490145) (lf 3490145))) (node (node (lf 121506572181645) (lf 123155772080168) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564237449) (lf 8412670172889455689804) (lf 14564237449) (lf 14564237449)) (node (lf 15906676909) (lf 134706147819630) (lf 15906676909) (lf 15906676909)) (lf 9060728856)) (node (node (lf 94569074278532) (lf 136349911810154) (lf 94569074278532) (lf 94569074278532)) (node (lf 1080987069697327248) (lf 1117009263874359380) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 206716307161192) (lf 5534689831825006821388) (lf 206716307161192) (lf 206716307161192)) (lf 12885934091)))) (node (node (node (node (lf 1597573) (lf 116555346771979) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 125357211287592) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522401300) (lf 8855464093750886432854) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 7453223273088327909388) (lf 3252619) (lf 3252619))) (node (node (lf 95118293082253) (lf 131949851967499) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 131954281644144) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558295504352788506) (lf 131949851967594) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162431) (lf 8781397866791225835556) (lf 3162431) (lf 3162431))) (node (node (lf 954848892909928580) (lf 116555346771992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 1008922877649223764) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 134702523744288) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309935)) (node (node (lf 14966595743) (lf 117660630351958) (lf 14966595743) (lf 14966595743)) (node (lf 13758980293) (lf 1008918475173527628) (lf 13758980293) (lf 13758980293)) (node (lf 131957436039342) (lf 134704670769240) (lf 131957436039342) (lf 131957436039342)) (lf 126450682626059))) (node (node (node (lf 1409392645) (lf 117656200593419) (lf 1409392645) (lf 1409392645)) (node (lf 11745452195) (lf 1035944469373550632) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748167) (lf 1080987063388209242) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 828750302298767380) (lf 3260685) (lf 3260685))) (node (node (lf 1433745) (lf 11543052312) (lf 1433745) (lf 1433745)) (node (lf 16577454265) (lf 1117009267364134996) (lf 16577454265) (lf 16577454265)) (node (lf 105784551419033653416149022) (lf 1103492968507588616) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 855785095410728998) (lf 3162443) (lf 3162443))) (node (node (lf 963857191810515078) (lf 131948912263192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15369674949) (lf 125357211287642) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 1103500666968145956) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506553)) (node (node (lf 123708011454623) (lf 1080980469271363668) (lf 123708011454623) (lf 123708011454623)) (node (lf 6375989319) (lf 8412679184486756958292) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 828750301493461000) (lf 811059) (lf 811059)) (lf 125355869110283))) (node (node (node (lf 7231862348606289805445) (lf 1035951068658057312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693858444) (lf 131948912263208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061472918) (lf 136347898544218) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 7969714098252183502870) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 117659287601176) (lf 2214731785) (lf 2214731785)) (node (lf 1392794) (lf 11543756890) (lf 1392794) (lf 1392794)) (node (lf 15101321437) (lf 1103503963892465676) (lf 15101321437) (lf 15101321437)) (node (lf 3277145) (lf 8191327239711350259754) (lf 3277145) (lf 3277145))) (node (node (lf 10537361555) (lf 1117019159478976536) (lf 10537361555) (lf 10537361555)) (node (lf 14430101703) (lf 126456722964582) (lf 14430101703) (lf 14430101703)) (node (lf 13282196226605860044840) (lf 1103490772168654896) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 12886007832)) (node (node (lf 11476967587) (lf 1026943870812586080) (lf 11476967587) (lf 11476967587)) (node (lf 1843407) (lf 9150593983432754987092) (lf 1843407) (lf 1843407)) (node (lf 8121147479) (lf 792708308187611144) (lf 8121147479) (lf 8121147479)) (lf 123158187999243))) (node (node (node (lf 9740061028098481635332) (lf 125352782102535) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452199) (lf 1117019159478976552) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987481624) (lf 8855473108646722584676) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 1812127763) (lf 136352327729176) (lf 1812127763) (lf 1812127763)) (node (lf 106115288670369) (lf 136350985551978) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 1103472078725873686) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 8781650087062056714310) (lf 3424613) (lf 3424613))) (node (node (lf 990878240020267148) (lf 131951865233448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 50033081294923) (lf 954875279644983372) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856929895) (lf 1103503967247908926) (lf 62129856929895) (lf 62129856929895)) (lf 12886179851)) (node (node (lf 1026915284114751620) (lf 136349911859320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5704933395) (lf 1117009264277127252) (lf 5704933395) (lf 5704933395)) (node (lf 136905708437688) (lf 6124985642184786214924) (lf 136905708437688) (lf 136905708437688)) (lf 1026932871938015243))))))
set_option maxRecDepth 524288 in
private def p32441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c60468ff0a0df1acc316506d8cc21ad27a9c0631ea541ae1e5859e8d8310cc2674645816e1b04322506998b230f425b8c069f973f2c05b4fa584d63e92831c15303691b063a186c09f9b025413b80d4871b025c1c6464380c602dc32187410c5a01f400282008d6f0a8c06a46558caa1d048314647816e3f34098407b816e190c32387410e6618b435b807b000e0d4a1c8c0970721419e53e8a830b1a2a2a832c06f04f20352831c6690371418607b80d4a0bf0f2426743e987d2035282ecff50d09415e07083b920ad3d4e11082971ea63e9282dc0e1077e149c82b464d8c9a02da82cc063028e04c282bc22d0c3f018c30f505588760efc3118358a0a702dc32486a38e3a1a8c17250518c8602da827c68b052d413605b86430e8218b403e42018402082a397c7450e5e170a825c14701be02060318080a093018c10e803b00f1411e7fa868ea08b018c03d86318c621ccc33681b4a087051c06f822104ca19ea820c06300f53ed605b8fb50c8540fe031803d00f540860c1903c9f6b1d04810467b80c63f64377867b0412003c0028fb49fb3018c31a865d1fb13f2e7e5820ea07b183c174503b8e3a1a8a7dec015016e3ef430d46898dde1a2281cc06d0352111409f46af8e661aba81bc1df04b51af635386bca06b05c47ad503380aa0924818c1df03ed40be32280b6a05b0bfc16a501381f6404a815cff7036540a617c82d0a04f0aec1825025828e404a341c0590d05407e03180d9203d408e2f982d4a04318e404d501f813601ec80ecff50c79406e07f812ea0331004259849aa02f12cc634501587fa1062119c08d0465404e03180df030e06cc09786590cd93e76035804d1f393d7e035804d1ebd404634486ef0c81403e074824f054d029604880e9049e0292806c8b7022a26f233fc72b0cfd402e05e80c91fad3e4e1fe84751f2518ae31586d4a013176c2fb50078e961b963a286e48e731cec39c464b8c9602da36dc6db0df21d42367c7450d9d40160e28304a007178c25b8614a0031524793472981ce1ca23a3c7490e8e3e42327c64f0e8618ba7ffc04f1ff13ff61e580d49ff70f5c265468383ba07da11ac235016e3ef434146818e821a027fcc06b1ff119de39986769ff303c40424ff78cda3fd639986309fe7051c0d94ff180ca02dc7e681369fdf03d427581ce8c771d0c31d40a580aa02927f6c7430d053f2e7e586769fd707141834fdd80ce3f727f4c1851fcf02dc04e86430e8218e27e3c58113e53eae025804d02fd19ce57d858115ed189e1e28faa8c471af405b86270c991866339867b0c32188c31686bb1f8d3f9632380b68c3f02dc32186470c32187c31686b71f8f3f1c03e4fe3816e0d543238fe18e661ada7efc67b0dde1aea7eec1d904153eae0488faa9fb70c3c21d835a9fb301e4001812e8d1b026c148863b0e861a327ebc04d01093f5604b8fd3878a03527e8cfcd016d3f3e7e480b68cb31ccc32c4fcd8cb23f2e39986469f9319247a6812e8d27188c3494fc7800e0d52394c09102e21ca27e2c7410ca93e8605b8fa10c59199638e86649f633ec43394fc3831a04ba7e0c285059d3efe3a086728cc31d0c33046b38e821aca7dec7430c893eee07181b3016e3e843344fb9817a0a9a7dbc0e50109196e32d871d0cf13ed609780791f6719547d8c7410c593ebe3358fad8e86193a7d5c3a507193d2604b8f489f53188c33d4fa78e961c4e3a28712840319ec05b86230c9507e60fc801d04013e960ec82089f470a4405b868b1f431d04321472980a60292314c6290e513c6678c85f49f3f007c01881f69f3b03b40424f1d8bb63c727cdc5db1f33118c2fc4f978bae0cec25484289f2b07942e845fd8ba612442fe4f9388361b542fc862b8c561cfa7c8c5db0c293e3e39b86978e8a1a5a7c6c5eb0ba60b4c3004f8b8bb617e237ac4d707f61bd47c4c6d1083507ee0ef805503f53e1e26a86cf0e8a1bca7c2c40109353e0e1fe841a9f0317a42e9848b0bf91cc639885c28da31cec3684f7f81ea0c1a7bec6cd0dc71d243714f7b8ba617f236bc7490dad3de618282a5854a0a7406a4f77805a00bc2824f7583ce0a0c1204f738b8e3caa7b8c27f04813dbe30885a90e8e1d243914f6d8bea3dae26a87390e761bd27b4c5d50a2e182c2144f6787f610627b2c1df05bd3d8e16d82df012a077c14082409ec301ac7afc0ef01090e2618b83889ebb025c1e6831707213d6e080811c9eb33d642a3855317553d665da854917513d5e08e802d03f93d561498f538ce61d04345469f8e821a7a7a8c0c101a2072a7a7c6b91e9b1c7432d4f4b83c217427a4c3cf07213d1e1eb80d49e8b0f247a1c19f098d180e2f386029e8312d426c4f3f81da3cf60cd81ca9e7703b479cc06b01090746080811e839b074405e81cc8c0b124c3024f378ba6181279ac2ff0559117e13e85a08713025c1e6838888b3117c2e684589e5f13a430644df89be1832264c09706223cba262c4c901a21312799c19f09ca3cc61e484ca9e5f0e7c1e283889e5b11dc2fc4f2b895a1832794c3810ad53c9e2fb850d1e4b1cdc37ec7450df93c8e252860c9e430e0424f4f1f87be0fc406a4f1d8bee3c6e3098f198e6a3c5e3a487469e2b177c23785f89e27042c0b14f119e222f742338c149e2311ac2388bc49e1f101c20480329e1b12cc785c4010931) (ReplayFast.packedGroup 6 0x22161a2851c8f831e0c3e0884b22c22184087808b011e129c30685d70baa206c43a912f07fa1b9c368841d07ca0c9c40047c1a29e221c3e0888f011e02342bb888510ea16048b4855322df1c4c8b6c7250b5145ae44291698b0215aa8b3c1c50605459638786c4a2c71bcc26a5161a2c211dc3b64f69867e3da28b0c84b111e176c045808f096a44e424e515f896a12728abc08b011e0fe48ab515d8116023c8978f8987fa3e24373515b9f16223a8acc4ff09fa00ca35bc29b0d6d455e24f884a8387070c0de80d4a2ab022c04784a3109644bc40d515385420c128a8c6c90dd1453e2b987c0a29b077c120514b8aea4526442914110e9451e047914581120e628a1c8852283023c0469130a27f1ce438a513d835a0c1289dd01922731b9c89bc7390bf144d61e483f501a944ce047808d0ade21d4442913189e615b2897c3fd093d44b603386bb1fc23ea47f2800b041544ae04783bd0d7d44a604880e701a9449e00d81f6a24b015c053512380b207f2890c63b0d69447e116911d861e446e1aa9119a0de01f2226c3d30332113478981c3098d445e0cf80f520f14456032843b0e623d3c09b511384ce0b92888c5d503f9443e01e80e1045a01f2829c26720a544362538180a21700f41aa9109a0de4102883c4a502c6006c053510584fa16cc1e5859ca20715e41da5101818202fc2cf502b831240aa87fc193025d43f601d807c8a6b09f487d452f8a5e14d42e850fb8b660ab287cc5050ba11ca6079872902e2014c12980a7024e43de25490f58bae1832879c09102fd0c6e255860c86330c6c18c85d0a1673ec4105501ba036196c10450ab84a642ca384c7090dce1262824c04b014a093c8554fdf83aa41247d88208841b3f7c10650f187a60d92877c06d034e0352876c4e5039d43ae82090e9a03a02727adc0591eb542260369088a1cf15c430650e5831e055a871c57304b9438617780d4a1bf09ec0d5907aa1bb06ac7a350db890610147cb50d986160d4a86bc433027d428e0d3806d214543560098354a1a70f5c86342c7858e1742868c2650a4a169c2c84f4785123d1a7efcfdf06b1433e328863c876304c47a6862082ef03ac0bb83b1014d433635f864d0c5a1af403e800706a5432e2e9860c9eab099429285a71eaa082a33ac20b0cea19f431286bd0e1a0cc41ab84670ab9432621d813683e314240f850c785121682862c417022d430e7b281f6a183095430650bf8952183285ec07d21773ec47d250b9809e3ce285bc52706160d5285ac3c706c942ce1d980a8a16313c479350af851242b61ea80d4a15702a4256817a83ff00b40ff4f73867a15d47b98516a0fb1b8c24c505d9f8a3f0a82dc0eb075e02a282cc0f50395415e82e807ca0a305d43064313862a0c4c2e8504380f23ecc7e1501f809a3ce27f4c6f709a93f9e09184ab02f91a3606e80410d193f6e7e5813e9faf051c7e14fcb8be20b2a7abc20f0d473f7c1aa46878d461a1a346c0890d193d4e0448fe68403019c100474980ce3f2a3a2c0db1fd11d0e04790568e83099482d473b84ca3d4a30cc0690c311cce13382968e630eec7ed472d8112407a395c0591ead1c86038907c8e3f061c82c471d830e410a302c5d30c0901f6031807c80f3018c03c407f80c601fa0abc08b02ad0826033820882b3022c0ac435780d20d5a1aac06906a9026e044809a870b023c1c2435380d20d4a1adc06906b50d660348358841b019c106421180ce0842105c0670415083e033820e826f019409b413180ca04c2099c065026504d60328134825f01940974383811e0e0a04ec089013908e60468238870f023c1c34237811a08da38bc06d1fad1c2639d87308dff1cec38446d98e761b6237cc73b0dfd1b1e3a286c68c3b1ccc30e46718e6619c2328c7330ca11afe3a090508d531d0435f469d8d521a7237bc6f90ded1bae37c86ea8dab1be436a46cb8df21b2a388c72b0e2d1c2e395870a8d931cac36447018e561c022e1c7490b851c3e3a487108d4f1a9c390470d8d4e1c3a370c6a70dc11ac635386b08ddf1bbc38f46ed8dde1c3236fc71d0dd91ab638e86de8cdf1c74337461b8e86186a312c7430d59170e39685c2802b189400a46218c42005230ec61d0029186e30d8014a057037c031902a9f4b019c7d24fc381fe01947e150a9830a4282853c5e70bf93dd604a8f749ee302547b846038ba6180a054c091015114662ea85188717025c1c5438f812e0e3a10cc06f0431090604a82408857175c21540a78122029a055c091015504fe036813e8a2f175428b451f8baa147a28dc5d50a3514762ea851c8863175c218442d8bae10b2214c5d7085110be2eb842e8bff174c2ff46018ba61802789c0931e25058e0498162a14b179c7bd50a385123ff2815d02b00f1428604580fd02ad427e1d98f2ea13b099c0718290a037063c033901aa13713947a2509980a6047284bc19f09c6072a1b2c07106c91a8632c86a0a12b3f64352c6ef0d49424e25b8ac2a123022406e80410135423e017834aa11b024c0d2907aa11707bc793508983360352843c031069542161b1845c8c930a0c2d140b78c9202da7dbc04b00d63eda841c04f1e7542060278f60a0ff012c7b0507d81ee0f1c06a507b81ee41e61e480d4a0ef03bc042c023003a02127e4c063016e018c7e450758c1e2a02839c4e308b9)) (q (ReplayFast.packedGroup 6 0x2ec0e78e6102a6495c3ac4ecf85a649726f6d25f08723c246dd814b0eb201bc0388ecf044a3bf26ddc07100da01ac6f78dbb087237b292fd25d05a601b4784807108b21f6292ecf091e6d496672e92591b5a01b4035925b828236da92cc06d1cba01ac6df4e5d9cba051c0a68e349cbb38fc0a18e5c9b87084432d81369b6701b40358dbb1b8605046d95257844a39e2784c1270192033424584cd24ae124403580bb00da008400b8f091b760b4c0e78e61029a048c71c4f098192033424584cd24ae124478482d30192033426680bb00d6008400b81cf1b8605040918db29e13032405d8021002e050c0a382d3039e048c7214ed79dfe3b5476785231dad3bfe7848efd0a4a3bfa784c5270a523c2292bc12705a61d7a7f4cfe90ea1377e10d8dde9c7b01bc0358e451c7a08946d552558442087475152538aee147a928c07100de493e27d8542a49b045443a51138312444a925c2650401186630c820aa4930754923c27304154046091811d095610a2361c0d10182073a344c0c1017e168a333c31107150e161c285910dde1b0a0abc66702ae000c00790108ccf199c33286890c7e08cc002809aa48b125c0ac5243832e09d481e501184c64042920c18d01fe04da91fc2fb05b148f6205923b863e174291cc01d023948de1358210a46b064c09b5233890e466c78f523187a20c7c1c5522f8e221ba2916c13f05a148ae4598115137148a639b86fd0a15489e20285f10ba142d685a837aa44b16fc15c522389e6142a7c7c55324461c0428685b70b7e17dc7c782b8a4471a6439e82b90b7617da910c19d2325487625a921d0b7a16e42b38fa70c21487e144859aa43b12d48a19210a437176c2fa52198c1605f40bd80530151485e27d8516a42b1b2c38152138be2115a908c4b50931483e2bf84f90acd48362bc80a304b5482e19a83430065423e00d908ea4133ad476285651d9942ce859807c8daf1b3436b843ca40f179c2ff52058daa1062901c091004e0064049812302fd4806048809504b6095c2bb91dea3ff123421451e38122025415091e2a3fb182c12d51f58122024c8fa50858bda42128fdc4a3090245828fcc4f30a1947de2ac85f6a3eb129c0e2817ca3e70e042b351f18aaa14328f7c38109311e062398f828eaf1d5c08a8780a3db0fec234841aa3d70e042b64fe78122009c00c80931fce05e28f4c60b02f9479e00c802903ed4796888825ca3c715cc12d511d877244728f0c25d23bf006401481fca3bb12d424d51db806e43aa300c5e90c01476606280b90555475e13f81e30431475681f8fb3025d474e13c91c8a3a3015c05451cf83ce17428e6c5d103ce0b7a8e5c4b30dca1bcc26b51c983ba08628e3c4e30999471607b83f6a38703cc17f82a6a3830ef4187852906b546fe2948358a37b023c1dd86bea37708b476551b984e2065c7f251b781d2091405446138bc2184a8dac0f32367067406a51b1833e03528d7c277048146b63a38734a3570ff424d51a99e4a17da8cdc06d2335469e279850ea34b44fc2b451a38b564686314873ca21344241a9519f9c1e052c6fb519da00e126a8cdc07108b1466624b83829d6f09a475b519780b2048a808c09b202208ca8cac27b054d431602390c4a327025414080d4a3231324706518f882e11e2327c4170c9e41028c6c0fb01fe37e2327c64f022d462e1d980a90ae60fda8c4c61b0c5d191e0328646a30f017401951858a02460e2f785d0a303098c0eb8238a2d70f0429183549fa3061c7e88134a2af15a48a5c2e3229308c416c51438dd61d4437487110b02159c2db8610855f03a405442a9855e02fc154513385d60b62447c4ad01460602445c875096e1b3478b86108deb119437a488789e2143243ac3fb08ca106a430c435083520c61fd883090971bdc3a8483188ca400c20d881b8da21d32400c4a30c191e0e2518428824f17ac2ff4121824e006c090476d8eda1e0a3cfc5810c251db63cf876d0e322004899888690031db438c888f011e02348b5476d90622184253876d1096022c04780890d961bac897881b22ae3e5c214880106420e6a3cfc83110c2129c3cf90cb111520c63b6884b111e022c047915f0dce1ba436886c90e22452440d83fd2296450c43a879f11163e047bd88310b9611948b9c517064210628a5d14b228e20028a1c08f0116223c425915f0dd21c448a15149811e022c447884b22be1ba4388876d095645248b9833f0fcf10a42e785168edb212c3cf888b111e022c04784630fce460443084b522be1bac37287510de6135c0d6876d10361214418900305c60b4c181476d88c6457408a876ca3031e7c445884b08c6123c3b6881b022a45728bfc0eb07ed45f637c8714a2cb45941cd517b81d602a28bccf7b0b9614623e0c6c907351e7e8bc8737111e40243e0879f10e945e63e088750e26450a8bbc6cf0dfa142c2de8418894312f4250515587f61b3c20c47c18f821cdc389915522e7223c047808d0ade45ac44351558f821cdc372917310c245548bac5d50c1945ce3e087370dca223c045808f22be212a7cdc5f108c13e662f882cc8f83223c2ed8f991f3621843e0888f0bb617e4238846b103620c48adc33f229f10142164f9b8f82456c7cd914f22e30cfc2184f9b9f36223a8adc4a3229f206c8a7915aa2c31014215514f88ea1db23cfc5570f3d) (ReplayFast.packedGroup 6 0x4d760f78a40a6b707bc4b7535998ce11946105357864e3d9a9aac11900654d4e25e8498a6a30f141c84c03896e300a9a7c5db226d4d3638a86f924454d2e081811ca69304544b34f93822a3e4a9a3c2d51a694d1625690caa68716042d45341805e007c091533f82ba05f299ec6eb0ea2184299dc6d50e054ce6917849ea66f079c0ef8518a66b153498892e9a5d21d32999c5ed0a794cc62e785cb08ad4cbe19e9216a65b11c4995c4b5260a4ca63729162a64f0b34992c1a1020e058a991c321242d4c862e0841aa63f3c347be8874a63b154c2d5531b8e6e17da98cc7390bf54c5e39b85fa9f133e24982531582aa4c4e17182daa62317842c38610a61f13cc8f84bed97da2fd2986c0f705592fb62c38beca61716042c68c6aa61316042c68bee977712d425b8bbaa60f045445e523d8ba617a491e530587fa4842981c40d0ba14c061fe912f1efa106297fc4bd18213e6e206813b1f354bf602e81fca5f713cc845c55721154be637186f0a5ef007c0fe52f58dc644ba979c1ef1f1d4bc606781cea5df15fc5f951ada35a17e278cc5810aa63c62976c34725d707d428e52e98e724022973c5870c254b960cc80d49fa301947e852e38bb63c9a970c27705594b7e39b85f4a27f44fc8b452ab86da1502953c10302494a2e2358914a48b0b8c18252298506167a913c6f70e3148760cc81ca870b0ef41c2415784ce055a88fc3b9223d41260749048a3ff0f441c851e58a9248a28dcc60723c9019e03391b8a0c7037c831488b8bc6222a88ac1952229406e138901a9eab088c7aa473b81c21cea7a3c0911e8d47460cc92a68083010404e51c780ce4a2a8dfc581243946d60c89244a317175c913514581d6462a883c3c1237d430613d91b4a157067c8e34edd894e441a750c03f0135128620084a09c5b09b41194e1f81c61cca398c0690e611cb601b872c9c3b128c8ff47bf834a4aaa3dbc1a502c51ece0cd813e8f2703ac855478d834a3c4a0bbc05302ed18ae31591450f6e1ecc3c687c7011202340478e230f2615dc12588791c3e450438c86cb07361424716478d8f6e1ecc044808f0ae615bc3c681f91c3d1e362b785730f191ece31587b30f8e15bc31587b30f6e1e4c1c98089011a1efc1c680d3048200c41c747bf83f21e3470e47bb8a5218623dbc62b25be03ac8a28ea10f8e1e4c1c980a900a64744305808b011e15bc3df91410f761c64375849f225e0fe421787b69d431e4c3058607011e022404685770ae6430412688791d42450438c86cb0736142476e52df8c561e4c1c992df01820e3296fc79307261ecc96f80a88f1b1e340f787be8f6745143c9808f011215dc2b988790f66450296fc01f071d4b6e1eb828301a9451644885730f8918ae045808f25b618ac2589145093a21328a2c793011e451296ec2d7060918ae31592db0fd11dbe04788351e1a2132315d2db0c56219496d8793228e1b14371808b011e22648af884c8c574b6c305862b09da07143c2462ba5b6123440f8493090e22543b7883525ae18ac78a52db8f26023c04492db0aee1ecc047808d228245a444052db811e022404687cd25b345a43d9c7190d960e623c9c7930aee15d43d947938f261ffc2bc87be8f271e4c96c92db0ae21f1a96dc7b325b315cc2bc88048f274b642bc8803228213cc38a86f923e21e4a96cc7c5228213cc38a86f923e21e3296bc11523d947c60f791f0a4270d9c90951458dd21b248a252d5890610a2969c42925a317347bd52cf8b6e15b2884c02d003607f203dc07b0002003488452cda27e17e22a2c1470a894b2e2d791a10bf54b26070861889b706b426d52c785fe4a92962c30b06ad4b0e1e892c18506167230cd11b0c314afe1eb92bd8356132a91bc1d9246d4aee02c8124a5733bc477c85651db54ade19391a6a56b128c21552b38bca177c2f18c9aa56317bc27d853c9e8f01ac0728f4683a301340e852af8ba20c4c956c50300653c662ed8f190c213dc60f18f70a5570f3c26552a992da07bc4c752a782d2058a952c0f30392073c15382ad2547129c939459b803e0c4480845998b32034c2cd52a184f2086294fc46908da11bc5ef52298bba13c491485f6a53b11c4233882ca48f14a4923529b895a060294cc5c90b8a118294bc167014d4a5627084c6a527061c0718646a52308843d3528f832a4a3621d8130a51702340ec861aa51317c416850e7894a439a943c3950139433e01f80db219d4a1628b92838b9e10ba940c07100de17b42a1527fa34216a293ec73d0bf549ee038806d0b9e172c23052798bbe17e293bc43b10593f761358fdc9fbf08747ef5275a35a4022939c5730c1949c635c8fe11e9a3f940048130a4df13ec28c4ddf8b9e172c22e4dd79bbe375a3a2c08b0e8949b6895862c8a8b09c433d45418a8a172c2a052518bda4942935c5db0c2149a617d81ce87070c3c1c152678dee135a867c09d219e045a88dc013000a446a932c56f0a2d498e19792618c4a18ba92fc4f10a1549761508306a4b301b40359258a243448404e407580ea3ef292bc5eb05a617fa885c1fd1e1315dc3064f058616442a149d04705253bf6038806d080a11726f6cded1d9f033406484ca9bdb49741698f091bda01b473a925f1b76032405d81cf1d26051c0378ed10eb208947824ded9e12497c6f68ecf1b7601b40378e690192))) (q (q (ReplayFast.packedGroup 6 0x116c22e83d309954fde00e802d27ed1f063e086e8a83705ec0be941980a6048a36bc3fb0dad3c6e78d85f8a277177c89d53b78de64edaa0bc5ab282b1c943938722a8270f3c1c6541188161742a07c581234550360aa91dc8e4f1c4c78b87c28d0b1a1492b8726a8171b9c3689014a76f12dc26a534580ae05fa98fca91153a2a5454783811f022a4c46c8115263d1c9e9db86850e4e2a8c5488a9d152a12d49a28a8f07024c148df93990dce2a7c54d86d1214a4e94231832120294d162ba9344a81340645c693fb1791501e7b8940585760b629fbc12327f94fd61c0920ea7df007401693eea78b0d0c28d53c18afe31ba9dbc68526ea2a5a967c3cf07151c2e39e870b0a594b3627d9332a2af05549e247b9822a1e023dac5ed0f711a167b9868515ba1c9c55f8ae9155a1ed45824f6588e623aa3dacaff0702455c25a93050ade4e643748af90d92485c19083968d0b1ed47b28ad28c3b075c30e868504653d963938ab308e22a5456c913315be08c42ed8f6507f216f49fc8ad70b1a4b342b44f658bb611c42fc87370d9e106c08a88e0955f077c8d747b59ee61ed45578f64a26f3e4c46c4aafa7ee11c41fe93692266055411893f516022abc1c08f210dce1ba489b8711259d4cde27d851aa6670d8c9994f6595d6176c7c988e2957315bc9374aa58ade147a3dcc3630a851ed655294050e4e2aec1c08ac10bb612d48df9399157a2ae43da87b90ade4e949378343066a4f0499b8f65276e0b62552c727154950163938ab4a80709dc18254018d921b4a7b5cf6b0bf14ffe8a88396a7fb05ec0bf80e701514fd623893f4a7f70ff479053f58bb64fd29fcc5d509f6460a9fbcaa3152e2a745478a95265b0e0499653f5a27247761fe91dca7e70ce428e51a5a34a17da1a3ca670a9a29aa050c4ad0aea007c05083471f5d4fc65f0847712494fbe09193e4a66f4cdc9f3d3e727814fb6049802927594fae09f82c8a7d313e42bf8568a5f3135497c849ca79f0e049e753e7819609029f2d27f05b64f860ce817aa7bb0b6418293d984ee03a415553d591d611b456753d38126025416e4fe78172030c0e78fe6a78300cc9a8c15f27594ca656e9019159d43ce04990f2a5ab13fc0f452d381a60304155527f82f605fc07381ce9f5f4d441da4f7585b23dd42e84117822e3ebc0da521b8b0249aa8abc381237e2c0a7b1c40509564b52573c381237d2aa624892d28e4f1c9c554833f15ce3d8c56f84ab22ae118c214840515a211b4476515789562c045828aaf27ba0e047968ad09ec72b9c255857521962c12573c33f160212ac5738f7315be2abc1c08f2d10922b42796c4b326523c32573c4ab08c611ac23b8429080a24d2393c33f0e4d2b0e93f921a8f8713e42c691570c251c9e39387c3152a4dd456e47c38e4e2aa49e084b527b22b0c3e18ae7237e0e045569375151d2b9e5558b030702429c9ea47c3895615d43e186f30de21c4c78b8ae70b02184430b85b722ad2b9e8658b0295872a749ba8afe8f8712ac2ba83b509aa118c21484310b9e05ac7b188848e4f2aa49ec84ab0e4e1f0c56c8adb0b022b9c4248ac295cf12dc2358fe924d5212620292d48f87176c25a884915ce1f0c2c091bf24d60e043a687391e5a236a3e1caab07021f0c9ea4ae7951e0e049e94849896a2a7457e933515ea1f0e27d87c28fcf070418247c3a6d244cc2f7918b02ba057c7b893548e4f4f0455493d9095615d41da80a10f862b6c04885db09561c9c9ed851709f6212457347c38aea176c25584b50f861f9c39a8f17271649ac2c0932f15ed1f0e05080910aea1f0c5738516a7a312dc5964aa995d62aa4569535585d648b2573c4ab0b9e13fc27e9355085d2aa619f8ae527c24f642558f7315ce2ba455493dd07024f429f1c1551e414f869ec8ae7279a156450453df87f210a2393c7270e721f9a8d1d1a320114f76202848508514f6e2c3854d0b511f9e2fc84630fcd4f6625591758ade45d29ebc2870a854cbe2ba932ea7ab12d48df939915ed4f069c18575068a4f0428b53d3a37e2a7a9e8cac5279f100425e914309314f362c0927f20114f2e25e8610a7933d2c0fb449f82aa127a9e3c2870b3d4d4e2009352a78b06b40bd46d98db21b9a9e1c15526d14f0618f9350a77f15c48654c03896a300a9dec1ef14114eee13c85b4a77312d49c553b782aa0b8c30a900722bd4ed62f785030ba14ece0f78a12a76312f425a8c16a75f3dc416c53ad85be0b6c1408240941b07bc50653ab8ae243da9d4c4bd181d4e9e19091a8a74b15bc90b53a38bda17429d0c2f505b14e7e25a86e70e9a457c7c8d3151f214e762c6936d1f4e184a9cdcf6b243546a68d49222a7334db47d3938aa40b4814381539783de28029cac32726014e4e0b7825ca7233e4c47246ef8dde1aea9c7c11508354e3627981ef0a190f761c883dd071d4e2e2c685e10c214e261939176a70f17142e3853ca70b0f9c9c1c3c507194e061189130a6ff1bb435d5365a6ca1c0a9bad13305d617ac1699374a6fb07bc50a537b896e1842800c4f10bba40029bcc5ef059d4dde2f48f7aa6eb3dc416553738bda0d8c22b537189263dea9afc5dd26bd48ee18e923aa6df119c2388c0ea6db13e42c68566a6d703dc153536985d60b6a9b3c055014d4d9636a841ea6c7482c28b536183de221a9afc5490bed) (ReplayFast.packedGroup 6 0x15443f2544b820605f29f5c2d527d551262ee8c2aa88f088c1168dd2a5d34ba493550e185da4382a22c4a70c1950aea158b2891e323c423388f108ea23caa21c017004a01ac038834b06f545b68b6879ea883422c5214bc39786119c23a892ea87f11bc49048f1963611bc478543397f6259c2348c32a8572ce423488fea843155c50853f7a7ee119c23a88dea7ef2ac423788dc97872f0c237891e87470e8c3064acf957e2b3c23488ea87d744dc1f54bb18bb6177c61a43eb87d6175c5d853ef897a486a9eec23127b94fb62e68428a7cf4fbc79053dd86fa15b29a8c2d5059d4c062798566a55f0e045c543eb87d644de1f7868487d70fac9a88685038a44cc175830504ee09049ee8a95803a048c88643eb87d62a445518a950bb644da917c363090e0dea8b6d14b25cd44f62f7853e97631a142538c0f22790fae1f58f8115fe0fac6078f8117622b749808aaca27b15ec3064bb187d6303c7c08685094e2fdc5be8bd30702121c1f783df0af60e346cb860c972b1bf48b644898bd212247bd43eb981e48bc95783eb185e2ec46508c5707f60c9c25e84190d9a1b8c24d815522790fae9f3913d02aa0fac9808adc87d72e545c583eb097a126c37386d125ae24429f3cc5f26022ee2957cc0f245e2a845fb8b7d255e05545e983eb07023c84374871122624ef61189132a55f1a140e284a7275a05f400e917aa45f1a1425390cb07de15ea8cec5eb26e144f634284a727ee4eb221ec5e3087a184289cc5e726e13e9e2f184bd080246743084c0f87ca1a12572c0c1099d0fae1fe8401178d0f6e1f583db01a92a3e255842a941f25142378c0e8ebb48bc79046858eba283c3428ae0941f1a145728a8f09564fb4507875d05d644cc7d384052316079c12082772272118c214833306824f9a89ccad515e6176c25a85f90e7e1bdc89e84d69f4f1a14507875d1f4e11ac5634fa795aa2b1c2ef84b3080250cc5794ae388d62b8a572ca0f0eba1a145798ae515aa12d42ed9139156d2b962388ab695c711dc4954ad388d62efa547c75d2841283e342875d151e2bc23dec567245e12723aec75d15ca50fc279942b0eba4d449f68a0f277a2bac97187bd080a12ac2eb854915c617b424191610852046c9574a0f89e61d74507935122664da41188f7102ba4d542ec85ef158a2b4c5758ae3097a16347d38610a87f1d745478ae8a87b17b42e892ad8a024ab2a15c75d15ca13cca15875d287a176c8458a08a87b1d74575543588ce30627fdcffb0a7950c623a88caa7bf12f47c84f1986424f7a74dc46f129d283e3ae8a968db70cdc217443d8db610f23aece9b141e11c423b84630eba3942758c55325d2486a3aed35127da1d7446e85d7095610148b0842902360c848f288e70bda4aba728c47708d6237a580c2b71ca1283e7588e9b1e322c0425a85db0bf23e442de908b141d2c065808f199d623a6c27994310bb612d478c908b0bb622fc5088f930bf2281439c93ab273e0e0450154339f2217e2a18d4331d354ebe1fe8f918e6e1cd43728f171f22126a9a7c4b50bb63daa994c6cf276d44e68d682e305b6055489c51ad8bb646b27bac15522753ac674d8eb108ee2382758cad91d62175c54a9329080a3a6c27982eb226617c49df8f751ee249f42ab93af286149f693e850c9d632b6474d8eb128694ca674d934f265150c62a48a5aa69f2b64758c5db1d614ca674d8c59181a13cc2ef908b14c53ac6279908b140d3a96801934f0e993a6e54786852856175ca1e9329080a50c489993690be207e47b8815d239e09040698277099650fc25a8a1303de3a6c75282231d614ca6a1e8a8f26a250c489993691ee205540ae93550bde2c1425a94410dd64ca2a20c75115fe4e2c57c543f951e2c12a1eca8f15b944ee235913a924f118c8b0846b08ee249aa1dc48322c150e62aa8a60a86f0e049cf5435a8562b045808471286750cc9be8f24a867155c50a542b951e2ba4a159431151e2c1456e936902aa477437386d10f7223aaa18ca8f15413e9e7d38568a85f1aa431c527d8e0249f289cd13923554d369a692e69e4b3c942fd542d8afa15a2a15ca8f157d507e2fa8f259e4a47e2a06c47508ce24a22b8c5711e554fbea0f91a6a0fb08c42b646d988021b6424d46dfa0fa1bea25fc0b70dbe12fa9d7c3630a814dd69d782ca951f4dd454753e58bc6100425e919d0c294f061c09352a6a300b49a84a8f951e2a5a985d30b278231e29dfc1ef140d4cf69268942a63f05540bd4a8fa6ea2a3a0ffc05903fd429e2329356959b4b9c7d38616951f2b3454a8aa3096a2a3c54e838127322a6c853931ea39b16e424d4acd954612b456688d9152a436c54881150f021b34371940d27dd2b365668155095a4efc5518a9f239a2a4c54a8a9d0bc640642c0933c981312d425b8c08a7a3317480c8c34a12712d484952d1896a12dc49351cd896a4f42566d421095a0b6c16f93bf25a2174c8e685e705c608c45518acd0e961c4c54e92e70b1a2a6a973c4f30ad14b4625693e5275a00c4016840f08424b42566d003159a4b9c56451cda39a4eb2a14cf7d0f014fbe9f793ac8db31b6421e542787a248ec1c843e987b20fa2a12d12f284748bc2b350ad80e242b2a10c68515314e061c08396a6030e04193901526021b4c0aa871127020b7aa0fc6e30df5507618c836487a7)) (q (ReplayFast.packedGroup 6 0x9949644e438dfa1b3c28882b7083938f688b83c708ad38e611d86849c67066404980f51fa5188618680490c4137960b581629bbb018c8264dd5807203f406f815928f641026ddc195086e397a6d9c3bf21b136be078806b035641e2450c09504fe0352444c3b9061e0d4a438c39521d5219e269818b20c520f608387b69073029c00f838a8c9f00e43274811831a04c23aac1952191133606480bb24d10d46070807c869f0cfc2bb921680eb018403a834f0be60324037802126aa0b52095c633208101de17182c880eb04ac03a8077019a032426680610ed20d4443387ef0eaa01bc036834f0eef0bec168475580da36cc3aa8e43028e38e23aac143029a39821a8c7691bda12dc3fa82d3069d01d603a87690042005c09183510922219a1a8c0611bda0324037802126aa1fba1a7c06f00da0b3a03bc7690ee201dc6f6412b825620e203ac351107a1d543bb80750256228203ac83d019a0324266876900da49e439f86f700ea36ec1a78e748eab1da4236877686a301843b480751bda0d4441c806f00da1d5417182d08eab1d548d6435180ea0d4406680c9099a36ec6f68769017601bc03688110ee211b47688e75028e3a4c0e782ff25223b8a408c07100da39b477984391dd10d463b4846b0bc63daa030c06106a217cc42b43518ed20d444388477102121c61a888710ed211b43b8435180c20d4442b48718be220e242bc7690fde37b42f487f5105712dc3ec435180c20d442f887d886a301841a8876909661f6a1a8c5f300c20324037802106a246b4171905a902301843af43518fea018640883510ed201842ec8f6a902317c4030876908d61d5623b876486a317c403a434f828e135a103c0df03663fdc820412b9bda01d63b48857096e01d203bc777096e1d92030c5eb00c101d625a882a80c317c406680c900de01b441c807700c2399c266881080c301dc3d387710be201b403580611b6e0894737406190721d543b480cd019201c40358061025604b42f78889099a219c10282071bca01d477440778be21e9c4388769019a0324037806b00ee1dc426688671baa3b540a38ddd05fe3a2a03bc5f10ed2033406580c900e217bc44484cd10ce168c77f4075869e0d4403b807490e31da406680c900e201bc03685ef111213344338e691ce6149c73c486b867e4992433c8a1096e20e2431c4b5275d20b68d085f6902301c40378ec308763b223fdc143028237123ccd18900f91da63cc80c9017601bc0368021002e1fec4358ded1f0220b492b85eb0bfa1da40e788110246045471e886710c638ca433c07100d610ec0a38dae90c701b40358e3b044a36a242fc1eb1e4d217697381eb046209623fdc85d10be1774a2887fb263521062b982a10b691fee42e871310ce0f9c3fd887110be218c27c858d0ace0e04420485d90ce3c042ab949910ba2044438925109f6499494e882d064249de7c591550e6d3c06038806f0a8215f44388f1d05c601bc0368e7d8bde0b42433c867019a032c2cf486790ce5284435949b10be153c6f688712936217c2c3807100da3e0473e92771e015286433949b10be21c4a4fc5dd23ee527639e862927b54a0e2bb92830a39526e03780710a8152662ac855710ce2174a4bc56f292b0cfc90b54938a72519aa2ac0a328a94bb62bc92ec910b15d44424f4783563d1a020c0dd00813a8606d8ea0a89315dca2447b382021eca2cdc31d0b35408613a90209f9f01947e750538312414a938c06524e10116022830b0a12105c19846a38a521a8c9235491a88a1a12a47c29f05320352a46c48d09d9522e07a8ffca913071c1824e6b9c9a378c0a18e6aa90f44cc17582430609521606780d10b3d520e09d8ddea90304ec167547f8b9a0432072c0e50151055e06e8156a8fb172c166547b8cc218ba29bc5370ba144360e2910ca8f30ff420e54778bde150aa24c4ff03e61462978c0bf25e150460c0817d0206465a5e5d3b117963102a05c4ff28e54f56019815f05b54c162f89410a5674acca24525ba8164c1272ed3d515d136fe72e8dbf24b636b2981c5ed260551d6049809505bd51ce2b78518a8e306ac16d42a7817203141534385861e15942948384a8df0b8c78e52af834204fa893c05d0a2d3ee60678fb89c8300b48934e3798164abc6174db98dc6457a6d8cdb91c8236c40a38e36a8db002435f4e5f81f604c26e0c2a104bd36e66e08db9029a397a6e0c1410286370211cc565047151ae18e838aa8d30b3c16581a7027d2b9605e8ae49d9f3b3c8cd4edf850a08626f7c2890b45056e0ad817b0336043239dcdef1dbe3b8c39d8ed09fb73f6c1645255807241026edcddb1b96495474c542b859e4fae08485d0a0b717c49f54ebb80ae416a225c44b088217426edd42b1bb537766ee8ebb045a37526eec223044a3772a33c28704313c6e2ed8f1a883316e420c4bcb896e302a5ddcbbb179551965cf8381188550ae113821b1ba5215e4388857096620f2478c8f12855518e6f38ee104423b2aa30c5f126054afe2558f0f006604642155289a57e132c26281a92511517e480811516552f2e5de84bd17954b469688937097a24a2a2ec943096624d26edceb924aa376a03dc06900f5516e02d8122a8b3129c8655457820a1742a23d4471d7208946ed5455895a440aa29c2d5059551463cc855110bd513e3f7944d8f1e) (q (ReplayFast.packedGroup 6 0x532a26cc5d309b20b546ba44d9838a443420acfb719590d7e2e985d7022a2f7a0dec7970ba6206449985d30bae248c45d8415082e17544ab88d503de2054231810f0c1206f428887030d962afc1af888f0302244404c839c86bf174c2ea8957129a23540f785110e061bdc3b885c50b9206b4a68835f08ae12c426c435f8ba60d7c6ba82d5247e070471c80d4837b174c2ea895711aa07bc3b886091042259c76a81bd1a3120862e985d512ae175c4918e430e4a20842d44ed58c12181c1f18ed529760a940e284ed060a0bc489a4ed58baa175c6b58d3500ba07f4018892b87ce0d2a40cc79708c617142eb85c91256517c462891503de20644908ed5123a0d8c22b84b1124a175c758891e9033175c46281ef10323b5448e481988c62062a2fc92b28be105420b879729be24d2a2fc47112561e5ca2f894f082a105ca6f545f88c6105420b879729c212c4a2f88bd115e3e44804545f88c61e5c20b94e10962105408785d729ca250ca5081c528bd528630483e503025284a718912a9cb1e5c20b841529be24aaa71c09902aa0e748a8849a92571e5c23185d50bae24ac48d8417082a256480494e109623e4449c54e18b8a1724a698456a9bf176c721931aa9bb41bc44448218ba625ac2c08962901b175c410880ca467071427649cfa46603524dac5d7115a273c23a89b4a9b70754132820aa9b341bc03f43a7874e0d2aa6bc37b29ab03ac1d79124a9a70d9c6c44d19898613b24e7c5d3139d0e166928d2d1a3634641c28d26a9a317142e4819f0336116a919c4c12465533e2a68954a99b2f6423b891ca997174c2eb89c0a99311c423a8946a98f04544e04815821e18242eb8814a7af11c423a894a904317142e4806d00e211723cbc797298e4f5c41054c78ba6175ca638bc6a7af17542e993d7022a24ca9ebc557269311d449548218ba6175c4638a3708ea294a3cbc4630baa1e5c410934908ea23342a9854911a6206446753499042118c3cb85d3022a2352410c4630f2e174c410854b0aae15549eb9349103317142e383630a7a172422b83d708ba06a42cb83f310314f5e2e990f3822a257a630c59729152f8e2cb85b49043118c3cb85d50ba6208408a89569043118c3cb84710aa2156441084630f2e11d42a885d506c62542410c5c90b8a118c22b845d035217542e38821079220649eb85d50ba6175c63083ef14f920861f983f118c92066036810f0c12175c06a8815a1e61d5a3cbc5d50b8e17142e985d70b921e5c410881917d220542a8855917c65324a658be69043171c2e285d30bae17242a585570aaa2fc44108825299a2fea3cbc5d50b8e17142e985d70b921e5451e8797148a154c2a48a43147e53361b194cb88ba14f422b81a907ae165c1f980d4a99317542eb836317c5531e2ea85d7177e155c51b545d887210dc6c85339a5a251744a747bd8f7a0e0479485bd26711ef61c087bca34b13e42bf854d234953162bf85a8a987040c3db409f813e097a42ec28b10b90c6e2eb831a863b0c741c854c18bae0b2c16781a72856462c09f5177a2ee4b7a9ebd3d70a7952fe0b49486a97b15dc12f54718aee146275ec4a9068a10a2753d46100653a760d294709baf3a746eb8dcc9d3b3a74110821d1d4d3a7674e82271d7952ee86582d4a973018c0708263016d52de133868ca2470774891526b896a49aa7b6c5df09663db208bc0fb030e045aa5ac4a702c51a1e255868681cb012c07254b380aa45ea36fc3fd09e60c9c28583810dbd52c68fd84a3090252be02d8428a95b10048f754ab8b0215a2a54c5750a3d529e255842ea94b151c2c385e11edd528e04a828329155286304817aa93730a44af846917e15266138820ea8f717341654f578a4e09c47ab47bb87821eea29ac2ff0a69498e01e830d072a498ca37c0d900f93a8e118815505b9086e7518eab1dc2086c7654ea39d4608a410f8eb89d473a8c1118e98a39b12d478b86e3239a1842a28c4a908614fde07a84ec8d4738246ff8e0b0782075418586a294fb29d49fb8a771512151c53f482d905a16ba53ad45114fa29d42a68a7094fb15242a98a7ca8a315442ab855918fd4f2602793c8a7ef4fdc645854f19014fde2a58555192d4d561168080a59300ec82046918512167a0dbc1b70cde1a42957c21905863e5294ec03701354a4607f8130a4ff128c87a52778c76026a103c187028e081a934c4a3291949261318290a08f411c14851ad844a149c30c51a1887211e28c4c30f07720d528bfc037208143ae7e69132a1931a4c70f4655830e195409750b1809e07f40fb905b8aee145a826c0ed0336073a798c1a91e613fde93f819b02f53f4e08392ae9ecb01340914c6198c22f8c2388c80879b0f3418b83648e1b1494924867d0e1a156a377d12d06aa080600680130401164637785909e030f0c26a45958786165277fc57304b13ba62c484b90c213b8e14585ae9dab17748584ea581c217a6149807c890b17a42428f7a91b7045446d4ae9842a07da55ac46b1d49237655a88e308e2237255fcabf1eca2ba255ac47708ea2ad2567d3f7159d3b462c08b9523f11a1e7878428846714e41bd41db83b61a1c119485d89e61c04388885d0a193a4e2c0946f060a0a2c8d14e8ba2de159a73cc3a522fd39d623392769ce701b416d8107006539b624b8e7e9cd314a42928eea9cc3) (ReplayFast.packedGroup 6 0x14941118fdd0cfa1a9c2f485651eab3d747064daf86de382a2f4c5a7044651d413290d1078638447aa800503b238041408daf0bd2369a151c5251ea60a8a7f9c2bd1c093d4e000800b216538c60c98df708a63f4a6b7cdf7233e19ea1f6c3c11c2a437491883ed220135567098d31843e42046fe4d2f8a520c2c1e0835a836f42740c481b69a5b093c75d4d1ba0e61182687c8ab116211c445d444788ea11dc5eb443f888e10fc2e84cdf829e052471a4cd996562d4c2388b7099af052c0a881531c61335606f8ff2957f237455f4cd18be2116a666c8a7022a261a665c4010931220e0a3813482b70c2c8b5415982b2056c150837922e105660ac82a11106175c7b285d305aa42049758d7107de4b7469a492b830e10e409a488382b60a848b8415b8ba60a8416a815a8c4305c4538415b87de18840ad81590bae0a84a0c92eb25ba508a438c2b719dd18860ad803b0ba60a8416a8cd501b235d4115946f24ee18ba1eecda51b2614a46a84235887206f20adc62110e2090c87185d50bae056c02e892a82b71884438824321c608d4666815b07ba33720adc5b319c6090c2e38ce119a217548ef85c505361594665872119b614f4291888307c2056a665cce3033206740cf8ccb19ae337c307849718b133361508159046a21c466c80d9199a476a66cc5d30bae0b548cb92eb02a2050c6b894471a05333631082a1199a33562e982d519a933361c9862110e2090c87185d305420e3c666839505aa35aa666c5d305aa35ba538c05302490e9e02b85d50bae0e9a11ac29b054208d406f80d91a2e403c66643a786220e9a438c2a10709190e01c945b19d11886150824f070b174c9a3423580c6171c2e2829b054216942d98621046a345c6918d2d201e090c01e8ccd21c6346c13786431a520f9c1b6838f0a7a349c8e983950709190e2d98d2d04de333469184630b6634b42ea85d707ce0f841c7944302b6349c0c183bd072a3d4a11ac6210b66171c2e2829b054208d429f853d00de0f1c0ad83e706ba0db43218d391b0a403c0a9872d19b1190e0c18063007a190c122824f1a62351469f826f226a054c69e926d2081190e2e9864303ba444402c838f05aa4bac6b78cd5029a199601e88708c8734fc66781530e5908d6031829b0c8601bc8e9821923ae00c40e98d310b663514137808d07ce0f841c7815b1a7a060c2b283bd0469190e31085b30c8619940118017222119962d986210c86090c1f08dd102b5190e2ea85d71a8635146978d390a4a08945388a3f07ce0c9c51646218b6617542e385c505360f9c1b3853d0716086497e8d431a8a34ec6978273044a1eea1c5c5d50bae007484342a384e60894321415b8baa0a8c2b986b71f9a02448f041598ba60a8416a8021004e056435b815b020618242eb82a305420e2c090817d048a0b7a1c5c3e3039d0566068815b0202340c0818d0f031a17548848d35242a018c07c802f0036008401385d728ba06ac8608d730242343c04586090baa175c0be8245014635541a5838b03ae35ac6b78621092e19940ac545d8b8a0b320add2150542174c16a92eb0baa442469a815b284735c415085d305aa35d41159423028605346818d1f288f066c7f754238baa233428483731ad54bae2e982d519dd056e90a85d52212008401386090ba61724151829b05420f8406a815b05aa35d469a8cef0456054445252dd89b206f290ac01b05460a8490a44d98baa174c26c835f08ce319c0f78a6c89b317542e985d708ca11ac26c4d95947a29dc6a9c4671495341e6838d8f19e651740de4d4d9a9a14942938d949a9b354c2918d4ca42b3ce48b851b985aa3e628b8c5d305aa32da89ac3a50711438e018801f2371004600883529baf372c7558ecb043a379a6e5cdd7044a087c6e54dd79d3208ac6e94dd185be068c16c49bb916a04544dd4dc9a88e518a6e3c21f044a373a655cdd71ba232ac6e38dd71ba232ac6e450cb84320b426e8cdd7045208ac10f8dd09b8f088c6e3482f80b60404091481386ce145a407c80f08ce11c4417480f901e11ac409506d867e212276ac4a3091a45c2751c091012a438a74bc48d256912661c09423093138e62bc8f2a996717ac2fe4cab844a08b41158e96939f37f42848e088e631cc483691b4936b15d428b48218ae6432a40cd2dd04b520562bb834925d5203612e80e9014d1e5e2ea8f0885cf17541734771864e488a34fd081060d1906832853e8c7303ec09944d997d207bc522441583de26021cec39d242a1442173c24f03f10a5635986dc837b1e5c0de814f1a56118c0de8797052a11d4406847702a2053c40a810f0c0e0b9c7db908301da38e41af84d9136a53444e781c901a61054a47825e882b1754954435f8baa175c5eb81ef14750b9e0de81510f2e331214ac151029e051408785d50ba6175c3b88819022a0d7c5228be903de044c41082e703820a546ba82ff082a32ec65781f900ba07f401881df241a0d2a20acf392106014469c42e78c1210540c042958642175c2e985d517d229140f78e39196e32bc17d82ff19720a540b3903319563a8c6594295996a099c2ea85d70ba62fa452281ef195e07e43048607194a096c06e81df013607f431c8641003e1a7c3498bf71f5e2f4c173829515ce2df271cd0831a8520862e982d51a06347c8268cb69033043c26c4771822a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac6fd8df7231a384438f83bb08660f3470642e981a20eec706831707210b8607180e11bf614d46d341e58306069c0d181ab1bee46349468e1083a709a4a7040ef833606646fb8fc31bf1021686881e501de382c170808481df384c0e98e151bee01940679215043203bc2f785331c06169c7028e1504d214d46fd80e305d2060c0688cc90576381c2e88e1f0d1644ac18e40858a6a37ec0e98e151bee02140778e0301c63f24a6541e583a638546fb8da703ca0d6444141e39e9a18cc04041d39bee0ba406781e30e36524c70582e11b4e051c6fd8199033e06748c68e111c0e074c3aa42e19bee14d46fd814906f2383a0f1c0bd003a3ce417083591bed074e32b865f1fda1af47e881d303c638b47004fd18432524c2908e0b077e164a441cdfb033a381c0cf8e11033237e417482e10e3638547e190950cb90b866fd819d0332078c17043599b4e051c17b8882810b02f404242e9a5d6033c7e88da705d207940a38e151bf63f640cc819f03ba47248c68e1129261484705875508760efc32f86bd06b13f467e880bd042a04a470980ef1c0608a485c8dfc9fa302f4067808504310ba67098cc92086384470282c105760b0c6fb8e0705d237ec0cc8df9231a3f0c32b865d0cc21a948da92431c1a509c70a471b819e086470994931c1614840c180bd1fa240848218e11077e43446fb843b0e35410e0d481ab033e37dc1748dfaa043384c79c8377009e4cdc4e788cc9fa3524c70580cf0432384c7078521017a40847e88e110352067c6fb8dfb05d210e44958f390cbe014435e92c51c113f46a498e0b077e10d47e888c7027a37da810ce0f034e06ac6fb84591c2210dc4634fd99bfa08ac7094fd1886e060c067821929261484705871b826a197c35e85928547383c8cf8153033637ea0f2ce13054637ec0cd919f03ca3812151c1531c0a383c0f2c43f054637fc0f292a4887f0f0479a42a38a4a08941398183087e37dc0cd8dfb01be0a8a21fc273028e37ec0cf819d1c22381c1078679207640820f2c1471bf6067c70883c31c0a04a48cf8e1303ca10fc38d8fe10b263cd61b68e0a8b2710ec1ac443f833a381c13a819f1c22183c1e180bd019e07942c985a50b4e3cd470141e581a2033c66485210a4608649578e0b03ca10fc8604fc9830609d41e08fc9087638440d28df9231a022c7e74fc9a4e23f44046800d801a38041ad852123ad220e70982e99b4e037c703818305d238547e48883045637f48e994e50a42382ca718e11034a37e48c68fd723aa197c7a68e090d7a18cc820800706aa0ee48c848839b4e037c0c18fd91bfa00ec82180791bf218b40d28fc51c22220c21d84371c160db47074fd985d238546d380df1c0e539470594e30102384431681a51f8a3f5c6fc4fc985d238546d380df1c0e060c06880cf1c06099c1168fd90d260a5c2d2859e85d3369c06f8e07030642bc7e48df9034a3844307946d05d2380aa36cda701be3f246fc81a51c220f0c8578e070306032406180631992539c1158dfd1c0a0774a7191d30586382c29985d102160c4c704903f23aa51b431654e79c0e384406f81831fb24256352902085d3037c116909505d1539606785392391538e06f8183017a033c21d83bf00f609d4133826d1c2a380c70085b329bf090c1554fc9a15e369ca6f8e0b07823f2218ec31d1c19537e07f94dea9c3169c14b54df8306369c8ea924b86ce38227e4c0ff0116060c7e450af84ea0bdc70345e980e251d406a9193050a09ec7008dff1c0602340ec90af01c217a492551878356461a87dd47521f6532e8598e06a977078c86880eea1f7099c13a8e031c2a03dc1e5906481df03bc13c82191e7237dc0288e090a4214d46fd83791c1e05241b78e0b087224ac7a792c49e7703cc8444675850e0f542ce455b858a0c0a29ac53506de382c33a8e1328ea01ac1bc8e0f06ea38241858e0521063cec4e7801d058237dc21c90fb0432519c13c8e150ab6380a87dc217266e445c22c8a4a8a6b381487d8df706de382c33a90b31c0e384ca3a80ed00d6420c79d83751bfa273c00e82291c0609e429a8379222e086470a8e0f08b2384495884390c1e308a87dd0d10ce91c367d2867d0d7a10e496246759bfe384c07690fb1c2a19d470190811e7237f4028821f06de1a8a33ac6751c16384c2d3822321060dac6fe89cf0e1943ee6ff90fb1c0636bc33ace1304460de470783751c120c2c293826501da3ce484180351bfa273c0ea8674a1f709f4076917121f5156e2d3855aa15f51d429385251c1642bc70a54a18b4e384aa31c4cf1c21370e0c9806500163f947f88677001e0842005c0090016370aa2fc26104f237fc0ec945d8422196c9205443830e0624a11cdf7058a381aa0ec06b01de03529bfc18904ce1afa9a3c08d04da3f927d8cfb1041d461e1e5929486270c4c8c352eb9c0a4a961608df6a4db06a409f524786aa48c62938e12a42b07746fe9215010947866fe8e0304ae478290ac1e503c607ac0778e0304ae0dac709851b139e47861148a0aa3b70674952517185fe3812871c3d1071943461608e048ab7148c4e7916b26fe156a860c5cd19921484291941d1c1542ce15d8e04a0e741cc07190831bf541ce70985a704e6421c839868f052d421e1118e12a0e714a41e08fe10cee0d540099246a01f132470445e9815a) (ReplayFast.packedGroup 6 0x3e416b8e070eaa1a84889420185c21c7c6fb81950002382c21d80b5044207669188133a25a08041ad40b78002382c38f8df700ca02d4045818d03b2380c22182e10a4202dc82a8e10816f04cc703802703b2008422180b70e3e0554a3f80011c1611341dc8e0d07da150a226c08b016e37fc38f8df7031a076470182e10886148405a90870e9104ce0ec81331c0507660ec8e150042009c042827d1eaa41840ec8e150e3e37dc0c6808b0002382c03280b5076e0f441eb864d1c1a384435e844c8887076470a871f1bee063404580011c16019405a8e0305c2151432686bd08860f441eb8e0d1c221136187843b06a5110e04281d91c2a380c2218027004211322a2ce030886076470a8021004e02141db844d8d120352099c44305c202dc6ff81330e3e37dc0108027010a0edc06a80f101ea369c38e8dfa88870b840ec8e150002382c01780d30512381c7e4813283b3076470182e10885076622680d30002382c05b8dff0a521c7c6fb808504ee38040ec945f0dde10cc21c8e110a5f4a54707444d8002382c05b8dff0a521c7c6fb80f90042009c042844301ae03541e483c51c221cc470644438002382c1e0871f1bee063405a808b00ca193435e864b1f5202dc6ff8529042109ae325864d1f521af4108d0d5042107560008e0b0e3e37dc07c8021004e021406b80d507920f1470891151c1902de01680b703aa0b849508e0283ab05540ea826b050a04cc703426b816e09aa0eac0011c161c7c0108027010a0edc1e083bf1c2a384414380d5021a103457240b7816e384a099c71f1bee022c0c680f9016a0194817866121c902de0aa80010e3e37dc0108027010a04cc1438f55016e0edc06a80f5110603c46fd862d1b4e3f147eb40b78e3e00040aa8133050e3d546fb818d0116382c03280b501f2021405b8f4d0eaa4904708843307ae133a099d47f0a7a173c0864005828e37ea000c3c70e3e04cc7a6863306de369c0028dff0002380c0ea919f06d23f4470441d585c24d547094001805a021400082790a8900161b78da702663d34319865d1f5202d40f280051c0602c40004005816a0754002807c83cb08841ac8005800a0822099c71f1bee00bc0428cc90cb6381c0f280b3032a061c0c680011c2237ec6fc8e030a6a042c6d3844d1bfe088409983650a5e03d42f48e1482671c7c6fb80f90866110c8cf8132889b0a1422641e58e3e37dc07c81e48cb71c7c6fb80f90326079609781e51b4e0db48cf4371844a3d4c3a441e58a6a0dc40f28dfa80031c7c6fb80f9000209f413c827b04ee38546ff8e071c020db47098525246e3ea41b7865d1b4e467c87f412b8cb648da000c71f1bee02d407c8021004e021406a941d01ae03cc6d38dfb028e061c0978fcf1e9a0004095444d804e008404280d50e3e37dc0168cc9032a061c0c68e111bf637e4226853b043115162a28e150a7208627e8d10f1c253f0e1168e1285270a4c88745e98bd2384a698cfc31c251c7e698871e9f930ee41c88e0c9f87021411182251c0650746d34f57a3fe38327aac021004e021406b8ffc9c5b0fa41c44d31820e4c4a495c3c1077a3d54705453b8a6614ec2e8488381ea03dc0788dfb1c06369c0a3935484d700b410c40b5816a09ac70a8275299509ae07c826b07aa0f5c1e88e0b1c2238344418df708761d547a78888910702d408382c505b509ae13080b5005a332413582190a6f14c429b426b805e02d413080f9010a0424085840d1bee0e446fc8e0d0b46148429c8e0b0e62518a05ac2610042009c01680851bfe09cc132826b1c2a380c70080b504821adc2cf40b59bfe09cc70a83d11c1a0f54705830f07ae38441358e0104e2381c05a80f905ae37e48da86631fc2491a408c195032e37dc38fcff31c0d1c6e042813e8ddf09cc21d852928b915161e083bd1c16383404b872086b308841a8431d84fa3ff2174c0df02a64102151c67d1f7e1af43168355000e01fa11cc26f047108367d4923683cb052470741d5844a384a077c3771c2642dc7044085810a37fc0778da71c260a8c7018d3101de369c29a8dfb063a383c0f2865f03aa37dc6d78149125507561518e0301de369c1748e13010a37fc0d390811c0e37f413881d5041a082a18ec0ef06f2369a174c67d03cb1af470980ef1b4e02146ff837906de0dd47078e0b1c12149c96284350872079470842a39c2603bc6d385351bf602146ff818304460994071837906de0dd47078e0b1c12149c18586ef063a0efc33e8e110d7a06a41ab84391bed08362938dae83cb06a46fb40ef9c2602146ff822503ca037c6fd819b033206746fb8df91c0e0834077901b1e9a0014319807e841b02146ff82e903ca037c6fd819b1bee067c708819d1c0e08342a28e0a841b0894293843b1eae004c10641e585d202146ff822503060a8c70585270dde09c4703835903c607921acc19d034e37ec0a38df685473d74706808f010a37fc11283591c220ba41b68e0f054602043168ff51f8a019c70381a7034637dc6fc8437231a2042174c0851bfe089405883591c220efc70582e90c5a02042a2c36d05450d660428dff030606a40d5819f1bee0d64703431d816a02146ff8527041d0ba67df80b5010a37fc1748521041d0ba67e280b1010a37fc0c1831d1c0e0ba470881a9033e37dc1acc5451bf50c760ce81a70346)) (q (ReplayFast.packedGroup 6 0xd6c6ff8dfd1c0a419413c81dd05860b041db8137062638241b08e0b1e0a08449638dfa81df110c70a94750446369c042844d03aa37fc2a0827301de3f3406a8e01025609ec7ee8e070cf23efc81d862d010204cc6fb919f032610fc1b841d5889a110c70a9475010a41941db83611c160f141e490fb1c1a38441118da7061e45ac35c903b011e0a8c30f8137058a0752226d475010a14046ff826b04f2474c6fe85450a5e11322a2c2231b4e434409b45359f2a0862297c2231b4e00ec1db911d00fa383431683cf0d6638442c992ea8a03110c70a94750446369c042827301de3f3406a8e01025609ec7ee8e070cf23efc81d862d0a02382c1e086188a03088c6d3808100fa00f40998e0906d2467a077c27328ea088c6d3808501a60edc0778619089b1c8470540ef81de1aec7d4820e888751d4226435b8446369c112822b1bfe474c6fe4005a58e0012111c2230a02380a111c0f1088614841b78e0b06b63854709947500d6000404283cb06ea0354704828705060c2c6ff8e0106f2088c7ee8e0f0cfa1c3435e8df721ae0d5a221c0f106de382c70984431bfe149c1ad8e1528ea01ac00080850a02380c11183cb06ea035470482831c020de47ee8e0f0cfa1c3435e8df721ae4b12280c35b1c2a51d4035844d810a01ea028c0511e71110e1ad8e1528ce00747fc43ed809e40c21adce1306b6148c6d7435b9c260dbc1ba835b1bfe0fb46fe821f0d450fb61b78e0b07820dd4704830b06aa1aec7d4835b1bfe03c4035808520e6380c1f68e011aaa3f721f6cfcd04ee090c1f082aa86b70fb43b6836f1c160f041ba8e0906160d5435e80f100d251d429a8dfb010a475c700826f288619341708e0320ca09e48e983e104320d6ca2482aa87db0dbc2be947500d600042a083ed009e077401985010bde14f21f6c57d06de150470583c11c260dd4704830b06aa3f8407880690a6a37ec03580851bfa4cdc1ad94bb1142380c1f082e10b4e08a43d2944304d23f921adce1306ea273c6fe836f1c160f04704830b06aa1ad47f680f128ea021470091e103ae41941e282391c190c76000871a854706540cb942284d7021407b90648423051c975420d8076035c174807d1bf6089c0798e0283cb09947fa867703c908066fb81931add075681e8e06826f04dc6fb947505c2380c042807302561c8470580df1bf6035c0ea90ed039e3fbc708845908761d9478f41d585c2380c06f91711bf504de06f8dfb05c2380c042919f22e23fba095cda705c2380c0588001010a09f413c82771c2a37fc7008525044a3f7433e86bd0256382c8b5910705460c2c2198e09027e0dcc8cf412b9b4e0b8470182791bfe089413e8e150a4a09dc7008fdd0cf240ec13d8e07025604ce0008085027e114c9218e108257037c6fd82e11c0602146fb8e0505fe04ac7f7919e82570b8470182791bfe089413e8e150a4a09dc7008fdd1f7e18b433c8f4d015a04bc001807e81df021406b947505c2380c18e8e150e42035470583c522d60c3c70640b7831646f205ad47500e20214716407b81ee0c72005cdfb1b4e051c05880b30016134427086550372383c001800d8cda3fd4174400b876e02142654001805e0004705800b076e3f22005c0b71bf21c7c6fb80b501f20084013808500163844077812b001a385410083d701aa03d484680f11bf6380c6d38147252500360058e11025602dc6fc8021001a4234701400d8002382c03d8dff0a52002c708812b001a03bc38f8df7016a008401390870266061c88b8dfa825703bc03d8dff0002382c38f8df7016a04dc0958e150a52370c703827b0502380c70090871fba19f435e91c11a5e403c706413781de01ec6ff80011c161c7c6fb80f9015a0b84701827d04ee04dc70a8e010cba14a4106412b81de1c7c6fb80b501f20a241418e071c02064c83840ef801638440008e0b0e3e37dc04284330872383c077800d01a64a52077c0011c161c7c6fb84391c1e10cc0058e110042009c07781871bf6445c06990aa81df0004705807b1bfe03bc70a820124621c7c6fb80b500ca3f9433b8fe100f637fc00082111c1503be03d8dff0002382c38f8df700ca02d4294826b00163844017808f1e92383203dc00b1c2201ec13f8e01011a02d413c8e0305c21c7c6fb82851c0e064c06980f9010a1b047f8407b8016384400680011c161c7c6fb8021004e021488b83c91bf603540c380f11b4e051c03d8433087214ba03dc0011c1602d403d400d8042009c04280d720f1002e0058dff001a0a1438f8df7032a0004705843b016e37e405a80f901de3fc404682d71c0103be01680ee801b002c6ff802d001a0b84701827901df07542908218801b381c00680011c1603e438f8df7032a10ec05a8ff1040238547cc860f107d00360008e0b01f21c7c6fb87550cbe1af432c800b1bfe065421d8065016a03bc7f89347001903be05b8df9021633241708e0304f24abc29081d4801703bc70180011c160d6c70a852902561c7c6fb8195087602d407c81d500163fc2095c0011c161c7c6fb80f904ee3804095875486b703bc701871f1bee06540008e0b087602d407c827d1eaa3fc4100c02f011e3d5a077c71f1bee06540008e0b0876019405a80f905c208046d385351bf60d6c323864d02921af40778e0e86b7023470080b71bf20004705871f1bee) (ReplayFast.packedGroup 6 0x1a861ab85051eee48e2346c33d295119f62c092e687db090c1f6467b877e134c21a8353052a11e2058c6b50c5e0d4c05890408cf308ac284807f24c20cc2006c00d10cd193e07e864e8cef0eec8cc465d80b201540bf465ba232222232ac6491bde0b62323c10302c5188e081861f8332058a30cc0e70bd3014c053459393f2128c25489b313ba0e044f1846309063cb44e84545979631ea297c15b0782188a21ec5e326f610f444587510282499a18fc31f071d14a637e8697244a143210ec5291db23acc10e8df48a53371c6ec822b1d3d14069b4913305d6041c8eb82d0899b0c9c285444f89f64f12221c1ef14c510fe2ed8c43087e176c56f8b4913ba0bac0e29152887f176c2ee8c530bbe303462e8a63087e110c5ea91fb021e11349798c4a889b13ec8c544438bb611d44a1443f8bb6298c2ac85dd18a6177c60685b70bf61cdc37e86cf23e2312c27d918b17aa106c08a8942883716e420d43d186c6493a1e7c57904bd0dc67b88e7c86b70d8c243845886af00bc00f811c863b04544df42c3a53e0b0c23a847717790c4ea6494cc85c3025c1e791b085874a7c60b929f08e62f1a151c4b3186909fe60284b7187509ae61f8c0918b90846108894d1246119449942239cd6088c71a81511b6d088e0a581451b590846108940d12310846238928a841b240c48384711221082e73d8df302863962100c2690d190796150830083b30e048a1849c83ab0e049ff94ac80f301bc03c41d3867651420dcc5770a3904de20093de82670c841be94548257119c9ab40b58b8a1832042c3211ce9002e2bc86848013172c1654007851246ca002c0e900aa02a479580a48007040c6f24001800237dc1118da7010a37ec0a380070006035c0028e0304c6099c7008e071c264d5416b862d20ba37e2003c00301ea001c00180091c1a002c70580bf016900260008df704460eec004400b800237dc0018223077e03d4004c00b1c21001e0038dff21660022042c0f50005001e0008df70006088c6d38007010a000c06b812b1c06411c042800301ae088c0408da6825702140008df70006035c1118da701e637ec0c3867a810b000c06080bf017234c2004ce07010a00240008df70006088c6d380f5204a37ea042c00301ae088c6d3806301ea03dc6fd90531c0501e60ee8312800f051c003402589160b52002c0f70005000600180f70446369c70190d11bfe0794336831d0002382c2298e110892383c1118da70006035c07a8dfb02a6062c26981b88003380c8688dff04ca088c6d38221063a10cc000862d0d663efc918820b00260d5a000c2231b4e380c8688dff04420c74219800301ae02ec05c8001199217c40028e11089e1114707820d00fa37f401e8f4b06263822002c2650446369c1108003077e00140c5800781ea37ea002c00301ae0762001c0250006382c0388005025637fc13282231b4e0b840318085078e01e4709947501aa0a0c700808d02663f947fa8006826701e40018e0b00e20f1c042947501aa0a247038197031e38447188df880f33854002812b1bfe088c6d3822105c20794709868f03a500960018e0b00e200140958dff04ca088c6d3822105c202141db8025026608048cf8e072326380409b8e1506ce382401e80790c5a384c7df85251fb904de09b8e11000a04ac6ff826505c2088c6d38221004a04cc1008e070006382c038947521b904de002812b1bfe099417082231b4e088401281330402381c0018e0b00e202141e183bb1c2a38341448fd48267000c79a40258006382c03882231b4e00140958dff04420004042813f08a638441e183bb1c2a38347098fd5050638047d28fbf0c5a001e887924a8007000404280070166000a003c2231b4e0014170812b1bfe099411081328007000c86b800300da00941dc80071c190096002812b1bfe09941118da704420b840ec4007810a3f54002812b1bfe09941118da704420b843dd8e151c260a0c2938e011fba19f47df86bd0c5a0d5c0038358800700140958dff04ca088c6d3822105c237dc70280250a4204dc70a94750c320efc708800b09ca07540018e07099a4372001c221293219e47df8f4d0c5a48d4001835883ab10cc84d41378446369c002812b1bfe099411082e10f750096002812b1bfe09941118da704420b840128e150a520f043b68748804b37dc002812b1bfe09941118da704420b840428e130a4e1db473087430e823834708800b004a38047ee8fbf0c5a0204887919f06e63822012d4a3258600941f392ce826748c430c412b825600141118da71f860a1c70a94a104c209fc70082851c0e034c1708133209e023417082231b4e018c04286bf26fe065c6fd8e1109ca132a099c28712563852095c06f010a3f5470681330256382a099c06f010a0f1c099412b80de02140958e11079204cea3a80d4825701bc70980050446369c042947501aa0f2c70a852304d220443a140059c06001470940ef84ee537a002c2231b4e51d4002852106b603bc6ff826b23a615146fe803b078e382c2918e1500fa0f441eb862d1c1a384435988891c0a10ec95240ef800a51d404285250a4e3854705827d215900161118da701de01bc6ff82250f3a088c6d380ef00de37fc112806d0bde0b3c0368df70196088c6d38085199200143ac40efa8ea088c6d38001010a332407782250456))) (q (q (ReplayFast.packedGroup 6 0x4e2498b4071866e1d0a037c61902e2047409081051f2d01b617e91da80d703cc9704061842a44f2012c101027d008e9f5813e802f005c01282d30fa10086185832c802f0184035802500de01b400b82ff00e1005e01180170f2a128c01287a700d6032c05d83ef0f460aac3cb879b0f42154c74987ac802f01d401080170822048a03ac0230eb20094030807524b207143f7407580d60094037806d05f20b440358061004617143bd8025019602ec253910d0efa1f4c306407185fa0b22035c0230f4e01ac030802509d60afc3f0406b8eb201c4035837b064201d43b4833f0f3647943f5879c8ed31d64012806d00d6008400b81230ef61e540e284751b6101d63b4807508ee383c3bb47ef80461dea3f5c5ef0fc11dde2f8802500e201bc03687eb08ba1ddc6d347eb80da01ac0108017024636c23f2c4b1139d008e011806180c21f86012806f00da0bac16847d988d63db23e9c2530555008e1f78022819333a4306402381921f4c037806b0046005c0fb80cb01760aac65540c9804a032401094b526d11f4e01287d100de01b403587d30fb218342e282d105f232aa3edc1470282329a3ecc0250fb2091c89947d98fa601bc0358caa8fa7005c011911122151f46037802500da0bac164478f851620b2249c4931f191df601280bb002e443495190e701511d7e2bb831a8e1712cc26a43cf81460f3a2d0c57728b103360569040810b3ecc6d74077884a516a012c077004a032c05d806f00d61e3c1568dc880ef01dc3f285a10fea033400b802303fa525c92893a50fa602143ec45a1804a01bc0358dd70f1d01de29080cd0be6513c012807700e201bc7bb407780da009403780770b411816278870a8b4315f42d080cd1e3a1fd22d0c521289a03363f780250c0a215c2ff40258fea03342d09047004a1f622d0cecf00e903363af87d105aa169406680cb00e201bc89c84930fca16842c38efb1da6149c783475f8fa2118c3ed87d90ebe1df23edc07100da466c6ef84b10fb612243f747dba5024cd43f2475f8fa21d7c41587ee8ebf129c89c875f0fca11a43e98aa90fc2529425e87da8fa31fac1f787d0905711bc3af47d18fd620ac3f787d10ed120ae3b48f81105637b23e8c3e70fa2176c82787d308e217e47b58737096212dc3ec919b24f60dcc94092650fca1f842a49388a09f176c8278f6b096212dc3ec84832335413e23b875ea08f10cc03a504380b64d1281ec575068a12a4942503b82164ff2218c4ab086140962e585cd09223da2810c4ff03ba14624e9c9d3138e12f44f1501b81264b92807c4a3081d3866044808f1c313ff66428c4717ce4fec5d04ff987024e527f9c48d094610c2753d3051d4d084616182109fe3319c6478c8b190e46fc6244fef8afe2a1a7f1c06907823f8a7eec4170cf53f3e20b804706611c762ef871c8a6711c45214531809e3ce405f91c906ea07742998531216114ce299804f1e7202fc7e791c88a67013c79c80bf23920dd40ee853321613f6619f81fc9fa3119c2388a489f9f077495881fc893313e42bf849888371b3c20d4f118bba46920f1cf1118ee30cc2328bfa8263052c0f181309f93119ca1f4fc3812a4b6a7e0c4371b5d3ea69d48c689f4b3e944c0854912f53e962a5855713e13dde77c8e691d950c7618e88b89eaf2ffc2398c7a9eab3d3c6d74883811a098c7f24811910620427a9d0d9007a536274fc5771d3e51249054f49864e4d9426642bf860e0afc1824ebd9d7a173c44246158bc212d430a4f3588e23e0a796c483024136a60a48da89e57024412b4e9f9d3e145a77fd30713853bf62e78ed98276043274fd15903ea147a73dd44926c539e673c866c897f022c24b83bb097d39e632c8dae9cd717c47e08f989cc310143c14e59a7ee07242764e45a98e22ea71ac5870b5138c678b86129c5b39143fd8e629c2b31dc2398bfa9c2709c41368eb49c230b5429a4e0f80c23bf2706c37306ce377a705c5df0bb63032704cbcb18bd36de0c28db6914303d445047658bc21d922c9c4ab0b251a8e0c286a2801b00f40064e078bc64dea702c0dd249133560c38cd49c070234a5c43eb8a0e0faa0abc18f02ad380611091ba87070ee41c14dff848a4f620fdc24903f519d629c86748db712a436d4dfd81b245fa6fdc2a11dfd37e601b946e9bef0f1473c4dbb828a36ea6d9c4351b6537ce241915a9b8f17cc6e34dc18ae6370230cc1710c31188e0b286229bcb1014a584dd987ae4a226eac0e1223d371e2ed92b295530cfc5544dc381ce4a5a6dbc0db036936be0c69290800b093c002406580ca064c3254dad8346464a6d3c5cd059d35be08d811925593556193847122ed34c62b9831a9a5f38e43424cc98432474c27f851889b7136c8a946ef89f6493c29e82870ddd328e10a81e8977b4c9416d4b95821e4c7a572c5871e39298e1b185ed080a115a4e7c4a7246524ae2f58f7a923315e430648a18796001a441c883192e163464e48838b02161c64948119936328c2bf8ca08f4b17b422e476589f21634296475d87de12523aacbc908ea24d23a4c581172a488a3a1c4a908511d0627d93a28e6303cc0e74535859a0b3c14285348e433a2473381471ba51c7e1c0875d0acd14be034852e8e3b11aca0f471b801214fa386c46b24f11bbe1eb859e8d83061c0da46bb829e4312351c14d1ba9) (ReplayFast.packedGroup 6 0x11c4a1850d7a8ea42b486b4e0d8ade51d428f8519068638cc09d8e0c946f43ec51b846b177d43ee23884671822154452450eb83560f4a86fc4ff043200226f1d1c923ae474c86f4bd984f209625dfcbd90aa228ea51bcbc10aa228da0e6c0ab0ade485c2f78ab921ca13eca4b94750baa17cc0e68de305aa4fe45df904f092a084403c94570212131411193391de5378e2b7921706860f8455c83f30fc20bcc0dd915321d90736055856f242e17bc55c90e5292e17cc09090eb05aa07345df8495042226bc6f184c525a23bca875c0ab09f643ac2b783e107e61f8417990fb108242c685882daa1f715bc90b8343157243b68189132a1d717bc2cb82170a7d43961b58531249d43865f0846b17913a36080811d00b23a3286fc0bf21bb4d9c12d50d7a1ae499402e90dd05a1435e2b790d69d1b51d428f851906930d247194de39bc639340a68e8ca1bb15bc8109467108207da86bc4ff05a2519c8e985b4a1ab172c60c496f85aa048472689bb0aa225ba0f2c8411142079260cc2cf18320b32868c279255d30668108ede977f13ec2f785d528ea4fe4a30807918324d425decbbd26922efa48ed0d1178211bc48e50d188ea119c49650c18a620dea7d2c94508e2246a4bcc3330fe902ae05589791f4a02ac4bc85490aae2882859c471147d3e965aa8551143d25e64bc83ef05d64da489989791f4a0a0c858c3cb0b660fcc78383049f4b25e44208685015625e4420898f0be63e927d4cfa918713e66241840524262122630c3130aa2152422388cc97c706ec18147e1a8ea0a945f180d481573e642f7897905d64da489980ab07ea0f8c8598f7105a23f4c09e87e1200a42ba055cf9912f202ac899936905d617bc1f98f7105a21a147e9813d1e7a42c2055c2eb28ea21048a98c6107e606ec05550b785e20c12859d4751082165c06a82f3037e454a858c3e128ea3b3a1b8c2eb0d0a0dc2857c2eb06e34da4899932506e142b617982f1210d02ae8a9921d05b5017e055805ea10f0f8484350aba2aa1d2a569cad317ad425651b846b14753e664bc83e11f31423617a908c9f3325e47cc85f305aa0fcca3a909497772eec5ea50958bde41ec10b877d211b0bdc06a507b85960b3c17a90ee9f3325e41f083630be651d416a907b042e3e6417b90869f33085ca3a8f99027a421e1f980d4a0f717cc16a85ef28ea150416582cf0b2e0fcc877442b8956173c6b7842aa0f305647dc50738276047282ad4af08553a6e30585b49833173c22894768eab1d54233846f124924d674d8c1908ee24d274dc46b1d353fee0d580d492f317cc4bc8a7c9e2b3e4c627497992f2154c2ab897f12f2155c2a98ffb1e2a297c54585db11a63e4c82a8a429ff73c544bc85570aa641cc5218ffb12fd41ce4bc85570aa63e2e4698a5f1f26176c5454f1592f2154c2ab8a5111a611bc5458f8b026e297a53ac2eb264e4da2525ca4b182a11bc4a54a4b88ee11ac49849798be629f44bc8a751e2a292c64685db188e25547c9905517cd3c562f98f1514f94156a3a85d7080a47ec6b791829e2b292c1b18a75090e1564a3a8979119a29e42538f15147a2124a1d8de5066635bc83887f49e2b176c2ac90789497292c4bc4bbd88de119c48d4a73977a0b4238dc5ef04f609f438d4a4b9496307c2ef8a7516b2255478a90730e6e2f9c372848d139e12c41f28ba1188e52b46424a4b8ab229e42ac8a4b0bbe29d482a88cd20f63c5451e8735091a3c5c4e784b1243629ca83dc8cd20f33e4c52c477d8efa0b6a823d07905b529d653a9046a0f33f4c1685071842a51da82ec4b5188d29d682e897914ea41c47fd8be720f225527fdc3630bde51d42558405090650ec3d293731ade04f47fd5079a0e6176c6465071a0ba41c460f50739f26311a838d07105b632341718ab4a0e3055489d8c46a0c312aca1d505d8ab229644668477269e29e282ac559143d414e2f7853f28ee0d842cf504fa85651a2823cc650ab229924bcc9e70ab225e280dc60b08513b4e2058ed28f1f176c3f282e30f1e40127eac10f294d1dde2568776822f050408b4e61890239827e6c0a3095a05f2065c58101951f963f2927485a712b41694fc39a620b6416d91d71f674c941684f979a621a127bcc6fb0e1e4b9a7bbc4051da503a612c825d01d20ab27b6cf4b25f93c7e0d193e09e1f1a144c24017802e3f0a783c01720353a9e00b8ea69d3f005c74f4e7b802e39ea6b7c0171add228600b88a09b5b005c6d642e1802e0b8277dc01725593b4e00b943c9d9f005c7bc4e3d802e3f5203dc01700f5001e00b80069c67005c8ac4e0f802e43aa343c0170d0d318600b8c609bdb005ca514db1802e523a6aac01729152aa600b8e3290bb005c71e4857802e4f52415c01721c11fd600b92be87b7005c1ed43e9802e0fa23f7c01724151fae00b92208fc3005c7e647d3802e464a35bc0170d6d1f4600b91288387005c0e147ad802e445a3d3c01721b91e8e00b90de8f43005c83d42a5802e0a9206ac01701a91e7600b8f1e8067005c019479b802e3c3a3cad2a307d51df67e982cc8ef724646074777802e028c44794551c6605fa3b4c5bd09991d6639b85ab85661cba24fc3271aaa16dc2dc92050a150cde9c492de80eb11d403a42d3814651540bf837d093d0afe2bc80a304b9032e314885d0b5502ee98c86e680eb)) (q (ReplayFast.packedGroup 6 0x235c46288c91832405425e87470d990d1e27d83468a6702ac27d85ef00be07342ea85f328e2204c16a844f12f614cc17d81bf004639f44dacf71226514ce99b83730a6525ee27d85ef0baa51d41b18ea7042a493a409c0ab266e13eca3881cd0baa51d48c183470ddf1fbc08593ac8a6749bc305933709da0d9c37743478bde0854030905305120b2a02fc3470ab2204c0e68551015614cc19f805f1ffe147c2bb8af6868f073440988e712f611dc1a3497b936a17cc05581cd1026017c29982d512f614c40278e9b05c6296c818903c94b751d424184051be6296c7b449b580be25ec2988533039a204c05588e71ce63a0c23b846f149125ee0e68813015614cc19f805f0be626d428d851f08c6120c2e7860b085e3e744bd8e9b05aa3d7c9224a2d85d60b52299c05f1ffe017c1ba80ab0a3e15dc0e688130a6602ac28f8577039a204c346868512fe153451645338ab2154457b405f839a204c055805f08c614cc19f89b514ce42d45ecc03117b1299e19f8e11136b146c28f85cf203514ce4da85330a9a42cc53345338a6629aa4dac5590aa231ac2388bee867b0cf4512405f839a204c055805f0be632ac4da82d51c22371c2fc8e8d206240f42ac8551189e326409b8c26a07b02ac0e68813067e3a6c171903d0a2e182c21785cd208d40f60e688131d360b8c2e59046a06302aca3a805922664da417590310206296c777c5771cf5296e2e58a5b1c653a3640989b50be63bbc16a4e11867e17542f88849080a37cc86d84ab1e963d6c6f18593219526d665580ab039a204c02f833f1ce626d47088e830ab215446e489ef16c21a1412191329d0702ac40981cd067e39cc4da8e8321aa51ec004842f0c16145a741c1cd102602ac02c897b0a2e15dc720811d21aa0b247ed8fd30f6602f490c4e1183ba38424dac9b512f640f2739c33f0baa17c442484051be6182c2558e8d0a6932ae05581cd1026017c19f85f30a36147c2e785cb0c1615dc217906d12f60b547418cab05a204043d9813f060a288606780bd055525ee2e585cf0baa14d4080813f019e069c86f48e7919e1534469433d8a9a288202fc813039a017c2ac8551193225745f785db1e29017e02f88e7102602ac2ea947521ae25ec739857728920b6c19e87ef02be3c6a86bc1cd21a939ce055947512f615dca2481f50a2e2f6473985cb05a125ee0e6881312f543561718e9aa15b42b45414f1b895e183252dc10105a1017e4738813039a17cc52d82d500be32ae17182f919563a6a02fca5b0be60b5405581cd10261a34473913300be0d0c78d868512f615642a889ee9e3715dca2494710536172c280497b8d0a25ea02fd4750a36147c2e584fd09fe15dc1688685048239cc09080bf00bd3a6e74d8f1b20ce1604856c54d14f5424e2a68a8094b7073440980ab0b321a3447385f31bae296c1a18f7f05d63c3c2bb944928e20a6c86a813b092a3bdc763852514593dfe1658ef3859217c47e982da94b702ac28d851f001215dc34282eb130928b65408a7b145a296c533932d147d2f66017801f1f3e15dc14d4a0197b20862473ca0111cd25ee4bf854d12f5280615d88131efd239e0e688130156424c19e8de3043213fc0ee9093039a204c1b980ab28e242545008edf058a00b4a2d822311ce154445f4a0186023bcc500509584f203dc1555093902607340558e831026409e0ee8fd19dbe3dfe8eb82d89de715642a88b609ddf475c8994e9b950215345454e838d1a146c27f8e118432378e05f80d307ed30664988559118d2efe2f794850d22008c73e4bbb9fa242525c0c04f1e7214c4880853e95d3085c2cf4a0989f617bc810806107aa493a409c0ab09f607345748a090aee4cbc40983f722024ac2504c0ab15d213ec0e6932f1412182c1fb80bf220203d4075905325620d9c28d8a370d0606044c24a3787ee03d48e29027146d2ba61e383cb256128de8e28f7f07ed282627d85ef24de145c409834315d2493a0e6c3ef039925be08182da8e770fd41f190ee8b27120c875845a885b11c42338b80853751d43f78e330a2d07360e6829b015651d43428e9f289207d4017815f10ae0b7c140831f85ee421a0e6c29b039a17cc05583e70ade175428f8519067e173c2e590ff063e383451b84c5085a384416a84950202041c7268e831de63bbc99c8497022a2eea216c56f0a3e0cfc87f851909fe172c1a185d507e643ec24a8f3907c213142d29475215a0b4409c82a51d9e16d465590511bda370439d8a152126282214dc1cd015615bc2f9947512de0cfc4358aa50b9e172c27f8bbf1d1a10b46f9842f08c6164c87d8c1905aa002417181a71e3604fc2be8e411d360a6c8434c1992de02ac19f886b0b9e15bc2f981cd154a172c5df8e8d1be6378a5dfc5d521ae38424b7c3e1039a17cc60c849512de2efc6f1cfd326d12efe0e685f3183212544b7910701560f9c1f99367024251d42b78bbf10820a8474f8de3215a096c18282d105063c1ca3f4bbf839a17cc60c849512de441c05590d70b9649941a190ec92df2efc2f9896ea20f02ac2b785190b9643fc0e68500a1f70864a3393ba983307342f980ab28ea15bc2f890fb05aa306409d8e9f130943fe2b794750a3e502c3f750fb8156073470683f30be251d486b813d039642de15290b701a92efe189855121f62efc23b88c4a1f7) (q (ReplayFast.packedGroup 6 0xa643ce4e51a1c22e72562d35917d1271e23789c691c73944471846f15892926524847708d6231a524ca4908de232a6e6ce871cca051c6e64bbb977629b45298465148943862328b8aa1bf430418250dd982611bc4a450d787ca0e3a86acbdf064e2e72866c32727cd405e5f4847318cd3d5e86682da862b0c542824241819e09046e849259226249424f894e9c5b2f14a194db592c6259c2c0896a8ff738b43fd8db498f34f4463c4bed9eae4c245f64f5797fa4bbc5fc4ed3a61631d2406c80d04b13ade2a3896690df405c625480f901e209443784651075385623a894e990715fc6414e099eae25aa5e5ce1512cd15165e585451c1212cc61b4e3b86321172702cdf90c6a1a4c14b8e051d6d130626184c1054938b6716814d028e38ea748d3031da600ca738c4290c1614726f5ce911bd6051c73848a1860e228418047fb8ff636f2866cfd3059107960f2925ca19724cc4a084bd12d53bb625483b49803125c6004e959d8e052c7334e779cee14942938eec9cef3b0c2918ecc9be33a546f881471ced416614e82f904820b62797cf2f20b107968f181e4a18302fc06781ca955f090c5574fc7879213b2151cc21189212f4647426b854609aa60aca3307022982604c57f1f8d09ae60a8c79097a09aa151cc09054609aa85ac0f507ed42ce7768ecd0a4e3be2856cedf059d4056611846f12b13bee77d9182885710ac8c54fbb84761e72721c5bd08391da63b48e4296eb16a426e84d50b5e3c04134818b1f75119e233833685a73e0c80a810f05a5217604a809104b91ade27991a910ba47e204fcea30d6e027c06a461da2824c04898826f0c392dce5ba846b16e53c66279850b1e32170a323c23d05be374432348ad8fde06e2455c8ab08ce22b219ec8b108d622b215fc5d5067901ae1e7806b057d424e08d81191c65414e1b98aa4989f08846274ee39dc60f3a81ecf83188940ee5838381163940c63e18b60a03706c47d1485d83d60c847d440d381a62172332c0d90cc92efe0138bbe8e3709e438d449f88e2127a3bdc4ad0ef5403e06c929c80c3140c0304e198116386236dc4070db53f2603490cc8f33018c3cc459b805e166a33cc03b0cf12176063885c999309e4664491d807a196a327c1510c9d1eee071937e836f038c0db4273923a526a136c2730f75076e13681da9f530afc9ee94549f4b06643e84f778aea14627b4c57324fd3c5602d834a9def070c0bd4e9ba012032c39e4e8d892a3bd234fd0830d3d3a0e0e284a72896443273ec60b0ba2515c81d4ae390564012169c32105a521d65938875166d283e5718a0e9cf711dc46648918b02381a43cc891228221e2157c24f055d39d61b989ce94c7120c5314e7397ce155c5214c35986a100462e41e9847a07a25e2cfc9178a11d44984331802a1ac41984e11a59a0f446efc28720d5320e2c08c829957120c8a74c99867e2a92627c2651d4930662a092ab0a7e0d9c9f64c0398063ea25f9d0e108e250d25dfc2d905b608ec0b080d488c3116c1b4846095a74dbc569427f84fe12d497f4b8187fa47ba57bc38909920dea52dcbeb08ea25624b0cbf308ea2582504c4471f4928062cb85408bdb17b41b18ddf0a8525ee1938b1887a317b41e84921a8020e6a473d0dd04b1039e073825a9027175c7bb4747838a1a12377c10124d917e68eb8a008aa3430492745339b625222289c0331c664c1219ec57728890736342899081574f5c5ee84771241017e055805f067a144c0e68ed5067e123470e8407216a0fc61f8901e839b02ac0e6833d00be144c2a885771daa0cfc99b86830a651546a4a80aa8a27128c83680aa867b073419e85590aa2144c5f78c990bb615442ac8f1512b9144e19e80ab0bf215dc2ac81cd157a02ac0e6805f0a261bbc0f587471762299c08a88e88ddf0734055805f0a2613ec2ea9475266e460c29982150ddd17e605584fb0a2e073419e855900be175419a85130bf2460c593860d26d2042c80745f99762145c19087470bf2045452d45f9983239d44b445138bde0d8c958924f07be4f1a1a3c6cf22e50cf602f81cd015617cc1a3881311ce11d408a8a0909de16648568e9b05c625ec2898dc70bf21cdc389833d277a15a2533c5f90e6e1b3c34b8a3fa6420ae2289c5cb0baa121c77b8e5705aa048480289cf094e1e5c7af90950c1a0b44289845306f525ee4bd90ac941307341a3881311ce045423a80ab1412371c52d8577147d296e2fc87370d9e145c190841e947f3e4c5034a09839a0d1c40988e7022a11d402f80ab0baa121c51f94610b3242b4a2d8a08947f07341a3805f090e204c473811508ea02ac2ea851b0b3242b4a3091971413395c4bdd0670b02424a409ca3f0a9a290a299c4fb0bde1754927853f06c22efa1a3c05f015614cc1a38515039a17bc27d8b81245e15dc7208f9f081e4fe23a3c46708ea30621a3c53301561754a3a84fb039a17cc1a382d50e8e39ec8c1810b26d11d1e90b805d09f617bc2ea81f720420184504924f06c62efa1a3d4750156485c299805d0bde439427d81cd0baa0d1c3f7874708c6460c4bd94570212088c462846718311d1e2f785330156485c02e9475039a0d1c3f790e50156485c3a3947509f617bc02f85d5230650ac0848217059a06743ce4747864202ac27d85ef039a17548c1897b28ae04241668dbf05c6) (ReplayFast.packedGroup 6 0x1c4c367897113c208c49c785bd285a16d24f0cc450f722f924b8c93912a64cb448d48018bb62f5c61c8f931289107e4b88801083e27d4804873d0c5225f480487370dfa4c3c45b89e108ee4d3c4ec441f883e25c640084191bf6370411d82eb26d2454c7a88fa4900310644008970945f402439e862914624d0c517497da68625f24fac5db12fe4bec4fa48018bae2b1c400497195da402439b86fd083e2bbc4b881ef23f240342944aef95da107c80487370dfa1da44df8973261e26f23b4c6fd0ed1107e08690090e7a18a420f4aed88323704175936922a6370c0cc801b02c52b8618d8acf85d643fc8994ac7a266091c2469158957739c473282ed200924be86e846b08ee24ba508cc71175e127c5fa409f9bf60a84802828105e60f8c04f441f93ce4d0c4f24419883e106446dc68513311066502841f13310cde1938419066d107e20f8a1111b52ade23b934e94232adc5088684956f25b40f7805f2012176c79384ef2316262409b898a9423017c55d805f156e12341f7878f14212aee4b68ab7a0121cdc37e81ef0a5214440878272930f12dc7b548db883e017c08690090e6e1bf44c381ef23f214a42888abb064e236a20fc10d15e6043420f805f159e2adc5638370959f176c9c88ad4883f043420f4a0585d644cc9b4815d200a09dc738441f80be2bb420f8ac715c2263c7cb8a05266a2bba563c48d131e1e3c1f78aee883f017c80487370d9e2adc20f8ae111ca1ee456a441f956e017c80487370d9e263c1f78aef11ca107c3c74a0b9416154ca104a0b941615645774a05896a2b52501ca4714de127c51a4987a0121cdc50586fd140628143b4c3270ed11e961b184870f4923c61938510883f4b5c2438ac6862707bc755427386423fca0dcc1ef14f504360869119021a44a4086926f089e4cdc13985f31572017c0dc8e11159d06e62f982d50c1617bc27d8ef506d251dc10a8f2f130904367bf8273037223c4086833f1fce44b2086cc9904e604340dc805f0be61664055831305aa261a086c8f10aee043428f41e996ce40c45b7410d837223c47bf82730be63264a3a805f064207a4016815f227a0b7c171823128e2173c277841f021e3bf40868495057a3bd264cc8f1037209cc2ea85f328e63a8c74f85cb193241641084c99837223c47518e9f28e609cc02f85d50be6172c64c82d502763a32478c1b904e63c3a29ac13b0a6906e613985f311e20cfc70e82d50b9a173ca6081b91ee251d49ba8dd1212523c67bf82bf1e1209cc2f9947511e217c416a937505ee424e17a879c81d303a42fc4f099efe129c139805f0baa3c2484941e98aee0d0c3f78e3301d207a2849caa30bf61cd478b87370e262a743e18a9a9eff3dfc13989ae9eff09cc02f8f7ea0b304ec64cc2d519313dfe8048f578e6e1cd43898f17135226bc3e189a69e5f480c2ea8e7d0fdd39562e79093294d09ce1758e550aee09cca3a9133047a44f428f4e5585d63952738d1f50f39395673882731e5e39543424f2f8baa15bca484e7184e64014342427385d609ca64cc5cf0a6909ce139833f1932494c7ab4c9984e60cfc9298273193239c45109369221600b40b14e7184e60cfc99b8f7f067e4cdc9b491131ce2120c7e982d10b9a172c28e860b060a188c2174e71a64a0b442e685cb1ce13c6e899936923ae45524c3cef917da161c2bf911484e7261c1398f1b222d261e4c38f2f20b13dfe89991d71efd416602f827320b23c6e2bb85d51e3541662fd87370e2644cc4ca899304624fa40e64f2f8baa15bc88f940b22b6370482c8f2ea2b715bca39940b21f60022139c2eb04e60cfc2518c9920da38742e685cf0372456c9698a2123b21e742678279291a0bfca60515ba2b609ce139898789f651c48574273930e0fbc2f991330462475c53985f117862f147888272930f261c19f8ed51c3a10248b882f105e6047400c879ca2e3261c19f8e1d0b9e06e4251906d193245c49698a2123b21e742678279291a0bfca3d5171930e456e19f8e1d0b9a4cdc8ad4edd85d629ca4c3c2eb130e15dc937913323ae29cc2e59470930f261c1f78e55a8ea44cc13b8a210f39261e76e83ef1caa121c02f90af132a261c4c988a70bf644cc39b82311e221b3c4dd91ed1395395676e805f0242333472a515ba6d2140418281bf02c5456625182eb26d20c140df8f13256a41549a54edd8aee097c17583011dba0c127abc2eb26ea3d5c2e5918a9eaf0bac8998f711ead455699282c89e5f0bac9b4830503323cba8a7c2eb060944f61a1833510ad44b625581b921264a0a894c33f266d2e569fd8b951f0544961c08a38a23f0fcc8928aa4a23315dc9374edd8aee175430681bf038e0bec76e82daa22f229c23a89869c2b069406a421388e23852074d1d7042603a220fc5fb0e6e1b3c389841f17da15a478e8bf8a22b11d44b25113a3ae5012885d1af05f20b62883c327158d2e8e6108c49190e52b45d1402b8aaa2352014c0290056141272ec55513f5238e4718e5c84b73edc840825aa20325041c08910a1ff091c8024a4994922354529846d14d943e65d18c490702321a7bccf7923f143b67a590f8a1d728cc2aa8bb4a1c32a142aa8c9c9d0f50e462d4a1f948a2fa42aa8bfa855f0154157409f8ae6027a50bca1f142e287424f8a18938f18a437b8b74867b0cf423b89c69ccb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c61149b38292052c6e244cf9d3a133a4cdcf2112e31ba43649380887b119425b83fb0879220e2ea897084ab52cc12a84de81bb0374441486f81c209948d640119f8a1acc21d83bf00224a3a1d1cc0310dd0e861d083a292f3033c4bc498799ae36a46d54979817a0ab2153c0c501720a9c75182ac8e631cc406780f3055909061208163275925c62ba8f228b6f17342db495b9d860efc764495980be3c724a9c31d1dfe161c4dd49259fa61ecc8f4491fa1f23fc240ac8150f363872486c23d0419226e44d87ee91cf0cfc72a851691a712447c648bd8baa173c27e8534866f12d419b45358be214d4019489b827621c47358218902b15dc27f81f30a391e6e2e788150f35039e07388e6912f12d47c38f8290ff12c47b748718be25202425c4b709aa212c98843498692395240ec5170a320174753480d8b0e3222405ce5d13011e3e8e590188e930bac78d85ef14e904ce3a481331d151c762c08f7888832cdc4188b6e858f1104163470f83de22fa173c58d05ce452c7bc46db86ae1b6a363d23b071d1a9e24184f50d0f046c1a094a68b730bcc5f145b78b9e413a2d1d0ab1c0d16565dc832717fd164e8e7880c885b10b45b943e381ee03541f182aa8b0b12ac2f7943b06c6120c08d8d6f0a86085427a4583881a3b622b6c0cf01a2168a299c2eb059513de04a8f2a89eb25e4343446b814612b4447846b02f912fe1b98ef4897740746fc421384264fc2235c10328b5119e14c83e888574d04a2d8fae806300c497b441f8e7e1bdc39e86290e6e1b1c8a38b74883307e400a439d895215e487a4337896e2712173c8871c621bea147c015021a269400a899b002a017c147899f05ce268c4d7846b096e4e6a173c9af00be0b9c4ce85d7130a128c93989ab135213cc2c089a1065312f466542e78bbe119a147c015051e26bc02f89a3093e26748c584ef0bb64d6c793428f802a017c4d489af0bb646a419083271cc22672146c327083908362818ca280e3101c038412ba04a17f2089c4050b2504462538ef6819702e429940bb832212fa036c27b00d901be029806e800b0b9c002409fa1a20b4200ac05f021a027c065812b0176083400a8a3510162e7c5d981ef09e61c74800927d171a2eb4231842a802b3e5c00a87af0f5629bc5438a8b022211dc46b41118bf64b2c39e873f0c521bdc5ba85a909aa13742c285830316406a00ac4ab03de005427991f924fa3c9c381870508c616ec365869d0572043c218916106424e0470540159f2e07bc8008c75193e226c44b88991f1e20744b285fb24fa4b2c08881130e7a16dc27a84f7051a18a47b580150b521a9c2ca420d94f22e946348c89110221fc7cb8c8d12b211dc2fd92cb0e6e1cf439f828d051e1b1c31486f70b5213542c18c4b07024e041cc84dd0316010c7da40bb8196027c05d8a0303de08345cf8b7f176611c4792420d83de083427991f924fa1bec3879133046215b4492847728c9083663a849f17f104ae065809f130604344f581ef13c627e4279927d08ee22f2065c419041a2b8410691f50196027c20c8329146a291c54387710e061b54095833714aa118c4e784c315750ca610680cb013e07bc1f78329176e2dfc7c7811512250ca60e284a706522fe45fe84f323f23e3c79386fb021e16e4371817b27c62f52194c3270ed2144439b87050bee1a742dd82b9073a043c04c910c841b032c04f8419041a260c25185d724e607bc4fc89fd09e63e3c793810f0bbe47ec4e8420d8196027c4d989c300ea22f2065c09f0832032c57080bb813e04346448ba517d64da4625815514b602ec9fd40cb821a27aa04fc0cb013e107c20c810d041a0ca4804873d0c52176c25d84f32352422c190934311a629ac23b8f63130e294225dd0090e7e1bdc39e862909761e3c2d485af0b0e0a2c900881d09aa4d3c258906914c6313240ec463125e11dc215895a8f1f12ac804873714d207bc294810f2876304c09b8c3c8977402439b86fd0bb62a0c0f7908b0a2216f41908f6304d63e4462a4329a0121cf431483292686176c63289550f1e11dc7b5432998c6254c23b934f1889083604f80cb20121cdc37e8871041a402439e86290e6e176c3b4890d20121cdc37e876912e21cd478b873d0c52176c520891f1422207c40e81ef211611dc2d78ee90b523dac288852909ea13dc134828f09760ca40888fbc921b13cc9a1944090e3176c086887112122ddc7c98b9090e3402439e86290e6e1b3c438890d268631949968c46921b318c4f0895290e32f9c9a18be48f1f417463240cb883e1064570809f20121cdc37e878f0196083651781ef23f214a4486811516f1032e20f8801051610643c7809f20121cf431487370ed2032c129910d021e14a40f785af1485032e1068245221a043c29481ef1482032c521478f821a027c20c841f100244cc0e290090e6e1b94367824526d244340aa810f1ffa1e3c7498463207a2f92400c2eb20090836253860d04ba0b7c16c816b05f221c469a409f900210646fd8231083e027c80487370dfa176c2f98f9713ea28ec515934f08ee0832515cb93271a28aa51dd0090e6e1c4c2ed8769147613cc898908b224928ee5e78ab7123d27d637e89710ed2241c7c98b8e92e32f6c9c68a3a9003107c20c8573013e37ec150810d1f2e2824400934f172240249a78bcd0e6e) (ReplayFast.packedGroup 6 0x3a921d9cec11d863b2c0558e21008a374c01b80d91d9a29fc0ad414586e63b041b68ec306163b2ca3a80031d1213ac0558e21008a374c06c808901ae35241d9895f1bf23ae46e5873100da051407781bb1d7e39fc709807b02ca3b34724852f0286065c5b18e66876702ac71080451ba600dc06c80d70c5a18bc359863b22d60274766839307960fda0a2d4751d8602ac71080451ba6036404480031d123524398806d03763afc03d818f1d9a39dc13a8fe2808b0de40018e89028a13947648ec706ea3b041b78ecb1d8636cc35a86251f3a420c72480451d310cc67ce8e88828b000c74481451f3a39220c8c121023a0414214414580063a2476381451cce2aec82640ab81560ecc0018e890c8a05d44dd40ab80063a2432281711c9202ac6e981431cce05447638677288e2be4764836d03360244765819100f60bf41578ecd1cee4aac75f8dd720e906460018e890c8a05c472480ab1ba60544763836d1d860dcc760830b1d96050c733867715f2256c0b38e7f0322066c01c808b01fa024475c8dc901c21e646ee911b04c2355473b40ab8cee000c744864502ce39fc04581711c9203f40ba80d700960dd4072837906de3b042188ec71d963b0c20b814500d20c2c73383311fee3ae40f283f701560f2c2d38ecc8cef000c744864502e239242758ec702a22e42322c0031d12035c7db8dd30c8a072c2758ec71d2a05443908e488c8b3edc6e9806329aa3b040018e89030606640cf819d033639fc7648ebf1cce022c0a18e490e52186475c8393074a03841338ec5061a0eec322867697233edc6e94b8f891a04820c8c19116c73b2457cc44509891c860299034815702ac79b8bca80e702ac5e5400381ae000c6e980731cce050480f8e48866342048db8e991d6a012428481d7066101ce0018dd300e639240a786ef86f23b1a039c0031ba6035c38b400382a63b1c1b68073035a1c8400186ef034e0b6a377c00300e606b40a98ec70dde05347248721020204fc57c8e210906506257cce7f12b63b0c764818b01be00dc080813f0866022c03180d700ee3b0486c8aef1fc22be4762400380e606b40a98ec70dde256c764818b029a392439080df0342000c7108fd308663b0c080803716c63b1403b8ec111120e548904b6381123f4c21981a10202018c06b80771d8243647f08af99fca098471e4a7fa4ee1ad252dc0ff1ccd27c63518e7e9377352430646ef9d121bbc6e9455f8a42017c2af46318c6237f24afce011bf103761c48ec481af035c07580f11c42374c01b80dd12be4102163cea11c91079e3db8e7e830f062c0c481871d923afc7338445230d03760788dd300c603ac7108037011203d474480f71d7202f405c8d4902a61c840a68ec71c920094080843308921114761895b1d92062c4dd862d1fea1acc3dd80dd21b20d4c75f8eb51d820c2416381e700b600ca4ddc0d71c0201f2377c721029a11143778e4892bf18bc31d80f11ba603ac8078e20911b33e4306413389e604ca34ac5d31a5d188602f92748a6714fc2a183d5245112f60a68fde885f0c7472289bb1e2240321a4c4ad0f2d00d601a8b628143143c36a8e42806b27c41759369226600d42e285f101420d2464b8c29193605546499445200a314412384bd03b2303c5d5434993e24a8c89b40a185d600d42e293690142325c4f883158d0a454c064c16924e5028601a85f1185231b464d8c9326d20554448874b0dca40646284035a2662be411e823b05d600d410c82ca806b29fc06481eb03de32044f88af90aee1754899823d006a325c2808c9305d62234a228c510142326c6368ae71755032618a850122662be411e82eb1476257c064936922260b440d08035192e08c40aa8c93111a0ae42df85c1171e1c646288c9b0dd6126c79084b51756296c636431594fe0bac51d913315f208f401a8c970a0208c49b481551926223434c86950e021c44371930f171e3204277851323164bb45f88c5127f62eaa064c88d021e04544f88bf1095610148c5842f06920c5201ad13305d616948eb8533147600d48a98af8806b2be41759133192e475c55d82ff26d217c42808a7f172208f42b98fc317e243cc0649197210647448ba927303fa33b46538ceb006a313a064c25f0c4247440644b9183de2be4640915323a21e5a5c7d4ab19351e3e236878e971b178c2c093ca96e712dc7f48e0696cf012c3c984de95df0c341ca8677285e0272576c3c91ff518162ee860526bd2b1e4a98e451dfe0c7402f91a283833b3c0e080d494eb07e455b8d428143028453a4abb85d63bcc2994ab7a7662bc2289c5d50a252a1e80487370e261b9425a838124ea48448af82e30b7a055483e82dc94eb15d471993f310ad296e11d83da8e13100425e870894ab07ac00a4a3ba226411a517cf77021928ae02f92e29423017ca074a0383ea07cc019409f8b96027ca3e49fd842638224face5116f921be1df886e93c7499427e838e93c301a404783b91fc9271610f89808feb06040be81031ec91e569cb8a988847017c203cd31080d10860f78a22880f101c1f385d70a0e07e400a8f0f153a1e542318aa30862176c9d344078232046c2eb84070846270a203c3e70a0e17cc2108407002a34c40fc4407895610a420384050236175c16a85b7042a51d43fa44218bae046c08c8421138751d477d43a38746)) (q (ReplayFast.packedGroup 6 0x36da021c0a91d8e02ec7608085000607446e98dfd0c5a1acc6d98ec9107a010a08fc08501523b1c05d8ec100421344001843921b21ae47a686ad1b5e11f473f828f02064aea05dc0a906ea374c04294d51c420d9c761805b1d8e000c6fe862d0c663f1433786ad0176104409281010206399c73f84391b5d02ee0548ec7010a00842688003234211e47338433086a04043d98ec90f6e39fc6db8e88815300845c7808581763b040428e2102e23a240b58e7f030a008426880030152374c01e80df208902a61b780211d860f9405d8ec106160de47638069010a38840b88e8902d639fc0c2808b00a6008406b8d490152047c3c9824f236e137c74c8eb51d9201240eb8db30d6a186c38b8a5a823f13440018d491d72038c0da866d1fc219c46d98ec904aa137c74c824d00923ad4765821b03ae07c205dc0851c4205c4744816b1cfe06140108367017603761ba8dd28177134400180df036a19b43378ff501764b2474c40bb9d760ebc6a48d2d0492095475c8eb512b6380a042c0851ba6000c3964085810a02761ba8ec0810b021406c80db0662374a042c021010a3b1c05d8e6706f213440018dd309d63a2404e86c081770214763802109a2000c06b810120723b2438b8dd309d63a240c58630813b19b47fa8dfc808739fc23180430042134400180a50cca37f41c98ec50c660f143378db71d1213943d985f128d60e2422b4085810a399c04e8393072a4e0c762409d8086000c06b80a50e2e374a042c08508723b0c001836f017502160108043023e1ae431f8085013a3b0c1c9839501b9047e01084d100063d343378daf0d8239fc0b28e88810b0c2c02184d1000636cc1a988891d920f0476284e51d9a3a24360866b0c7602741c990e28043352404283a1004102966fe80d921d100860528e2100060084763837901771cb46e9402182ae021406b838908c60dec79b87170042504c22c402180420842052c085078a05da042c1571d82008406b8ec5010a040438b8dd31d96029408f805300b202ec71040a582ae3b0406b80850e2e374c01e8ec5000602947108dfd01b20e5487440a5810a0294763810120723b24762836d1d860ee476580d70e2e374c0ab8ec1000605c40b58e891cfe037c24b8f05119239dc2a78dc90b6624fa052c0d7010a1c5c0ab846306f60f1c0528e2102ef014c8a281771375029606b80850e2e055c6e98ec11d8a000c33240859cce3b140ab8ec11d960294763808500a6013402c8e211ba602ee74c8dd70a12498a052c1571d82000c1bc836d1ba63b0c1dc819d00da22247a98e210d7237246eb8f4d017602920cec36d1d860de46e981571d8210cc21d8ec9079205147a18e88828b00f41034085810a10cc23180211e6e0842042ce671d8a055c7608003010a0dbc76188890d6a1ae431d8f4d1b5e39fc0a2816502d63a24710804301b64a1a0a2c00306de3b0c44486b91e9a36bc73f8021254d02167338ec502ae3b0401080031ba600f404281730c5a3f146d7814482e7374c001807f1bfa37246eb80a51c4102160ab8ec1007a000c3328e2102e205ac7448e7f010a0ba20abc00306e60dd41b38ec71ba63b0c0ab8e6708721324762806d1112388435c94d51e9a02ee0b580ba82af00844174145a54e39fa077d01f1ba5034e06994cf12ad034e2a48eb6808b035c80f4021808a008476280ab1d820c342088003086621240bb8e2100860e5419686ab0d621acc31b88891bfa3b0c1b78dd28157000c26293391d910086010938280e349b476440458992008406b83671d863b141878ecb084a3b1c21384110006017c02283f707920f2c7648ecd086a45ac14a847a808b352402285b10c1901167658f370a8239dc02f8034804300840228ec301560f1c03884a901ae1d0c2e7840506ca3064a3a8da7214651ea022c0211d8e104400180451d120cec76087430616101433d8ec907b2131c0d581a9059102ee6d78e7e808b008402280ab875a43da036d4dd1bf9011676380031d821d0c202909b0c461ecc7648e7f1cce10dc7aa8db280430e4c208800306f210946e98ec1007a01141b68ec300421ac431b8dfd2082388407087291d71011676083791ba63a2406f803d00060db48208ec30c5e1894010400381ae034c1ef81450006024c846400380da3ae40018e89008a374c0778e950336034c1ef80d7028a1f4c75a826309ca3b242688ec702a239243d984330156388406c80631cfe02ec762859b21ad034e6a480d700063a240558e21008a374c0778e9503363b1c0a88e4900da3ae40ce87b30be204040e581651cfe05cc75f947b02ae034c75a90b51bda436c76691971d32376c100417380063a240228dd301de3b1c0a88e4901ae3a540cd81cb02ca39fc0b981cf0f6604040558e21006e03641788e3d1d8a3ccc7648f9915de516c760419d81b216941f783e10396073c0b9860d060237242d887d31c0901b60018e891a9201b40a2c0031d1201146e980ef1d2a3b1c0a88e490202066c7ed40ef815638840228dd301b2018c04480031d12035c27581450396425c0c1819d03363b2475f8e6706da0dcc7658ec312b63b0421d830b06a63f8435e8fe50c6e09d41338e131bf23b3475c8dcb0b6603ba0a2c0ab1c4201146e9803700063a2406b836d06e651d40a285a507c20ecc2d980071d72372475f852f84ce) (ReplayFast.packedGroup 6 0x1160078ecd015a3afc0528ec71d9200fc76280211c92035c0258117008a099c7098eb9002e0fb40d28e991cfe03f41ba8ecb1d82142418686bb1f9e1ac4329404b9d920f5c0528ec7035a008472480031a92036c0718e211d720244025807b0b661e4c0d28ecb20920dd45b38e990a3e3b048e2850903a6105c48d4045815a3afc0528ec7031200fc762808f205e18ec35f8669024a38847f286af0006011475c83751d960414760412580420b1a04ec0630139003e0568ebf04ea06240528ec7007e3b1404780211c92003c6e980630072037c04ecfa105d1003e04e80ad1d7e09d40c480a51d8e00fc762808f0176374c007811780d20212007c03f1d8a023c0528ec7015a3afc0c482750176374c00780db01c6388475c8ecb020a1aac359815b0109041601f8ec5061a00847248417008e3f3c196850907260abc74c400f807e3b14047818904ea02ec6e9830d0042392420b804700063f94817912b0ca21abc7f68669065a0e4c1ca8e21009601148628eb9001e46dc11c8eb48177018c06f8fa100e102b60528ec71d9200fc76280211c92035c1e480ad1d82011c20b830d0176374c038862f0c4a0cb41ca8e210122423205dc0211c92029476380ad1d82105c764803f1d8a000c06b80bb1d9a3d1c3d38e2101260e5486780fb81fa39fa05dc0211c9202b476080471d9206ac06b83c90fa63ad40d6803f1d8a09bc05d87a30126024473f81791c421d4c1ca874481773ae475a826f007e3b142b28ec11d96169c042815b0a461642056c0dd01be008472480391d92029476382e90c5e18ec056809b1c4102b631686810356035c1e487d31d6a00fc04887a715da48241308236814b029476440a99c3e1eec34540a586e600fc762836d1d860ee4034808f0006035c76083c906f2374c76580df1e0a40fca3a8e770c5a061c35f826101aa06a40a28e66807f00fc1b680a91c4202b474480211c9203ec7608047007e000c05d839306f202946e940a9815202b4744803f06da02ea056c0211c9203ec7608047007e000c06b8d49022e38841e283a509d60db41fb8ec306f201a46e98ecb020a09840b88ecd255639dc0ad83c10eda3c14056812482e30e941e285b120a220e2092cdd300063f8435e8fe50c6e038403f8eb9055e372a082c03f078a0db476180fb1d82025c0108e490006035c1708aa921123b244ad8e7f1cce10ec07e8105251d045e010803f01f639241bc8dd31d82011c00180a507264e0a082c65f0d7a436207dc373007d02a61d583a9137500fe01f86271c4100fe76380211c92026401f80fb1d12036c0c28ec9015239fc2648ec1082e0414733811709a21efa082c3c5024a0e32054c0fb1d1200847248ec701fa041432886bb015103ee07d8dd300063b1c7ae8ec31bfa18cc356862f0c4a18b4359837d02e23b240108e490992426c7608433082e0c2c86c92c508f63f3c1e085490c0903ee7ae8ec31d8e0084724800306ea3b04765841701f6399c0ce8ec9086a36cc35c86ad00be11ea0cec4e51e7e3cdc218804281f73b0c18580211c92105c034803f0112000c06b80fb08720674764819f0366436496280b31cee397c1d880170cae197c75a86250dc2075c7e7900108f506ce35a8fad218906766dd8f4f1b6506161be81711d8e000c06d818b09a606d41ba866d1d823f846d9808482e3374c06c81711d8905de0108e49033606844f88e8882e300847248dd30072000c0bb90410c5a1acc2648ec702e23b020bbcd49074105c66d983891d8505962ac8e7282af0d9c7614125a5364c9205dc0bb06f2374a05dcec301be049431686330d6619bc1e2800301ae0dcc760815707ee3b2c0ad8ecd0b66061c05d41578006134427081b503163b22092c0df0042392401c811f80064102082c0211c92198c85440ef800609f405dc0451d7102a62648ec0810b0dbc761404581c606ca021c05f124500860218ec301763b04042802106de374c01e8172804318bc31280431d8602ec76080a9010a008406b836f07ca0fbc6e985e91d963cdc01e8e21008a0c2418b835d1d8a0e547ac832e808b010c76180d7010a00841f285e91c4251d4319866f078e011473380a909a2000c0778e891b6e39fc082845321e217bc83d4105808a399c0108101034252d404280d70152010c761947509da03be1e3819b0f66422427284e91cb2115417882ca808b02ec76080a91d8e021401084d10006035c07781031cfe01146e9803d02e618b43198fc50cde3f0476483e509ca17a47448db71c4103be04281051cfe03bc08f8dd3009a047208fce8901763b040548ec7010a0084268800300e218cc3378db721323882077c02101de139476440ef820a39fc0548ec70042134400180d7086e3f0432f8f4d0dc218cc23c841101de02140018dfd14e23882082c623020a3b240548ec7086e010c76180bb1d82021401084d100063a241b78dd300e218cc356847908220482082c0bb01520214010878d0f060482038c03d05d1010e05d80a91d8e021401084d10006010c20884a3085204140388e670872468436e8fc5002236bc0f38ec880e3008402184a3017602a421481051cc21044760830b1d8e000c3d98e890cf601c2021c04307ca0082021c0d7010a17a4710834d01523b1c01084d10006010c7338439023e256c2728e89024a530c73f41259cf2))) (q (q (ReplayFast.packedGroup 6 0x35e27e851c819b08fc9d040bf8baa1d0205dd37d15e502e655b8d34816f1c3c47240b384760fa2058c581026502be255906c815b1b5c96b40ab84760bb416e40a58b022b0a04ec053020605ac08e409387fa0b4a042c0e1230200ec82b40838632115a01fc03f20cd01fe58f925700db2c7c5ef8bdb00da0bac9b489b7062a17541af8bd709e628ac5f0406d97b6017c5ee93cd17c1015602a879503f20b54755405594162a82025c80b13d1010e24a82111b3d004e3fa8fab01063c1a004c0430026012c0018f8107a2017c01a85250012372411291051bd1010e0258871008a51d40098bd91406017c7c08a128027010c02580030012379c03f80131c4a01b476d40438012012c022947510e217c42ea80551c663bbc0fb8f4b059e112c2288ebb06f5004e03f80091bce012c1e8804528ea000c28381df2066226c7128ee7006e37e455792630c5a18bc7708ef11f7e1894132820f0412004c197839313c60e24961804280ff01fc09e804b00123724a3a8871010a3f6c13d9086810b01fc02580091b9251d404294491f964b4c13d80f721dd0216a3a804b10e20f44022808503ea22f4777408580960f44a3a889b1dce01fc00180091bce08846e480451f0207dc15492d300aa016422f8df31c9e3be45638bed221a105c77a84490086073203fc04b0be20b3a036d0bb1bf1012ea3a85d5009613ec02281dd28c21fbc9d28e108097409c022ce0d00431a340868f810042284c708868d021a3e04408800900961664022404b8042002415492d308be26d410e4045808a012c6fa82271d65012e11682291b9d01167728de104563aa2010cf810d1a0434004944924a651c42bb832109de13ec01a85f9008a02640108a85151228cc60a857f22ca159a022c577289251c427d85f9021a00d4a5e825d051608c40108a8515124fa42bf87130e4a16b2010c8110b320872004c37500123e0416a8fff0a3e182c346925301ca3e04086851b09fe03c479c901f008a006c01040458302265a010c747048100267ff868d021a3e0400483750a364cdc92984ff25423b7c1808aa080133edc0108fff0d1a04347c0804501e23ce4028851b0a3e494c305906d009a012c3fa80090436284a004c2a905fa0022025ce451c8e271472740219ffe2a94a39836b06860ddc01094831c6500867ff856f004e0082021ce69216500fe2c3858114f5008628f85190686014405c8e32801f02fc13e86408007010c025806d1d8e008472480451ba600e4021800f1d1200fc76280031a920c3420b83c71d9619e474c80850c5e37f403f81731c42372402a9051055e427c8a24085804239240368ec7082e000c0228dd3007e3b1418680391d9619e474c800f1d12035c3128fad065a0e4c1ca8e2126ce059c07d90c480db0db4021404586de010e0108e4900060214022806d06ea3b041bc8ec70862105c48a8ecb0c02010a036cdd30042392401c8045010a00fc7628ec3061e01a40078e89011e000c6a4806d111202c471086bd02ce18dc73f807f24aa03f4070861b1d7207b48288e9900aa1e4a022c00f1d12027427580451a92024c0078e89013a139406b80450336072401084eb1e6e13a4724933122c23f2c2f887571dfe391417182f10e7625642a18952813b003c74480450336035c0e540938b6e008495a8ec7001e3a240cd8e490006035c0e48f8d11563912042c433001e3a2404284eb015502167618ec7086a3b2421980ab001e139474440459d86399c022808508721bba042ce67007e3b1476188890042392400186b91e9a18e2022ce671d8600fc76280211c92000c6e98039010a011444440859cce3b0c219843b08723b24763800f1d12138c7a2404780be29da022c6b90d7a3d3431b80cd1cbd003e007818b007e3b140108e49000601147608047010a024c1bc836d1ba63b0c06f90411fea2782049cec7007e3b1404780451d82003c1dd818b010a02ec6e980211c92105c186800306de19ec7614085801e02740428dd306de0de476184351d8d02160578261004239240228ec1008e00fc762800f0776000c04290410c5a02b47618f050022399c04980a51d963ae4a3a807b1ced02b60108e4901ae0db41e38ec71b7651d473380d5014b00fc76281a11cda05da04ec0af013a374c0108e49008a3b04023803f1d8a003c1dd8003208218b431986b30d5a4364761836d1d8e134c8c7409d807e3b140228ec1061a003c0108e4900060dbc1bc8ec31fba3b1a049c0d704ce098c1348ebf1d6a3b3404a90a2810b3d3431980af004239240228ec1008e047a022c0451cfe024c04281a101ba00fc762800f0776062c0108e490006035c031803901be410431686330d661aa405b866f04c206d406a83cb078e3b34761830f11124624259858f070d021600780211c92000c73383751ba600e406f90410c5a00440ab4045801e00fc76280211c92125c35180dc801f00fc762800f07723b0c022804b86ce3b02022cec9014a00fc762800f077a3b3476380211c9201146e9803905d218cc337862f0c4a02cc1db80d7082e0c34196839506fe388435180911cfe069407780d4808b00fc762800f07720212007c00f1d9a02b475f8189014a3b1c764803f1d8a023c0108e4901ae01146e9803901be0ba404e862f04ce384c31d8eb9002e04940d28e211cfe09143278ebb1d81) (ReplayFast.packedGroup 6 0x17c40b891b885e3006c01682f11fb20482178c13b0be23cb4206908502420cec14782f11ef626b2178c5f10a010a566f889b305290ba68f3804485bb13ec27f81f505aa22f2169c3430baa0d8c27d82091d210b3e143859c85930d8c10442c783760c12157ccef0c19097621989d3096e0972154c1211f6e3e743fa42959b7a054c731427d899a16f414640a183de0c9c15c86990d361c04050426f825616845e08c11180a076e08a81da846f0f2c96041db88e6225a0adcfb72172097a082d109232d03ee13e810501f6283c23182370be6238c19e81f303ea51d427a40fb84fa017c0ad80fb09461e5a07dc463046e03ec0ed846f03ce2a4a0edc8ed11be238409b900882b7041480a81db03ae2cc4237815a83b7017c08281db202a09bc0e288b308de2722137c3ef1d2625542378c1e820b04140edc26f125e09f402f81db08de177c163896483b72cd45658ae113990416082827d055e128c15484f308c6017c14a85db2012160475887370e6a256437e87131e32065c0ed94aa852b0b244e88ae105290b2623785df128617dc79384010eb1041602f82a9055e118c1648ad113122a4c2ed858102090b2623785df11c223b4163c1370bed0abe154805f279a24d2154c4f304fa118c02f82af14960b1c2558423126a371c80482a914550b1e19e82af89e609f4231805f09460fbc5d885f71e4e0aa639b87350dfa0acc78c4295920211bc59d427d8eaa2f0c2f9821107de09145e2426f980e11bc49e425d8966277212ac4e70f2d034e069895d12a2154c01a424f8c164e4a126c5d5103908fe23285a28473017c2fb414584721c4c12686fd0bb6017c12a824f0d6e13cc2858145047e0c9c482423f849e08e4389805f049a402439a8f170f8608fc49d8407122d051612682390e261bf42ed805f04aa093c35b90090e7208fc431939f070205142038902849f08fc02f824d04721bf48fc81eb049e0a3a12ac8a709a21a12126c4d1049a1a14453824d849a095402f90090e7208fc12e8263a3c6072642083f31d3e0f8441581c884bb23d4a1b88ee84ab093402f8909150e24e2126c23f049a0d24127c5f309a24eac4578d0f269d0936268893911663e5c504934e847f017c804873d0c524d0c11f85db12aa13cc84581dc848b017c9e6423f80be402439e8629268624fc02f84b520121cd478b921b11d22a1c4878349117108e62ed805f263508de75e810c844b04544b941ed88ca4ca20eec8c1114a22fc0f688cb24ae0774466875b11aa017c9b4913302aa057446480b3047a44ec46188c7093e061446241ed917e229446081c507ca124c46a9487002907760ee88a5057e22fa0eec1dd1ee622920eec1ed118a089446388c311960774231823709aa1bcc37288d11702232211bc8cb096623220eec1ed118a07744658237020615bc9bb88c71ef60fec23285cb11ae0d1c9db423783ba429446581ed118a08944638465119e212c46b42259f0207720f6c12b03bb07740f68a49067e3d8c45241ed91ae2354465934f119107760ee88c51196235c46a88c311a24cb446441dd91aa235c465932f119e07741f3810283bb4cd425a88c8820725fc005ca8b150628940058a3103ba29ac92b8a5f1512017c543400b895a07b40ee800b21ee28949b48103013a10aa0f6c1dd14d608dc51881ed14a2297c2598a83295a1b9c39c870d044a2a220f6c1ed20c225fa11bc1dd12fe07b42eb8d2e83db07b45124225a4ae289210ec14320250216113808484370cfc40a420f8aa616a2104c50320e1081e2058e3a8227398408940cb888e405a05ec0bd019508062a8933683bb077451241f185d644cc9b48ae1200a46bc11f815d07c507760f881dd091a290a0f8c97f03ce25fc54589cf09860f2425881f115121884171900501ee383a0f8cf8d091e07b60ee8a4283cf273c1e484ce83bb3e2c92b8a8881b713ec2ea85772892036c74841d780be40220e8d10902c507261e58bbe836b13e48f941b3a28652b2049c6cf0dca024a0cec3732149064617b82f5210d061e19a9216830b101435341798f1a17420bbd067007e3fba0b9c1151e9105c616a90ac826716045b9411f83de298208bc491022e22ec2468f9708c61234248811712ce047c241894d1266258c26a86f11e2e22444b5411f822e1244246894d090624cc2598940822f047c08b8463090624c42ef805f0bea24fc09b8968824b2214086411f80be047c241812510d6525c2e584ff02e204cc7e8904705c626bc55a899e82e3049443584ff0b96525c24182eb1fa2411a092c125026622ca0adc1371271055e2b788e6824b0f9c09241458e6a3c5c39b871312161f0c489412588c60494099c48d1f2d04962fd87370dfa0a3c0f591f9116d047e24681171296047c4a2876b0ade239c458411f891a120c49485df08c6017c2fa87370dfa252408b894b23f207ac08f8947080e0f9c147411f891a252402f84831252177c23185f50e6e1c4c08b894b023e0f9c4838381126d047e9b6894e822f123408b894f091a045c4a48463090624a493c87351e2e4fbc49b41178906118c08b87630ece017c2fd873d138e1cfa08bc46300be177c2fa873f0dee1234241933909a9041643f89ce81fb129448c40fb867e128c76a848d00b20642077cc25180a0e045c240e58946120427640dda202258a06dd1270a31)) (q (ReplayFast.packedGroup 6 0x3741f7896711fe24444b18e7509622e048a1896a810f026419f83ef12ce0f94730808681330f940b580990642045a04cc16b11fe071425383e51222250406e80e502fa02641cd88eb0d8a0064371893321963c2a072c3e5128205ac47f81c51222258c0aa897107ca03744a0891112c63c8424e840109620394499416b82d6043c4ab88ff038a129c1f2891112c6248c193816f013205f40aa894128f23df49fd416f82d60f944ab891112460c9c087891112820374490947882d7258c4ab88ff038a129c1f28911221a05ec04c815511d605bc491894101ba05aa0b7c8ff094e07140bd8155221a02641f2801904e624cc4b1891112820374200839b22a23c820b5c3270f824fea064c0c911fe22ec0e29486822f39841f7808712cd03260fc88eb0baa15dca2288ba818b152c9b0408f8a9e505a046c09322c5022e08b81d2810f24cc4b1896b1222250406e90cb0365016619383e7122100060008059011600042ee876d0bb6016402f85fb011a021c3bc888108ea1134414408d81f60002045c5f700be0002044c0fb0bf5021e3d7889903de05ba02cc16b0e6e1c4c046805910f21cdc043808f011244cc9b482eb03f62abc0fc9109060a4e140cc8cdd0192058a043c7130dca0004045808f010e45044268015225e4eac40f40878002022c0478847225e205c9d580c5051d016639b86e50baa021c045808f22660bac0c287c70aee08f40eb81f50f0e511442b886910a213f498280590939075e000808b011e04344418869113e457c428418585d64da42ea8001010e0fbc18a816d00661a340864033a2662abc019914c82db4da417591330476454c066c199210d023639b871302d602348a086e50116023c3e280cd109a44bc40f8ae100321dbc43240cd82d61cdc046871322821e12046c737030a023439b86e5113203343e2408d8dca0004043808b011e0234788816d0eda1f34899823d27f21e6c414912f10b1061643b888102db0004047808d227e075a0b5c16b0fda023c046816d0e6e1c4c3fb91690fd105b60b6800082d70fbc0b5416d83ae1fda0b5c16b030a05b43f1418583d61dfc000810d06921ec20b5c7df00021fa402f816f0fc605ac39b86e50ade1dfc043808b011e239c3ea912f0fb905ae0b5876082df47e48be914082db07bc3c8416b800211dc02f85fa819b022c047884d225e128440f80191069020e23293b680030004041877e8003020c3f8808302d600043d84059913e12dc41b40018d2a4e0c02c8089019a0004047808d1c46386416b8e2702de1b0c70d87f7030a38ac262816d0ec1061604780890c1e0f2c717416f80b202240478e1902ba132c71587f70fba12d43ef416d811e02240a0814f1c2e111471440cd82de016470c816d019905be02c816f071e48f40c2817d09564d020c2c16d10421f7c12b820682df1b0c1c6405982de028c045808f00b234c43fb82a7030a1ffc3fe87f922be1ba43889141100506160c287e2854f15cc045808f011a4e14740824922f20dcc92941858116023c0448185108601fc89783270f8106163ee808b011e02248af86e90d921c441cd9141064e207a02cc0a300b2022c047887310b22024153914700321b1497a882880b31fb405187df011e0614045808f01120e6402c86c51b722132153c08b011e022442c883f0732454480c42578fee1fb404780890732016436286e30edd081e04788051012061640191bf0ff105be0b780cd8ba618ac30640838106124c066416b8c565162066c78905d6020c25381c5011a228c3e491530f2e22743d4887b0aaa07bc38e88948107495c3b9808324ae214c045808f011a033441187891146457c37487111f2e22748b48894819b0454239915c818b18ac18d4083a4ae21b202cc08f0112023496c403385da437a014d03704bd006600c85d7017e00a42f884051ed900a66558f6300b2462c3508483080a41cc8424027803202fc2f884050bae00c48764019817e17c420285d7018a006401485d08033020c7b18333080a1a1c01381190be2175c0198f95080a020c7b184832426006424285f126a2020c7b184050d0e0ccc0138119006617c42eb813d239e0b7c066816b0f42095a062c0831ec60ccc2028687004e046406282c90065031600c82a709ed020e0138483080a020c214905505e1020e0138483017e17c420285d70946462c32380c50a0a081c7988082818b120c20290851e62298a013c48321b602fc2f884050bae50ec18b8cab23162a3c3058341004e217440983188033120c86d80bf0be210142eb801923160314a1d8317151e182c18c40c58bae17c42028019017e462c01486a1030a473c899401989061014842813b0bae46149da82dd0032061499293688033120c2029085027a04ec5318019018a031c08e8e7109950b76a1d8cab0c160d0442e8032822717c409d858305ae0b4205fd18b080a02fc24285f10bae37cc19f84831c3a3d8c1978f5b07a6044c66880c3033e027c18282dc865f0cfc7b18009231613fc20280bf0aee12142f885f9145a29ca178c2f102390c6628290ed003a164a18bc3331955009e1b9813b062e103484280270ba605c2013c13b081a0bc42f8831708c2009c00d840d005e04ec842802d0a6a0c6424482d4863304ec2068583034a17c41e9431786e617c4206813b210a14020b8c13b005a) (q (ReplayFast.packedGroup 6 0x2cac0ff8b2327320f9c81d41ff87de2c945488b2b040e2c8427981ff040228ac59442078fae036c0ff8009165108060f78a1883ff2cac03f90a508c63e0458d84b7276e1b947c08b1b07ce2c1ca568b1c83af4dac2da413b83e62432044d3690c1a042ca5a81bf103100262f78009018e408c1758088818f51d427d80090baa460c777810b0be64da416a4089a80e411a010c08900be08e42ee90090042006457d8021018e379420287a50276175c4e140c78042006402f900915d6008400c805f0bf6402423b88ec815307d4976810c8043017c80480210bf602a423a89008153017c8048021165502463528090804302a4063805f0bf6118c11c85dd0bb240240eb896106c607fc27d820100420ba41048515049907fe0eb83e50831075ea3a913304760f9400a9487037e1e72063c3ef018e022602f8088818f02a400c805f0bf6118c11c85dd20122bec2028a6306c642140eb813d210e031c26540a980be17ec80482128003000405441fb80022dd2032c00100c907960008fc883a700046ee40678002019a0bdc0010c3504be000864c8213000435f40f380023f92048c0010c9501e60008fa280c305ec6b84009812213ec030905b240e4994004805f28ea4cbc03c82170a6204241b08aa101e60b1417980d50d0604bc0c6cdbf005504be0e390b481e70c041818a2101e64192084c21709f6499483592b080f313ec03092650012481c82d809100be17542f7924f0a7e0d84348859f28f61c6c9e48dc9142501862f785ff00c20d0c104809103ee0024a3a83430bde175427d80610412017c04890e505a64fe428a829b0212515c0e9833f0056125412a8dbe80c30d8400494750bde175427d805f06d2180c04890e527f2074c3f7806100f20b2c1449379034e03541f986908123002402f947509f617542f79473240e4cdc8c1809106d20dac0e987ef042a14cc1064091801251d499b926f0baa13ec2279471240e017c99785ef04120242004d32f09f617542f7818d03fe08240049207266e49bc22794710f9602463f78e7d132d002627d81ff28ee002477581fb031a4cbc29085311bce0f2c0f2833f06e612fc33386031de2462435e8637025e024441d88251c4a11a46fe412f83fe3bac29081fb07964cbc0f286671de2462435c8f4d09f651dc2988de7041217542f787ef025e460a0f2c4fb24ca07920ffc18d03f64cbc1c48ef10a724cbc27d850706da0dbc1b386031bce4cdc82d92651dce52cc7129263072a37244038a2100f507ee0c6932f09f617bc29f92b107120db41b3860320b63dc495c8afe83a70424a2b8223005506360c692cd03a506362be84fb145e4cbc0fd8ef506e6416c9328ee7296638942fd8f9f0e7a0e3c3148ef10b520e54555412f81f2042408594571cde3a14727818d028604ba0fdc00901f5074e958836d03a507962f7947715d214f20ebc2171401074e07d8ef481430c9c0f780a10b7e1704287933b051907465ae897b16550726190823e8367123c7c641ad83a24da20c2c23101cd055e0ab818518bd055e56f805f13ba06b4625815717aa15dc2ea885b18b22d24a228c4308e217ec39e8629036630340b68c5d0b5253142be92cd18a506ce39b86cf0baa15dca22933d1885055e0d68c4b10b60d3c10d801918a6310c606870d0e7a18a44ee815718ba531462c41ad888606b439b85fb0bee10fc705847100322f520d6c6fd23f231620c2d257169105ee0de8cee82cb506c09040d3833637b2045c1ff232d01462d2855e809b034c0398c610196151c01a404b80be3912001c69f060e0a7c79c804d00a205ec14c818524ae07941bc808b000606b408a816503a610c400a804a835b3a3c0a78ef482cb059450f40039c9e38fc7238e4d043e337c2ad80028117495c0f2802b002a0f943bb808b035a393c726855900e506b618e922b0ab20c4a0c2d25703ba0614183829f053242040bd80511e7201341bc81ad022a06cc00a8981086229120d9c77703a608920d6ce471c961424023418583ba3a3c183829f1e720134727814f06f23bd20bdc29f21020144929416f84ca0a443478ff506b105ae5e68bcf147215540f78ed117a9045e1e48e1481cb0bbc0ae82da81bb0bb43ce40c9894e1d1c8fa89cf1f8e13041fa8ae2813327ec4fb858113fd00ae4b1802b122201644b38099129a2504573896a80b3016404c8f97117500ae02c93ab0056037445d402b8192255c015896681bb03244ab896712d6258c05888ea819322ec1a488ea80b322ec475805901920d2406e40c980b20df447f877501ca12b4051910308d606ec064823108ce4832064c0e5014612b402c837d220611ac0d680c912ce255c04c894d12c625044b5867d244e3d02072c0dd00b1032647f805906fa03741508573095a028c1e7910300524bf202cc0e512ce032411888eb1246258c0ee811712ae44c40f787150df201648d3411791fe1dd40e440e5819223ac45d89630462077408b89570692039208bd13122fa4c3a072c1dd12c61694118891101ca00d46da856b022e1c642aa86cb12ae0e5c2bb9322822f45bc2b540e589f215fc2a78e8a819344cc47f40999176021e04c83ef12ce0f9448880c912c623fc4a080dd010e248c0728117266e00d208bc3fd038a129c90784990e2a1c6425886d10dd6273c2318b9481cb2504043892307ca) (ReplayFast.packedGroup 6 0x181c11c8005001e0be402f80211b0234ac39e867f0c52033c090888d24563bfc09181a91b46183c0f0931d09da1d7418e41238516171468582d102820874101822f03b9033e0728238801f017c6ba400581a2033c2e2800e8007171400280cf01a208e4001800f85fe0bf479d82cc800700142e9802b0c1217542eb800302b207e455b800f195e41fc15487f51c8a33a2007cd170c12175c0a6813519d2068409c81648007001409e82390ba600ac07b800f0292000c18181a7024505262eb823900260be410a814901ca04820a4c5d50ba6175c50f802b022a339c67281490fb60de467a42158b8a0b04823413d8ba600ac30485d70c0e34ac0a08d0b034204e4a0d81211c8a2232002c5d301ee17540028ab702b2085406a807b14fa04f203dc36107964e1a002c5d3005603dc30485d50bae181c1268159042a0ab400282ff1aea34d450f9109047d001610a824d02b2174c01580f7002618242ea85d70c0e035403d8005221242e48cb9411027e0894722825480f717542e98d4314fa0d8403d9386849b03dc2ea81f9001e0e1414e9086843f017c6a141778a8629f2007c5d50b8e17142e98a2125a60aac0bb800f14f902e635e812e802702e41268012826b17542eb814d028e33940828cfe8247048c68140b98406087c219828b0ba602e417c82ff0582095c6c08d2b1a1606240a0802b03ba04d401086590e7a19b433f8cd5045d05063048607028e05046628f5f1119095e05c82c1043e0bfc2ea85d300be00ac12b815903f22adc68b8cff028e05046578f5f19d1095e05c82c10026171c1b1933325320f5c84a9475043e3a746d840b98026087c30485d50b8e174c2eb86071aea51d402f80b902b2287c999802b022a0abc09085b900f502e62ea85d303f202e212acca7028e339a126c5c70f6908fe8cb8115055d08e683c8978844b174c2eb8d0b0096339210fc5c50ba6087c13d827928a5087e986815926d5085613d827705b106e630494d11a3100762eb88dc8027004c2ea85d314fa0074009813c82ef17542e98a74827b174c2cc88111b49048e65b81471a3d01662e98a7c803b004c2ea805f0b32369400e8aaf1a86016409181ef02ed048e091858d0afe323202cc05f0b3236942ea8059042a31f202cc05f155e350c11885d70b3236945f6828b0c12181c01087370dfa1c4c0dc92230ee244c4190813d06fa37fc1da401d8026175c02f85991b4a2fb41458d57003a016464a8c910433176c41640598baa016410acc8318fd01662eb8bed00be008439b86fd0ee204f402c805f0ac6008439b86fd0a1a07ac91183210e263ea4339413d975a28445d44059981227ba00ec5d5003a16342bf8c8d00421cdc37e80c5020500762ea8123003a0ff402c4123901a321202cc5dd00be13c401087350b860acc793401d98b2161c62a4013a8ea01641bc801300b200742e285d30b920dbc22b83c90f460a94a2940b7956e33a2009c0d1019e016430485d30bae181c05b8f6120163edc1578013009635d205bc159027a3ee400e85c52051016600e80590ba6056416a80f70b8a465416540598ba617540ac81f9053a007430485c50bae02dc02c8ab7195e34d48e182f91a2e0b440a6813d19d204849019086816f05642ea83e7083100760ac821523a609e42ea85d7043200740168123043e32bc65b80b70582470c65487db1959087e0ac822500be087a112c1590baa174c55b8059070a34d4674814d02860bfc1608cfc843f09e42ea8d751a860b048e187fb016d085683b92a0811b11cc25a808c830b503c2c08e931e520a2c0c242138b021c543a6916c8403129c90141f7885a27d20ebc537208d064692b8190836b3b5c0e641918bd63dec24581b502da15bc0c88cc92042485c55c834303ed06462b781d7242e13ec0c841d78bd605b42b781b51f720804720813f05a209ec8ca868903ad08062f590531ef5078612e89d3066e27420dac92b02da15bc2da83cb06e64e9428f851703c243ec2e58def0ada3e04720922c8323179c85283690a8505b6a3a819127a60b6c16c8e9f0476058484340ef82ae31d463781b5173d02a6599892d01de306c0548c2b159209bc4e540ef81523e340778491178103be077892d022a29342aa80a1184e0f9c5c240ef949a02a461585d3184a08040778c1b03de47e437e89cb0e4a1dec5c29343184e3e5c5e08c0504fe1b7a077c0a902562f040548c2b18223e34231816d180a03bc9954201892602a20b6c0a90ba634bc4e540a9806a2b24419802100be1cf4314816d184e30949a18c2a811f1f5c0478b23152204cc594820103fe175427d8009021a02a40f98e9083ff2c840998b2900421cdc37e81ff164e2c949878a1884032a4410982011641084e4ce81ff164e04cc59480210e7a18a439b86fd00be2a44771820d83d647e4592413383fe2c9c0478b23227201fc8528f8108c62c6c59581331649023e0ff8b2704262a4459581ff164e0854309874b0e9a1c4c37f8b25011e0a2c1068b210aee2cac0ff8521164e4fa42cc823104b228642a78765044215dc12d8df4811f023c50c421583fe2c9c1718b2509f20b6411885690e261c942d4854f1431024604882e4842715fc592420d965607fc59385870a8e16a439286fd018a2862103d49d004108061a4899c83ff0fbc595807f03fe12d458e41ff964a))))) (q (q (q (ReplayFast.packedGroup 6 0x368c1df835506a6148421d8d0b243e0b1402e401f800a17142e985c9003e0f1c1e483df08ae367c07d85450026350200fcd9f198a001400f802d00a50216113835080a7000c6b38d4306f6364c11380e1007601f431686b3231213246cc402d803e3314037800500060d9c6b38d430086089c070807d0c5a18bc7e28fbf0c76536c6a880531aae021433a802d1b4a15946cc4053850a350c0018d6700a603ac8488ce080a7025457690ef0fd636b46d18d0b052a3f0468a402d8006359c57b913507260104670401f998a01bc00280030c12181c290809706ce534c6b38d430086089c070807d0c5e189401683cd06ca366400f830900a6223420b832d07260e5467080eb014e45ec78f87d304b1014e2eb9340805b001404b8367008633146a180031ace089c070807d0c6a1a4c317863b0a4201bc3048607086606f444680cf00a600b2067cd430006359c2ea85d30c0e097c6708055156e10641c98040805b00b407c8d50805b172476f802d2021025e6628005000618243038d671a860dec6c9822701c200ec04b8433037a196c4468d9900b600c204bc37b000a350c290806f00260f941c58edf218e0172045ccbd198217142e985c9078a0f241ec8cbf1986115c07d84351c6d01be662808b00de148400185c70b8a033c1b683730a86364c9c38d891ace0a1c185822701c243f431686350d661a4c1aa9189077e36646d180970f5a04e469540cf800a350a045c0051a8633140678d93007601bc06785210006171c2e281411ace36042a19387044e0384133808b050e01f409f80f50c5a368c35982e1231236620a0c0cf06f504fe0cb813e819f01bc0028cc51a86367ca6983630026350c01d80031ace0384113807d0c661ab4317863b1b02182430384d107ca0504067888d082e054423f828f205642443278d2b19c2059c68a40cf819e13943d98da3086e342a067c03b0006359c11380cf1b0105066a1803b0006359c1138d810c12181c0de888d02821864067c0cf1a5505066a180031ace17542eb860704be33840209107156104fe1df81d281b3000c070809b1abe186421a81bd19d901be0378599000a000c6628d671a8636046d18da501c2089c01d8267032e0f0c0e940c3844e12ec020409b8006038406c8cd280df00142e985d7079201bc06184cb07ca0804147878a80df0f2425880050006026c0218d89198a359c6a18d8101c2089c133813f01ea13941fb839300fa18b43178ff50d661aa431d8625008233846fb8d99061a0cb4037846306da364c4f0891d23120e0c0c9818f0bca1b62037c6090c0e367c20b806f111904fe0018d67198a00146a1822701c2360404d80431a5601f431a8693213904e60018d67213a3602067c1532055010e0218cbb009232ba04dc367000a000c6628d671a8636046c980e1044e00ec04587ad09ca378c03e8393075e18bc670863b0081022e662803b0006359c11382671a56062404583b91b320e9ca5b8ce0811733140018d6701c2074a002c029000901766a683dc800b001406785d50b8e171402e809b011604e42a19123027b0b04672413980b20012045c0cf000a017404d837b0baa171c2e2808b0272329a04dd475000617542e385c50ba6175c53e804b270e150c1e582bb042e0b543f382c701a9022e001808b1aba08b409e809b19e104f62ea85c70b8a04e6891854300b104a6293803480b3175402c408b8252174c02f802b0286051c04580030baa174c2eb8cf319da339c88784eb0c5a12543598433258a04d62908a7c8117017c2ea85c70b8a174c891854305a200d490f8d4c80bb017400280cf000617541b68cc11ac63614070822d221e18d4349808b19ea448c6a780f984ca0a42045c0031ac600f411685d50ba629f4290808b1a12026e0a181dc8117000c6b182c1026a353a02ec005019e174c2eb846306f6022c04d8cbb00ba329c20b81bd0096053c94f846f195a0714594409b8baa175c082808b02a605440a585d50ba6175c6788ce519ce00f416082bd19d6017c04d82111c5a139409c8cf70a8e0a8a04dc05f0ba60d8c01a852519f6034c16c408b8ba6017c0154005800618242ea8607000a534c6628d67007a0384045888d22463544110816e811700141b68d9f037a10cc66281510ba603ec0154005819e18243038cc506f636246c9803d0616022c44680051a160b040018d6701c2364c2e385c50a863544110826d1b4a08dc85e8d568117000c6b380e10baa175c891808b1aa2465c1ac80f90c5e471c31d8d570136092467040058006359c0708d93028649543168fc50022368c27086390866001209cc00319da0b0409a8cea80bb17542eb8104806317542eb8311073e0d2a014c05d000617542eb860703f200c4888834b075e00a2067c5d523be32dc0678d74826b08841328fb106b1033e0018d59045a040c2d38d7700f6033a091ca45064e28ca067c5d300be289a03dc0031141010e01e803b1a71000ea3a8002804b2b4c56240138baa174c2eb8bbb09b207bc5698c20801f3edc3fa40058ba6175c02140038ba60014816800f00050016001800f000a000c07b85d30026171416a82f900be34ac01282d120ca01ec51d40258ba60b5417c8d81002618242ea8607058204fc0128d510036442444682711ec2350c66280df097900162eb80030ba6004c14586090baa) (ReplayFast.packedGroup 6 0xf9c1f783f328ea001c84381a3071201046b28d011ac634746868d61086e134c60040418b92171422d822d221e18b47e280411a1234a47eb8d128083175c1f785d3177500f62e285c9001a116c00283ef0062000c2e985d7007a356c6be80411b0100f62e285c9001a116c002800306ce0fbc01885d30bae00f4a698d5d0082361201ec0050062003402181970b8a172422d83e707de018c00185d50ba6175c01e80471b3e342c6b38437029600940fb80e104ce0c9c8208bc900fe18b425c8108808f0014018800d008617142e4845b07ce0fbc00185d50ba6175c0238d011ac610dc01281f7064e017c5e34047806200142d2803a808717142e4845b0bae0fbc00185d31aca36746d18041845a2eea006c00500060d9c00080310b4a0af40068d651b0e368c6bf803b81c208b41338292801b00142d2803107e60fbc00186070b6a00341b383e1007635e46ad8d211b020384116910f03363cf4a3a8635039e07043498261052d00ee00285a5006200041f983ef0006181c2da800d008200f401d8d631b3e08b4297403b800a000c30385b507de0fcc0008043007634aa021c031000a000c30385b507ce0fbc1f98001008600ec68e4043807a065c2d280e1045a099c88781d30c6a1bb402885d50ba6175c4fe8c61097243542b0404186ce348c01dc19b01a648fc0e7400d86ce000c06f800d29a635746c29475045a054c85180811af2432431a400d800600346b18d9f045a51d488790a30c6a43246be40378bae0482000c031000a16940018607006e35646b9803b0082347c1f983ef000235c4269804306ce35ac2da8d7500e251d4116863521461a4c70f8d68808735c46b985c50b9235b422b8435165d00061f980031ab2018c2d2860706da16d46ba8d6d28ea08b41df90a3000235a2020c005006e00ec0cd80f507de073a01dc3ef00060c1c07a8301034e18242eb86070396480c03d85b4806f17142e4803b006e116a01dc005005a00142e985d70eba35c2018c0050b8a1724018803b1982116c016403b800a174c2eb875d006200de1b692988063330c0018cb5000a174c2eb8607006233043ae8433089232f403483bf07e60f841b985b5198a32eca3a90d921461af465c8267032e04bc0718cad288e066c6aa87e1050e017c0948cb08063000c00285d30bae181c0168433037a329c0809419232e097c1f78abe805b174c2eb83ef0421007e001819700ce03cc1338d46800b000c002801f00de00b41bd8031196a33046578097045200da018c06f003e00b41bd8005000600c46b18d331aba08ac28480378baa174c2eb8a7d14ee28f41b18d52806301bc00f802d06f6001402185d50ba6175c070822d00fa18b47df8031006e29f4290836317760f9402f8a77143e28cc1938d3929b6352a01bc031000a00b402180e1003e08b403e86350dda01bc1bd85d50bae014c290823306c6040c2d38d451b1614245de855c806300140378d3f003e00b46c28509045a17542e98046805b01bc01684c91b2e01bc0168cc10006358c0028d3f00760d9c6c7801f1baa1484029402d803e0d9c016805928ea000c0458031008200dc02b80df1a3a1eb406c8d64806f000c3038005006e3aec12c801f06ce01bca6b80eb0baa175c020908f0062022c016805928ea171c2e285d3018600ec04280a70c6619bc06780f91b22341c4338d252112034c1ef853d009903e61e4811702220fda067c5d728b5030e1b385d71a76190c05340378062022c002801f06ce026c02b80c31a76333c01b80a6818700ec042862f0c76029c8488cda814f17542e981351ba9015e002801f000617542e98d5f1a6608ac01d813522390106018808b000a007c1b3802d00b251d400185d50ba6175c1c983e507b20ebc1f4809b030601046af8d33045600ec32d911d0866078c2a380248083026c11680411a76333c1dc803703a6375432d826904ce148421a8d451a6e434c6a0404180760214317863b0082336c6ea85210a461674671403181160014001803107260e7c1d78d3d1ac2030c66e40318116001400f8367005a01640379475000617542eb803101d6535c1d380571b1a34f46b0834b00760214184862d0c661acc337916b1b360f2c1fb80d509a2070c0c190631a4d00c60458005003e0d9c01680590006174c303825f019e026c00180311a7a358466e822921fa407484840318c1217542eb831100623c54053408b800a007c1b3802d00b218242ea85d7011632fc18883a7073e00c478a80f9014f410c554818080b3171c2e282870a7a0162045c0a7003e000c65a8005195e08a40378367011651d4304813901d6535c1fb80d509a2070c65684ed036e06ac65c413986ce32f40028caf000632d400f85d50ba63294848863d1fc204d48c440f98006181c12f85d3019f0a3c4cb40a786ce32f4187806f011600146578003196a00b400f8393075e3294020863d1fc245ac8c48cc70a420b3a04bccaf0a1232ea037c36d005a377c1b6801f0baa171c2e285d30a7a29f202ec11705b5014e02c801e805b007c2ea85c70b8a174c0bb401f800a000c037801f06da0dcc0218d89198a359c6a18d93010a18b4359802d08664b1486c8521077e0f046d190d31b4900b600f8cc5000a0dcc02180031ace350c042862d0d6601bc2e985d7005a138424a402d86da364c1b98d890616)) (q (ReplayFast.packedGroup 6 0x31345c984230ed22f3a018c001006200b400e802900421cdc38986fd00be055c2ed80070d6e15c462a4031803a00c4014402d805a281c00e802902ae001c52e80210e6e1bf402f91f901622952016c01d005200b4018c0210e6e1bf402f93bf23f22b62016c01d0052008439f86f70e6e1c4c02f850702ae001ca3a913305d64da4118823b02ba19f41f48015172607bc7c782430ed2043c802816b187a12ac00c892720d21352014c031005a001c014868507de2b6a014c029005b001c2bb8039005a00dc52b402d8aee001c016803980025112016c01d02ae017c80487351e2e00b40038349021a07d40f985770bb600dc4228c3d293e1e7c61d82e3030e215a01bc01d02ae017c804873d0c5200b49a1803720d203ec9cd4037805a00740ab805f20121cf4314934327b6313442780da805b000400e8263000e0d2408681eb0aee055c2ed8c55288a30fc3af8bd108e200b2018c001003a055c0038031094e071456a805f188a3a4c9398c468063296400e81570bb600c462391f70ab21cf43149343188900c60008c39003a055c2ed80070ae23e5c00a8bcd03d611c4622802d94ce04540a24029803a017c0ab80070e8e3a4c56c401d803a312408f8c570052316c00e8c4902ae3a1c768402980022b740038b47054249cc175936902d20c1200fc0e520bd00760008add000e05b462d8c5702ae15dca228c4110aa00749a187231e2e2244605801f01b600d200fc15715ba05b462d8c57003a50549a1401d8002298456e800702da316c62b81570b0215dca228c4110aa153c01a80db292a485c60581c917a5005e175868522ce40143a3913326d2442c6ff815f03e22a52009c1bb267d003e0ef8e410481003600080fc800f268492b89d913b600340038156801b27540ab89d90bb613cc8458974800f262c01087351e2e1cdc38987c3018e275a002c54d15c9000e0d884dc8003000430485d70552003400380050002000c30485d50ba6181c1b785b5270e29f46c98d0b046a2232006c007000a000400186090baa174c2eb86070b6a0aa4078836f2172056c9c3805514fa35d44468d43057a333480292dc800f001400186070b6a001c2e98d9f0baa29f40028da10006358c6cf85a70002171c2e2853f0a6234fc1148102800f0de40004005800217543038005009e07e488881df04b500160008379001a003c0de8433021e001c00285d30bae391410880010ba63edc88682d4801f001c00080030baa174c3038d3f156e3edc12f400d800218242eb82a90c0e000c006825f000e17542e980b6800f000400380ed2106003c00080030baa181c0ad80bb043d003e000800f00be0de46cf400f801e15f402f90090e7a18a40098463001e00040039083000617142e985d70c0e1724108801d29a2115c12f825907aa0a0c3e8401388c600042ea85c50ba6175c2e483ef06de115c716820f1779003e2be84b10022000c3038001000e420c076819f002e09642eb800f11da11d4560400f801e000400380131f3a33d2009c007033e0f5c27184ca801f0004003908301da067c00b84b1001e15f4008c05f25d1003e001860704b2175c47681151581001e2eb857d000e12c4008805f25d2003c77f40118c12181c007803700be2232003c007001f175c0008609001d00367db8000800f001c00085c50b9200dc1bc836f08ae00340088da31b3e364c21a81bc8023175c2e9804a801b18242ea85d30bae181c67a888d004a155c5dd4007800218241bc84ec800b000400283791ae200042e285d30bae1724108843300c23d94080836f08b900161f780010baa171c2e285d306de35d40bb80011aea51d41ba8d6b06f235c40018d590a620a1c69a879d045214240dc85d50ba6175c6ca4001800a181c00183ef0b6a001c6ec8000800f001400186070b6a00141f783f300020f2414392bd000e025402e400780020f2400283ef257a0b62000c001006200142d280030ba6175c003836d06e600346b28d871b460384887822d0c6a1a4c00892990eb900460018d65057a1ccc6bf400d80060dcc1b683e707de0fcc2d285d30bae1d742199299057a00346ae8d5f1ab60c2c1df819706a61ad47f086610022037c04d8d1d1e7a18640b38ced21423432008c0630582007a006c06301c200341df80111b12360486c819704ce02e2008c3bf045a00446bc90d920de443a008c3bf01c2065c13381e4801b360c6c9803b1af5001e00285c90b8a003422b800707de00c41bd80030ba6175c0148bbb002634cc1168d42800f001c006800507ce00040188063000617542eb8d9d1ac635f46c780e104ce065c1df81090c5a0dec6cf908f045a21bc03e81e51a9e00e421d945b0279001e2e485c5001a115c2eb800507de0f841f980010062000c2e98607005a367c161880f0b6a364c6d18d67057a001c0708d0b1a56004426986690d8100b6006800507c20fcc01880030c0e51d42da90a3000e00b46848d9d1ac634a46c7822d028e00f4825402d801a00142e485c508ae00b201ec0110c59003601880050006181c1b385b5001a00f414480411a0a534c6c38d5d1b0a0654a3a843701c208b48438131034603fc688404185c617142e4845b0006181c2da857d07ce0fbc2ea85d30bae01046cf8da31a1600940fb8437064e2f1c78e8bf28083000c30385b5051217142e4845b07c2) (q (ReplayFast.packedGroup 6 0x24c02a8015009602de12591328097024c02f80210e6e1bf402486e500aa07ac8fc850d110e2ecc2778ba726d244cc2f7804b02aa0924557807d173201de8ee800680eb024c00a406d8092017c0498b1900ea2402024c049012602ac5bd8b7f0bb6008439c821316f1012605580210e6e1c4c0248bf509e6001c8f5823122662c9a024c00700421cdc38986e50dfa017c0368077104e2fe42799223070247ac02483230462187416f840327c501de010873d0c52017c9a1935c80db02dc02a80210e6e1bf402f85070be647e42868bf90b7a3e4425a806d00ee023a05bc05f0126008439b86fd051e07ac8fc89bc8157017c01087370dfa02dc0f580ab012602e4478805f00421cdc37e91f9162502e6055805f00421cdc37e820d016f0154049828f00c6024c05580b70bb6017c283808f142e02cc84584f3162502de0478b190167008439b805f0ed102ae049801507de01542b9803700aa478c9b4948702d24304066409380aa014c04940a7895a057c215409380820f9c049800d00a9024e02f80550af2024c18e8eff1d364032049c0210e6e017c29481ef12ee008439b805f0a5207bc4b980210e6e1b3c79a800680cb11c40494055814e0154283841900ca264a053c0210e6e1bf402f850723f202ec02a805f00421cdc37e91f903d6005439a8f170e261f0c03290af141901564c2805f00aa2a8c2ed8a9100421cdc37e83eb153a13cc91191f9082616aa02ac0071546017c804898500be141c2f987370dfa029c190925f1536101c02a40a79e1e398409b8a9280e3173c03840a59da603ba043cca127ca30ba03bc0771f6e0fc4886407790020a6414f91f5038a129c01b825302fa01dc08b89ce80ef129c0e2803704a605f40038155221a3a0c12882a1092600342318487091a249400a8087002601dc0468deb004a3732046ca1f21c23fe4875402583d6005400981ef0245004e4f480a515e2319c01580070026323c00c808d17d2032c08a90f91f11004e5788c871842001c01289e916b6323c43e84ad014601440098c8b0b023e9c0aa80ab07d100961518c21014e319c5ad8c8f123e2e8c37586e50ea21bcc4f490031a620b8c01284da814f27a4052cb5b15e2027e2538acf006d02365f4808d13d1026e25a800680231044008809f0032026c92b8b5d24ae001c5738b0e813f027c92b8b4a813f006404d8c6718d2017c2c083a325d1026e04d8c8f184603ec2ef83a31ed5026e48f805f01f60292008c02d073a2fac2c0800717d601fc25a801117d2495c590402d805a026c5f38019183e01045d0809f1916008439b86e5191a4f04003409fa4ae2d6204dc02d01362c9c04d925717f6008406387370e6a2fbc3938bfc8137026c3af89aa813751d410d812b00820d3c05f913326d208c40aa800704d6026c5da88110f79026e135800700421cdc39a87390dca3c5c63c809b27160e045d4409b800e09ac63c939f271631aa04bc577012d00b6642802d17e9025e0f9823d25aa44cc074402d825602fc6168c9d004200b464f408b895a028c00980b305b102262528036810b05ec35a4081966a0204042819116622a4c2b980891612267c01c8d31000e2cbc0478381064e2cec25a925b2732118c85280a8810b2cd459d8a1b01162cc459b80850aaa1c949a1408b933e2cd459b80891612022c597800715ce2cea045ca930aee516404040899526014c4cf408181022ce2042c6fd010a03140544081811202045984089801202a401087351e2e1cdc3898089166902062f98b351672008439b86fd00be02048fc40898f862cea001c4d50b5216bc1e1826900050216367869703de021459c85e71ef617f4231808f11e64e3c08a85c1057102160f786fd0aae47e459a408183de286a000c00103ad01f6000808880f700040bc407980020c52038c001013d01be00089c280cf000436340238002008a032c0010ef5018e00092a280c30004753405d800214ea02cc0010a6d015e00092c680a7000471c4051800215c2027c00124e501360009184809700042e840478936455c26b4043800234ba020c04300820e744c24041873a0f9486d88d30082011c34281f9132e4aa426281e101f63aba023c39d07ca0f6486d836d008613140f08371226619547b881b480870e746074041800215d485f403d83c2135201dc41b14cd00de000860c8063236c4c987c3039900b609b80068007135426e8003031601e200ed34f000f001c7c0801d233a001a00ec007003a495c47a401d82ae00b4018801d096e2cf2018c031000d00b6003802d0063495c596402d82ae001c00e8b3d005a32cc099402d88da178c21e924d015a0454367812d10621bcc13a84d71e0200a617281b10d4a019200ed257000d002e0f690a6800f055c016803702da007401087351e2e1cdc38980310f86002c5a080290062007401087370e261bf402f85db005a002c00384230d6e00ec3b88b0a8077002c0ff4037800200c400e80210e6a3c5c39b87130dfa017c016800729221a14873856f154e1f0c56a877115ae108c559403180162d0a016c00b1686055c0058b45048a0072014cb3f0017007400381570052008402f87370dfa00b41038031001607bc8fc8c5480630f9c014802d09e2007402f81570bb6217c00a402d805a007401480210e6e1bf402f8007006200540f591f918aa) (ReplayFast.packedGroup 6 0x54004803b00662fb401885a9005900c638980308077031c1b84033800644cca3a82eb26d2002400a80050022475c0198a2f0b963eca019c5f3046210bc09080210e6a3c5c39b871303d6077c01881f50066044c289403381f600ea004c011000a005400180210e6e1c4c372868522664da4a3a8349018e001c11e815502be04340fa851300660024052403380421cd478b873d0c521cdc389805f026e02a43e18e35185900560088003000a00fc008800304c6008439a8f17000a00cc55c8015000d00fe1318684802b264c4cc898d27722642004d019281230c2001c003000a00440b68f0e8007001400880030012005401f80c7135e527c4d3403f8ebe0d24010808f000e031c0258863007e2d3a025c08f000e008439f86f70e7a18a439b87130d9e17cc02f80a519b21fcc3dc81fa807f1cd478b87370e26218c3e18b4c802b004400480210e6a3c5c39b8713018e07a2004cf0f000b00144418010800b004400a800507de00fc004804b000e008439b87130dca01445b78c9f186a4f0c790405180a2027c5b293f516d501464fc93f513e5012e01087370e262ecc5db8bad27d208c48998b18807f0044086801503ea07cc002803f0be200444d780c71fa23b7201fc011017e17cc04f8201018e05c42894015800a0fbc00a87cf002e2a8a00ac999000b00fc00a8005130901262c083811e4216f42b3403f87de001400a89950006527c8578990802b0054008857707de0014441800724fe00fc2ed8f93117200441f780050aee0054441800724fe00fc2ed8f930006527c06388b4807f017c4de90090e6e1c4c4df818513610056008800500be40240638f56800b004415f803f002a017c0248a9d00960a2c7f5900505c60aec3f28959000a15f49558af48097017c10c4049807e091400a403f802215d401c401580220fbc253801520da12340f38a9e802b001c02f8011021a402439b86e5157a2aac57e93fb02aa012a008c0150022011c4c74015802a004402389ea802b004400a804713c900560088047002a09144f3401587de004402389df0022005402f90090e7e1bdc023809b24ea0b8c02489b9003203ec01f404985c6011c238803f89b6269200ac011002a017c80487351e2e001c9358581008e279a00ac011008e277a008c05f008e005401f801120121cdc39e87350dca18a4033804926d20554003805100aa4d0c6324055a39a47742c0802c80a3017c80487370dca011c631913b23ba307400c8be48093005401f80670d09004601f80150092011c04f8c69000e323464480210e6e1b949b4801102aa2fac9fd8065174901260238af2807f011c5ae801500421cf4314804700be2d5c9a18b58802b0054253804f00a2011c20c8a98802b1a1401f80510042005402a8049000d01560238b5c802b15cc01b8015297e4da2024c739008e12d409b939f275e012400c8b8307023072024cbe507022dda01fc05100be011c63490090e6e1b946318685172e00fc698807f000e4f0c9fd403f808e2d2a00ec041051d000e00e8a15007e01540b6810300be0074024806d0f5611c44c185fb06921cf439f8a350c521bdc001841e807f017c0248019007e293c3ec800680db0074523403f80aa05b4081805f0aee0074a4a801901f617ec39e8629298a2a0200ec05500da017c0b6900902061cf431485a900da01540b68103003a15dc01f8581292a290200ec04908e20072036c04909a21a144b64055808e29e40038055269e012202ac049008e39ea024c04900aa0fbc4bb405582060124010873d0c52017c4be8982809301241f7805500cf47d404f801680ab01241f7810300421cf4314805f14524d0c511404b8cba430a024ca1d008e2994010873d0c52017c5378a690d0a098c9a18102808f017c01087370dfa024c023828f03d6144419091f9009201b4003840507f214a40878ff303c23e444fc404780421cfc37b87370dca1bf402f804900da001c20283f900aa12ac059804b23f214441908529021e3fcc03780b7008d012e03681eb0b9a024c033805f000e012c2f9807501720e0416a8ef0817301b40248021000e1014040813716d502ce18d8048808f03ec023406f80da012420280fb0956008439f86f70e6e1b9437e805f000e0fe48fc8511064214a40878ff300ea011e0408b4f0966011a036c04900aa006404980bb051e030c05980b903de046408d806f1b8e012c003806d0566020451484f307021c22061c0b90092024c05d828f0166008439b86fd00be529c1909223084102ee0f580b980be008439b86fd0a220c8402491f9016614a47ea89a88167008439b86fd00be0124049801503d6144419080b3294e043c29440b38126005402a850701574da4a438199035901b60108735056601b42ee84f1166a170c200800680db01bc5af404b8092001c02a806d00421cdc37e80190096154c049801503d647e45c38137176501b6049804b00421ce403680b9163101b60498b128097024c025828f00be00840f587370dfa47e4589804900aa024c025805f051e07ac01087370dfa47e45d78f6900324da40038b871eea2e62025c0490126015400c804b162a2e24570936917363dd4003404b809234c402a4049812602ac0108049009602cc39c8b13162a01b405cc5db0425012e02480210e6e1b3c37e805f009609f415b88f08097)))) (q (q (ReplayFast.packedGroup 6 0xcc003815500c600140098231002213cc00680350e321c44375874f1e42024c01e8b8d010d011e049803d004e3e9a021c0070046027c16c80110476010c022c005002613cc019800702ba0554011809f28ea018c037871f07b60242021c3fd011d00ce01982da8077100404040358ad247ac013403385ee008ca3a8fbb05bd008e00380330046013c16d4023804600cc9b480a88047010c0118033000a004c0088581006a01e41c093cf260202cc38a80190df21b44065807f256e0adca3c4035802216040028013096a0b7c1189313159900ce0198067008600140118155006a00cc07e8047002601e401d801901760764008403b80f201fc077801080670014009803b00661ba4388806d004600d4022406d80da44ca022c0a915ce0042019c03b02aa008c01980108077008c25a803502aa00ec00c8043012602548038f84807700d40aa8023000a004c02184b5014a46ac37486eb0e221d440088087004e19f48a58616806b055407180530122013c01180050026004427980330dd21c448a491ea80670e048af935327f602cc00c807e8047008c9b4803e8047001c0aa8043007a00140098023002100c601e803101b20302011c3810056008c00c803113fa3fe2011c033017600ec23692f8800b0d240b6804528ea001c011875f007e00440388035017e0014048407181220044069838101b602ec05491431701008e003816d008a51d4008834900e2008a037c06f0b0200fa038c09100de00fc9e780db0101008e003816d008a00441a48035017e024427c803f065203ac0114045808a01cc0b6809700e101ce2e5905a80e30baca3a913c808b1e5c038852126d20bac0b480f3290e0112002c38101d600149cc4071806a15dc9b48169290e49ba011c08f00320202010c0cd002600ac0118073022a01c4066801300860384050802080e3004ca3a936905d601c4342407381ae004a038c155000e022c0464023805601cc23980fe802f005c17580bc802f0f7c00b85770046217403a80df1ba2005c2bb802310ba0f7c03a80df10562efc182823d115a0b6c0d0807080eb071c0df882b01aa08ec16c402387be521c8999369038e08ec7834017802e01d404f8a7d004602fc2cc8e5b01fa1cac759401d8142007203ac09f00e9005e0258017019d01b6036801081bf0354176940305b1008e2498a050046030a013c0870b0200f2011c1b3021e47ec7f9848d1d2e10240119269005649b41ba80270529008e073810f1d2e173c2e681b31fe612341a091fb01be071c0df802300563ce411140df9d2e10247f981b323f649a41ba926d01bd039e0e2810f037e0bec74b8f1305b5009e013819d01f1009e19f8013020215540138013020203ec073809f0aaa0082073c01301ce035a080c0e701f601bc073805e80df02a404f806e81f7039c07c83210082040407d8047010e02dc00384b303aa0042080d4750032161406740fb867e004c2aa802d01ce0cfc19080fb000d03fe2aa806681f7004c008804101c207549e784b30065039e07d80e7019d03f60f7801281f703e41b9834106ce51d410484f481f332cc01a833f0026152c013833f196600d4009854b0042038c53e40bb817600cc259803a81830ff44cd40978276025a05ec0c1017903ce51d877c815b11a405640f188ca2dca076d3cf000d03ae27c8381284a4c549ce40e99f8e0fd485b4095810e00f44488010809f013c07480e31f2e02e2027c0e30172025416f80eb049e013a075c0e301d607ac008816d0026001c076815501a60244077c3fd219903b604a82de81d7014c073406580ca00f40508030812b0a0404a831e81d315cc01c80e78172038e1f3884101c6039a012c0131ef200949a640e7854215cc1f08def22a603a432480e681d300dc16381751bda47f2071c3f31082165c8f183e101aa0bcc858406d89e608c48f54011802201b2001c00308290236001808c81c3000c87540138006004a06fc0030319026600180988057000c0154035800600d206cc0030b29035e001880a81a7000c59440cf8006265a066c003143d032e00190d4818f000c2a240c38006391205fc003102102ee00193b08173000c4d640b7800630ca059c003182d02a60018b6c814b000c5be409b80062ab2049c003171502460018b16810f000c5da407980062e7203ac003130101be00189fa80db000c5b44067800629b2032c0031519017e0018b0280ab000c550405180062c12025c0030f95011e0018c76807f000c5b8403d80062ee201dc003186d00ce0018c7a8063000c5ff402d8006294a013c003142500860018a26803b000c4e0401580062fea008c00313ee000c015936902aa0bac00380111942027c03c8c73002a00640ed8bf6802b000c0038c9d1942224c61780870f1e3e9c0d881af0b12162c048401180062bfa007c00316062bfc2c08b04801315d419c80d6800b12d403f4003800a0044004803b000500260088009001e12ac00287970d09003e00a80210e7e1bdc39b87130012000c00280112266003c013857704c603ec00e9033005a00f4052402d89520d1436d8fae802b0054007c00900060044899936905d61d24a03932505a2172c0078124802b008439a8f170012104400180050022011c13180bf03c200b499a921b13d9002600280030022017c02380210e6e1cf439a86291e2e) (ReplayFast.packedGroup 6 0x9c08a800700263e0c3678011003e005c00c804b0106015a006c011003e003c00681150079003e006800f03de152c08a82e7007d0036007800d0a9607bc29484f1018a1bec38187050daa1a7415c85c1083a0c94195803d0e961c1c2f0801d0c2214ac014802b07f62182014c2b107fe170a006c00f018a003c014846908e6152c0f78529014213c438187050daa1a7415c85c10b760ac420e8325065600ac0398021001a017a014c1ef00520312015c74b0e0e0074308852b0a5a0efc0348205010a0d4a014c7030e0a1b5434e8a3e801f077408a8067001e007400c80170022003c0458030803701d4029804c8003000400240158b4a00160148005002a010c2bb803d007e006c020806100221604078801e803701ec04480570036001a014c005005d006e9e78048802b00140178011005215e400a80a30056006c03580a71f9900ae0148015000a00bc2568579016a005a014c011000a00a40ee801f007a011c02485550ed21c949a1803e80530014021401b814612b4447817f010201e407a8f06802b0114002c011000a045400f401388c601b2002c015002200ac00f8037005201bc00d82e3011a004c00387811036185400280328037001ca14801a80df004400f807f011e01f2014c0110056007c01b801900ae022c2f184b71062162c2c486f5015a0624014402b80e2004400f8031005600dc0378087009602842aa8055016200ea043c037005601bc1a48055007603b4030c01900ad00de00c8011003e015c0338469002e00848f686cf0de61c2c003401d8b1a00dc2c6858700ce005c043806d0056010c00e806100ae007c0f692d6811f1b3417186e30035021e00b8001002200641f3806d003e015c231808f010e49343698701018a016a043c001003e1784023804909e2152c7a482b5010d023e025804100aa13c42a5817280270aec009408d857a004a035c349020a01aa045c0571116007a043c4f100ae010400f83fb0e5e4eda000c1910001002600481d081030024978407f80121102035c00900d501f6004887480f71224000407980121b0a03bd139000101d60048a9880e70024551407180122a5a037c009134501b67bd800080cf17ac00040658bce0002030c4910001017e0048b1880bb00245a6405b80122d5a02cc009134d015e004808080ab0024586405180122c42027c009161d013600489a4809700245a54049801223ba023c00911f1011600488a88087002447e4041801223da01fc00911f500f60048900807700245a740378012288a01ac00916a900ce0048b608063002450e402f80122362016c009153500ae0048b50804f00245ae402580122daa011c00916c900860048b52803f0024047401d8916000200dc2db02aa01da00ccf810001005e9b88000802b46740004013824e0002008ccb30001003e5148009a4ae0002002c001091617b2001d0a50003000c0008031019d000e00a80b88003495c00b8001000a000400b9257001e0044899823126d2038c01580c30032058c0d281a100060034004835b00390026a3a8019002e44cc11e84fb1159000e92b800f002e51d4899801b048e006401b8001047a08c407184af000613ec9fc80090046103a001c0130006009200dd36924ae003c00c861f229d006692b800f0002005c2f780070242030c0158011226608ec118936902aa0bac071801b020e042c0b082d1059a4fe402c805d00260064182801f001a346c00e401f805e007c7a884cb1f350066009802b01c6015c7b089870ff60084006808c8003495c0078019002e17bc175913326d2038c823800112de04741ab809d02c6187c02d80d107220c14123927f1dda28da000c2eb002e17bc00c877d26d23f4c92b800f004e001c071834f002644cc11d8155005a3c4c0b1804d0002006c0198e97003f004426280bb003e097c2bc8047071e0e0406b8f02803f00ac7db801e806700ac07180571ec2035c3fd402d8032038c008815501a206940cc8305048e00dc93f84a90176011c1c6838116023ab2013d257002e0d3c00780aa803f02641054017a4ae038c1759133017e1664007801104624da40aa8007002e475c00f8019004d007e0618121003e17c408982d10342058a013c0bb0f7a0104023401f8422125472b4005803e44cc5578249049608f4002936928ea17bc0618121004e07f427d93f900c201ec03e8211092a031c7294027803e00149b4801b0c3e521a012c0130022008404c8f78803b004c03280250b02009c00e8102804b004c27992e7004a1c5406686f90da247b405b802d012615542664023a5da018200fc0050171006600c8023090a007a011c485003202bc067401f819e008c019800500260fac2318055007215ec4e780c9003d00ce0028c0e8063001402a800f800a012c01180e501ba00140118c0f01360044018805f00720714182828b01ee4864028800f02aa001c2d687250dca1c4c02440318046129c07281c500720014025856f00260fac23180e880470014342401580aa00160088033006a008c003815d00c651d417a803b00320f6c002801507fa0112002c023013e00ec00c8005002613cc019800702aa00c42c0803d07025094069403d8046027c048403b807600d41718033000e0554011809f27ca00fa01dc023013e020201ac023013e010c00c80070076010c16c80230032)) (q (ReplayFast.packedGroup 2 0x4f0401d4017a76e3c3402f838100490026008801900ae003c009801f064e002402a8465276e1b3c96b80488027003403b80330026018c0164013801a0162007c027008e001400d804f00ea0044006803500b6007c0328013022a01340088573003e001c1c08f890072012a006c011001a007c0008067008e) (q (ReplayFast.packedGroup 1 0xf9c0024003802a004400c8057001e004c00f800d000e0024001805100ba002c01140038022006402b801f0006118c7b386cd0d9e1b8c00b80550042) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32441 : (runProg 6 (evenMask 217) (s32441,get4 s32441 0) p32441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h91 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4535,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z5789 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z6889,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4691 u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u71 Z1169 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2269,Z5855,Z2269,Z2269⟩,⟨Z3517,Z7337,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4837 u32 32) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5309 u22 22) u117 117) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6190,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z7832 u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4919 u14 14) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1879,Z5718,Z1879,Z1879⟩,⟨Z2827,(R Z6594 u116 116),Z2827,Z2827⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R (R Z5122 u32 32) u84 84),Z976,Z976⟩,⟨Z2166,Z5805,Z2166,Z2166⟩,⟨Z3323,(R Z6961 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z291,(R Z4730 u127 127),Z291,Z291⟩,⟨Z1223,(R (R Z5245 u22 22) u32 32),Z1223,Z1223⟩,⟨(R Z2321 u61 61),(R (R Z5871 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3609,Z7506,Z3609,Z3609⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4865 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1712,(R Z5611 u32 32),Z1712,Z1712⟩,⟨Z2613,Z6314,Z2613,Z2613⟩,Z3825⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1952 104),Z5740,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2876 u127 127),Z6698,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4622 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),(R (R Z5153 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2219,(R Z5821 u109 109),Z2219,Z2219⟩,⟨Z3378,Z7078,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1375 91),(R (R Z5276 u22 22) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2432,Z6014,Z2432,Z2432⟩,⟨Z3663,(R Z7589 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z547,(R (R Z4881 u76 76) u109 109),Z547,Z547⟩,⟨(R u100 Z1753 100),(R (R Z5627 u32 32) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),Z6390,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3866⟩,⟨⟨Z798,(R Z5019 u14 14),Z798,Z798⟩,⟨(R u7 Z1996 7),Z5756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6789,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨Z88,Z4655,Z88,Z88⟩,⟨Z1129,(R (R Z5170 u84 84) u109 109),Z1129,Z1129⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨Z3443,Z7199,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4776 u22 22) u76 76) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5292 u22 22),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u104 Z2485 104),(R Z6094 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3732,(R (R Z7695 u28 28) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4897 u76 76) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u100 Z1797 100),(R Z5644 u32 32),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2692 u36 36),Z6510,(R Z2692 u36 36),(R Z2692 u36 36)⟩,(R (R Z3999 u32 32) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5038 u14 14) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5773 u127 127),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z3029 57),Z6838,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4446 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4551 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R (R Z5066 u22 22) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2119 121),(R Z5793 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3205 126),Z6893,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5190 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2274,(R (R Z5859 u117 117) u127 127),Z2274,Z2274⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z428 65),(R Z4853 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R Z5599 u32 32),Z1659,Z1659⟩,⟨Z2576,Z6218,Z2576,Z2576⟩,⟨Z3787,(R Z7852 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4928 u14 14) u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1919 u109 109),Z5722,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2833,(R Z6622 u116 116),Z2833,Z2833⟩,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4587 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R (R (R Z5126 u32 32) u84 84) u127 127),Z983,Z983⟩,⟨Z2183,Z5809,Z2183,Z2183⟩,⟨Z3335,Z7023,Z3335,Z3335⟩⟩,⟨⟨Z296,(R (R (R Z4738 u14 14) u32 32) u76 76),Z296,Z296⟩,⟨(R Z1230 u84 84),(R Z5261 u22 22),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2391 126),Z5962,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z7521,Z3620,Z3620⟩⟩,⟨⟨Z493,(R Z4869 u76 76),Z493,Z493⟩,⟨Z1731,(R Z5615 u32 32),Z1731,Z1731⟩,⟨Z2632,Z6334,Z2632,Z2632⟩,Z3829⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6731,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4630 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R Z5158 u84 84),Z1108,Z1108⟩,⟨Z2224,(R Z5826 u109 109),Z2224,Z2224⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5280 u22 22),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6030,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3675,(R Z7594 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z553,(R (R Z4885 u76 76) u117 117),Z553,Z553⟩,⟨Z1758,(R (R (R Z5631 u32 32) u109 109) u127 127),Z1758,Z1758⟩,⟨Z2668,(R Z6410 u28 28),Z2668,Z2668⟩,Z3881⟩,⟨⟨(R Z805 u76 76),(R Z5023 u14 14),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5760 u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2246,(R Z5842 u127 127),Z2246,Z2246⟩,⟨Z3469,Z7224,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4781 u22 22) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5296 u22 22),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u104 Z2495 104),Z6114,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3738,(R Z7751 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z682,(R (R Z4902 u76 76) u127 127),Z682,Z682⟩,⟨(R u100 Z1846 100),(R (R Z5648 u32 32) u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6534 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z859 u89 89),(R Z5045 u14 14),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5777,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u121 Z3047 121),(R Z6847 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4455 u32 32) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4562,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z943 u27 27),(R (R Z5070 u22 22) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6898,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4711 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5237 u22 22) u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u100 Z2282 100),(R Z5863 u117 117),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3548,(R Z7466 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u26 Z443 26),(R Z4857 u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R u65 Z1692 65),(R Z5603 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6262,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R (R Z4932 u14 14) u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5726 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,Z6642,Z2848,Z2848⟩,(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R Z5145 u84 84),Z1023,Z1023⟩,⟨Z2188,(R (R Z5813 u117 117) u127 127),Z2188,Z2188⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4744 u14 14) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5268 u22 22),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3641,(R Z7564 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z515,(R Z4873 u76 76),Z515,Z515⟩,⟨(R Z1736 u36 36),(R Z5619 u32 32),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,Z6354,Z2652,Z2652⟩,Z3837⟩,⟨⟨Z776,(R Z5002 u14 14),Z776,Z776⟩,⟨(R u104 Z1965 104),(R Z5748 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2907 104),Z6744,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4639 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R Z5162 u84 84),Z1115,Z1115⟩,⟨Z2230,(R Z5830 u109 109),Z2230,Z2230⟩,⟨Z3415,Z7160,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5284 u22 22) u127 127),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2454,Z6054,Z2454,Z2454⟩,⟨Z3710,Z7627,Z3710,Z3710⟩⟩,⟨⟨Z561,(R Z4889 u76 76),Z561,Z561⟩,⟨Z1782,(R Z5635 u32 32),Z1782,Z1782⟩,⟨Z2675,(R Z6442 u116 116),Z2675,Z2675⟩,Z3885⟩,⟨⟨(R Z810 u76 76),(R (R Z5028 u14 14) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2019 71),(R Z5765 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z6807,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,(R Z4426 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5178 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z5847 u117 117),Z2254,Z2254⟩,⟨Z3491,(R Z7270 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4828 u32 32) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1584 91),(R Z5301 u22 22),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,(R (R Z7757 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z689,(R (R Z4910 u14 14) u84 84),Z689,Z689⟩,⟨(R u100 Z1853 100),(R (R Z5652 u32 32) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u126 Z2812 126),(R Z6554 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z887 u22 22),(R Z5049 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5781,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z6879 u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩,(R Z4463 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5117 u32 32) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5801 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z247,(R (R Z4719 u117 117) u127 127),Z247,Z247⟩,⟨Z1210,(R (R Z5241 u22 22) u32 32),Z1210,Z1210⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5867 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3568,(R Z7491 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z473,(R Z4861 u76 76),Z473,Z473⟩,⟨(R u65 Z1700 65),(R (R Z5607 u32 32) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),Z6298,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3808⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5734 u117 117),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6666 u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u29 29),(R (R Z5149 u84 84) u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2198,(R Z5817 u109 109),Z2198,Z2198⟩,⟨Z3372,Z7050,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4748 u14 14) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5272 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2409,Z5994,Z2409,Z2409⟩,⟨Z3647,(R Z7578 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4877 u76 76) u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1744,(R Z5623 u32 32),Z1744,Z1744⟩,⟨Z2658,Z6370,Z2658,Z2658⟩,Z3860⟩,⟨⟨(R Z783 u32 32),(R Z5015 u14 14),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u7 Z1990 7),(R Z5752 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z6760,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4647 u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R (R Z5166 u84 84) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2237,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2237,Z2237⟩,⟨Z3425,Z7171,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R Z5288 u22 22) u109 109) u117 117),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6070,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3719,(R Z7632 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4893 u76 76) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1790 u36 36),(R Z5640 u32 32),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2684,(R Z6494 u28 28),Z2684,Z2684⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5769,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z3018,Z6817,Z3018,Z3018⟩,(R Z4434 u32 32)⟩⟩,⟨⟨⟨Z162,Z4683,Z162,Z162⟩,⟨(R u71 Z1161 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2264 u36 36),(R Z5851 u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3503,(R Z7290 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z387,(R (R Z4832 u32 32) u76 76),Z387,Z387⟩,⟨Z1637,(R Z5305 u22 22),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z6162 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R (R Z7768 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4915 u14 14) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5713 u117 117),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2818 126),Z6570,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4047 u76 76) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2083,(R (R Z5785 u117 117) u127 127),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6885,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4523 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4539 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5062 u22 22) u84 84),Z917,Z917⟩,⟨(R u57 Z2102 57),(R Z5790 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3121 u116 116),Z6890,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4694 u117 117),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u71 Z1171 71),(R (R Z5187 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2270 100),(R Z5856 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3519,(R Z7358 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R Z4849 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5310 u22 22),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,(R Z7840 u116 116),Z3782,Z3782⟩⟩,⟨⟨Z705,(R (R (R Z4920 u14 14) u84 84) u127 127),Z705,Z705⟩,⟨Z1893,Z5719,Z1893,Z1893⟩,⟨Z2828,Z6602,Z2828,Z2828⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4583,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,(R (R (R Z5123 u32 32) u84 84) u117 117),Z977,Z977⟩,⟨Z2171,(R Z5806 u127 127),Z2171,Z2171⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨Z293,(R Z4731 u127 127),Z293,Z293⟩,⟨Z1224,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1224,Z1224⟩,⟨(R u126 Z2386 126),(R Z5872 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,(R Z7512 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4866 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1718,(R Z5612 u32 32),Z1718,Z1718⟩,⟨Z2619,Z6318,Z2619,Z2619⟩,Z3826⟩,⟨⟨(R u71 Z745 71),(R (R Z4984 u14 14) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1953 104),Z5741,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6702 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4623 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R Z5154 u84 84),Z1103,Z1103⟩,⟨Z2220,(R (R Z5822 u109 109) u127 127),Z2220,Z2220⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4757 u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1376 91),(R (R Z5277 u22 22) u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2434,Z6018,Z2434,Z2434⟩,⟨Z3668,(R Z7590 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z548,(R (R (R Z4882 u76 76) u109 109) u127 127),Z548,Z548⟩,⟨(R u100 Z1754 100),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),(R Z6394 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3868⟩,⟨⟨Z799,(R (R Z5020 u14 14) u127 127),Z799,Z799⟩,⟨(R u7 Z1997 7),(R Z5757 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6790,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4238 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4658 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z5839 u117 117),Z2242,Z2242⟩,⟨Z3445,(R Z7200 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4777 u22 22) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1553,(R Z5293 u22 22),Z1553,Z1553⟩,⟨Z2487,Z6098,Z2487,Z2487⟩,⟨Z3733,Z7727,Z3733,Z3733⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4899 u76 76) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u100 Z1799 100),(R Z5645 u32 32),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2732,Z6518,Z2732,Z2732⟩,(R Z4013 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5041 u14 14) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2064 104),Z5774,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z3030 57),(R Z6844 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4447 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4552 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5067 u22 22) u84 84),Z940,Z940⟩,⟨(R u121 Z2123 121),(R Z5794 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),Z6894,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4703,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5191 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u100 Z2276 100),Z5860,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3545,Z7420,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z431 65),(R Z4854 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),(R (R Z5600 u32 32) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6226 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1920 u117 117),Z5723,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2834,Z6626,Z2834,Z2834⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4590 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R (R Z5140 u84 84) u109 109),Z986,Z986⟩,⟨Z2185,(R Z5810 u127 127),Z2185,Z2185⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩,⟨⟨Z297,(R (R Z4741 u14 14) u76 76),Z297,Z297⟩,⟨(R Z1231 u84 84),(R Z5265 u22 22),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2393 126),Z5966,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,(R (R Z7529 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z497,(R Z4870 u76 76),Z497,Z497⟩,⟨Z1732,(R (R Z5616 u32 32) u127 127),Z1732,Z1732⟩,⟨Z2634,(R Z6342 u116 116),Z2634,Z2634⟩,Z3830⟩,⟨⟨(R u71 Z751 71),(R (R Z4988 u14 14) u32 32),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R (R Z2900 u54 54) u64 64),Z6733,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4185 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4631 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R Z5159 u84 84),Z1109,Z1109⟩,⟨Z2225,(R (R Z5827 u109 109) u127 127),Z2225,Z2225⟩,⟨Z3388,(R Z7129 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4761 u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5281 u22 22) u117 117),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6038,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3677,(R (R Z7595 u28 28) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z555,(R Z4886 u76 76),Z555,Z555⟩,⟨Z1763,(R Z5632 u32 32),Z1763,Z1763⟩,⟨Z2670,Z6418,Z2670,Z2670⟩,Z3882⟩,⟨⟨(R Z806 u76 76),(R Z5024 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5761 u109 109),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2955 121),(R Z6796 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5175 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,Z5844,Z2248,Z2248⟩,⟨Z3470,(R Z7253 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4782 u22 22) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5297 u22 22) u127 127),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u104 Z2498 104),Z6118,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3739,(R (R Z7752 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z683,(R (R Z4903 u76 76) u127 127),Z683,Z683⟩,⟨(R u100 Z1848 100),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4024 u76 76)⟩,⟨⟨Z864,(R (R Z5046 u14 14) u127 127),Z864,Z864⟩,⟨(R u104 Z2071 104),(R Z5778 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6861 u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4458 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4564,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z954 91),(R (R Z5071 u22 22) u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2138,(R Z5798 u117 117),Z2138,Z2138⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6899 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4713 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u22 22),(R (R Z5238 u22 22) u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u100 Z2285 100),(R Z5864 u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3550,Z7483,Z3550,Z3550⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4858 u76 76) u127 127),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R u65 Z1694 65),(R (R Z5604 u32 32) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2592,Z6278,Z2592,Z2592⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R (R Z5728 u109 109) u117 117),Z1924,Z1924⟩,⟨Z2850,(R Z6646 u116 116),Z2850,Z2850⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4604,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5146 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z3355,Z7040,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4745 u14 14) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5269 u22 22) u109 109),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2402,Z5982,Z2402,Z2402⟩,⟨Z3642,(R Z7566 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z517 u27 27),(R Z4874 u76 76),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u100 Z1740 100),(R Z5620 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2655,Z6358,Z2655,Z2655⟩,Z3854⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5011 u14 14) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u104 Z1966 104),(R (R Z5749 u117 117) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2914 104),Z6745,(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4211 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4643 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z5163 u84 84),Z1118,Z1118⟩,⟨Z2233,(R (R Z5831 u109 109) u127 127),Z2233,Z2233⟩,⟨Z3420,Z7167,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4765 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1427 91),(R (R Z5285 u22 22) u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2461,Z6058,Z2461,Z2461⟩,⟨Z3712,Z7629,Z3712,Z3712⟩⟩,⟨⟨Z564,(R (R Z4890 u76 76) u117 117),Z564,Z564⟩,⟨(R Z1787 u36 36),(R (R Z5637 u32 32) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2677,Z6446,Z2677,Z2677⟩,(R Z3898 u14 14)⟩,⟨⟨Z811,(R (R Z5029 u14 14) u109 109),Z811,Z811⟩,⟨(R u71 Z2021 71),(R Z5766 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4430 u32 32)⟩⟩,⟨⟨⟨Z141,(R Z4671 u127 127),Z141,Z141⟩,⟨(R u7 Z1148 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,(R Z5848 u117 117),Z2255,Z2255⟩,⟨Z3498,Z7275,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4829 u32 32) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1585 91),(R (R Z5302 u22 22) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2512 57),Z6142,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,(R Z7763 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z691,(R (R Z4911 u14 14) u84 84),Z691,Z691⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5708,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u126 Z2813 126),(R Z6558 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4043 u76 76)⟩,⟨⟨Z897,(R (R Z5050 u14 14) u127 127),Z897,Z897⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5782 u127 127),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3071,Z6882,Z3071,Z3071⟩,(R (R Z4465 u32 32) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4571,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R (R Z5118 u32 32) u84 84),Z971,Z971⟩,⟨(R (R Z2159 u46 46) u58 58),Z5802,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4720 u117 117) u127 127),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1212,(R (R Z5242 u22 22) u32 32),Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3569,Z7498,Z3569,Z3569⟩⟩,⟨⟨Z484,(R Z4862 u76 76),Z484,Z484⟩,⟨(R u65 Z1701 65),(R Z5608 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),Z6302,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3821⟩,⟨⟨(R u71 Z736 71),(R (R Z4980 u14 14) u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5735,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6670,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1051 93),(R Z5150 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2207,(R Z5818 u109 109),Z2207,Z2207⟩,⟨Z3373,(R Z7051 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4749 u14 14) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1372 91),(R (R Z5273 u22 22) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2411,Z5998,Z2411,Z2411⟩,⟨Z3649,Z7585,Z3649,Z3649⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4878 u76 76) u109 109),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u100 Z1749 100),(R (R Z5624 u32 32) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2659,Z6374,Z2659,Z2659⟩,Z3861⟩,⟨⟨Z787,(R Z5016 u14 14),Z787,Z787⟩,⟨(R u7 Z1992 7),(R Z5753 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z6761,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4648 u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),(R (R Z5167 u84 84) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2238,(R Z5835 u109 109),Z2238,Z2238⟩,⟨Z3427,(R Z7172 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4773 u22 22) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5289 u22 22) u109 109),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6074,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3722,(R (R Z7650 u28 28) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z626,(R (R Z4894 u76 76) u117 117),Z626,Z626⟩,⟨Z1791,(R Z5641 u32 32),Z1791,Z1791⟩,⟨(R Z2689 u36 36),Z6498,(R Z2689 u36 36),(R Z2689 u36 36)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u1 Z828 1),(R (R Z5034 u14 14) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z2058 104),(R Z5770 u117 117),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z3019 57),(R Z6829 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4438 u32 32) u109 109)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4687,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u71 Z1163 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2266 u36 36),(R Z5852 u127 127),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3505,Z7291,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1638,(R (R Z5306 u22 22) u127 127),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,Z7829,Z3775,Z3775⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4916 u14 14) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5714,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2821 u117 117),Z6574,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5054 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2086 57),Z5786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6886,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4526⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4543,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,(R (R Z5063 u22 22) u84 84),Z921,Z921⟩,⟨(R u121 Z2112 121),(R Z5791 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6891 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4695 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2271,(R Z5857 u117 117),Z2271,Z2271⟩,⟨Z3521,(R (R Z7360 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4851 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5312 u22 22) u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z6202,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3783,(R Z7849 u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,Z5720,Z1894,Z1894⟩,⟨Z2829,Z6614,Z2829,Z2829⟩,(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4584,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5124 u32 32) u84 84),Z980,Z980⟩,⟨Z2177,(R Z5807 u117 117),Z2177,Z2177⟩,⟨Z3327,(R (R Z6999 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z294,(R (R (R Z4733 u14 14) u76 76) u84 84),Z294,Z294⟩,⟨Z1228,(R Z5258 u22 22),Z1228,Z1228⟩,⟨(R u126 Z2388 126),Z5954,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,Z7519,Z3611,Z3611⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4867 u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1720,(R (R Z5613 u32 32) u117 117),Z1720,Z1720⟩,⟨Z2620,Z6322,Z2620,Z2620⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R (R Z4985 u14 14) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1954 104),(R Z5742 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2878,(R Z6710 u116 116),Z2878,Z2878⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4624 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5155 u84 84),Z1105,Z1105⟩,⟨Z2222,(R (R Z5824 u109 109) u117 117),Z2222,Z2222⟩,⟨Z3384,(R Z7080 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4758 u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1384 91),(R Z5278 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6022 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3671,(R Z7591 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z550,(R Z4883 u76 76),Z550,Z550⟩,⟨Z1755,(R (R Z5629 u32 32) u109 109),Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z6398,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3875⟩,⟨⟨Z800,(R (R Z5021 u14 14) u109 109),Z800,Z800⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5758,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2949 121),(R Z6791 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,Z5840,Z2243,Z2243⟩,⟨Z3446,(R Z7213 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4778 u22 22) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R Z5294 u22 22) u117 117),(R (R (R Z1574 u27 27) u29 29) u32 32),(R (R (R Z1574 u27 27) u29 29) u32 32)⟩,⟨(R u104 Z2489 104),Z6102,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3735,(R Z7732 u116 116),Z3735,Z3735⟩⟩,⟨⟨Z679,(R (R (R Z4900 u76 76) u117 117) u127 127),Z679,Z679⟩,⟨Z1817,(R (R Z5646 u32 32) u127 127),Z1817,Z1817⟩,⟨Z2735,Z6522,Z2735,Z2735⟩,(R Z4014 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5043 u14 14) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5775 u117 117),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z3032 57),(R Z6845 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4450 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4554,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R (R Z5068 u22 22) u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2125 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6895,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4704,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1189,(R (R Z5192 u84 84) u127 127),Z1189,Z1189⟩,⟨(R u100 Z2279 100),(R Z5861 u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3546,(R Z7449 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4855 u76 76) u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u1 Z1666 1),(R Z5601 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6250,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3799⟩,⟨⟨(R u7 Z716 7),(R (R Z4930 u14 14) u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5724 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2836,Z6630,Z2836,Z2836⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z5143 u84 84),Z989,Z989⟩,⟨Z2186,(R Z5811 u117 117),Z2186,Z2186⟩,⟨Z3351,(R Z7025 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4742 u14 14) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1233 u84 84),(R Z5266 u22 22),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2394 126),Z5970,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3633,Z7554,Z3633,Z3633⟩⟩,⟨⟨Z500,(R Z4871 u76 76),Z500,Z500⟩,⟨(R Z1734 u36 36),(R (R Z5617 u32 32) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,Z6346,Z2635,Z2635⟩,Z3833⟩,⟨⟨Z758,(R (R Z4989 u14 14) u32 32),Z758,Z758⟩,⟨(R u104 Z1962 104),(R Z5746 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6738 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4635 u109 109) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5160 u84 84),Z1112,Z1112⟩,⟨Z2226,(R (R Z5828 u109 109) u117 117),Z2226,Z2226⟩,⟨Z3390,(R Z7133 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4762 u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5282 u22 22),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2452 u127 127),Z6042,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3707,(R Z7596 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z557,(R Z4887 u76 76),Z557,Z557⟩,⟨Z1765,(R Z5633 u32 32),Z1765,Z1765⟩,⟨Z2671,Z6422,Z2671,Z2671⟩,Z3883⟩,⟨⟨(R Z807 u76 76),(R (R Z5025 u14 14) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2016 71),(R Z5762 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z6804 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4251 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4667,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2249,Z5845,Z2249,Z2249⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4783 u22 22) u76 76) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1581 93),(R Z5298 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2503 u128 128),Z6126,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3754,(R Z7753 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z685,(R (R (R Z4904 u14 14) u22 22) u84 84),Z685,Z685⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5650 u32 32),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6542 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u26 Z866 26),(R (R Z5047 u14 14) u117 117),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 Z2072 104),(R Z5779 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3058 121),Z6866,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4459 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2140,Z5799,Z2140,Z2140⟩,⟨(R (R Z3234 u61 61) u64 64),Z6900,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5239 u22 22) u32 32) u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2291 u76 76),(R (R Z5865 u117 117) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3563,(R Z7484 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u26 Z456 26),(R Z4859 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u65 Z1695 65),(R Z5605 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R Z6286 u116 116),Z2605,Z2605⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R (R Z4934 u14 14) u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z5730 u109 109),Z1931,Z1931⟩,⟨Z2851,Z6650,Z2851,Z2851⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4607 u117 117),Z35,Z35⟩,⟨(R Z1046 u22 22),(R (R Z5147 u84 84) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2194,(R Z5815 u127 127),Z2194,Z2194⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4746 u14 14) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5270 u22 22),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2404,Z5986,Z2404,Z2404⟩,⟨Z3644,(R Z7568 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4875 u76 76) u127 127),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u100 Z1741 100),(R (R Z5621 u32 32) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2656,(R Z6362 u28 28),Z2656,Z2656⟩,Z3858⟩,⟨⟨(R Z780 u14 14),(R Z5012 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1975,Z5750,Z1975,Z1975⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4644 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5164 u84 84) u127 127),Z1121,Z1121⟩,⟨Z2235,(R (R Z5832 u109 109) u117 117),Z2235,Z2235⟩,⟨Z3422,(R Z7168 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4766 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5286 u22 22) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6062 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3713,(R Z7630 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z599,(R Z4891 u76 76),Z599,Z599⟩,⟨(R Z1788 u36 36),(R Z5638 u32 32),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,(R Z6454 u28 28),Z2679,Z2679⟩,Z3967⟩,⟨⟨(R u1 Z814 1),(R (R Z5030 u14 14) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2022 71),(R (R Z5767 u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4431 u32 32)⟩⟩,⟨⟨⟨Z155,Z4675,Z155,Z155⟩,⟨(R u7 Z1149 7),(R Z5180 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2258,(R (R Z5849 u117 117) u127 127),Z2258,Z2258⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4830 u32 32) u76 76) u109 109),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5303 u22 22) u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u57 Z2515 57),Z6154,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3760,(R (R Z7764 u28 28) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z693,(R (R (R Z4913 u14 14) u84 84) u109 109),Z693,Z693⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5710,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u126 Z2815 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4044 u76 76)⟩,⟨⟨Z909,(R (R Z5051 u14 14) u117 117),Z909,Z909⟩,⟨(R u104 Z2076 104),(R Z5783 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6883 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4466 u32 32) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4573 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5120 u32 32) u84 84),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5803 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,Z6947,Z3321,Z3321⟩⟩,⟨⟨(R Z269 u14 14),Z4723,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1217,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1217,Z1217⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5869 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3570,(R Z7499 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4863 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5609 u32 32) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6306,Z2611,Z2611⟩,Z3823⟩,⟨⟨(R u71 Z739 71),(R (R Z4981 u14 14) u32 32),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5736,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2874 u117 117),Z6690,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4618 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),(R Z5151 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2212,(R (R Z5819 u109 109) u117 117),Z2212,Z2212⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4750 u14 14) u76 76) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1373 91),(R Z5274 u22 22),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2413,Z6002,Z2413,Z2413⟩,⟨Z3651,(R Z7586 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u91 Z538 91),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u100 Z1750 100),(R (R Z5625 u32 32) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2660 u116 116),Z6378,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3862⟩,⟨⟨Z788,(R (R Z5017 u14 14) u117 117),Z788,Z788⟩,⟨(R u7 Z1993 7),Z5754,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6762 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4226 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4650,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,(R (R Z5836 u109 109) u127 127),Z2239,Z2239⟩,⟨Z3428,(R Z7192 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4774 u22 22) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5290 u22 22) u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6078,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3725,(R Z7676 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u93 Z628 93),(R Z4895 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u100 Z1794 100),(R (R Z5642 u32 32) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2690 u36 36),Z6502,(R Z2690 u36 36),(R Z2690 u36 36)⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5035 u14 14) u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z2059 104),Z5771,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3020 57),Z6836,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4439 u32 32) u109 109)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4688,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1165 71),(R Z5184 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2267 u36 36),(R Z5853 u117 117),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3506,(R Z7292 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4835 u32 32) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1640,(R (R Z5307 u22 22) u117 117),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6174,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z7830 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨Z2825,Z6586,Z2825,Z2825⟩,(R (R Z4070 u14 14) u32 32)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5055 u14 14) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z5787 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6887,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,Z4527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R (R (R Z5065 u22 22) u84 84) u109 109),Z924,Z924⟩,⟨(R u121 Z2117 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z194,Z4699,Z194,Z194⟩,⟨(R u71 Z1174 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2273 100),(R Z5858 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3522,(R Z7409 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R Z4852 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5598 u32 32),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2560,Z6206,Z2560,Z2560⟩,⟨Z3786,(R Z7851 u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4927 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,(R Z5721 u117 117),Z1897,Z1897⟩,⟨Z2830,Z6618,Z2830,Z2830⟩,(R Z4111 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4585 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R (R Z5125 u32 32) u84 84),Z982,Z982⟩,⟨Z2180,Z5808,Z2180,Z2180⟩,⟨Z3328,Z7003,Z3328,Z3328⟩⟩,⟨⟨Z295,(R (R (R Z4734 u14 14) u22 22) u76 76),Z295,Z295⟩,⟨(R Z1229 u84 84),(R (R Z5260 u22 22) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2390 126),Z5958,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,(R Z7520 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4868 u76 76) u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1729,(R Z5614 u32 32),Z1729,Z1729⟩,⟨Z2623,Z6326,Z2623,Z2623⟩,Z3828⟩,⟨⟨(R u71 Z748 71),(R (R Z4986 u14 14) u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1957,(R Z5743 u117 117),Z1957,Z1957⟩,⟨Z2885,Z6713,Z2885,Z2885⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4627 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1106,(R (R Z5156 u84 84) u127 127),Z1106,Z1106⟩,⟨Z2223,(R Z5825 u109 109),Z2223,Z2223⟩,⟨Z3385,(R Z7085 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4759 u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1386 91),(R Z5279 u22 22),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2449 u109 109),Z6026,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3672,(R Z7593 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z551,(R Z4884 u76 76),Z551,Z551⟩,⟨Z1757,(R (R Z5630 u32 32) u109 109),Z1757,Z1757⟩,⟨Z2667,Z6406,Z2667,Z2667⟩,Z3880⟩,⟨⟨Z804,(R Z5022 u14 14),Z804,Z804⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5759,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2951 121),Z6793,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4662,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨Z3447,(R Z7217 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4779 u22 22) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1575 u27 27) u29 29) u32 32),(R Z5295 u22 22),(R (R (R Z1575 u27 27) u29 29) u32 32),(R (R (R Z1575 u27 27) u29 29) u32 32)⟩,⟨Z2493,Z6110,Z2493,Z2493⟩,⟨Z3737,(R (R Z7746 u28 28) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z680,(R Z4901 u76 76),Z680,Z680⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5647 u32 32) u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6526 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4015 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5044 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5776,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u121 Z3046 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4451 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4556,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u27 27),(R (R (R Z5069 u22 22) u84 84) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z2131 u109 109),Z5796,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3231,Z6897,Z3231,Z3231⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4707 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1201,(R (R Z5236 u22 22) u32 32),Z1201,Z1201⟩,⟨Z2280,(R Z5862 u127 127),Z2280,Z2280⟩,⟨Z3547,(R (R Z7451 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z440,(R Z4856 u76 76),Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z5602 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6254 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3800⟩,⟨⟨(R u7 Z719 7),(R (R Z4931 u14 14) u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5725 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2838,Z6638,Z2838,Z2838⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z995 u28 28),(R (R Z5144 u84 84) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2187,(R Z5812 u117 117),Z2187,Z2187⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4743 u14 14) u76 76) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1234 u84 84),(R (R Z5267 u22 22) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2396 u109 109),Z5974,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3635,Z7561,Z3635,Z3635⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4872 u76 76) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1735 u36 36),(R Z5618 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,Z6350,Z2651,Z2651⟩,Z3835⟩,⟨⟨Z765,(R (R (R Z4990 u14 14) u32 32) u127 127),Z765,Z765⟩,⟨(R u104 Z1963 104),(R Z5747 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6741,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,(R (R Z4187 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4636 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5161 u84 84) u117 117),Z1114,Z1114⟩,⟨Z2228,(R Z5829 u109 109),Z2228,Z2228⟩,⟨Z3413,(R (R Z7135 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4763 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5283 u22 22),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6046,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3708,Z7615,Z3708,Z3708⟩⟩,⟨⟨Z559,(R (R Z4888 u76 76) u127 127),Z559,Z559⟩,⟨Z1779,(R (R Z5634 u32 32) u117 117),Z1779,Z1779⟩,⟨Z2673,Z6434,Z2673,Z2673⟩,Z3884⟩,⟨⟨(R Z809 u76 76),(R Z5027 u14 14),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u71 Z2018 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z6805,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4252 u22 22) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4668,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5177 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,(R Z5846 u127 127),Z2252,Z2252⟩,⟨Z3472,(R (R Z7255 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4827 u32 32) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1582 93),(R Z5300 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3756,(R Z7755 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z687,(R (R (R Z4908 u14 14) u32 32) u84 84),Z687,Z687⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5651 u32 32) u127 127),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u126 Z2809 126),(R Z6546 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u26 Z879 26),(R Z5048 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5780,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6878,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4462 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4567,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),(R (R Z5116 u32 32) u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),Z6911,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4717 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1207 u32 32),(R (R Z5240 u22 22) u32 32),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2310,Z5866,Z2310,Z2310⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4860 u76 76) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5606 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),Z6294,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3806⟩,⟨⟨(R u7 Z725 7),(R (R Z4935 u14 14) u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5732,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z6658,Z2858,Z2858⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5148 u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2196,(R Z5816 u127 127),Z2196,Z2196⟩,⟨Z3359,Z7049,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4747 u14 14) u76 76) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5271 u22 22),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2407,(R Z5990 u28 28),Z2407,Z2407⟩,⟨Z3645,Z7577,Z3645,Z3645⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4876 u76 76) u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1743,(R Z5622 u32 32),Z1743,Z1743⟩,⟨Z2657,Z6366,Z2657,Z2657⟩,Z3859⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5014 u14 14),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1977,(R Z5751 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4646 u109 109) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R (R Z5165 u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2236,(R (R Z5833 u109 109) u117 117),Z2236,Z2236⟩,⟨Z3424,Z7169,Z3424,Z3424⟩⟩,⟨⟨Z334,(R (R (R Z4767 u76 76) u84 84) u127 127),Z334,Z334⟩,⟨(R u93 Z1487 93),(R (R Z5287 u22 22) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6066,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,Z7631,Z3716,Z3716⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4892 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1789 u36 36),(R (R Z5639 u32 32) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,(R Z6486 u116 116),Z2681,Z2681⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5031 u14 14) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4432 u32 32)⟩⟩,⟨⟨⟨Z158,(R Z4679 u117 117),Z158,Z158⟩,⟨(R u71 Z1158 71),(R Z5181 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2261,Z5850,Z2261,Z2261⟩,⟨Z3501,(R Z7288 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4831 u32 32) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5304 u22 22),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u57 Z2516 57),Z6158,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3762,(R Z7765 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z696,(R (R Z4914 u14 14) u84 84),Z696,Z696⟩,⟨(R u100 Z1859 100),Z5711,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2816 126),(R Z6566 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5052 u14 14) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z2080 104),(R Z5784 u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6884,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R Z4467 u32 32) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4575 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R (R Z5121 u32 32) u84 84),Z974,Z974⟩,⟨(R (R Z2162 u46 46) u58 58),Z5804,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z6953,Z3322,Z3322⟩⟩,⟨⟨Z287,(R Z4727 u127 127),Z287,Z287⟩,⟨Z1222,(R (R Z5244 u22 22) u32 32),Z1222,Z1222⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5870 u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3606,Z7500,Z3606,Z3606⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4864 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5610 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),(R Z6310 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3824⟩,⟨⟨(R u71 Z740 71),(R (R Z4982 u14 14) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1951 104),(R Z5737 u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6694 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4619 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1060 93),(R Z5152 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2217,(R Z5820 u109 109),Z2217,Z2217⟩,⟨Z3376,(R Z7072 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1374 91),(R Z5275 u22 22),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2423,Z6006,Z2423,Z2423⟩,⟨Z3661,(R Z7588 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4880 u76 76) u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1752 100),(R (R Z5626 u32 32) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z6386,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3863⟩,⟨⟨Z794,(R Z5018 u14 14),Z794,Z794⟩,⟨(R u7 Z1995 7),Z5755,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6783 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4231 u22 22)⟩⟩,⟨⟨⟨Z87,Z4654,Z87,Z87⟩,⟨(R Z1128 u94 94),(R (R Z5169 u84 84) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2240,(R (R Z5837 u109 109) u127 127),Z2240,Z2240⟩,⟨Z3430,Z7198,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4775 u22 22) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R Z5291 u22 22) u109 109) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u104 Z2482 104),Z6090,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3729,Z7682,Z3729,Z3729⟩⟩,⟨⟨(R u93 Z631 93),(R Z4896 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1796 100),(R (R Z5643 u32 32) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2691 u36 36),Z6506,(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5036 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5772,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z3021 57),(R Z6837 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4443 u32 32)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4689 u127 127),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u71 Z1167 71),(R Z5185 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2268 u36 36),Z5854,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4836 u32 32) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1649,(R (R Z5308 u22 22) u117 117),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6178,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,Z7831,Z3778,Z3778⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4918 u14 14) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1873,(R Z5716 u127 127),Z1873,Z1873⟩,⟨Z2826,Z6590,Z2826,Z2826⟩,(R (R Z4071 u14 14) u32 32)⟩,⟨⟨(R Z915 u90 90),(R (R Z5056 u14 14) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2093 57),(R Z5788 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6888,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,Z4531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32441 ok32441)
