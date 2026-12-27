import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s33083 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 7305766433879904206896) (lf 155653)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 1026940575498846284) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712081641) (lf 1130525565817438282) (lf 16712081641) (lf 16712081641))) (node (node (lf 7527046286980775231620) (lf 123151744958475) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 1117018066275729494) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129722695761) (lf 7305676342096147333132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517438318590189256710) (lf 864776894657298456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 1026932877440942134) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066955) (lf 1130496974353940492) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058410315186360) (lf 6494019608349008805910) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112411) (lf 1080987063388209176) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 1053965465221333050) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564942040) (lf 138000520839204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195163) (lf 8560289137286418513952) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3162463) (lf 8560289146082511536176) (lf 1597587)) (node (lf 26941055131685) (lf 1026943870812553244) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 6272559594774731063308) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695903) (lf 1053942377691824182) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 8043744281021662281772) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 8634112174264247173210) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007735) (lf 8560145011103226118156) (lf 1007735) (lf 1007735))) (node (node (lf 1261056275853262868) (lf 125355868651544) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864796144030826654) (lf 1026943872557383734) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321693) (lf 792714906532446228) (lf 6510321693) (lf 6510321693)) (node (lf 2056429) (lf 8560145016600784257046) (lf 2056429) (lf 2056429))) (node (node (lf 18144022470681) (lf 6715389547731715719196) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027736550504854511622) (lf 8043699256020504772672) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772442787) (lf 1130525563401519142) (lf 15772442787) (lf 15772442787)) (node (lf 3457321) (lf 104458973855780) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3441003) (lf 7969885257028256448574) (lf 319495)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 12396716465226540220432) (lf 8855419056655101018196) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726093) (lf 7010438364923710062604) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1053967668673855532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 128657893703776) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 128649974464536) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 136351656640566) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 1130534358420930582) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 101165807468576) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 8264961085922410414108) (lf 123708011454609) (lf 123708011454609)) (node (lf 1777861) (lf 8855401031261475225664) (lf 1777861) (lf 1777861)) (node (lf 135805726957799) (lf 855780694075883568) (lf 135805726957799) (lf 135805726957799)) (node (lf 3277119) (lf 999900283486847014) (lf 3277119) (lf 3277119)))) (node (node (node (lf 42334217805837) (lf 3473785) (lf 8781650096957661364312) (lf 42334217805837)) (node (lf 12819226795) (lf 981879282807029804) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 9150639019429028773972) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090831) (lf 7010483400919983849484) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190542357) (lf 14630871130) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1008906378532044854) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 9150666053121420951658) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577781975) (lf 8560145015501272629268) (lf 16577781975) (lf 16577781975))) (node (node (lf 86322065875085) (lf 963886874261880856) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 963886874261880890) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708908190) (lf 1130494776672829472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211535) (lf 792721500716531744) (lf 3211535) (lf 3211535))) (node (node (lf 3691372583) (lf 7527136358968959959068) (lf 3691372583) (lf 3691372583)) (node (lf 129207314784459) (lf 9150666030031676768320) (lf 129207314784459) (lf 129207314784459)) (node (lf 9076870067985174806694) (lf 138004682702958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 828759099868315690) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 8191210149419573297200) (lf 548875)) (node (lf 90068884532267570048622602) (lf 1026937273742688284) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 1026943874033778764) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030211084331) (lf 138003608223824) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 385035) (lf 125354795687964) (lf 385035) (lf 385035)) (node (lf 132504104607917) (lf 1026932876769853484) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 128657222615126) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 8560054939110678544396) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 125354794778648) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 1026937275487518774) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 1130512367516958732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 7305703369191469744150) (lf 2056315) (lf 2056315))) (node (node (lf 6375858207) (lf 128658162139160) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 128658162139194) (lf 13758931077) (lf 13758931077)) (node (lf 1153045214564909216) (lf 16844980260) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375389) (lf 792726996127137828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 104465953325118) (lf 1409392645)) (node (lf 33538124849165) (lf 123155772080156) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 128656551526476) (lf 7449731143) (lf 7449731143)) (node (lf 9224444023324234301610) (lf 7231790286609372577804) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214731789) (lf 112159514787898) (lf 2214731789) (lf 2214731789)) (node (lf 1507506) (lf 9150548925446248644652) (lf 1507506) (lf 1507506)) (node (lf 122609976631447) (lf 9150666044325327929434) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007699) (lf 891789697402585100) (lf 1007699) (lf 1007699))) (node (node (lf 50031738740763) (lf 1116987273641295896) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 1035953270835429430) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105180088500219139439820828) (lf 137998775910422) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1941725) (lf 720660605190799386) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293661) (lf 7895981168451274506268) (lf 53330676293661) (lf 53330676293661)) (node (lf 14430101703) (lf 9150503900445091135552) (lf 14430101703) (lf 14430101703)) (node (lf 127558718603460) (lf 138001058709546) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391789) (lf 127550328799268) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1138699) (lf 3408241) (lf 972881979022901310) (lf 1138699)) (node (lf 7449485359) (lf 7084369473998944649260) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 8634085149367948017748) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 8191029985643268849676) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 1117019166726881382) (lf 66526426882073) (lf 66526426882073)) (node (lf 991349) (lf 7010510426915794632724) (lf 991349) (lf 991349))) (node (node (lf 51129505521691) (lf 963875879145439256) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197630113) (lf 1008911876090232890) (lf 141300197630113) (lf 141300197630113)) (node (lf 12913153249393756454942) (lf 1130496975293464602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3350935) (lf 1044923081459793952) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 864776894657544220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1130514568956166192) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 7305766428382346068006) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 1080958476085575724) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 136353669906516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994831) (lf 909804095509135372) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 117108525670547) (lf 1867787) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885013) (lf 137999850315814) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 8560262109091584475156) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 1080980466318344216) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 14227767354) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1130500274231050272) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 855785095008075808) (lf 3326223) (lf 3326223))) (node (node (lf 127005875298467) (lf 1026926278626246684) (lf 127005875298467) (lf 127005875298467)) (node (lf 8043708269824413548682) (lf 8265096220299510841420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032807) (lf 138001460625470) (lf 8121032807) (lf 8121032807)) (node (lf 3162443) (lf 7231979454286396899370) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 7969885249331675054128) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 8265105201110486532124) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062970472097464460) (lf 9150593979034708475980) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 58830516477995) (lf 1071978764957499486) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187979) (lf 1080958477897957420) (lf 1187979) (lf 1187979)) (node (lf 1080969475564880044) (lf 112161729380396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641470535) (lf 1026943874973302874) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074417) (lf 7969786150348663422988) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117659959222418) (lf 819749693805658136) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094009373) (lf 8043744286519220420662) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956382669815962) (lf 137998105182220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056427) (lf 8560081966206000955414) (lf 2056427) (lf 2056427))) (node (node (lf 14966595743) (lf 1053968763756265496) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1053968763756265530) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 1130500274633703462) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 101166881308708) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1044942878038360132) (lf 4630814725)) (node (lf 130304007577771) (lf 1117018062383415324) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 7584194667) (lf 7969660049559096819724) (lf 7584194667) (lf 7584194667))) (node (node (lf 5436088337) (lf 128649974464519) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1053967672163516512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111830139851395718072385586) (lf 7969903243938975268876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 1080963973643681816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 15302311990) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832853149) (lf 792716006044074006) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 7305676349792728727578) (lf 17249018049) (lf 17249018049))) (node (node (lf 87046200935750735069642768) (lf 8633850931400998748188) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575865442498) (lf 8486457142587358347328) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 61029942616135) (lf 1130514568553513002) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408183) (lf 7010555472807673069606) (lf 3408183) (lf 3408183)))) (node (node (node (lf 614411) (lf 3506545) (lf 8560262132181328658494) (lf 614411)) (node (lf 4228243495) (lf 1026920782141767724) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1035953272848695380) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 6272586616372495335436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403111059) (lf 14227767307) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 128654404042796) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 15705342058) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147479) (lf 7969786154746709934100) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521685) (lf 1080969471201902616) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027620231053472) (lf 1080969471201902650) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025195727) (lf 1130511268944838682) (lf 123710025195727) (lf 123710025195727)) (node (lf 3383707) (lf 8560036935707285307424) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 981870486714007580) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 123158187999296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 1130525564072607792) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 8560145025396877279270) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446959) (lf 7822284272944942678060) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400518164) (lf 119861129461846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855513644349823500462) (lf 828753600296828940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295474325) (lf 15704342539) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 7896071254737473241142) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 138004682154094) (lf 51133398212635) (lf 51133398212635)) (node (lf 1693419988130267224) (lf 6493974572352735019030) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 990878240020267148) (lf 125358687567896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 14362001466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517712) (lf 1130514567882424352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227927) (lf 7969849211738563002400) (lf 3227927) (lf 3227927))) (node (node (lf 126456052375714) (lf 105563585773596) (lf 126456052375714) (lf 126456052375714)) (node (lf 8634058124478159274122) (lf 8855392030659290234956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835916005) (lf 1130531062570352702) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 855785096081817648) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1044931877553176624) (lf 1597573)) (node (lf 1053937981860438154) (lf 8634058096983858167836) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465227) (lf 1117018065604640844) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245347) (lf 5682263784414951669772) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1302667) (lf 100064886734902) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 8634031084182186917932) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1035953273251348570) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 1044936278015803404) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48929945346069) (lf 954857684640038936) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211759) (lf 8855401025763917086774) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869901) (lf 1130488178797658132) (lf 6241869901) (lf 6241869901)) (node (lf 892989) (lf 7231979443291280621590) (lf 892989) (lf 892989))) (node (node (lf 12819095703) (lf 15704342552) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1117024657037197370) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772475619) (lf 1130512369261789222) (lf 15772475619) (lf 15772475619)) (node (lf 3326241) (lf 104465953177636) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 1071975470918910040) (lf 10000375941)) (node (lf 129754184655018) (lf 9150620974244193681436) (lf 129754184655018) (lf 129754184655018)) (node (lf 1071978770998051014) (lf 117661971955796) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194605) (lf 675616912335618060) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 918839882200645639) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 8855446056262632734764) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798002144061472918) (lf 8855473106447699329120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 8781650055176219508748) (lf 2023603) (lf 2023603))) (node (node (lf 711654513434574986) (lf 116553870163992) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187618913386528) (lf 8855491097756464660534) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832804045) (lf 1130512368188047382) (lf 14832804045) (lf 14832804045)) (node (lf 1157561459784024256) (lf 7010555466210603302938) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 123708011454623) (lf 819740897981153308) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638143175) (lf 8043744292016778559552) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798918) (lf 1130534359763107882) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 891813892429758502) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1663115) (lf 3375481) (lf 8781560015069509140550) (lf 1663115)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 15302557780) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929839) (lf 7453178237092054122508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 14362001419) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 864791188308705334) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509781) (lf 8855491124144743727206) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 7231979442191768993812) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736230924) (lf 125358016397336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5033730115) (lf 1053954470104891450) (lf 5033730115) (lf 5033730115)) (node (lf 122610245099679) (lf 1130525562596212762) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260685) (lf 7010555469509138186272) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 1053928081825677340) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 15302393920) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394278) (lf 16845832272) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 8781559997477323096102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 8486367059599694495788) (lf 7583834161) (lf 7583834161)) (node (lf 121510599237781) (lf 123159664394326) (lf 121510599237781) (lf 121510599237781)) (node (lf 1974385) (lf 7969741114352389636108) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 16644137080) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638710399003) (lf 8855301946572114755638) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357961242) (lf 1130488178260787212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 855766396733521942) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214846487) (lf 1080983764853276696) (lf 2214846487) (lf 2214846487)) (node (lf 13758931139) (lf 1053962166686400570) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490649) (lf 1130531060557086752) (lf 141302345490649) (lf 141302345490649)) (node (lf 3408153) (lf 8560199065293870940192) (lf 3408153) (lf 3408153))) (node (node (lf 7046750245) (lf 8265060165114212745244) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 8855401037858544992332) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 1130525565549002822) (lf 16712016103) (lf 16712016103)) (node (lf 3244369) (lf 972878686393663536) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 7453340386469849055280) (lf 548869)) (node (lf 58827831877675) (lf 112160655638556) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 8855419052257054507084) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621465828) (lf 1130531063375659082) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 139275) (lf 15301017611) (lf 139275) (lf 139275)) (node (lf 132503030849709) (lf 7822338316140471222316) (lf 132503030849709) (lf 132503030849709)) (node (lf 972894631594852500) (lf 15302574166) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129722695729) (lf 7453250294686092181516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 84023517546408279848181766) (lf 918820090991050776) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558541550665754) (lf 112162400469046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066907) (lf 1130500272888872972) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153058410315055288) (lf 828759098526138390) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596059) (lf 1117015860944044056) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 1080987063388209210) (lf 125908377182403) (lf 125908377182403)) (node (lf 1013431976714764448) (lf 138001460477988) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244315) (lf 8781695102167609573408) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3277151) (lf 8781695110963702595632) (lf 1597603)) (node (lf 26941055131661) (lf 8486511165991677591580) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 126457528238156) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 6493920523659648335884) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8265105209906579554348) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 9150621008329054142554) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 7453367388276404027404) (lf 974947) (lf 974947))) (node (node (lf 1261056276323049492) (lf 1035922479140667416) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105565935550638) (lf 8486511180285328752694) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241820749) (lf 1130534358286712852) (lf 6241820749) (lf 6241820749)) (node (lf 2056413) (lf 8191327228716233981974) (lf 2056413) (lf 2056413))) (node (node (lf 35736342749209) (lf 774704901707366428) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768159698950) (lf 8265060184905422045248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 1130531060959739942) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 972881979022753828) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3457387) (lf 8191246185913173721150) (lf 581639)) (node (lf 3288719403) (lf 131951865233436) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 119860995244116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906726061) (lf 7231799293808627335180) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 12886040640) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1080989266438127660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106603545) (lf 131956428636256) (lf 48934106603545) (lf 48934106603545)) (node (lf 1859763) (lf 7010483405318030360596) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 131948912001048) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 918839882200645690) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034767) (lf 1130491477735243802) (lf 53332690034767) (lf 53332690034767)) (node (lf 3252619) (lf 855771894291660832) (lf 3252619) (lf 3252619))) (node (node (lf 864779649745649808) (lf 1026920781068025884) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1908933) (lf 117660629778496) (lf 1908933) (lf 1908933)) (node (lf 131407277777095) (lf 855780694478536752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 1044936279760633894) (lf 3309887) (lf 3309887)))) (node (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 8781695136252470034526) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 125355868766252) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 128657088397396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090799) (lf 7453205258689818394636) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182728842672787832836) (lf 1117015860944044043) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 1035927976698921014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 131957099724906) (lf 16711885015) (lf 16711885015)) (node (lf 16577781943) (lf 909808493958610964) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 1008922871206674456) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 125358553333818) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926440472734) (lf 1130496975696117792) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244303) (lf 8191147090228696973344) (lf 3244303) (lf 3244303))) (node (node (lf 6912663591) (lf 7896071240443822080028) (lf 6912663591) (lf 6912663591)) (node (lf 120410416439491) (lf 131954281152576) (lf 120410416439491) (lf 120410416439491)) (node (lf 1908841) (lf 1130511271360757822) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 7010555475006696325162) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3408215) (lf 8560145030894435418160) (lf 286739)) (node (lf 90068884532267569981440010) (lf 8855392004271011168284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464516) (lf 8486511192379956658252) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 59930564976683) (lf 138004682096720) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 647179) (lf 1053928081825431559) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 8633995055385167888428) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 9150666042126304673878) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 828759097855049740) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782210711) (lf 1035913683047514136) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 8486457137089800208438) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 909804098395127820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007723) (lf 792716003158392854) (lf 1007723) (lf 1007723))) (node (node (lf 10805829787) (lf 131956697071640) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 131956697071674) (lf 15369674949) (lf 15369674949)) (node (lf 1153045214430691488) (lf 138003608223780) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391773) (lf 855777391849848868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 972881985465417790) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 1035953269090598940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862223) (lf 9150666036628746534988) (lf 7449862223) (lf 7449862223)) (node (lf 9224435015574619766954) (lf 7305577262904345001996) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 119856096297018) (lf 3288473613) (lf 3288473613)) (node (lf 12349489300) (lf 117659287601196) (lf 12349489300) (lf 12349489300)) (node (lf 122609976533143) (lf 131956025983066) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 7969885229540465754124) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 11543085080) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015575691422) (lf 1053967669344944182) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305051) (lf 1130494776001740822) (lf 15101305051) (lf 15101305051)) (node (lf 140754267504860) (lf 6125039693076896153626) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 35736342700049) (lf 8264916049926136627228) (lf 35736342700049) (lf 35736342700049)) (node (lf 15503843527) (lf 112163071557696) (lf 15503843527) (lf 15503843527)) (node (lf 129757741859012) (lf 1130507971483648042) (lf 129757741859012) (lf 129757741859012)) (node (lf 3457325) (lf 1071978764487606308) (lf 3457325) (lf 3457325)))) (node (node (node (lf 106507) (lf 3441009) (lf 999903577189777470) (lf 106507)) (node (lf 3154468903) (lf 7527091331768779194412) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 8855446078252865290324) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 8781325796003048243212) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 1117004867103031372) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 126455380754476) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 15436906598) (lf 66526963769429) (lf 66526963769429)) (node (lf 958549) (lf 8560036929110215540756) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 981890277923356696) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 125357210992698) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913153249393488019486) (lf 1130500273828397082) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3482023) (lf 6494001599448057430048) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453062800) (lf 918820090991296540) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979623499) (lf 1026943873228472384) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 138000521101360) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 855775194034716710) (lf 3440961) (lf 3440961)))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 1116987273641410604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 8265123247394833252438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407411994799) (lf 972854491231846412) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295408787) (lf 1867915) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 12214288438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 138000521404464) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 6125012669280108625942) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 720662262378037388) (lf 1117009263874179096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235342531) (lf 981902372551442490) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 138001058627616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 972878685319921696) (lf 3227925) (lf 3227925))) (node (node (lf 127005875364007) (lf 8486367050803601473564) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 1026937276963913804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121098345) (lf 1130522266477199422) (lf 8121098345) (lf 8121098345)) (node (lf 3195211) (lf 7305766430581369323562) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 8191246178216592326704) (lf 1138821)) (node (lf 129204361715875) (lf 8855401011470265925660) (lf 129204361715875) (lf 129204361715875)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261609034) (lf 1130534363252768862) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 7896161321232462676012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 8634085152666482901082) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419363505) (lf 8560081960708442816524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117659959279767) (lf 94561892663320) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 999876090942701580) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 855785094336987158) (lf 2056411) (lf 2056411))) (node (node (lf 10671579287) (lf 1080990361923141656) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 1117019159478976570) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 138001058676774) (lf 15772459235) (lf 15772459235)) (node (lf 3211553) (lf 855780690384781348) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3359079) (lf 118759604551760) (lf 1155205)) (node (lf 130303739125901) (lf 15302098972) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 1026938377012428884) (lf 14966972615) (lf 14966972615)) (node (lf 7315742797) (lf 8191020978444014092300) (lf 7315742797) (lf 7315742797))) (node (node (lf 5436219409) (lf 128652189450298) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 1026943871886295084) (lf 34638307680279) (lf 34638307680279)) (node (lf 8191327264458147414166) (lf 1080989269927788640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 8191264172823892541452) (lf 2056439) (lf 2056439))) (node (node (lf 120407194837147) (lf 12214255640) (lf 120407194837147) (lf 120407194837147)) (node (lf 1441187619047702576) (lf 8855473083357955145782) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 1130500273559961622) (lf 15101305045) (lf 15101305045)) (node (lf 17248952545) (lf 7453250302382673575962) (lf 17248952545) (lf 17248952545))) (node (node (lf 87046201075363972919820304) (lf 8855211860285916020764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564253893) (lf 8634031095177303195712) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616103) (lf 138000118448170) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424567) (lf 8560081975002093977638) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155211) (lf 3359091) (lf 8560289153779092930622) (lf 1155211)) (node (lf 7449468967) (lf 8486322023603420708908) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1053967671358210132) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 6493947545257412608012) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 14228217940) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 9150666019036560490540) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 1117024664285020272) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8121147447) (lf 8560081965106489327636) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521677) (lf 12885426200) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027619828400288) (lf 12885426234) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025195679) (lf 1130512368456482842) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 6494019613846566944800) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1008892084880883740) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1035953271506518080) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 8781505954281794551846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 7896071249239915102252) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530389) (lf 1026943874704867414) (lf 119311307530389) (lf 119311307530389)) (node (lf 1080995317913600174) (lf 7010510422517748121612) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14295408773) (lf 15704612970) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 8043645207327418089526) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 666609718919331852) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303956299961) (lf 7010483406417541988374) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990879889489035404) (lf 1080981565829988376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1613893) (lf 1008926169741606970) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 137999447359520) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277079) (lf 8191210140623480274976) (lf 3277079) (lf 3277079))) (node (node (lf 126456052433063) (lf 7822338307344378200092) (lf 126456052433063) (lf 126456052433063)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 15638257893) (lf 1130534361105285182) (lf 15638257893) (lf 15638257893)) (node (lf 3490125) (lf 882806693846089776) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3473755) (lf 1071953475720052784) (lf 1204363)) (node (lf 1053936882281627786) (lf 8855419025868775440412) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465223) (lf 15302492236) (lf 5436465223) (lf 5436465223)) (node (lf 130307900137643) (lf 5903624713299868942348) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1433739) (lf 864791193341919286) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 8855392013067104190508) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1080989269525135450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837104) (lf 7231979437793722482700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48930482233367) (lf 963864884028997656) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 117659958689846) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869853) (lf 1130491477332590612) (lf 6241869853) (lf 6241869853)) (node (lf 761917) (lf 7305766419586253045782) (lf 761917) (lf 761917))) (node (node (lf 14966579351) (lf 1117024657037197336) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 16107044922) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 127555697704996) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 1071984267011932264) (lf 13221601413)) (node (lf 1062946280693907596) (lf 126454307012636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 8265123246295321624660) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 6124994649384040972300) (lf 7315497005) (lf 7315497005))) (node (node (lf 1319057) (lf 125357211607104) (lf 1319057) (lf 1319057)) (node (lf 11437260579116744491030) (lf 9150593961442522431532) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798001593970114710) (lf 126458870415456) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 6124994653782087483412) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 117653516009496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 128655075131446) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 1130514567211335702) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 972878684917268506) (lf 3162371) (lf 3162371))) (node (node (lf 106113677893777) (lf 7084369465202851627036) (lf 106113677893777) (lf 106113677893777)) (node (lf 1777863) (lf 8265105220901695832128) (lf 1777863) (lf 1777863)) (node (lf 108203214782563847118798886) (lf 101166881873968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440955) (lf 909828290939273254) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155085) (lf 3408249) (lf 972886377069412422) (lf 1155085)) (node (lf 12819243183) (lf 864785690750566444) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 8855473099850629562452) (lf 14430134467) (lf 14430134467)) (node (lf 13503521126143666798638) (lf 693631313797922828) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7748434236364146507923) (lf 125358956437594) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 918834384642457654) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 128658296356966) (lf 14564384981) (lf 14564384981)) (node (lf 16712130791) (lf 7305766418486741418004) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 1053954470104891416) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 1080976068271767610) (lf 5033746499) (lf 5033746499)) (node (lf 1008928926708973774) (lf 1130531060154433562) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293453) (lf 7231916398394055458848) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 1080949679992553500) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 126456722931776) (lf 129206509478091) (lf 129206509478091)) (node (lf 8781695141208057757862) (lf 138003206307928) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 972868784883367974) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7526974222789667537028) (lf 9328607239) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 8633941012189639344172) (lf 7583703057) (lf 7583703057)) (node (lf 119311307415701) (lf 1035953272982913110) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 8191102043237306908684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836387863) (lf 774704900767711256) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064422427) (lf 105565330604086) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584816600607743361050) (lf 1130491476795719692) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141303956054201) (lf 828753600967917590) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228128799) (lf 14630469656) (lf 4228128799) (lf 4228128799)) (node (lf 14295802051) (lf 1117012562409111610) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179297) (lf 1130534359092019232) (lf 123710025179297) (lf 123710025179297)) (node (lf 3490073) (lf 1044923081460154400) (lf 3490073) (lf 3490073))) (node (node (lf 7046832167) (lf 1026932875696111644) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 9150548943038434689100) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 1130531063107223622) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260753) (lf 1044936280431722544) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155659) (lf 3490133) (lf 855780691592855600) (lf 155659)) (node (lf 90067113590792198824411146) (lf 8043735265026314502172) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947140) (lf 9150566957436944203852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925227) (lf 1130534361910591562) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 196619) (lf 385041) (lf 385041)) (node (lf 132504104607919) (lf 8043699245025388494892) (lf 132504104607919) (lf 132504104607919)) (node (lf 990909030104334484) (lf 9150621006130030886998) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129454063665) (lf 7969759128750899150860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279781031942) (lf 963856087935844376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178115550791936065562) (lf 7896161326730020814902) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245001371) (lf 138001058463756) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531562716496056) (lf 7010555464011580047382) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4228112407) (lf 15033171992) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 15033172026) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191840) (lf 138001863180324) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277083) (lf 101166210138148) (lf 3277083) (lf 3277083)))) (node (node (node (lf 873787397950750852) (lf 3318163) (lf 882809992917844030) (lf 873787397950750852)) (node (lf 24741897609229) (lf 8855446047466539712540) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8855491109851092566092) (lf 7449731147) (lf 7449731147)) (node (lf 9224444023324234498250) (lf 828743704692031500) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 927837191354318986) (lf 12214951990) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388627) (lf 1026938374328074284) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 126458467762266) (lf 119311441649815) (lf 119311441649815)) (node (lf 974931) (lf 8191237151226128269324) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 1053936877918584856) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 8855446061760190873654) (lf 105565935550622) (lf 105565935550622)) (node (lf 6241820701) (lf 1130488178931875862) (lf 6241820701) (lf 6241820701)) (node (lf 2105581) (lf 8560262110191096102934) (lf 2105581) (lf 2105581))) (node (node (lf 35736342732825) (lf 7084324429206577840156) (lf 35736342732825) (lf 35736342732825)) (node (lf 14430036163) (lf 1026932878112030784) (lf 14430036163) (lf 14430036163)) (node (lf 1062977070778040516) (lf 1130534359494672422) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260715) (lf 1044939574134423588) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1187973) (lf 3285391) (lf 8560181067388035842110) (lf 1187973)) (node (lf 3288719399) (lf 136349911810076) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 1026943874570649684) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 7305586270103599759372) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 1117018063457157164) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769431) (lf 136354475212896) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 855765297221894164) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 475160) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695665) (lf 954868679756480570) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690001951) (lf 137999044345882) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260675) (lf 909815090625413152) (lf 3260675) (lf 3260675))) (node (node (lf 1008894837821505680) (lf 8855256896282189807644) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1908953) (lf 8265123235300205346880) (lf 1908953) (lf 1908953)) (node (lf 131407277777063) (lf 1130507971886301232) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 1035922479140782124) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 9150666041026793046100) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 8560009903114404757516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046451145187332) (lf 15033171979) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9076653869361651925158) (lf 1053942375476838454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 136355146301546) (lf 15101272277) (lf 15101272277)) (node (lf 16577650871) (lf 8191264177221939052564) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230797) (lf 125358553333784) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 1053958868151468090) (lf 15235326147) (lf 15235326147)) (node (lf 1004422578034032798) (lf 792721503199559712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260687) (lf 8560081971703559094304) (lf 3260687) (lf 3260687))) (node (node (lf 88859811120685952352403462) (lf 8043645193033766928412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 136352327729216) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642343) (lf 1130512370872401982) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293511) (lf 7969786166841337839658) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 8781505959779352690736) (lf 548883)) (node (lf 96218878664867) (lf 116558702215196) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 8634085144969901506636) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 61030076801099) (lf 1130525566756962392) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 1116978478823964700) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 8855355984270085161004) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 131955757547606) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312604388730732592) (lf 7010555458514021908492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 100066162565266) (lf 1080949679992307736) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362575917) (lf 8855392018564662329398) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956933029609626) (lf 909804098797781004) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007707) (lf 7969786155846221561878) (lf 1007707) (lf 1007707))) (node (node (lf 10805829783) (lf 136354743648280) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 136354743648314) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 138004682096676) (lf 1859683) (lf 1859683)) (node (lf 3440925) (lf 972870983906312228) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3440993) (lf 1044939579503476798) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1053967667600113692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 131955086458956) (lf 13893198023) (lf 13893198023)) (node (lf 9224444022773874507946) (lf 7453151215494289850380) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957261) (lf 123151745236999) (lf 5435957261) (lf 5435957261)) (node (lf 1458324) (lf 8855419034664868462636) (lf 1458324) (lf 1458324)) (node (lf 135804653068439) (lf 136354072559706) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 8191246158425383026700) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 963870381587218456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1080989267109216310) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1130496975025029142) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 7010483408616565243930) (lf 17249018097) (lf 17249018097))) (node (node (lf 53330676293657) (lf 1026915283509805084) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503909063) (lf 8043735284817523802176) (lf 15503909063) (lf 15503909063)) (node (lf 129757943210180) (lf 1130511270018580522) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309873) (lf 828755801064947750) (lf 3309873) (lf 3309873)))) (node (node (node (lf 221195) (lf 3457393) (lf 1044939574134571070) (lf 221195)) (node (lf 4228243499) (lf 7896026213243641315372) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 693631310845132812) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 13690830859) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8855491092258906521644) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 1080992568731107434) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 828759098391920660) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 125357210992664) (lf 18143888187405) (lf 18143888187405)) (node (lf 1153027620231119024) (lf 1035933474257109050) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12913148743045081579550) (lf 138001058578458) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 954848888547131420) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 8486511185782886891584) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 972874284387729456) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 7969849215037097885734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 11543199788) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 8486484176279750525014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796814) (lf 1044912086343516172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10537312389) (lf 15435874315) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 138001460928574) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1693419988264583272) (lf 6272586621870053474326) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 990879889489084564) (lf 14227767320) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161633475) (lf 1008923970718318650) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1130507970812559392) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326229) (lf 1044936279357980704) (lf 3326229) (lf 3326229))) (node (node (lf 100067236438178) (lf 8633941003393546321948) (lf 100067236438178) (lf 100067236438178)) (node (lf 8634058124478226456714) (lf 8486457149184428113996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1621361844068098150) (lf 1130525565012131902) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244363) (lf 855777393057972266) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 8781560002974881234992) (lf 1204357)) (node (lf 783720904639398026) (lf 117658213859356) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062970472097415308) (lf 1053967670821339212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 109412288176133265261609002) (lf 1130534363923857512) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433745) (lf 11543085067) (lf 1433745) (lf 1433745)) (node (lf 1080969475564880016) (lf 8265096202707324796972) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 65427317907527) (lf 9150593986731289870426) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153054011731837160) (lf 8781442889593360089100) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 963870386419851410) (lf 864785690750451736) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356244535) (lf 1026938374999162934) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 1007709) (lf 972878684648833046) (lf 1007709) (lf 1007709))) (node (node (lf 12819095707) (lf 15435874328) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 15435874362) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 1130507971215212582) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 972874282441244708) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3408231) (lf 127555697705040) (lf 1220741)) (node (lf 130304007577741) (lf 8634112140179386712092) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 8855401042256591503444) (lf 16040714439) (lf 16040714439)) (node (lf 7315742765) (lf 8559955859918876213260) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187981) (lf 136348770959418) (lf 1187981) (lf 1187981)) (node (lf 30239992635415) (lf 8486511174787770613804) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1117018066946818144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 8781559983183671934988) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 105557411708952) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187619047702560) (lf 9150620988537844842550) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101305037) (lf 138001058545686) (lf 15101305037) (lf 15101305037)) (node (lf 17248952513) (lf 7969759136447480545306) (lf 17248952513) (lf 17248952513))) (node (node (lf 87046201075363972919787536) (lf 9150359765465805717532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15637995717) (lf 8855392024062220468288) (lf 15637995717) (lf 15637995717)) (node (lf 57731273252903) (lf 1130522265135022122) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522871) (lf 855785095410728998) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1269899) (lf 3391859) (lf 8781695118660283990078) (lf 1269899)) (node (lf 7449600047) (lf 8855256905078282829868) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1080989269122482260) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929895) (lf 828747003226963980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841255) (lf 131952938975276) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498008) (lf 16107995248) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 7986798679) (lf 855785094202769428) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736280084) (lf 981896874993221656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 981896874993221690) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1130514567479771162) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 7010528447911373914144) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 125354795024412) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1053967670016032832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 104465953628222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 7453376409769309945894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 8265006130714777223212) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785941) (lf 8855446079352376918102) (lf 121510330785941) (lf 121510330785941)) (node (lf 1080995317645164718) (lf 7231871351402665394188) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 954848892909928580) (lf 16107044875) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 8265006136212335362102) (lf 16711688377) (lf 16711688377)) (node (lf 50033349713947) (lf 1130484879725854732) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 765694402843934742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302559) (lf 1117010363385823256) (lf 1302559) (lf 1302559)) (node (lf 11953868503918561476612) (lf 125358956036154) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944727638820388896) (lf 1130522264463933472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293463) (lf 8560145022098342395936) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981531652258) (lf 7896125283639350624284) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 1130514570432561222) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178833) (lf 891813893100847152) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 8191327243009885143088) (lf 1335435)) (node (lf 1053937981793255562) (lf 9150566931048665137180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376005711) (lf 8634112166567665778764) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 666609713080860684) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695883) (lf 918834388870463542) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 9150539918246993887276) (lf 1499315) (lf 1499315)) (node (lf 103367511405016791359471638) (lf 1117018066544164954) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153054011731804336) (lf 7453340366678639755276) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 48930482233365) (lf 981879282806915096) (lf 48930482233365) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 1026940574022451254) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 14020074998952721350716) (lf 855766397941694486) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14966841503) (lf 16107044888) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 16643981370) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504007331) (lf 137999850012710) (lf 15504007331) (lf 15504007331)) (node (lf 3260711) (lf 882809985133166628) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 7969876249829001691198) (lf 13221666949)) (node (lf 129753983303820) (lf 8855491083462813499420) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192781) (lf 1026940576035717204) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 6272568601973985820684) (lf 16175177963) (lf 16175177963))) (node (node (lf 1450129) (lf 1035933476740448320) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 123156845821996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 8855491120846208843872) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 6493929535256949604372) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615114) (lf 119852807700504) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389089) (lf 9150666024534118629430) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 137998776270870) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 747685501624156192) (lf 3187075) (lf 3187075))) (node (node (lf 123705863938193) (lf 7527091322972686172188) (lf 123705863938193) (lf 123705863938193)) (node (lf 1908935) (lf 1026938375670251584) (lf 1908935) (lf 1908935)) (node (lf 128108608643271) (lf 101166881923120) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473723) (lf 101166210482214) (lf 3473723) (lf 3473723)))) (node (node (node (lf 24740152582149) (lf 3424633) (lf 8781695125257353756746) (lf 24740152582149)) (node (lf 16040468655) (lf 918828887084318764) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 126458065109076) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143398363182) (lf 8191048000041778364428) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 963870381587251254) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 131956831289446) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130775) (lf 855765298430066708) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 1080976068271767576) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 1117004865827602490) (lf 5570617411) (lf 5570617411)) (node (lf 8265145767599913156766) (lf 1130534358689366042) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221))) (node (node (lf 1017911383730471075) (lf 1116978477548388380) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 120410282221763) (lf 8855491103254022799424) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076843046387410583718) (lf 138003608961118) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 1044926379995037734) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7527046280383705464964) (lf 100059182202891) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 8855301941074556616748) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330671253) (lf 1053967671492427862) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 7010528436916257636364) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47832447000599) (lf 819740897712504856) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576050203) (lf 7822338321638029361206) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 137998104821772) (lf 122610379350219) (lf 122610379350219)) (node (lf 136904835801273) (lf 7010510428015306260502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375612447) (lf 125359358738456) (lf 6375612447) (lf 6375612447)) (node (lf 15369543875) (lf 14630469690) (lf 15369543875) (lf 15369543875)) (node (lf 123709890961569) (lf 137999849668644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522841) (lf 1071944679627030560) (lf 3522841) (lf 3522841))) (node (node (lf 7046832165) (lf 8633995046589074866204) (lf 7046832165) (lf 7046832165)) (node (lf 59928820162629) (lf 117661435084876) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 1130534361642156102) (lf 16175145189) (lf 16175145189)) (node (lf 3342673) (lf 1071957878195994672) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286731) (lf 3539285) (lf 7969849220534656024624) (lf 286731)) (node (lf 90068884478223274941366282) (lf 8265096193911231774748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 119860458373196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030211084363) (lf 138003205521488) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253963) (lf 864776894657298439) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 8265060173910305767468) (lf 106114751766673) (lf 106114751766673)) (node (lf 990910679573102740) (lf 126458199326806) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312605488510992464) (lf 8191120057635816423436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 981870486713761816) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 1130507969470382092) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058409375531192) (lf 7231916392896497319958) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375596055) (lf 126459138850840) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 126459138850874) (lf 15369609413) (lf 15369609413)) (node (lf 1153045214564941984) (lf 138002265882660) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326235) (lf 855775192826560548) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3342687) (lf 891817192172601406) (lf 1089541)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 9150639015030982262860) (lf 6375989319) (lf 6375989319)) (node (lf 9224444023324234498218) (lf 7010429357724455305228) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187857) (lf 105562444922938) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 8855401020266358947884) (lf 12416606357) (lf 12416606357)) (node (lf 122609976631495) (lf 128657491050586) (lf 122609976631495) (lf 122609976631495)) (node (lf 974899) (lf 7453376395475658784780) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 1080958476085461016) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 123157516910646) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241755165) (lf 1130491477466808342) (lf 6241755165) (lf 6241755165)) (node (lf 2105565) (lf 8781695096670051434518) (lf 2105565) (lf 2105565))) (node (node (lf 53328528777241) (lf 7822194192156302082076) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 8486421113790339317824) (lf 15503777987) (lf 15503777987)) (node (lf 129757943210210) (lf 1130500274902138922) (lf 129757943210210) (lf 129757943210210)) (node (lf 3326251) (lf 1071961172301299748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1179780) (lf 3309935) (lf 8781541996272953114686) (lf 1179780)) (node (lf 4228259887) (lf 819749694074175532) (lf 4228259887) (lf 4228259887)) (node (lf 12396716473473078755344) (lf 8486511196778003169364) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177933) (lf 7453160222693544607756) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 15302230060) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 1080990369707851878) (lf 53332287348761) (lf 53332287348761)) (node (lf 1126035161941164210) (lf 828753600833699860) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236557) (lf 918839882200645656) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197695649) (lf 981890277923356730) (lf 141300197695649) (lf 141300197695649)) (node (lf 105784551419033653416149022) (lf 1130494776270176282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 999887084515000352) (lf 3318163) (lf 3318163))) (node (node (lf 1008911880453079196) (lf 100066027552796) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127557845958852) (lf 1026940574693539904) (lf 127557845958852) (lf 127557845958852)) (node (lf 135805324288199) (lf 1130512369932877872) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 7231979452087373643814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1053936877918699564) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 131955623329876) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 855760899175383052) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 1867783) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1080963973643714614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 136355548954736) (lf 136904298930389) (lf 136904298930389)) (node (lf 1117028512710705334) (lf 8781559987581718446100) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88521223348365) (lf 1035944469373550616) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 1080980466318344250) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 792721503602212896) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455))) (node (node (lf 127005338427555) (lf 8265006121918684200988) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314768067) (lf 8043735291414593568844) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584161895) (lf 1130514569895690302) (lf 7584161895) (lf 7584161895)) (node (lf 3342663) (lf 8560081977201117233194) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3490135) (lf 7969876242132420296752) (lf 548899)) (node (lf 129204361732267) (lf 8043744272225569259548) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062962225558880396) (lf 8855446073854818779212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076604459) (lf 1130534362850115672) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 10469212171) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 7453277316283856453644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117658348609682) (lf 10469212184) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362575901) (lf 116560447045686) (lf 4362575901) (lf 4362575901)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007675) (lf 8191147084731138834454) (lf 1007675) (lf 1007675))) (node (node (lf 12819112095) (lf 1867800) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1867834) (lf 15369543813) (lf 15369543813)) (node (lf 7181492323) (lf 1130496976098770982) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 1044928579017981988) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 1071961177267748926) (lf 4630683653)) (node (lf 97318390292621) (lf 1080989265364385820) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 136353133035596) (lf 14966972619) (lf 14966972619)) (node (lf 1941613) (lf 666609716033650700) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 15301296135) (lf 3288604689) (lf 3288604689)) (node (lf 1507476) (lf 9150566939844758159404) (lf 1507476) (lf 1507476)) (node (lf 135804116066455) (lf 1035953273654001760) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 909804095912099852) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 125356539822104) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356260897) (lf 1117018064128245814) (lf 35738356260897) (lf 35738356260897)) (node (lf 14832853197) (lf 792716005641420822) (lf 14832853197) (lf 14832853197)) (node (lf 17249018081) (lf 828753601236353050) (lf 17249018081) (lf 17249018081))) (node (node (lf 87045020344130017658339344) (lf 8486276978811053899804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023044291) (lf 1026937276158607424) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1130512369530224682) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 828759099599880230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 352267) (lf 3482023) (lf 8191327250706466537534) (lf 352267)) (node (lf 7449468971) (lf 8043600165833586163756) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 123159530176596) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 6125012663782550487052) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 13691347020) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1117021365750136938) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121147495) (lf 7010555462912068419604) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 1035933474257109016) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 1053947873035026490) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 123710025195735) (lf 1130507970409906202) (lf 123710025195735) (lf 123710025195735)) (node (lf 3547567) (lf 7010510433512864399392) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 963856087936090140) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8855446067257749012544) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 972874284790382640) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 8191210143922015158310) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 7527136367765052981292) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726246480931749908) (lf 8855419057754612645974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 6494001588452941152268) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670533) (lf 1117021359777448042) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 7822284278442500816950) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 138002266234954) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583256) (lf 6125039690877872898070) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 1008923970718318616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235375299) (lf 125358687567930) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 1130512368859136032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 855771895499833376) (lf 3162391) (lf 3162391))) (node (node (lf 126455515504802) (lf 8855301932278463594524) (lf 126455515504802) (lf 126455515504802)) (node (lf 8634058123378647646346) (lf 8634031101774372962380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506789404901) (lf 1044939575409836094) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342667) (lf 7969849217236121141290) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 972874282441506864) (lf 1335429)) (node (lf 8633859947400709554314) (lf 1026940572277620764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1080989268585611340) (lf 1695823) (lf 1695823)) (node (lf 109412288167125515646877738) (lf 5534689831825006821388) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695889) (lf 100059450884103) (lf 1695889) (lf 1695889)) (node (lf 1080969475564863632) (lf 1026937274816430124) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641372183) (lf 123159932829786) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445818464107210014896) (lf 855785093665898508) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 18143619768341) (lf 918828887084204056) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244527) (lf 8486466144289054965814) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869909) (lf 1130534357749841932) (lf 6241869909) (lf 6241869909)) (node (lf 893021) (lf 1044936278686892054) (lf 893021) (lf 893021))) (node (node (lf 14966579355) (lf 1080992560946429976) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 15704342586) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 1130511269750145062) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 1044931877552914468) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1613957) (lf 3424615) (lf 1044953873154637912) (lf 1613957)) (node (lf 96768634470540) (lf 8855473069064303984668) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040845519) (lf 9150548947436481200212) (lf 16040845519) (lf 16040845519)) (node (lf 7584194637) (lf 8781316788803793485836) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715085) (lf 475147) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 15302656096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 8781623033578455236620) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 112155286781976) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047604256) (lf 126456051843126) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101304989) (lf 1130507970141470742) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 828759098794573850) (lf 17248821441) (lf 17248821441))) (node (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630405) (lf 116561118134336) (lf 1630405) (lf 1630405)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359035) (lf 882806693175001126) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1400971) (lf 3252619) (lf 8560199086184591867974) (lf 1400971)) (node (lf 11879702699) (lf 9150404810258172526636) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1117018066141511764) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929871) (lf 7010456379322219577356) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013756563) (lf 125358687567883) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900407449987481624) (lf 16644866168) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 7986798647) (lf 972878684514615316) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280076) (lf 1008918473160097816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294659) (lf 125358016397370) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 137999044706330) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244301) (lf 828759099197227040) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 1035913683047759900) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1080989267780304960) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394310) (lf 138001461477438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 8560199068592405823526) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 1026926279699988524) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 9150593984532266614870) (lf 117112149942421) (lf 117112149942421)) (node (lf 1076488969238724782) (lf 7453232280287582666764) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1237015) (lf 16643981323) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1026926280371077174) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 1130485979237498892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775325369) (lf 792716001010810902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846491) (lf 14362001432) (lf 2214846491) (lf 2214846491)) (node (lf 1459208065340948484) (lf 1035947767908483130) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 123710025212121) (lf 1130525562998865952) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 8560172043696106668064) (lf 3326231) (lf 3326231))) (node (node (lf 3288653861) (lf 8043699236229295472668) (lf 3288653861) (lf 3288653861)) (node (lf 51132727140427) (lf 1026938376475557964) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175145191) (lf 138001997496390) (lf 16175145191) (lf 16175145191)) (node (lf 3211601) (lf 101166881570864) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 8560262124484747264048) (lf 1335443)) (node (lf 1417261) (lf 119857237147676) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 8855473095452583051340) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 6124985642184786214924) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433759) (lf 981884783653765174) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 122610110882003) (lf 15302606938) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153054011597586608) (lf 7969849200743446724620) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10330573015638421454868) (lf 1008900880973791256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732412989545260630046) (lf 119858981978166) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321741) (lf 1130496974890811412) (lf 6510321741) (lf 6510321741)) (node (lf 2105595) (lf 7969849206241004863510) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 16643981336) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 1130522264866586662) (lf 15772442819) (lf 15772442819)) (node (lf 3309863) (lf 891817184522125348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3391851) (lf 8560172060188781084734) (lf 188423)) (node (lf 129754184654988) (lf 128653330300956) (lf 129754184654988) (lf 129754184654988)) (node (lf 12396644407632502292496) (lf 8634058127770183745620) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726117) (lf 6493929530858903093260) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879587985) (lf 12885426183) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 1035953270164340780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 9150639026026098540640) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 7010438369321756573716) (lf 2056371) (lf 2056371))) (node (node (lf 981870491076804746) (lf 15301296152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197744825) (lf 131953610063926) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 1130525562327777302) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 792721498568949792) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454621) (lf 7896026204447548293148) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638143173) (lf 8486466149786613104704) (lf 15638143173) (lf 15638143173)) (node (lf 128108608643239) (lf 138001058758704) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506491) (lf 972878685722574886) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217707533) (lf 3449251) (lf 1071975465952673872) (lf 42334217707533)) (node (lf 11745452199) (lf 954857684640153644) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8855491114249139077204) (lf 14698569923) (lf 14698569923)) (node (lf 132507192090855) (lf 6493974566855176880140) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46730922074131) (lf 14630469643) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 136354877866086) (lf 15101272279) (lf 15101272279)) (node (lf 16712130743) (lf 7969849205141493235732) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682651) (lf 13690830872) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 13690830906) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708973726) (lf 137999446999072) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162383) (lf 7453277327278972731424) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 10469457948) (lf 1368103) (lf 1368103)) (node (lf 129206375243971) (lf 128655746220096) (lf 129206375243971) (lf 129206375243971)) (node (lf 9076870068535266164902) (lf 138004280049768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 8560262118987189125158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7527046286980976582794) (lf 105557411430407) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 9150449846254446313516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990910679573217476) (lf 1080989269256699990) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129856716849) (lf 7231889365801174908940) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84022336846697872777953286) (lf 85765799510040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 8265060179407863906358) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350171) (lf 1130494775330652172) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153058410315186392) (lf 8560036930209727168534) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2080595991) (lf 1035951066443415576) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 125359358738490) (lf 117111747289283) (lf 117111747289283)) (node (lf 141302345441441) (lf 138000118136868) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162395) (lf 8191327234213792120864) (lf 3162395) (lf 3162395))) (node (node (lf 162734700625958) (lf 8855355975473992138780) (lf 162734700625958) (lf 162734700625958)) (node (lf 44535388872717) (lf 8265123241897275113548) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 138002265931850) (lf 16712016101) (lf 16712016101)) (node (lf 3375445) (lf 7231979457584931782704) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p33083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c8a78104a30303040639180a3131c4c24484970aca36828c3c0b3011d461643c87b69bf716cc2db8dfaa307087c11091211b6146068958d46a2ff1c4c38890c11bed45f61108cfca2f71c4459d51799b3616dc6fa475590d21d52252c4a50b0145de0598d9ca1131ac438e908910a545d66fb91111c11342668491111a2945ce43487a2a2e306fc1a95111886644428b7c177028e023c032916d8ebe219c3a9516b80a600cc03c51698e46459e019803502e1459621284291be91d263f3808f0e921da28b1c763011d4586047839f0ec6457e42b87e08f3f1e7c41287e4a2bb01040218d989b8f371c8adc5b706b60e8a8acc35b092e0e8a888c713222145568828261003e0872888c4ab0ac936fe3898711084a10a46e490c11b8d36a602a91109a0b43046fc4aad955a44f489091551b5236fc1928aad22aa44f48ac8d04a29702cc20f914aa2934524047515984461c8438f869b1bb219fc56a4dbfa2aa36fa8abc035008d455613282cb0ea2450c0f65153a29e023a8a6d14d011d454642b8770a29f1dc442b8762a29b1d942e380fea297023c33f91498ece09fc3d6c7470f59451e026804f1a9144ee029816722111dbe433876e955b2ab413286bf227607b2556c017155a45160499143802e011a3c2c8450f092ab6132832b05962ab4023513b85960aa2556c71f012602dc5564325864a44ec88e51418962043a891c17f01fd44560ae9130864b0c9404c9122864b0c9439091150479448e192913d04b6448c193513f90d21e0288acd17064a44f489a8d7b0152445412d804b043e1c4c388821d1b1a007c011802b225635740a380630ea61cf43bf913f064e02840ce819907e2384c6a08e05018e13cc096513f864a448c89ec721047d44ee1928721012602541938287016a08fa89cc8670fb944de4348760a26b063c12d8de186820c9a192c3251bc144ce3c881b0a21f443c3c851318e2604f602a813ca217442c0a380531a2d44be049828ea25b063c19e8326a25706548825129819204323cec773108a1e72192d12d22560bbc19291211b720c9c049828f225144b619291211b72096c894512b864a44846dc8323067644a66e982211b19449e6d28dd3224b07dc6c6512386763782890c7112233015c88c50b780b242da88fc7470f3d44760198046907f21bc41f511b859a0432888c713222144661308218a22f0b3419e8322864b0c94563511582ea1c4c0bb81791aba3504889c055222303440a0510f90ce1d7a886c0b11c15442e0a18145028e348c68b9109807201e2879c7130e22109c2118aaf9bfa43047024325864a1d4444880468ea3024c04a832a864b1d4438f86b3064a0bc43804751864a1d42426c6890e971d2c4264325878a0c92556c353064d224639086bb006e16aa3a8c7210e3e1aec2d28aaf11221a543a848918bd638523a8c7130e2222445668aad070e0df43a88a8c955f1aec39085a511261c4c5578711159e0e1c1be9108864b0c9438f86b321e50c961928ad6a2132a3c3a8c3ef07963812192c3250ea1441e39186bd071611fa882c7131c1f01540a047518e421aec3a885a699e310cc2b247519a82383c67887110d7a1acc2f18ad10be62b2c2c786cf0dda21643a888330b720e6c24784b715550c961668de086470c9404f8322a2071c44134867701420c9a880c3850f6b14e423f474f8e9e1ed287fc1d503ae1b1a87ec5f90dfd1bbe23588050dde1d363a68862a1f714840d38572a1f301b420a4155824e055286fd0df0f6d43de14e82aaa1eb1b7c879c2f10e05437639690dca1e306b449047c78ea21f1a877c279158543b622884dd01e21202875c335057e43a63e387af90f21eba873c6c90ddd4396297872aa1c703f415f481d8f1a200e42f8802902b205443c87888ef71d343bd47bf903a20c43df50e190f2205286fc87910b143762fa86fea1b7180437f50d9837e162a404c87910110a1614682850149435e00f80210b45435629e806d037a05ba869c6d9098e434607e849aa19f098410a427d84fa06ac19c50cd84be085a865c6410a5e0f8420550c98ae2431e42e885f105943162d2872908fd430e05e804689730d9c25c50c180b210b41b383f0a17f024c04b8560a17b025c05081c4a1771f8c2e3c8450ee516f62de85c70d8d42e604e8024a16f10bc1f850b58dba156a859c6ff0db61b741d850b18c8e193c56150af817606340e150ad886e0292855c0cf08c542a629a8410a14f1ad436084b4a14b02ec0c681c4a14702ec023482190ce2082850c0c901e9072e29a8414838f072c04981c68e0f13ac383509f8e222e5a84ec0bf06860a5284dc7dd2133219c3fa44b980b210b41f444b389721adc259455f8e3e1c8c2c5455b8abe02842ad50978e3a0ccc436886f0f91425636984d10ddd424e720811b1d3d424629e872aa11f146438683cb0c66423627b908b8e3a2054844c87910d5421e1318218a10b074c10a50838e3a1eac4278872a103193c83fc5350e5541f63868519079613ea83dc51509f141e606780d902d941de36486d109921bba83ac6c10d6e17742eb907384ce07b2838c6c90da61bba837c30f062229f2836c9ef061a26ca835c45508ae0092834c63904ee1a32180c70f05360c541838300a0cf074c12f81f4a0cb14543868541089e13da202c6370a3e1012375c6c90dd5) (ReplayFast.packedGroup 6 0x37fa912c24704a236422e1c713086e15942448181009a44442e18d8f244634b22e1c71f0e421c4413186730cee170c34f5223818e0adc8c552219b42384c35d86b30e2237e490fc5e1243b16dc5c851b784ae46da6f9c09705290c961928df2a437381435d86b30bc245e45ca52019bfe1c8c38f8587240235c2252c4a5039147b611191eca433015c3888263043a008c389843107e1485e8ed8df6a42b34e46d78de5018e0bf409852138eca21144118d631b6e15242b68db2a4231c4c907c2fd16f948366bd8df322160bf410f8131001608123b4c769011d482e17e871123f1482669f84f31a752abe70984f3155d480e8ec9202a40f476c6fc841d1bed2abe3898711155d481638987111bca37b486084f31bcd368e6d184f31b6d480e6d5824f1be5347e6b181451a3d48062b68b84a3ff07cc14782b1065a0c72884d1091ab947f630783d4a3f71c4c2798a1ea3b309348ec50998ada42628fcc60f172d476e38891daa3ef093417e800d001e04c41e7820a85730bf45a942b385720acc84451f5892e462a8f9c27317c545968b28dfd084238128f8c147066227c28f7c75f011d47b619882fd14b547ae8ee82471b5535e66bc8d689a0b341470051e98e2636c42798ca4a3cf350438986bb0d661c441058b910f46178443490c10ec234ec212808ea3a71c4c38884250852474a42ac86f10aa1ac28eac71323aa0c545be51e58e262f228f1c2fd0639478624485670ab5477e18a894491ab1c8c38986b30e3e1c4435e804f00a2358c6d88da32182125c25d85871b6615b446a51dd849a090c6e251db8baa19da8ecc2551b71475e2b68444a1e710ac8794d799af21a446bd51d58e262c7a8e9cd71218235ba8e8c8450f81443e047910f0369473e10f828ea39b108c04751cb9b8a0adc69951c9a13e2d3a8e3c0c905554716348866ea3870b348aa51c184ba19da8dfc7e1073946f60cd84a3021d46ee06e82ac8fb3215c3ec51b98d2242723f3c7c50fcd46de0298711045e08628b6d16d011d46d63b0808ea133023c22290990ebd46ce12e8694a363369c17e8dc49a33015c68c51afa3320ce28d6c6bf055146ae17e8204a3531454227854109f1469e2a08cb6a34b096c19351a3832a0bb28d0d17d011d467633291978e3e1c8434a5193861a09cc19c4dfb8e421c4411f823d04ae087268cc71123251ee643787b897bb45443ca42f3847a0a3a0d0d1a11a8646746a591971a321c8c38f87210e2200d4023918f012a05bc6fd8d571aba1a6c33f8997147a06940d08bdd06a60bcc1a851a1a32e34648cfc035214546768cb91371a31466e3fe87c50eb9466642e87caa32f03748a451958e4605c48b4918ea327074c12f821ca31b09640f651898dda460e38e885b10de21b23d0c84f0f41460600a803302e604fa8bfc0cb22f644128bec8450ec945ee04991568ddf1b2422684cf0a2e1bba3a6c74d100945de86385729b0707dc6c1515586760c8a8a4c6bf0559205e4378816a27b024c023513b84f20cca42ec85f10b91d9e3b3808e900321bc4005137817a455a84fc32d0f8f1f1c84f512d8e222d3c3e3c71122f60c545ef47b786661f1c3db512b837e0d4288dc0550e22446a890c1950655446e10d8219003e027c8825115831644526d4c1931b51445e05b913aa21335243078d549c0710dc2b04dfb806a33f26cfc0b522d53616065912a9a3b024c04c91089a37346c68e8cf5028a33e268ec14d028e346268dcd1b1a86052c67d4cfd8e3e1c843888047012e19dc3398aad8bee1a7a3a1c19922351cf6388866f0cee19e420b9148867b023c89b87a285e70c943a1804104920cf40578d9f05e60144047875f0e7a1d4c5568027006600dc89e9121143207dc67e8d8507f6019a50cca1922fa3402556c047012602543a882ef064d0bce3a182f30e221c4c86083bd03f6380a179c743155a0c9439187210e3e1c4c38886bb0d66178434d82f3112201641f883ed00320d848c78414912307dc6c342f38e461c843898711012e027405080a3008e0cac1938019006600dc44882f3227a105430183ef1bf634745654da38e261c446d890c11b5d0cf619e87429b3f107c212842922fe37fa6ccc1d10b6e07926cbc8570f3534768c18d869433089c1118d7e867b222c0c7833d0176070c0239169002a4412445c1f71abd1d1e88e8cfa8e870c941248aad22ee1d1c3a18199059a445c191832b065a026c05182611b1e04346d48d471ac205dc8c687230e261c4401080c907e234740b68d9b028a183c4458a19011e13cc3af8da10e7a15843c8856703651d0e556874722ee0c94390871f0e261c44695874302ea05e40bf8d611a8e44b402a9105222a028c1308021227a33fc34d8d9d1b1e0fc4111867f1b36183c56647478e220124026804f1a8e363c0ca91548e872ab46959181007e0c948c682490e261c44047875f0ec61d9c39e87430e8e1e443b887e1108e464c6c78d971ac2063c896833d01460c8c158918b231236648608d9b0c1e367433f865a9b2f00fc8c69195022e046c68e8d9f006a0eec1e08047078a36646cb8093012e368c1ab91890b620e8a8cad181007e1c4c38880ff02020ac42448323065a06d42b3855b1b42125c2a08d99194e43043078d9aa3271c4402b82610432087489e9191802e463e05a8046a31b107c6ce518b807e)) (q (ReplayFast.packedGroup 6 0x48046824aafa2220e6c557921099df33bc852923d215d429635f86b324d533be35986bb0bc202f43888cef1bce36546f28325247e16dc3078a359722049c51a8d23a2d2011a677c2fd24361c8c389871f19de15842b284a30b1533be17e871123f235e47094b77a21206821aec4431a3e0d748f483a923d248842aa90a486bb347c22184170f36451c38986bb0d661c24907853f222245742f08d231bce33bc6cd8df51be2381417e85b7011e2ddc3b0876310d2215c1ae910a9a47110c8a38d1f241e44448ae853f082e1e6c6918d951bca36d4192835b0b6e4582885c7e1073d348e8ae8417012e03dc389871105fa442c6918b790c1e35ec058808f0ec221a43c087a3241a04ba885ce0b22e9348e17e915d2416105c04b8da51af60744058808f0ec221a43c087a3040a082c10f83cb221604ac00080c522de348c68b8039231d483e9078de71c020bf4900520f8e3e1c8c2c3920f1bda482c709520f8e261c44279920f242235b4192856d0c1e324a910d2211bce0bf490d5221a4b637b470982fd0c1e488292dc4f324223284307832488871c4412e844324b648b433b83ad23d1496e22180bf0d7e1acc35e8437086a47a4258925b24d70d0c17292699192043292dc4df03914296852923da2d2428a8f4c10f11930054851444384ba1e6c391871f0e4247a40d08d551aae350c05e80b1088648b4052911100a649742c38d5908220f2c2b688c8a3d309748f49213817a02948fac013008d47a668f879b086e110c6da8df11af235dc05892569be337fc0588d709b6b37a40588d6c9af313cc9084d1f8f36451c6d88d491b1e01046bc8db9084a347c8fa8df11b6236e42128d8f00821c4c3b1876510ae21143f088231b6a496c6db4db59b6236e42128d490e2613cc8f485490a9a25ec26383bb1b6947d66d88db9084a363c020879b23ea37c60478df11b6547a635d86b31b5e178424a91e8a3eb36e42128d8f00821d8c3b28857108a1f8441191f5084a13cc2a4854d0ace122491e4d1f9b6235e46dc84251b1e010405e8d490f36451c6b18d1f2426023c0549267a23a3402909cdb9084a363c02087130ec6215c3f0921324b744442b28daf09120d6c24a83a2a42736e42128db709e6484a68fcd631b6236e42128d8f00821e6c68f808f24a302c46d94d1f9b7210946c780410ec6215c3f08d1f23eb49441ad8495073d347e3b2884510461d844348781084a36ac2798d1f0a9935e605e871104ba35e49168677014a006c1d6810e9af336c46d984191b1e01043cd9147086e10d46bc808f1be302b46808dad8066463a6bccdb11b5e0d6c6a48db709e610648a3876110d21fac1e883f507f236b46808037231d1e6e3cd824d049636523cdd25b1b55110e21a915d086e105c04b825d228e023c3af87630eca219c42b88450fea1e6c3e092671af237c415891f50342353c6aa8d571a8635648ea856d0796110c33c8294a3eb105c21a915d011e1d8443487a30f021d7c43387f5086e025c12e8295051e19e410f926905fa37a46b691d71bd937c620b843522ba023c3b188570f36025c12e8df11a8e354c0e881e50b6a47d414a4df1882e10d48ae808f0ec6215c3cd876110d21e8c3c0843522ba10dc04b825d052a0a3c348821f24d20bf46ca8de51be207442da81e4a4d3081400581d10262366c2798da09af3025c6bc82b1021a00540234d79865a10d48ae8437082e49a48f18d471aae35646bc8d52a4d310d48ae8437082e36546f48ded1bca35e612e865304da1c440e881e50b5e16d4337867923ae35e2933c765108a208c3b088690f02105c6d58db11a9236cc6db8d6309e615b42a38d1f8912347a932c4372459498e20b842123b63792930c67f0881497e24b8b1a9a530adc6945089a11235028f5cdc91b4e183c6e951dda3ba47ac6d350898c1e34b224acdb90b6e363a248c4950922422292ec7230e261c8402a805300b233e420888c71aa9496e1288d8ea3eb1a446ad51e5856e47d269fc185031234fc6d48d589943365419287130d761acc38885e11bca16dc65051d5a3aa4792682c7130e2234126dfcdbf1ba549662448564a4af10dc704520f8e2637a49078db2918f0fe446352558a7e492a5eecbdd036947f61ad91fca4a71c4c5be4c6b8d7a1acc1cd84bb0e3e1c8c2c387131ac634b42b6849718d549466db84331b5d493e0c081831bd9492e391871f033e15b42c3924aa49b35b41268d62a4971c4c64b52498ada325a91fc3251b2a1c4c35d86b3073648fa923c7df248b21a43f5524380ae095c05243ed80b20fb2920c28b014948fe2f085b7194946de3ef87e110d2215c3f5876307a2023c1fc824b1a0e46dc6d5523d812e1afc359811303920d0c1724d1f821e0604051809d009a1c4400f80c101920874098812d05fa347a91dc4a10b15453e047914f020148be38f87210e2248ba91cc2db065548de05c921ea46b1c4c38883f180b20fc2919c60f15c9487e12c80a49c1737fc705860f243d48b635d86b30e2248b290fc39b0d761acc388921f1b39476e13391daa4630adc5755175a2ea34f2911c181009a488a304c433086e37f21aec7a30f020134006800f06ba04ac10582050a360c44304908ca45f099c33986770b8a1a7a916c25d0ce619dc34885dca45711148f0839ca44f489c6fa9229883237da913c4210836) (ReplayFast.packedGroup 6 0x3724390823b1a1e088c53648ab9b620bf46e4871f06a235c41988b52915308e403e48a1836627b44f28797079a468244fc765011d1e9638f805d06a236b42e1c7230e4208ec0b785c305fa1e9444f84f31aee47b468a489f8e262d1c5308331044633ea3d2c7131ad2340c6e8814709e627422e1c7131b4e34046b18db7028e0cc427989e4825f01740978d8f05fa170c44b8d911b1e367439187210476104467f83f9044629722e1c12f1b1e0bf402e8d910e461c4c38f83511ac20cc45a384f30f4a3682097c05d025e129444b85c2913310648c345c3886e1c4c2b284890a7e010491287230e421c4411d84110b860bf444c8dcb1a22088c5338a610796297244cc0410302013420c889f1a0602cc04792230ec633dc42b88991a11227e17e83f914ba088c1128d808b8710dc3898565091248940c0804d1b4e34046d980ab0832023c2e187631b5e215c44cc35b237d129625288978066428a252c7230e261c8411d8411094a0bf444c88971b96382411184f314c12266390823b0e26340c68a84f31432298244bc71307f229745aa822309e63742252c72104761c4c6d38d011b6e36cc27983f914322a12097c05d244a1c8c389871f06a2129409787a5886e1e6e2b085650ee3137c2c5412f816a01040c0804d0c120bf40e887830ec221a43c087a3040a087c8b58771028604bc09580c724111e0e3b98dcb1ae6382405791cc8ee7106404780b3016235a23b8c033016a014c39186b30e421af48b5807d02da102c06483c1076e4502304c71f0e46161c3898da71ac636dc6d9833109e615b45e244a58e3e01741a887230e261afc3598721082205bc252843706bb15842b2858b09460bb41ae44a58e4208ec39187130e3e161c30482fd094a13cc4e88b5516e62d1c5308061035233ea304c71f0e46161c6d38d011ac636dc6d983f9066215b45d1405d8c1201723a2cde91bce1c8c39087111a0e10440b783f9028e27f2304c6bf22f60ab224ac03321850d763918721082205bc30482fd06ba1d1415b8d9d1ac2125467f47459a4e34f424a8cf68c1336cc6b18d8f1a0234b41fc8147056e26f2252cd151aee382424ac14707f2272a221c56d16e50d76389871115ca2b7c1e58ada83430bf4919405d80ba015c3888257043a02f48a14129a2da019a02ec6bb0d661c4402e81a116ee06040bf924f1bce36546d583251a6e444430785e11bca32842db8129172106861ae8d4f030a34fc0d08d2486bb06040bf924f1a6e0686888926480bb451c39187130e3e0d740d08b770886125402e8de7064a183c6eb84a50c121d142b0923b0ac91d161cd92051a091826219920e894b02f41a183cf9a46070a02ec6bf0d660bb417e805d1b3648c469d405d8d7e1acc176879b073602f402e889d056e482c6a0405d85fa1c4c388889711322b7c57283cd09e6422430783cf018e3694709860903a215942449223020a1dcc3b8884510ae1d143d2878300220814095802700ba087c0a180791a2d125622181a116ee1acc35d87110bc212546f38d951bca0c9405e85b70c1e28d465044958d66068435d85e108862ddc35f835d05da0bf424a8d9b1a7638148bc82b715c5125622181a116ee1afc359835d05da1e6c8a382fd0e26129444f849515bd227e35986bb0bc21c4444f8da50c1e427c6c98343169d227e38882b71a723504844921c894b0bf43898711113e2de456f860f094a369244fc2fd092a129444ed20b1b4912968ae81d1056e34e46938d3d1a8242242db80b123cd125635986bb0bc21c8c390871115ca2b8c30783cb1b4a37f456d85b508160f0c70a444383422ddc35f86b306ba0bb43cd87131b5636c46c78d2d1b720adc21284430736125421985650912488c38984330aca12842b087230e3e1c846d9858b015a340425283b7081512960198053017a01ec0b39194892b1c4c6d18b1e88871aec3598daf0bc2125459b41a18d7e1acc1ae82ed0e461c8412e84430342353c6aa8d471a4a355c05e82b7113a10d40528053094a497244ecd471a4a0adc35986bd24ca354c25d925f1ab1110e12e835d0e261c44221889d073610d433b889f075a159244fc25d0d7e1acc17687230e261c8405e80a500a6104444f8de7240a37a44638d06913f1c4c38882fd113222ac45988a924120f2c15b8d9a913b097435f86b305da1e6c8a387130d7a45749169265082e12ec44e8de71b2a37946f68d371bd20d6c24b84f31622375c0f183a318da46dc332909d1b69227635e86b324ca12ec91682fd113a2284904889f1b3637d470082b7092e2b72450c71323aa2b7c5b58343127a03f469a489f8d7a1acc25d87230e421c4490484f31b4237e415b8ae515ba0f2c2478adb1c1a0f04205489d882e4574391871f0b0e494c904889d018e366c6fa8e011be2479244ec41709e648246d08d7724ae031c15b80b115c2023c3b0876310d2215c3c087710256069c07f444384ba1afc35982ed0e461c4c39087111b5636c46c78d2d017a0adc2218435014a014c450889f094b10441e5889c888734b438986b30d7a49946d784bb1b6e125c2798b1086bb1c8c38f8d1f08862ddc1ae80bd19de444455791e9214a1292557cd1f08862ddc1ae8cef22220e6c5578de7240a0c943078d059bda35b439187130e3e1c442c38de90ada324a557d11107362ddc17e8aaf2416))) (q (q (ReplayFast.packedGroup 6 0x1f8422291e10741082e02e82590e22068421b86770b5e19cc33c83cd1a32451c05e835d05f20a3c10f820b049a0bf419e8443092a35bc1ad839f0fbe357c43481cf0f4646aa24ac24d043e0f341ae82590e2219dc2d780b1242e36241ad81cf23561e9c3f3839e88870bf4126821f06ba060433c808f0ebe1d8443388690fea1e043d182092356002c0e78131079611046c4433d879a10dc01f804310f634e40cd921e84170d7468c8d63041636ca17cc05d079a0d7468c91470e2209640d084370ce61a4433b85af0cf21aec390832d0b4e0be417e88af08860cf21aec42124510cf612680bd0302023c3b288450f82478c158832fa286463217cc0bd079a34646b18db3244e082e6d780b100860d6c1cf87dd10ce1fd422083f924cd068610581a11bcd082e105805d1a3236c46b887230e421254687816f047a361c0a38225136d082e02e832f249e34648a382f906ba35dc058841904150be67048d791b65082e38f87230b0e476438882f906ba384c6db82fd0c1e073c458833d04150d7638f87230b0e1c4c2798d792492358a197d24f00ba096468c9147017a0f341e784a509e20d741478295043e19e427a8dd9065e02c46b5432f811e1d8443487a30f021d7c43387f51bba13cc303832e89eb096405e82950cf20a3c10f8d1909e20f3c9278443011e1d7c3b0886710d21fd43c087a309ea38246d984f30c0f0bf48d5800b026113d69278d1909ea36dc17e91ab0412002c22083cb026113d69278d1909e64754167921524a60bf4635435d9a3213c425283cd079e110c1ae44f1849a49346db8db309e6492a252c259082e10849034443817a110c6b980a9223a3442221c0bd016202b43a343cf8e3e1c8c2c380431b5e37e46fb8d6f05fa15b445643cd886a476a1aec0bd249e34648a387130d761c8409786790d220a242d383cd1c1236cc279835c879b1aec39085a7011e1d9442287c10ec6215c3f0876110d21e8c3c0875f10ce1fd468c83cd04b234646db82fd23ee47fc2d785d5073e37e21e6c71309e60cbc1aec2fd16e90cbe8eb8d6285f31c4c6bf8d8b1abe0bf42798442825f02f412c8d190e420a4c88e823c80bb04bc02e8d471a9607dc6a242b3833644420d5c057210d04be097805d0355081633e85b319b906ae6e28d831b2906866b68ded09e61c7c39187131bd2161c924412f80ba04bc0d081ab040a064405d83ce840b0814912871f224e1c8434d88c704720acc6c78d7d1b3a0bf4110867f14d10ace1968181009a36b40208a19113106ae02e8891034208140d5426b81920ab2102c0570e2202ec0238017006637ec10d41ab8342017425241a1825e017491286bf0d661c7c1a882050342366c6e48d7100820cc4057835d1c02066c176889d1a750686102809f01321c7c02e8351025e1c440d5853f0336068410c826b056635844458d6885671afc35982ed23aa13c427a8709065e0cc489683cd0c1a181c3d28ce91a562bec15982f916a51e960fb8d2915f50f368928da4865f1afc35982ed23aa13d46c88ceb23962bec197909f211e2bac8ea8127138e01dc58141a18d7e1acc176871f06a2489438887a5079a35846b18d7b1a4e0adc0d043cda3aa06040268331015e44b41e69089007e023c3b288450f82225c3078d8f113b0adc57d4897830236946dc82b723c51e9638891eb236247220d5c71f00ba0d4409787a5112e36446b48dbf1ba201040d548878e261c445a38b4f09e6183c70942058e3e01741a8812f244a060402687230e2608146cd8dc91c0a35c40208331015e22ac1ae889d1c010d766b88181009a1c4c879808f17922d4c3af812710ce1e440d9856d1bfd081638f805d06a204bc102835d112e36b4443489d8f36010402b87110146086410f8899a29607dc6c448878a7e48940c0804d0e461c4c0b7826b014615842b285670912221c6b08d7b23a633ec02080ab011e488c3b18d2710ae44443f0915b1add221e0c0804d066202bc44e8cff028e221c44c489d830201340208899028e345c2129223011e33dc3b18d0910ae0d6c2db87e10745226638987111141225e02e812f1b5a1c7c1a8872302de09ac04a8899066222fc44b48998e4605bc6bb91fb22ae346a44bc331112e10940d589ed1a29225e3898e131a2e13cc0a389e486bb1c7c1a892251b2235a46df8dd3008206ac6e88dad0082060402687131a0602a4047876310ae1f8413580a30aca12249118d332222371a135c0570e421c4411f8218835748940c0804d0e2613cc5e4897b035a06ac2a4808f22fa208a102c71f00ba0d44097922503020134390826b118e1e941ae8053016a0294219869b22ba1dcc17e8a6111321d8443487a3040a074444e4205816a00cc02987230e420814105821f0c1e01f46bd840b06620f0c5a886851c291dce6dc8d631b660cc433f8be286bb0174097871f06a2231c3918721047605bc4fe889700ba04bc38f8351118e1c8c0b789fd0f4a1c4c35f86b306ba074402082fd244a06040268433146a21a43b0877314c3382c6fb4a3585fa01343d1920b040a088c68b49fd9ac647c468049ed828e27c2463c71123d646c45cb412f8e420174388812f00ae098c10c821d232208fa448cd9b11223722097c711025e028404f86730cee017438f87211559225e6b091ed19fd04be02e812f1b620bf445588971b62) (ReplayFast.packedGroup 6 0x1f4419a47c186ca0d8c36344258f821d7a175c03902ce1092171c2e30d720baa3cfc79f073d04a60258128901f02a48b7480d883a475a402c53f11a91ff602891fc8fe7010c6cc47ef8846456230bc70b0c2d185638586148c271c2c30944f78e1a13da095c04d0255019e0258066840f013c103412d809a04b2098c04d02610e7e021839e80c7012c03143d380a20f4a1cec04307390e8e02183a28743010c1d041e580820792082c03f0209040601f8100820700fc08140ff807e03fa1e8c05107a101960258064880b10f4202446d8d9611b2238c6cb08e111be365846e88d71b2c23543d580a20f52376c6c90dd913ee38684fa89f31c3427c47eb8e1a41ea182c70f06090c0e38783028de31b2437844698d9611a23f4d06f20d91f8642f88368fbb217c40647b390be1eca3a3c86f0e8d1ea643787a88f1721bc3c5401190ae00423b5c8570ed51f6e43391ee8e77219c39d47d390ce1fa23e8c7d30fa11df63e9877c8faf20c441747c59062203a3e1c83110091f0641887f28f1f20c43c747ab909e210a3d3c84f10711ac643c86b08f4b21e441e47a390f220ca3cdc7c5104d1e5e3e288128f071f143fe47818f8a1f6a3bfc825108d1dce412883a8ecb21144114763908a1e5a39ec8690e791d8643487d68e3b21dc38e475f90ea1c723a3c86d0e391d16435871c8e8321cc38e473f90e21c72358c8530d6114a640f852880231d04008473d8e7e004239dc73b00211c2617e8181049a0c72316c0c7007e448a315c70d235118a629d90ec8c4f015c866462580ae433a308c72d21b5183632590b087d301641f4408180a6020203ec05300f90fae02c83ea87df01641f7460b8e22189a10ec0570439085602b8214842f015c10b421980ae0862304c0572109086e02b821a8a171c4c28546078e2218aa286c7130a19143e389850e8a131c4c284407b80a601ea03cc05300f101fe029807e8b871c4431445118e2218b227ac7110c4904ee02a813a8273015409c413f80aa04fa278c7130a21129636d90dc892b167c0124491909e1eaa221c7330d3d109605b805300f601e40e282ff03850fde39b907e879f45ec08643cd8c9e08e21aec4e30dba1bfa192c18d24d10bfe39b908085f715f42bf872a85f315ec0e342f38322159215cc8250f8505063e287ee825f219c3bf408f809602ac113802b00c5017602e80550e26023c0c588c90281023e02e917f025e1c8c023918f0126023a104c017003e44f488241a180420e62097c03500aa1c8c3899180811f05cc898405d80ba34640978d5516ee0f346a980430842023c0d08d4b1a9e353405d8d191a9209348a380471a8a00540138033006e08841048cf91aa2349405583fb030a04a20d0cd191a9e350c0bd8d49049a352c05783311a960f346a9804304ce34646a491471a8a088439e81fd0b8a356a047c12f1aaa017468c8b77079a354c1ad842104ce353c6a4824d228e02f46ab808f0342350a047c0430e2205ec058808f0ebe1d8c43388570fea1f841cf85af0cde19dc33c843723ae3562097c12f01761afc159c047041700d41564209831a0b3c08641a1a23a02fc12c8d190e4206841a182f28343082405f82591a321afc3598721047a0a4c0d08017002646340f782e7233a0634052420984b21c442e291c4834302fc023412f8342379c02e8d191b56451c0978209064a183c6b68dad0e8908269318d6d02ee37140578d1923ba0f346f28043011e1d9442288230ec221a43f5835b1b5633b438f87230e261c246f4922f086e161c6f684f30ada34141e88b730a8e182c30883f705f60bfc24841a18e3e04bc1a8805d1a3206846e48d711b620cc415c41a180ba04bc38f83511a32068415982fd0412082c02387230e261c7c04980970f350ace38f87210d361dcc6d3420b8c1235e417e8dd11aee0cc444342098e461c4c3908711006a00cc8b480371a36104c4e889d90796272a0d0c05d079a099c097871f06a2060468c91dd228e1c8c3908711245e027404b84370b8618241e780330f061d843b1886910ae1e043d187e123ee0684337869f0786102c45441a19a320f341e785af06ba0e7c6fc8df71ade13cc92a412f8342379c02e8d191b56082c192860f1ada1c8c38f87210e2204bc6f48695078a0f0c6f5858b0816378c2b783f5181906860d08209056601741058e051a3236c40c09203228e1c7c390812f1bfe37c434a841f011e0be421242b3807e010c69d82b31be9109605e82590ec21d9443488450f461f048d58425239d0be668c8db1039e361a104c20b00ba082417c920b221a35ea17ccd1924a2358a104c05d1a32451c0d0820b0302480c38f872105f20bf4097869504120ef43889165011e010c458860f1bf9082617e80bd04b21d843b28869108a1e8c3e08425051e087c10491ab039e183c6c6442585fa02f40c08259051217dc8ff433d875a12da17ccd1924061c7c3908db91b66109417c8daf025e0ef434a42f98e26010c1ad808f0ebe1d8c43388570fea1f8409786792455082e0d0805d04b21c4421b83cd0ce619dc33c85af0416379c6b692631bd236d46f2804306b60e7c3ee88670fea1114220856f07ea37ac1e08de28417017412c8711034210dc33b85af0ce619e41e68d19228e1c4c0c0820b1b6237fc6f88df5049a010c20d808f0ebe1d8c43388570fea)) (q (ReplayFast.packedGroup 6 0x46ae2c885dca353202441450eb8c42188c2eb418182fe060487550e9a1d20cd28d0c6c10d8a07728ccc53102e546563ec87eca323028404b81c8a31f19a42cc85d6a30f099491c5183812e025433b518186c20fa28bfc5031c1d45f687f81eca2f313cc098517582fe031c082516f88b645b61b786c6a2d702441b0803d00491a7612581e48d331a64392869ca2cb05846a1515d8a5e0f642ab515b872e16aa8acc1ad22a72d54378514f8382161a8a5c16f13ca451e0658e0ea28310c430e836f07d544ce5a3912490371eac40d5131821e0bb240ac81502ad44b622891278dca1b1a892c5370b0d448e0c78d7aa23b1ca40b7816d007201f2888c3e1082543162c890c4a21b1b942584425854203ac15644058a3e1094202510b8caa163c30951098c9e01dc11d50f386fa0e3c01241a1802a0682876c03b0101219e02c805710cd438e36d90dd8e621c0286dc7ff219f202424d50cd8a4a03846f1476b8a6a1cdc3b550c58be6169283dd07b0b4d42c606e846a9b6b138c6da50af80b20154298850ca15b1b6c38050a5803a07b284fc29306a5422636282aaa10f35f42b9508589c236d283dc6c3055141be322872aa0db14f42084ec38c8a3b062c885a69cc3014c02b823c9c8b014c02b8e158c9a08f2709c4e508fd382e02980550a7603c40b84df580a601546fa433d8dc20cf2704c53309b2341a3bfcfe3044e39f232ec65d0efe1d9a702c091008d2b6e56d873e9bff37fc11282211d19380604e809900b201546df85630a1937fe73382231f2537ee3648dfa9bfb0cac1a84dfba30637da6fcc09122ad37de2f586ec9beb14dc0df816e9be302448fa4ded8796184a6f5c3cb09ed37a62668de7889a11aa6ecc05900aa14b46ec4de58db2438a6f1c44b098611aa6eec01b002603d26ecc4530a1d3746394816e91871d043a58686909b21343a048a5918622926e5c23b1b93026c04882949723080c5c886149b8f0afc6e286ec90d321a42e14daf8d860ab20a5c14b1b5d36ae3698dc6829736ac761814b1cc1230e18a88c29b5f36bc7964dc7857e439c6e2c74f10c936fe02c805508b2143a6dcc74d08d536d636e87029b671d2c3a04ce999d21cfa6d7cec1029a395a6d5c145028e389a6d3c25f03a607ba6d2c03b00f9368e38f81d983b2076c3634da1a0ca13142a0882b902e20ac2b9473b8082073439d4d9d817e0d0c1474d9b8b6e0e826ccc3eb07e214bc6a24d9585ae04326c8c5690a95363e05f818f0149363605f81910149362e1fc83f51c51362642086148d4f1a24288c74b10c10b0e288864107d10aee15d86a70585361e27983d09b0716dc7224d818f0a1d640324d7f84b60a3a6bec7d70ebd35ee02b8261014935e6320860a9aef09940f64d738186031c70c4d7181ae383a6b7c03f229d35b62cd8d6b8dc61b1a6b4c097012a19ca6b1c5ab0c96193404042078486073c11082069ac310a42d8839e9abf064c0688114852f05e48a98102846b08d405c807c85230a5c04a82909ab714f403b81729ab3096c1954d57889612fc2354d518e621caa6a7c5330e5535362998aae9a9714cc23f4d4588b2142a6a1c0cb027135061c284869a7f11fc69ec6c10b4934ee22991009a73114c23f4d378c7a1caa69ac72d0e5534ce37f86b50b4d34ae36185aa9a531cbc3954d278a2a15ca692c52d08a61202691c4530909347e2fe85a49a371b9425d4d178716345622884829a231cdc2c04d098e66162a683c451090134161c885aa9a071ccc3954cff8b2613d267dc52f07c2142267cc78f0ebd33de415857099df0e2c8624ced8b2e0092675c7c310c6439a674c80308d53286130832698db1d843fb4c6b8e6a1caa203c43d0c6e101a5e2c5970b2a00925c8c7a50e892de6265846906e610525bbc4530a112dce1419240955b145c5564b55a3320cd25a3c1bd036e0292572c0f105592b8e13b822c95c3460c3754adf89d21842420c85d10812b760d4815695b721748734aaf8e6e1caa556c44d09f52a16130912094c314bc2874a35807601ea50cc3ed07e20d840e549fd8eaa1f7a3f7c03f092e1fbc85d810493db166427a431d848e0cc43b382b90639279629b817293a33ad42db8ea6939700cc03d45578aae116428448d58326034409c48338c9e104a3c9c097012a20cc2c4c5990ce5160e2c487270b05018e03187930361232606b8138918f064c08648bf830a0adc07f48b188b214ac2a7850882b7032c0c5815b027122be056802d07fe019a421c63f108522b60c781c8915706742b144958b4212522e8c5cb0ba21b1a454c4ef0ac922860298170913b14ec395436b9b5a05aa1b4c36b06d21b1a44cc18f064d225e1a4872a91230d14395488b853a0aa2443c41d0fb521ee0cd810c90f319043034877a1d20cca3b7c76f226521d62c985a490e709741474871813e070a437c5390e5504ae17e8181025521b60ce884490d703d406682a890d319d433988678b32181a42fc4db08a2440242bc56f087d214e1ab839c8cc3198405247938eaa1e4a427c5230e39211e21b8832908b09a485648438b26181a41ec3ff00c920ee2b781b0907302540498326906f125c082483384d219d232dc77f0cb520c61af83b0905f12242d783b0904f16d4412c357073d208e1348326903f1fd421f476b8c821caa071c0630eae1dac07148138e3a) (q (ReplayFast.packedGroup 6 0x2872988c53900e60e4c20a530fa61e145428f8c06a61f304c28c8c9695c31b24570530d8dc21b1a608cc111402147c5134c118a4e1484608530ba616147c29089fa93c327845d1852713cd278628f852113c14c2e604852714414c269848c130a4e28a2984c51f0a42280a983ccb70a3e306a972c64525c94c16621851917e9489e34a92270d3143e629e90f882cb059411e53038a2e148c60053018b2e16aa649c5170a3a324a97fc5170a46301a0efc1df0bb92ffe28b85230a3a2ffa97eca59155603f449552fb8c6a29da963d1b3258d4be629a8580865f02f419752f78a461d02676c7290e4a4a023d1c7a310b10e562d685a7072a33b28d9d1b30d3d47068e0869ea5eb1f448c952f388b24432438c0bf10e20a3a978c05b02b14bbe07e88070efa047a976c6e1075a12c2975c5f70d294ba63298694a5cf13ac308516d86da45b2972c72d0bf61a52971c4c1099631ca60acac10c763052970c6350c662a2296fc44908d5281e2fe85a693f327e496f89f30a3e281a96fc5210a4e2fa24fcc5230a3a14944fc52dd8352204a96dc26d04714b663198c08a5af18cc60c52d58c6627ea969c36f0b4517be2c885ef0b4d4b46218869aa59f32d425f8c80a59b1b842eb52cb86ce10b41f552c9806e0f1a963c4310ced4b1636d85e0a58706a40d2897ca5831b842f05239a47227a295fc15b0b094af618a92788f7f1efc18251db8da2476a95dc25704394ae600f8021043a028c1f852a3813e028495152b7832a0c9a67bc81719ed4ad600f8e0ea5670e1c6ab52b188b600928d7d1af21cd4abe36986eca55b0dbc1f84b798a7a216c4008b78a5371c2c2c786cf10aa4a6a955c4e10dba12c2954c43104c64a8a845d08b15594a9e0ed85a6a54b049c55652a3843a008c1f848418d9e21046a452a1870e431294fc19301a204ea94ec4c115b54a6e42d86eca5331d1c42d86f0a2df45bc1f852958be2164494a52978dba138c25852958db6175a949c45d0d8d4a4622e81091a354a3e8708828a51b0384377528b8e66161a675cceb08e14a262658470a50f0a1c11f5285813e0722863d0c70de14a0e32a8c5ca50313ac2c0527f870e16aa93ec389082949ee0d4927996aa41c293bc18b01490a5e01f8296a4e318c4669526384ae0a5291cc1a71299486e0e9825f043925862628960945f18c451751f984c619ca8edc4c515b5452e29b914aa2b313448ac40638152018a6ccc4311b3145e6213921a85d71c841754d91883a36423f7c1870fdd2116029884482ab0c2c0aa40678056019a6f4c5171bd1060e0c19178a22314bc8884d9b8852366a41ec0ad1079363e12d8d8e901b191c34f4805816220323fec0f710091fce21087fc849f093c3f94e138a66384a8ecc1d524c546e620c9238a30f065c8ed510b832e481a6aec02923f1355e29e91d89aab09748dc4d538332461a6a4c6312215351e28e8d56918f034446347078e5e1c1a68cc04d0e221c4c0288d552182354c0278d491a32351c90c8d5d0d761acc938413d8e2604fc0108711027a02841f89275832a017284ac6c9212933fe31f8cfea2ff065c8bf50858e5e4212304c25f0c11231628a851f118949ce21b8263014949c62db85e111d941de21e85708e9b1d3483b526f89ca1602936c85d0dd949ae0df9124a107420c116526989b611fa933d10b107e2124344526584b207ca931c2c703e1210642090e6a4bf1b0c2ee468d8b2618fc2d342c38586182a288c68d0a221bc292ec43104c61884338525b886e06742b0469d83a21a7292bca1506162dc292ac80108d527de28b89f6a4a7494c92a86371829495666692538c6218cc60b5251953218e462f49f78a4a148c4fb524f8a661202926c0bf0b05492e37185910bad33c605e8294894f129c678517f81b245fa422c0b51089272e05a89caa14300d4850524988a6142a920c1971a8548fe056841f0251055628d8154a47b1b1c3e0923b8b3a009291cc35907ea0f426ccc6211b31189e0e98626a46703642838e0ea4630a4412b823ca45700c41bb51db885e476a914c6410b3e0f7c27a5227851e192414a5225817e070c0e4828f052a488e29b866f8e6647aa336c66d014619ba910c25903dd487601d807898db0ffc01680ad08360d5c63688530fbe457c3b087f906ea133421f4c6d87fe00b405684c3098e0dd4636843e989b130c26384c91899486e02680430916060c3a4885281f70d5c20d83ff005a22bc094875701f6457c1ce52178a7a05ca90ac2f724230a74156520f8a721212906c6b90559482e28b844d08d135f66be8574a41313bc2ae52078a0a04ea194c33b0651481619c85750fae1f3a901c64b2121480635b86c505d947fe24b8100a3fb09dc1868338a3f714bc20851f9829a02a403251f78d821212033c22700cd47d61018300a3e31d3437851ef8d8a1ae425d51ed8da2439a8f5c6490e55479e08d81790369479628b8de6a3c71d3437551e18fc6457c2e39163000a0402407c6c10d6a12da2efc04d101d176e2ef86b50bb53cae0bc8f2aa3bb0f8427a51db8a0a15828ecc64f00ee10528ebc35b07a14756296872aa3a714742b950db8db2112c86d846ca39f19142d251cd889611a28e5c279067116262ee85890bbd47260f2879d020946a68d490d2a38b14c439551bf81e20aba8dbc64d1a560aa28d8c64d0b59) (ReplayFast.packedGroup 6 0x722a32c0e7026a05c29f9c13527e5518e12b8218a24f116489354538146514aa30c25704ba182aa2fc257042951760c9810ea8b73fc474b82271f3144be04f912ea8b30c34a2bc30714d935fe41c8d7e90e7460c4395455a09a15b48295453812e0a3a41ec02d107951460ca8e0ea89f0d84012544d820200143ed544b81860402a24c289047d511e130821ca88b48d402e544386da0fa2348c5930d214d3e186934ea793024c9e4544184ca07ba9a5d34b0a1d50fe1348676a87b06340e45425a84a2b5aa1dcb9d062a2d02a0fd36d283d50e63649298a86f164c2d55435853a449aa19c53108c204d4a19935d0a1d50ce29893f90a160fac09a90b8a86304cc28552d1a5a20fb2a17c309061a2d4aa16c6e328261b1aa15c315172d4e860d691929fdf401c7d182211fdd4e7e9cf93a0a8530ba4a13c0d50d8d509667282031739508e3729292a843169c36185950b2e507e156941d81ce0092a0dd3cf28330a7c150802495b71b249a48adaa8270a8ca09529b8d924a6aa0bc45927f1505655e8ab10a822aaa348c6910c15504e1528024a82319dc34c540f84ce07ba881d10300b94fee9fd9334a81b1094156829f0049502e28e851f17e949e618a830724f15026372845d054a1b1aa03c53b20d6009407484809a0714dc6815215a42a0abaa02c97b280715044bb4d1b80ee41b2085c10b1a35500618383049a5314dc69440cd819a033c36353ff854a0b929fec1910ac54fee0c8816c906714f441953f98a6214229fbc1c902d51a462c986430d22169a9f6cb3f062a2e6a348c64304721a449f653f581a612da8a5cb47014a01ac8a553f388c2142a9f8c63715c14fbe36886cf190d4fb611e823900d6097414a4dfb8c6e37ea9f5c07704794c1629b8aaea5ff4bfc98253e9899225a21ebc3d72151266e632899b0986322a1ebca1907ae42da9f3ca9f099e24aa9f2c4cf13312a4e54984c1099e246a549ca93099224629edcd3b27b54f8e37085d895532a7455484c312514f8625b887b09614f7e9648046a7bb1b4c59f53db8a6e0e14880848708aa4f6c39284150816059c85b8582a7b714dc2c5858102ce42dc20653d9a6921baa9ebc0fd1e294f5637185d8a1a314fc22590d0a7a7137c68453d18a6e162a990c4eb1a1142c628b844b0db203f4990849b024a202c0b6880121614f3e17b82a8a79b0bd41a750fd8db61cbc27590fca7971cbc275858aa793025c2b253c7889a113c61b53c58a761202639c97d099231ca9dfc4c5277d4f0e62c8c9f275a263a9e0c4cb09a225929dfc4d112e14ef62628c32a3b71b248ed53bb8e6a0a141a953b9897a41c283ec70b0a3241f29dbc6e10d8e48ee2cd923aa76b191c1c2840aa6274c4c01253b3899226129d8c4cf13094ebe1bf8484a19f433c42c4d0789b6341a9d6d1bb0ddd11be352846ea757191c20a53a9a33610fa9d3c4cf098225ba9d2c2f705554c8636c80fd264213e29d1c2f105514e8664b8517189d4d8e9b18cc2a73f147428a8c42a73b04940b6539b89ba341a9c9c53d272520ae28a84c7105641929ccc6dd09c618429cbc43d1af91c162718704a72b0c345ff531fa63e18c431a8ac2a727191c69a5383a7060cca566c27915994e462c786d70caa4e3e0f185baa6434c8424d538d886245b41f8481b9036184a970c02308c530569708c14a64b113c2a093250c554e2e1b483b0a71312d425b84330ac14e1e133917ca70b025c2b153838e961f329c0c5eb04f214429bfc0d5022146a68d48570a6fb1b2c38e52f58c960e1c2ff85ac8e3b0c340d692f50e394dee32285a6a6f310bc1f6537784ea1a229bac45b0d8d4dce21e85eb04ea14429b8c3c908154dbe17890f6a6db03b415648518fae214201dcc3b007605c29b5c44f0a82434a9b4c2770d114d9e1c785a8a6cb148c60753638caa32ea9b0c72506a54d7e3858ce4a6bb10bc1f5535b8e161d1a9acc59126a94cae092932a9a3f191468f53578b2216a29aac3ad25994a76368929c8bdf19142f753538c8a16b25ffc1ad06712fa65ff8be8a19343248734a99a6a618ec3198a98a6a72fbc31a8a82a65b11343f54c3b82da05c405b807c97d32fa428f851517cd2fa65f48519187535ae2c88d6a981b1c2c9964a87981a18cc31a8a86981b303431d8ab69b1336243765251a4a218c431a8a9aa6a3313c268896ca3e347c4236534f84e60cca9a6c3d908154d2e2178562a513147494453498da61b3c59b53478b1e195430a53458d922b6a9a1c0f10a764d06242933f8d8a0ab299ec25701720a4a99dc929098e2aa2825c0970ab93dbe7b7904b0ade3dca7b7c56b0ad23dba99ccf71209215b482748a180aa228299bc1c902dd4cd60b68171016e0722999c6d10da62c4a83ec74521c241f2993d3270c6618d4548532795a218ec6144cf7a64e18d43188ad4951b150467b906495172a2c31986350c622a32567cacf0c6618d45474acf959e18ec613533188a2137423f52a18c964a82997c12509f54cb63868ca6a657067c0b653298e8e1f2419c532799c618e45684c3f8a3a145461f4a8b9516309431d8acca64b20643ee90d2a6470d841f74a8b8c6e18e454553218fba206298fcccd0c722b0298ec6d316754c6e01c8078a633043425d5317889e13da98ac54116354c4e371859d0d8d32569898c950a36289a989c5150a42))))) (q (q (q (ReplayFast.packedGroup 6 0x287c2908c969087015c02c8842a2b719348ad5563847a02e403d484d8d9217944265561862214843a3555f8e521a5289cc54f0b011f5689c87d4aabb02fc11f4bf78c6e2fda5aac6d316a9259e62384d112cd556e26584cf12fd556626584cf1301555e2f28c50aaab199c2ec55539b1a1a524b8c4cf12e152ee01794baa80b50144c255518dc60bb2182c20306094b061d692c0aa9f1664305538f8dae4e3a6c4c58f0caa17946c452db860e0c54180833304024b6aaa6c3152a971c3c1839096a7eb4fd49f0554984ca551e0f681d5055155161b6850107e1550e066802484570c24115554180720202a9fc29f055154f6148953b8c9a3b02a9cc64d0b4d54de29c839108fd5246a4880249b1b10dc6c654b383c652caa9ac279153554ce2b681b2a3ab1c4c8ea54dd8a7653728cac35907a646541bb4bad80662eb2810c60319924082a98d44506c20172a97c03d08fd37ae2278deaaa5b1b4c6fb53cb8b324f2aa95c64b0b5954a606580cf0a15549e29d8484a4d3114493455258cbe27b2a91c22507f62a42a57c17b01621da282cc2630439415e36b81e3295d1ede18083150f6d3e6e82b8f9b1ff607dc7e15057a0ae07f40fc8faea0af3e440fd8f849fb314e42434fd78d9614943a34fd59faa3f5c82b85b720b93f5682c8fd50b623f6282cc5b50b664162664ccc919a717a42f58cc69993334c2f38cc8a14b4294052552183e607bc16890feaa3f031c080551d83b20852a8dc42f2301074e0e985c503dd5466277813a86070a6c1815517832e04e2a8ac19b0225544e027804d1ca13aa620f84291d512f760bc8bdcaa2305e4a878bdd97ba03faa87c1171c4954361ff8d5d24561e063c0875caa173b2476281f91dc148c63218d288c231bfc308872524620a52a1ec0bb28795426397858a907702c441d53399ede4ce2511c9c103c6288aa83c5910be2169aa82c1d304be07b21e7c0c9079d540ea6581f301aa027c0865335a66a06340b6545d81a25172a80c0bb039153fe6578c51099633224a4c42d06ce0ec2482c949035a06a448249499292069c4f154fda9fa2f444a981a713e153f6a7e8a29034a2612a7ec1ad0352243aa72d4e50a1e142c2d494fb86c24d72a5cc63f297153e61f08a60a9ef032408854f584ce07caa79c199022553c62a88580a9df133c29293449a4f150469354ed88321102a32c72f28c953ae29090868e0b1b7438254e98a661ccc93754e78b360ebc2ee50f781e243daa72c6c10a16143c1b7935ca9c71c4c2988d34955310bc1f449199552247c2658918953b2a7455d84cd12512aa626884cf15292a4e5498aa8a9c314e420a54df8b321762a6ed06b08fd536e1f38508a9b3117425b54d785de43daa6ac30b0e8d534e177888a95bb1cd41a84789853614841858add062a1e248c28302a1cb1c4c87254d18d92149c1879298a99f1cbc27586fea99b062c09c5261816649826f0c18f1bc1486690c86930d1e098c31084311a0a087401190e507d5532e87f81f0a9930fd491554c7884e214aa62c41b091e214aa61c05704be0292a60c42106b60e72a5fc219042a076c27a54bd81a2442a41bc187106d52ee1ab846706e93d8e31091f89de33d8c7ae84971de152e62c9860aa49314b492444058c6e1012a5bc62107d541de28f9076a96b049c31554b385360af2a58c38b1a3d36e66dc86eaa95f0a6c18a82bca95b192439a82890d2d52ae07e8efea9531b1c23982aca94f1914862c38b218928661f686471431529613194a383b20872a50c5d5281d526e29a92809b4314546d0544b822e512aa32c6dd2935502e2989464a79718f4a05483380ee20ca9dac53527954aa629c93b4a4d71cdc9354d058c424aa2422c64b1a0902ae0ce884480cf02ac03351118c824442a38c52b28e14fce29893f2a3c31934a3e4d398a5a34e207dc03f01f5453601f914c830305dc0c0431d82f60c72207c03f23c1103620787290819512e0bc944aa93f146439f549d834a2072a4dc4e10dfd16162728584a9330a841554b5596aa1bb29f8c5e527e1207628d844d01c211ac40e81549b1b09746c65497835214842b951c1a3821a52613d49719c218dc61354978c6218cc6154281847e08f4140821ca50f01ac94354958c1618242f04fe580aa014c7f2549380a601642095491a826508a9fbc05500a6024404c93f6a91f32246608541194d523633292cca917199c34c54898d6e1ae406d548780da10425d6c0b500f92e862ca83830b492e7e5cf8ba10a462eb22abc5310aad521604d80249b7f14c46df45d38ba61b1aa41c1bf13c952060ce83268aaf4fe42878557032e0292a3fc6e30bb9476e28f91daa8fb165c2d352a7a54e0872942c095250951ee0c58e0e9b7f36fca198024a87750ec5f2547987da0172201c4031d2d51de2cb8a06a47f00b491f53758dca4dd2a3ad1830d3551ce11e823f050608726b6c29d1ad90b4e16986c68457080c11554718a9e35125cfc5170a322e7a99dd33b157551be1c88414a8db1c3c3858b96a8d71c343878b7ca89f0e0c22a8484a817197c30552938dc24a4a503c645140d4ad695a8214a66f460c34c4fe39bfe3f8c73e82271f153f960488099266d3e56a058c4f0a46304a7c6c059289d39ae7358fe51d2208947ca4e6b9cd608841138e849cd739ac1118f8ca8d314742ba5467817e) (ReplayFast.packedGroup 6 0x531e7548e22a2f3024c04f914303dd35567188093013e073c70d80470236005c70b8e251aaa387c16781ec9aab38c40e78e1b0236385c0c98e191c3a09446aa81f91c69152e24594c70a961d943f14d55878638a41de8e2b1c5e02c48bc4883892e0e8214bc17504aa10a414b84971c66065c70c8d73009a453214bc40f052e013c3cfc0091c420e8c2d78da68ec30ac40f64611833a0caa1eac435076104560cc8114863310bc71942cb817a09640f780470dc6385c0e78e1b2b860064013803726ae38941658e271c5238d471781cf1c3602c401f80bd04b20c641dd8e2b08360d5c1ea87df0fc6457c3b087650fda0ddc71083f31dc643ac9ae83ef1c6613bc2b684970a8d0c667178e1b1c6a37c471883c70ade046c2ea83ab12fa220c71b80a50b06107c33d81970632386227ec1ed003e04420e7c6111c5613f471a8e1d039e38ba308c56909fa38d405d8e251c3a0eec0fe8e23065e0d0c1688611242915a670f879f09fb0ef471585691c3e13f471b8e1d03ee07e47128e231aaa38d232ec5af016738bc12f8e21009e096471182671c6e00fc12080b3083e19fc32e51c9830a00fc15b800722c6462c6cb800b03c9001e00280072391570e0bc817b1c2e0b6c71355c18b8a56fe71a80970126025404894bd2b7b07f471155bb8d0a38baa13c0d3284d426620e9098ab7302f4adbce2329870ef47548e34a89b1fe43fa9151289952f605e80a4a53f2794a5e51e982f6091c3ed4d61827238623f6c04f049a458a1eac39f1ac216bc2da8e371c3e450ca0740d18162067c1ad804308320144a618e2303a647a43f687f922c605ec0be817902ee389c7198e171c3203441ea9591237a38c21eac055083219e433f8e3710da35a430283d509de4a7c4f2925aab6b10dc33954c3a98638cc1e18d8b1c5202f40588419078a011c718801510ae1fe48af94c1298a122470b95af8336043aa61c3c31b1602c420c856d087e1fe48af94c109161cf2912c6751c6d47a68af94c1091247a40bc81771c2e517470c51e983a6010c028841901621f6c3fa83c50162106471891e910ad486604a80970ce9074e1208243048a09247108e1f03a638da8f4c3c31b15427620f8e368fcb02f471183bd03fa38d22f6d5a31c3d15a627e8e3704ce17140f78017214513f632984fd1c2e17b42b48e228bdb0f0c71484290bda214c3f2911f0176011c70e801723d209640f785f7213a38928f4ccf51c3e094c2db81cd03ca389415b83431c4e096c0c792248ad302ec02380bb078638a42f68429003238740fb8e1f078a38c44298e2f0fbe457c33f80b322e61fe4220844507e63b8c2b48e33032210bc9ae94c30c0a081c71044fd9c5e38dc05d818d19ea13f471190a3002636340519225068638926c6d21f2486387c1278e2089fb38dc21485ed01760f0c7148357073a457c3fc818d2b5e19fc05992611c62111477185670ad20714719842f0ac2461c27e81708bdb12242f68773891e1cf61e28e308bdb385c0c691e8839f07f47118e252b6a38c41e08e291c3a00c42f68df11b1a38cc12e83570176106c0218cf506860a54912818b031a386470b804d018e125c1ce87df0ec21cf4a6481cf1c5a486471045edab6a38c41e08e2906ae38dc75485b11ac219ec71187e50ee617b43748e2506864852adac5e3073612f41e395b3806e428aad8c0b30d0a1112ad7cea92b5b0f1471a55ab84c610c4ad4c6210ced569e1678e24aa8b10bcaa255a585963892ad1c1f71c39568620d8e2ea38702cc7174ea983fa3872127c24f0f3f38d40fc8e1c849f0f0c71483bd1c563aa42db83570f3e0f0c714804f04a601042db824f08520d5c15883251c3638948e18e27073e55ac717559f80d605ca88ec64722395666acc898eab3b25644fd8c0117d62e94a4e8b56ab37248431d8958ab3328cc62c8b8f103a327a59bcbdb172a0c5459b559796622f6418a8b8eab2b2a0452c831514d9477e49991df12a550c68388b309def17a45654e399c7208941108e3e9c7338e41118ef6953b246454e51e78dca12d27c4c53128613b8e7c48ee307f638ba7c4c3ff07ea38b2316c62d1f12091c7c5462d848609347c94319816200fc08d856f088a1fe43fa87fb22a21f6c3b1862d0632479aac9c3571ac152361d5948ca94310d4a5085d500460ec2081c179091e040aac8c41b0ade1112ac7c01700f50f4e3fb924507a553b61fa94eca337466c22054df8cbe537a006cd6f081e00341ce558d961e2da418a8bb6ab172dc458d83151785562631e94610cc61a5a83ec63320f9561e228930cab0b1b2484b53978a3e4e5aac1c43d0ae9560622584c108d50e463258390a1bf1134070846a9ca341c486f830091670164029805700aa01847418e510796049c4594d4f8e66353aabfc4e51a1134f61c58d3d1c250e4629c8391292555f61c59268aaf71394927481b879618cc40d84f6aaf30164029838708194bae32392eaaaef1c4c295872aaaeb190c43355738c9e42429d1c6b90d86175a450c29d27450726029805502d6026404881c90a6e2282ab8c09b01320c9aab7c52106161c3c0d49328a4bf1ae492f556da2be0e7aab5c7e7295d0e5632583949a8313a46a055698d720aa22d2c64b0b4934d63248d34a3ef14e41c891f71089559e38586330a4e1d1aa8bc02108be2984a8b8508aacb)) (q (ReplayFast.packedGroup 6 0x40c71b84d32b6d0b862b4802105a60ec422e8489049a385c01f8085018214fc0c3841d039e0ef41dd85d31c3638d471884b50b0635bca2688050ad61b7447685e511c50b4e1268e17010a030420b8433085a38cc7168e2f030e01442b482d31ade174c70b42d3849a385c21987db1c6503fe1268e17007e021406080ff082e10cc21684351c6638b47178e37030e01442b4876923161e0c2468e3107660ee47148e350cf653b207fc0ff0eee1e0c0e783b70776386c7178e291c6215bc26a82d31c460b84269909c81ff093470b80ff02f245e207fc24d1c2e030407f85d3839e0eec41d8e1a85c3093470b803f010a030401085d304b2096c12b8e1f1c4e38840c2804f05c209048b1460f8f3a1a722e9c01b001652f22e4c2590677007c3b042e1a2a2365c082882f0d390b7e8c58253856207c2125c61d0495093606982ac8203002c0fd810084970fc41f5852f0a1509062b48e2e811b07940e68e1c810b090400f808503da094c71b824d1c56092c042808d0182002c67a82b1054a0b7c2d785cd0cd20914a1180d508c2385c2b28e33106e1ddc3f3888285bf021412082db803e07ba129c0850482007c0f6825505b6389a126c08504a61724152824b010a008467a8255049a38dc71085d50c3e508c1ea42dbab4a0212129c0850482007c0f6424b810a090400f81ed010a092c71b82550b91092e04282410182007c1258435086e10c47158e331c5a094c0fa82b105b6385c24b88372176530216dc01f010a090412981f519ea035417082db1c4e529445f4253849616bc2188e2d086e38cc21a8e2b010a0904060801f00160874710824d1c4e0cac6a982b10fde385a125c0850482006c00f800b014a07bcae08e1c848b17342e940859c3e0914711800b0036090404282511c4e02941258e21003e18941438ca0810b387c717824b1c42091471182511c4e094c71b80850482030400f800b19ea10dc719832b1bc20c9c10e82b1054a386c196833b0c3e15b4a1482df2a22385a1e9c00b021d0d6620f8e2d1dc61354307835907a52f760be9098917f0934710484d883e09548b1454b8ada05f4715841b109a16c42a5484d8ada05f4715835708360e7c8af87f9100a19ec2a5ce35078a152c71848279c5238ac1ab841b008601642b4800b085e209c71b81cf1c3602f4a5e921f2486096c70f8e211c4e16dc0bd956d0fd9209e217800b0f2b0974a5e42d38fce38a42b4800b19ea530c715841b2b22531442988570cfe385c244848b07e638dc7199141021e545471282a501aa0b4a26ac5691c5a3b8c20c843e89a710d4005825d2425103e134836780160ca214bc40f0739040e20f810282eb002c12082490201040e0bc803f0ad215bc33d944d08890406a5e8e228017040c7158795052e387c717800b083a38cc0ce8e270336385c15b81911c36065c6b981031c5610647168367083e38dc2b4856f023622fc5ee877719e61e0c33c844707e64b2c25c865f0ab20f52005ce2f02ea134c70d800b1c4e06640ca819d1c2e35cc71984d5104e38c424681010eee1e6c6c8482782060eec71544d5820638ac08d8794836b38740fb8e22801738bc2b484d5104e134c70d81031c560a5c70f804102ea094444f87630016385c0cd8e330ada426433c8cf3036a0eec4264cf38126027c1968331052a388a426c19b1aaa38ca005c2971c3e01047178569104e05d412891631b2e040c71582b703ca002c1dd914d1077046c71848279c5e15a40818e2b052e387c02680891c32064c0ca81971c2e389c71991c90fb712343cac3bb1c6115a6058917889ab16bc0818e2b1c5e0a5c70f80a1013e073c70d83bd076e0eec71a8e291c6216cc2b78e3709aa040c7158e2f052e387c02081750ad225242448795113e1f6c3b287f5087e0fcc25c84ef0ab2151c7194795820638ac1b382971c3e09441258e271c4206540ce8d988ad338bc7168ee306b210fc3fc87d92992387226ac04f00a23884ad48e2c820738bc20d81031c2e064c70c804d02ea0a5c70f8041031a386c05881991c4e09448b1915f033638cc050809f213219e42b48e3109160e846cd85af2449040e717841b052e387c0208175020638c42698e1b0162135424b8e33033a065c7138e1904a201348b1915f0ad30f141e08e35104e38a226ace2f09a6386c058841b052e387c02081750ad2389c0ca8e19009a13543ca916322be0e823cac4d51c5e134c70d85691c4e0674719856d083602c40818e31052e387c0508253049638dc71083c1074238a48af87f9087e111477186791ec513560818e31052e135470f45699c5e134c70d841b0162040c71882971c3e09448e484d58b6a56b2269c2970ad1040e14b81030ad2386a081c48f1c5e106c14b8e1f008205d467980b10ade046c081877722a21f9c3c187970f2a0e741d08d9b087e564426984d5107606d400486370a460c3c8b182451099040e08d82971c3e040c8a295a68f6f0c1c3db55a7856e389a8ffc7290d3d45e60e78e1aa28b05d40cc8195033a385c6b991ff1c651726ad28e26852f0a5c70b8093013e011c00b95a703d90a5e14b809f228a07b214bd1790b5e073c70d95c30b8a172471b8e2b052e046c39e4297878638a415881cf1c3638bc214835701620a5c1cf8e270fc606540ce85c71ae620dc71955c383d203dc165ce350596) (ReplayFast.packedGroup 6 0x426c4024103801a38ac0038e350166387c2da80ff2b76388a07fc00d1c56002471b8df1039e386c005825d028238bc0528e2d0ad2106c21b835b1c660e7c2b6915f0ff210fc6c580d1806e011a059c0091c6e503c00b8e1d008e001cadf400d800e38d40048e3709a6531a004ce1d000e38d400485b11c561f940038e35001216bc2d88e2b1c5e16cc70f8da71c4237c40e78e1b00160edc1dd8e291c6215bc1ac842d243e56f2004ce2f016638c40048e2b000e38d47548e230cf615a40e78e1b078238a4046854b22be38cc3fc8827001902ce05988ed001238ac0038e350cf615a421480431be2073c70d95910ff21e0c8af839f07420d6c244848b091e38b47198e17025610bc0ba87688167002471580071c6a3aa471180bd0cf615a421486531be2073c70d800b0bb6487c0598e29078238c4ac887f922be0e7c1d0835b09160c6471640b3801238ac32980070bb638d46f8800b1d52388c05e921f0cf615a40e78e1b011a152c8af8e330ff210bc006d4ed1c59002600483ab0012001c71a8e2f0cf6073c70d84331c6615b40068cb90776160a006c6530012001c71781cf1c3610cc719856d19764a2c399955e8013001c71a94c71be205d40e78e1b001602f492194bd243e388412d8e1f009e07441278e270082385c0bd82b71c5e07942b48d971099001e08180d11c46074c7178569039e386c0038e170e7a106c0bc811b091e02cc004800c8167046c05940d19be2034407f8e3681a338bc0e78e1b0016134c0a08e2b01a238b207fc3c31c5238bc0e78e1b077a38ac2a580d11c66209c71640079c5e04c40e78e1b000e002c07f817d02ee38cc70c84ab1c56034471685051c1d03fe00580ff1c4602f46f881870282060c71b8e33085e36320c3c1cf1c3638b40688102830703fc7118df10016050471b83bd078638a40e7854b1c35050621887948263001c1e9412b9c36002c0be81771c663864217929f0a0a157207fc0ff02070ef471540ff81fe0f0c71440ff8836074c0e78e1b0ad2001c1ab8103237a38cc2b680fe82070d5c0e78e1b0836074c2b48e310ade03fe7128043039e386c003800b021e1d0c2448e27073a0cc43f1915f0ec6458c0d9804d02863582059c179091e0a5a046c41b104902160e78e1b083610c421b8e2d1c6603442b695b11c69003e321823e800f02cc71595a1002a001c8618e22800f17b40468007049a385c1328e27030a1972003c0071c66023412f8e2104ce38dc027808504b2388c8e1824d1c2e00fc1328e27030a1da40a0800f0146030400f800b24b20b7a007c00f1c3202cc71584ef0a0a1fcc716408d801e386406c824d0042005400d801f19ea07b40f7942d0b7e0b2a003c01f000e387c04682650ec2001c70f808d04ca093470b8187016638ac24b800f1c32036406b80850182007c67a88370eee1f9c120918b009e01440048e211c5a0e8c2d7921b03ea188c16e86c6811b389c0598e2b0182093470b808d106e1ddc3f39151000e387c0c38497007e0214120918b0fda1e7a046c0071c3e0ac41268e17030e007c0f8865d03d9001e1268e17000e0adc07f8e26800f02cc715808d1c6e16dc1268e17030e125c04280c10482001c8c540ffab46388c0598e2b011a38dc2db80ff00160ac41948e2481ff02cc715824d1c2e030412b825b1c42389c15b860f106d0236ad18e23049a385c0c380b31c56125c04280c100160974120808d231603fc15882b71c36389c1a08320811b007c02780511c42023471640ffab46388c120824d1c2e061c0598e2b092e02140608d6f2316543c15882b7081e389a046c6210439003e07f8e1f036a003c71b801b0016097412094bd001e38dc1268e1702fe01340598e2b007e021420b8431086e1da47168e330fce0d6c24b839c801f03fc70f81b5001e03fc70f824d1c2e096c71382b704820232007c24101fe387c0da824d1c2e03fc70f808d1c4a0adc713800f06cd02360598e2b0852093470b817f010a013401f8767223e03fc70f85b70119003e0598e2b085203fc70f85b7049a385c0bf804d007e021415882410ece1da488f87e703ca003c1cf40ff803e03fc08191c32442388a081c12501fe040c00f813104be099412c8e211c4e388c129812a826303fc16d4103816638ac126801b003e002c20b8429084e38dc719826703ea029415280db08c211749e440ff803e03fc13295a503d903fe12085af1c4e03fc71a85bf0b8a040c0598e2b1c6e10a41268e1702fe013404280c10ee6462a095c0b31c56093470b804d02fe0304042918b091e38c424b8e33007e1d9c15c91b5227e04ac17e870902860c7419682f91c35040e0598e2b1c6e10a41268e1702fe013401f80850182008400f800b0562172471191c303da54148da87690146388489f87e705fa04c427782c307e238b41ad81830746496471940ff816638acad0824d016604942f180ff04ce09042e68e1702fe0134715803f010a030401080150036007c0058cf5113e171c19d883722ea38cc24484370aca1184a1681ec81ff52249d185d70d82036a059c1030b5e03fc158824d1c2e007c0e78e1b02f20b4c0598e2685a7040c00d800b07560ef4adc8e35014a096c1328e2303f6387a059c2b71c3e02cc0f641039c5e008416983b105c238cc2508e310912093470b8085039e0ef42e98e1b1c6a))) (q (q (ReplayFast.packedGroup 6 0x64c8894d7b8bee465a6b9c4c3216135be36793f09ac31b2c94e455788b2155a6aac64928e5354e31d93729a6f0054a194d2b8e26449a3b8c5350ee1101e28f84069a3714bc9a64cfb8e6e453a67cc735236533d60bf951e99e706546bd4ce98a0a42da237c85d100611bc3764c778a6a31363258387081530ee39992f88fc71cc43f14c3184ca07ca603c4d1218e43ea56ec51f2b052a3636e84dd0dfd29ae18a896093931cd414686450bfa1a7a4d1d17723d9260e29d926892eb17e4871496b89d234ea129c19104a50f4e31b83d292c716448d589630bad259e0d684cd23a5258e13395b492c30a6c6f248f38d9633a2471c73727a1238686786ea8d4f1a9c37648cf8a6e436227cc44d1bce13e406e939c85971b2c16544b1875a1b8422884b0917f03846dc4887862218e439f488389924f5a436c30f0e7d1d3629280e10e9a560242ac7330a6a161a426ccdf19ce195467248478aae0f94052883b8ab23e2241bc5990b3a0872417c593105b0e1c68f482b9872133c4bb48278c0e13d4412c2630ce92066aa9869e8cc7198c71c8e3c900b164498647f3896e03249f047ef83c61fb607e82c085d3179c9c842e78bf64dea004c2e705d2099400447e781fa3c7a3f2c25b0526024c6ac47e385ea1c0e15486b90e051f7613c8ffa8fb711dc156479f8c7e50da3c9c70f053621523c0c45919f51dde42587e1271d110620d84408ee700b41ba878100c91da60ba86c129f1134e02184d28ec3066c2b14693850a2b72162c269033a0cac3b0816f02e6032c6c28055086e45fc16288ab0ee61b8c3b4829d0d8d0b160ce876102de1ddc0b980cb28a245fc3498d8500aa10dc3c982690e6a4eec1c982c50cee1da489347938f2650d23cec73507251e5622586d11b711dde13494808ee710dc42385bf287d1da601a923a8ecf05e40d847618a6214dc92d4693833a09a44368055064e05bc6fa85311c051a3e349868f0e550a96251951485471b0c15282a321e6473a3a4c731279917162e294f48e870e1ca95473d8e7a269418389a28e7b0c3418489c88e130c441878a748d3b0c441858a6a8a1310bc16d4139827204fc0cb85088cc7016c71c8ef5044e3c02330c017003e03d232ec0ed01ce48ea310c70f29a9187620a852f07e21032307c5fd0d19039623380e48847108c6c345ed82de00e40b641e5840607922e9c0cf2561172614e85c79ada4c4a24cc63319a1105e32491d487f72f140e74155861633e40aa413b819604ea110ce6507f63dda03dc03900f5053e0a7822109d2136c6474221829e126423c85390a5a14cc25e8221180e30bc609844f0a82257c0d3936f1606434c3ee882d1a4d0886299852d0442053c24c8417079613a4662899f0a82069c415441789d232b2110c14f09d233920a7c479029e23cc1208cd0829f053c29c822108f2172460d422188f214b41e585c7193d053e299852d0a7212642e98633181a144c25e814f09b631e436893450a660c2c5c2414f8a5a303424c82210a6614e42e986c908f2144c3938729097a136c2ad940512f625dc2278da1151a423c0a794fd087a0c44772899d12560a2496842218a6614b429c85d30c66144c3938729097a069c20b85ed09b6495c36487411afa4d1494c87ab04421a8c2f1861325d232322f6c4db18e1105e0d386330a5a144c3688da1082e2df22e9cc071826136c5fe895f034e36822e4c539119e09022e3c52d11c2090224cca3f146614cc2748a450a72280c2968a1f079628a4289872909b6431450a8a3b089e15042c784991035090639482411a560ab22dfc7330725088621e822117f915ae2a98f888ad319048ee455d8046085410d82632451126626286d1089e41942a0881910ba1f7437585b10931152e2658ae089ab16840ba44d3ab2610a43a444bf805a02a40a38d810259109e324911c882f1c3c1859344881f2f142d443d3887a1a1a1d7c36f07dd0e8e323873320fd0e8618a81a516a90e7e31e9525279612e487543938e2234da1b3c7350c920a2434f43598cc619821a0d41905590cee6d785a886530e4c90743218b2217cc9b3431d8c82197c97583198e4e105217ec1a522a50be635286a10a4a33a2170c59b075e175a16fc3ad23550b769c1868885b70d841f842cb8a4a0b2a169c4df09650b2e0708ce885872b4c55d843d151d0a5e6268297099e134461842b9aab6259a110c541105504ae0958e931cda088474442b78e4a0d3214bcc4d18ee31342668c3684bf097c4c1896b097e25d212fc25f274e258a12fc4cb12c1094e85e8562849f1144a9b424187060e5c23e940c83eb0a8407382ac83cb18c49a341d3870a3f620e8c38b09061b0468f41cf8c9a16aa0dac68d29c9061e2fb94ac830700540738c3a82eb0f8443c414181e60ab2098c64f1a3504ae0958fe7044a3e5a095c22704463e3a081c72702e50406058888681ff19b433a84310c0d02ce1ed80858c8227b2006d15f0119002ea82823c801343fc0f74007816616bc003800901fe388a004ce2f000e02cc2d7800d1c56002471b8df10016106c2f68267014a10c40428e2d0ff20d6cab64007800e38d405e94c68167001c71a8df10166387c0818095012e0402081c00d1c56001c71a80b31c3e16d40048e371be2073c70d800b020617b4711825d028238bc0528e2d083610dc1ad8e33073e) (ReplayFast.packedGroup 6 0x52360848f78a5e7153c979548986f2102aa39c0eb00490b2e22582caa89b14ac2c55449899213044b254378dc6112436086c528fe0bb41cd80f7093950ce2928517142d50a631b920ea84f517417645d3853a37c42f180ed0cba174c9cbc1e928fd481628f851d17d51a0e31b93968d031a0434192048b93117c2e454238e163342a0ec5eb19a94fc60d489a2a61b0c3c7eb45d38ba64c329f5c45b276d22fe26788be9d53136475453e98e2614ac55753db8e664f5e29a858aa7ab03c49c7924ea7a301dc29e816ea79b4e3c24053bb8e724242895c7372255238e0df88e2906714f4419518f8cd219ac05249ed8cd2463c21689ec8f7f080c1e5844f024e1efc27d49a3898a268a40ac81509f54ebe22893b694d721dc53553a7a0d612029d2c729047d4e7604b80a103854b7629d8d250902115c930d2dd02e143a629d926092c30c540d690e912c14e4610187b6a66b517499a538f81e21b149d253878cc20ab29c1c1c10b154dee0e080a4a65f1b4486c407f817201fa884c83f106938e60d491ca9b570c3c0d28338934715044d14529840209b48844181853638e418a8dab03020cd40638149025a04bc294483380ee20cc0b883c9265d4dce2cc9494a6d3193c9f553678da64362970c01f25c14d36184873ea68f1b3c86c533d86124362989c30b1add43b6876879ea5f3117ca6d8024a5d3125436342dd84f20b72428c85107a54b76a3d8172a57f192c0e5508d8c8e072a3dac70d21190dfe1bf87b4a56303b4a0e518980ee47cc141828b0a7a356c0b8918902620f6c1ec8d55003e51ea931c0bf24c54a7e3998694a53b07a49ea52998192043a71dd427021d360e6c18e3a86eb0d5c1ba4db98d421aa46dc52558d52495293bc44b11e549ce326907aa4df192c1fb51718e6e45c26f6c6331bd949860788ae50d8a12020c4c73520dd03e607c81891b554966321860a867f0cfc395431b8c8e31aa0f0c29b03c20c6c15e5247a48e0ab275dc0e11d7535ce29f8d72a4af130c8e652478d8a493a91bc52b0b7d348e2968d22a463195470d4429818e10a290ec5e52439411e27783e8885313bc096407d80fa05aa0d1c1a308513f4e82a8fd30b6a411a914c0f10d0d4896321872aa43b1b3c31886550d4d483e386949ea3e701dc327823ea3db193469451dd892e3c328ebc3071c7113e628b84f8a11303c484495268d371ccc34d51d38a6649ba8cac51b0c412ab68ca8aaca39f14ccabf51c386120c2c4da51bd8d861ae435f86c50bba4e1c9d1519989ea181c131951ca32f291c18889b89a7f17fc1c584e90dfe1c943938d3e8d0f14ec24343f58caa0fd43434cef8d6a1adc2748ceea317149407095809b8b0c54a598dc51ecd462602a9276a2f30ffc0168357011a1f541bb49fd93fa023272cc04b00a239628bbc501085e510a3eec5eb0fb945d68f98ad4a2c74f242c14f798dca12dc40786bd0d8a0a5a110c2211ef14586139827915a5453e6d6840c9c3f1b4470f5145809e012c0288e82a2731924221512789ca14cc243442986ae10a214bd3752921097e14b825ea027123c2469012a087410c24b848d2081410e821848f209d10a6021842922c1447e392858a9adb1c4c363845f88c2117c012436d86da35b206dc6c101b5447632781ca93e727cc50089f513ee3582889d19f055543ee21b8564a1d703248bd810ea1c714ac39791389e57162c0c885809ddf11dc8554d898d9e3622775c70f173905fe775817702fe3bba775cf2b1dd5437e32185a10422182a172c60922320b92744c4c127d1303e74489ff0a42303a86cc6c92311434e21894b693fb27f445750cf80ae49ca33ec1951191184e33e89de87eb0ff41fa8612a18f00d4aa14399806e0e62862c31114bd42ee63484cd198942de29585510a19427684e816aa16305ac0b9853128a142768cc81929d03013c0258e80a133108492394c0a11f1ccc29a869f082202e47f3507f8c9a17f42d691e121e541960cb842f220a008491a502f8d721b0c2ec4fe7882248742054fd98c6e1d127cbc21103b93e3e1f080849f1354dc3608844903b069c266881c9efb0c5443b90569eef132c8f24f678d9e17a43764f638be63b02780cc5f0c662fc216dc43105b53bd621883e89dcb18dc60d4ee38972510c25b467d8cfa27c2754c4511a953a4e29092dc90270c5440940db81b648ea744c51f0a4e2892736cce704f22f92732c295046d38e618a83029c6f28342908c4e8cfb0c544e3467b8cf63d8433e8f7c8cf71a1433d8f669c6b40a47f8867f205d38ce633851d19852fbe5f7863117e138c616484b69c5f16ac1da85a69c5b262c31889889c57188c3634e2983522d52713c8d51a893896a38854f257d388e35c86bf0d8a528a08ac0d30229388609c850e81af035c09f4e1f8da62c6a70ec6d91681386e31c93689c33145c86f414f8a76053a70bc5f72919380e058959083930bd40e44df587ba545a115c635045537ae28c8dea9bcf14aca784de1883e498269bc01f1a6d36be27293da884310848eb44178e6a105a429c41b10a5368632790e49b3708bc99e42e18dc20b826ccc539275d350629c8d409b2f014c91b4d918e2248c26c6c6e129cd362e2188f629a2f136c68b4d878c92512267dc53519f53616397949a96ef14b45bb48758c7e21d26c0c63d2a4935f602595128327)) (q (ReplayFast.packedGroup 6 0x3324b8d44912e230ca455c30d061e26b244cc523268920ee399949b0c8e4b1c84747c18a3a147c5f6476194f20c245a6473d86f6501a2e9c4010459173e39e94b306160c4452d45cd8a4e2faa2e5cacb06122e5206dc0db0ab1166e924842f08f515de2918c448ab317a4665450f88b220ea258ccb709a2263a251c5e90571127ea5f85c281b7534c06d42858e6a37c42f1949b101a1994142447b88a614b423cce210196143a213c28506a1107e5198ac700c2306a1d7c7351be2178c2958d111e56162c2a881c1014a0a14a4543998a3228121b6c0932709092e33285d6820f18f432f869481b7036ca0e81070732178c14e8df101e603ac91d86e305c2092c1b683ad09b6561c70b9531078d0db62ad91cf05e6028c332922685b355ec241848509b614b42ad410781b60e6407980471072041a125c0f31072011a0c2c6c70e461202083c29d01b61b8ca0e85e3020e0614170839908e611ec23c86c70e221c848ce805d05b20fb2117c3852681061606d859b1be21674a398398820f0a7406d86e3283a178c258810705c2061438893cb0cbe3604a6f839f0d324a741b681eb070a0c74117824a830b036c2588107053a1b8ca0e8df10bc60e64079818520d607a487582ec830b0b8488086c7030a51e21ccc6e92429041e14e80db0dc650743748df10bc616642ce85cf298e0bb43948727020e1a7a170c71308a61b1a16ccdad08290b1e1c682c685ab0e3401a8486858f00d42414245861e559a0c2c665075606141d785d6830b19941d584388307126460d410ba5c64ef462240db8dc650742f180db0cca0eac4f686992746025ca2984272839036e08581830dd237c42f185cb01b6097c276824505b20b1c78a8563012606440cb8f3b009a031c81993df058e3dac05882d520560b6478a818505620e9ca5094132072107c12a914d022e00d476b424583061ba406d84ed0b9607a408586e3283a37c42f185cf073252842ad92c91ad9036e14e83ad0b96042c0c186e3283a178c06d85d70cbe34ac2b080930aee0eb437185e30bae07a46f8922f048a0a5c24f92c881b7178ca0e85cb0b9e12f42e686990216128c2cc86bb075a07ac0c18df10ec215640cb912f05c2036c2e991a48ec3178c2e692130d31172e08581830b9622ac14e86e30ec20bb22e5c5e3283a0eb42ed947f24be199c25194812aa1128e1d68df10bc6042425181aba59248ea085c1830dc6507437485e3021613b40d5866507564ecc2e785d68357060c374810b09da50743718df10bc60a740d581e90b9e0e64a5083c72592011c6b68839017a54c412287c1215648521ccc29d0dc650746f885e31af6175c1d390c70559092e6f8828f008a009406682ac83570a74a0e810b03061ba4276825f1ef2199c1258399113206ac7068e071aea15b465b41aba83a042c0c186e904be1b8c14e8f790cce13b4125839910722f6444c83270bc6537c0d58577884e44ba0d5d41d0bc651fc371829d074e537c0d58427808e0b8600b82e083571b1c22d86e904be37c42f181ab084e191c40685770e4e0e242e581dd1ad9172e9c6846320f23f9a2bbcdad0c39109e7ca85768733178ca3f83a7053a116c37194450d8e439c42c8809084d092e33385e30d82166c2e583c7259236b41cc80470c8e02f434f87270822092ca2e92b72aa13de62f1941d0dc6537c14e810b0dd237c42ec86990b3a041caa888391afe0b8402341078b3a0a747bc912f020e0b8491d4f79821e032490a45cf8b9e1734964857ba1861a622bbd46d182a51649a24427a86e320a170c2ad034300e46aa410ba83a1b8c2f182e1075a042c3718577034217340f481830af61af46958427097a3de48d2d4fd2b313de62e982ac9b1f50bc563457b8aee12ec16782a883431b8c1d685e303424b322bbc6c505b212ea122d22f0489109e1d68df10bc64bb435e92c9052d042ea0e83ad252237c42f185db28fe199c360923b0216011405242e19c2e4ecc0d0d49f059e222a0c1c6e3283a37c417081830cca199c32f829d1b1e3de40f494a10b9a06842bb857b29022864122917f0e9a340c21385ed1ada4f227bccd8f053a50740c1866705c21b8ca4082ed033609ac0874a198e2601746d68a189b1f507417081830e6637c4332866722661d320d0c2e11be2178c40c83c725920e640d08361008e0d8c04993c90a5652da67ed1ff27bd060e6f8941d0bc61a6494f8649225e514c0c181eb2979060ea0e85e3253e1ca46f886e305c21ccc97586990c9244bca298183251618f414e85db0bb24b2c3608cfc9b1b0a7416691c7021d33f62b291a5284e143a3a6c74d1905060e14e8d8f017e487c0e182ed28ba060c087445b8da2320a170cdf10bc60eb426f83c7259220641cc81a1008e008c6c6845b05c2025405e8f7919fa0b649db54c78d82166ca61c48128e703cca3952278e66025c91354b78e661594052858b037a3882a59c30f0e7952969588172a93f1b042e784baa9371ccc3238694a49b54bc24051ff8e6649348ff8580a92b1ca42c548198e6637c42f18647187620649ed482b90561304264896ca92314dc5a38d088e9b263c62c874d14654ece33283ab0bb525de9d98c7909a225da9d9c4c5276527b631e89eca7074e0c05250f7819604fa4d1c515134531d617790f69303524463a84c91301524626884c512e5) (q (ReplayFast.packedGroup 6 0x2bf2406cbd10a3a2eda287c50f08b24fcc98c44a78456116e65b851d18b108ae2f7807919f214dc11584bd1a1206f425e85e3238d08ae03c8cf9284608ac3328c1501b61ba417b8323094e40ac26f845b215519963998df10bc6191ca4d8819101a42448d9866509be44bc3898565226508ae67c807924d614fc29b81bf27a6116c5638c59131e320c5c7844b137a03f414d849b101620443d4874f058233440fc81fb04550a1693587330bc6191ca4d9091050a19940ce8a18a3ff1b149fa51cf964e132c58751ad85520abc076941899f333e42f78a48a2ab50bca2b8a8099f333e42f7946d182a26f436990aba68a1a4e5638309171d06ee04a8093012e06ec195869294934f0465b4a4794920c341838a4694932b641848a4899f333e495089bd196e316426590aa99f3178c323807901b61cd467c92eb101a199484891ad22aa511401183a703da48b2179c2f30a42149c57f4a03a39e28342918a02a39f14942938bf48ba326ec2928aee80f301e428991cf294e174432383851b3e10528e7c5ef00f2444e519852518b1063e0c78a328ba317449854b2b8a4a148c4fd40798bde01e234ccb5f040630a217cca510c6a2caa03cc07901b61ba417b82f88ccf4bec5ea44a781b6565a17cca3305f2174403c84a68ba3178c125c4e5239e467c12544a78d922f6465b8ac7171e0ebc139956e875f18d466842f985f201e42e785e301b6508c0c784430c5e1ca462c8d6119060eb49e991bd22250be606d80790b9e09b43648bd9158e31644c784cf01c206948d7931d0c6a0be20c7c0db17b232dc62c81a909962e3c95e8b3080f328cc8f386670bc647fc0c7807909ca473ca74824b088606e40e0869927be0ebc1538721094e174203cc5e30cce01e460a9423137a1b4c909418fa3fe178c06d818ea3ff178c3338079182a508c4de86d301b647fc1a191cf242712c49a251ff9be2178c15482af053e46f41d394728ccf199c8f3c311158d199e4de86d30e6a199c3178c15229a43944c780e10dde327a83ac29f270d199ea1189bd0d9237c42f1874710b641d48f384430d321ca4332866727721cd46848f2b26f5479e369828d0bc64d1425e91c7a7be0eb44b85075a84626f436980db0bc64d1425e810b0dc20eb48de82ad0fe6198483a418f8e6a0d341a982a9031e1ae436195492aaa0caa437c6e1075a203c2ee40798e6a191c40692eb10de14e41c292a9051a199491a8415003201e24dec0db16610bce4de851f1381092e6928733239e53a42998f2b2af6382417984a70d6e1b04125514d952e18d462942df8dc20b7a688c385255234ec6884b178da21b4c58b4b918ca62e4288fc47b1a49300e60189ff0a32286a601c5270a36300a881c383053e51ca86bca170a3227ea600c31114ed2e0e28d8c0096a32d44183830d14d12d4653e830916a12c9665e8bcf164a2ae48478b82a16f149429189fe9c43149428e8a288f7f0a6c3df4a618a56388209bc45f026e2982855cbd919a22b1c5c7908f8406394283fce5117b141e628b8b1ca0730324ad75033a73a160a7bcc3810b493dae11e8239017201ea4b1cda712c53c0606680f480df01bc2084c5b8bd2316a5f7cbef0c6e3c0279dc025178a4dd260ec5e9183a33643198c1e872b192c1ca4dbf9a56165c6df4ed78c9a2aba70bc8b125964bca706c9970c6a249a60ec6310c6e307266dc70b19b5381e7038c4b0a3e2fc2703c51d26c935fe3858ce29af7556462584d112d135d68cf858a9a37148c6014d11a1820f1a66ec4df1162379c1f542a39d821ca439293570d1a162c151858699731ca488f4c478c9a08fa605c5eb0bd232e42658c5a940b37c42f185a9067621d62ca8aca8527027c0498292851f032417640db81b60a3c43a496383de096411c48758bd617a466e47c1817e0a4a06dc28f01b6178c3e0838f008e0edc04a809724961a3433947c181b616442f185a885470ecc4b141eb83d619ca147c0db0dd237c42f1864505461ccc69e929f051e41fc1b38875140a1f049f781f5242a169c34680cb2282470485b8c0a8f831ccc32284df08ba1f0408491e70aaa4702147c0db0c8a28142f182a3253e110c39991b329a60a3c346918298172fb42f48ca518ba4a344ca4bed8bd228ea44bc8970b0d2d3600a8b4c972b178ca9d48758e661914a4d880d0a6a17bc43a84310b7e470243ac28922060e8a411c0e92a4d1f06388859328110a8e2f180db0c8a0a8ca58859707161b046f88ba128e6121443a814f09050a8e06d85e30d1a37c406d86450bc616b41c79421172a51dc50282a31a223552151d46d01b62814a6982a327de37c432285e30b5a0e3ca108b9509461f042e7932726890a8e06d8a0529a637c432285e30b5a0e3ca108b951aea51dc0848d110c8a178c2d386b51be20a8c411809f01424a9c11e8bec87ab0f549ef47c1981617a43e04c0b988e148c2f48c0a96e717a465d48239046028c0f7832705d9208e6f885e310461a645b98d1a9047503c41182ec87ab0f5434a4d758c8a37c42f185ad28ee43ca68dcd7f24420bb2688ca3501724cda623c5e9188d31163878b6897db027c8979410972b178c3a14195832a208a0c2c6e508a206125a6cdf10bc616b42d3839717890e566f885e30b5a0e041ca4acb8b2e51ca52dc5e306cd158e68d8562940b17bc06d49eda1ae) (ReplayFast.packedGroup 6 0x2e0c5c3864d0bc6169c2d686c306e60e2c15680dd0bd6092c62d89930da6133c5b94b8796322e545c1c5eb001601e45bccb9b06122b525b9c71b19d52ce62728457110520ce1b9883296672ccc4ea831114c52cce184830b13592b6e56d89d5061e2d2a58cc00b28392b9e96f86c683bf16341cd81de93672b9c4ed830913652b9e185831114d12b6e183830b13d128662998a18940b4efc63949bd8a7626f24fbcc1b0a4e28ca4c0c4df13ed233e16f907326b101e62f5807884cf318c5b48bb723ea2a7a117c5171a3501e60058a0516321b4c502807904ce14ec00580f1119e08bc92948cf801601e413388cf140a14ec0788d07130231fc5b98cb30e164d148ed8515182e0e146918c9a940b01e4133897387164d0a467c26700f2036c37486a2913325444418bc08d47139447193d48cbb0084088450f8a9e143a24dc97308e1099e03c800b01b637c42f186e904ce31546648b1916e6262c369870b099e126c659851d212a1a8c9a2862f263e01dc5bc84490896113463f8c9b0dc20eb438991bd0d8e1974156449b80f2002c3748cc91be2178c24d8c7f09be0eb49ef80b5017635a44f2865d25991a8e5b9870b00162c6436992531132305a24dc00b1316133c58c807920e2218c3bd885910121b4c3748cc901b6178c22580fd0936127429f839b237a49ac17b82ab01ba0482133c00b04ce4a844678d7b1c0e002c2f18c1d2a7635fc9a2800b1afe036c2f186c90d461b4c56d8b3914aa2b9c5c89358919f036c13386e906422e1c9e780790e6e281425e88ce940b01e40df800b0bc6036c1338321170e35fc60e93dd25424d5c15682a306e6037437090e7268a216c4008c6712e711b4291844b17f1099e0058c5b04ce1c2c005824b13261b4c26785e3183a4d1429187430bd2307a03ccc5300f20e2c5024267801617a466c407998a6307400580db27ba099c4868a0b147a2ccc267870b254201e49a2426781b6002c9ee8c53183a25cc1338c5b0a4a133c07094ef199a439a133cc53183a002c06d85e325422e0c13389f29707002c03c80db27ba2e0a4b9cc53183a002c06d85e3132e25a44c9870b0a4a35844b9826785be4d64133907503d9307600585e319b61d0c60e4cdba54254ec5454ccda4aa216a629c00b19a9312e2a788b120660faa22bc11129ee115c9274c0189ca34e469d8de7223e0dec1f54bed98de34ec5fc4be7a1ce46bc42d826d0f164bc411f4ba1938a28f44d989ef23ea276a5c3cdf10bc62d5a5c1cd7f26892dce0058ccc96af46f41d39418966717ac5994b4da1ae149c5c149938bd2264a4fbc4590a9e4bb24f9ce89186a133c4b9439993ee0e64293851b17cd0e6638a871b13ee0e644f94079a16e01e2599c5e9146d092e06d824a9633036c596492f962a13244974931963213244984b2b834e15d258bcb17141614846254b178a3a14945124b078da21b4c58a4adb8da21b4c58c424b8bd22cca03ccbf10a4e282a005c5e300f2002c1254a6589b6345252dc38b26a5002e03c800b0bc60d9c06d86e91be2178c9e7829f237a0e9ca3992148e9b0e1420a418f8d8a1ae48be902e801701e452d800b00f2178c1b3807901b61ba46f885e3279e0a7c8de8d55074e01c4a0c400b801601e42f1828b22720d9c3a6818e80d301a411f400b80f2002c52dc5e304970d9c3a68558801701e42f1824b06ce1d34005919d0746063a005c0790bc60d9c005874d81b61ba42f1874c8017036c03c85e3049615640518649276607b4ac7800a849701e406d86e90bc6092c52d874d85ee49ca125c24b0e99063e5198bd9061e063a125c0790c92036c37485e315b654ec9398a6504960bda56dcadb0ab1092e6f885e3049652b256dc07901b61ba42f183ad237a296c9e74a658e6647023b0c761061a0c1c5324a97896a0ecc25d4823a6062fac28c8c3c8b9b41e458444a396c6148c5ab422b965617320e8cb0918a62a5c8fa8bae83771b3c58b407980f2178c0e8822b0c8a2c1c0e8822b104606ec9938f9528da01e406d84a315b617a42e548238c8a37c4a58838b169a1b044118bc4960f1ccc94f8443238210dc9358872956b1b0c14f82a121e6347a491c92309a22ad24dec0f11a0d20ee2f48b868aef48142bb8c0883a3074411586450bc634f403c883b14061ccc94f91c1086a10dc5f68cfd097a26f2565cc59099e263a4ebcc5d099e2652343cbb1099e253a2e6c5cd14110746343822b03a212f4583424b8cee50fc04f824a915722ac60089e883a337c42f1864529622e8456581d0935f275c4d7830b14c9275e188830913ad1a1e3438b06947728ec7eb8c5c960f01e42f1855917da2dcc2908743160d2c2e59184cb16152c1e5f689bd937a0c4477b49bda64e036c56d85e919b51a1e03c84a2884f0c44536424b8e6a0714213422b80f215620ddc0790bc61d0c2ac40798456178c12580db00f208ac29d86e91be2178c4de84bd1a2203c4343848103764e3a343c6871b4a4b7257ec38d06f650624dec0db045601e429d80f11a0e387ca5389bd182a51b434993072689286637083ad09b611443f98d06937b01e41158647070a43e49888046903303c4691422b8bde08aa408cb030a462c3a253cbab062a2d7a142c52315d908ae253822b00f20a14332cc590a46306a142c2850cc9147e28f8aff0a462c1a28fc51f0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f40d1836b045e1b4c37588610f4e1ba417b82e9132a17cc939436b80fa254a0d1c07d02d2267203ec1690dd20bdc03e81a306d608be14882790fba07561e28ff8834701f40b48a6900fa068c60f8a6302d2002c36986eb10ca1f4442d88010f721ba417b864d1c8a48548db91ad05524b6c06e837307021ae45b384710936143c117407d8346298c0b4800b0da61bac43087a70dd20bdc1b5829117c60ba403e84df03aa3fe413a8a7880fb152c19085f3254201f47fd8f1704ea03f4539454b977e22f453c80fd235a09d432e8f0286d7351453141a3983e298c0b4800b0da61bac43287d110c21d2c3d386e905ee0dac6a282910a9618c413c82e90fba1a247fc86530cb213b41dc8eef077e2ed47fa88ed1fe609f40d183388a9705a45a8854a86d7307c531816900161b4c37588610f4e1ba46a28291168a0ba41b581d517b52ed63b081d58be60b7c46781d5279d0dae37482f709da0dac7fc827514e52d165da8b511689351637482f71c8a46dc1be91ac99f347cc9319368983f298c37482f7175f422470583832359060636986eb10ca1f4442d87b90d92243418794d112864d9c8ca818094c72f6400586d30dd621943e88a6319f209e45b1d5970665298e0b48cd492cf08f495d823e927f355c1bc91ac917717f4322907a8343391490a91b70552440c0d047ef870650621d0cf4104da07dc11c95051e9905a61d08168894717f472c957923590e8632286e905ee17f483d433585ee17f493941d185361fba0b4c6d300161bac42d88650f721f440b481d117b23de419a89d5211e26b219ac3a1034a464c53141d182d2002c374870b05ee19240e8873305562b6c19a85130a5614d49b386332b390cd6324872b0646565c6eb41a1a42a41d40d0886a83a3002c0b481d10da61bac43287d11a7a2b6cacb833483a3192436986e90dd6216c40082f713d225340e8873305562ebc70c8bc70e2614ac8f542ab9a9e36241e08dda83a322ec4a689e90da61ba437588630ef6216c17b86c91a7a2b6cab38ba50246037407082ab183e2eba0b4c00b0da61ba4375885b0f720bdc5ec8169237e24fc6dc8d8f0e16002c68183a30c5e4d9c251908f03a2148c544493f80161b4c37588650fa2216c3dc8d8f1ef242dc53193a116fd05a637481691b72488a0b4c00b17b23f5c36986e90dd621943e888630fae216c40087b90c924f3c90a92db053e03745b1893f16fe35548f289671a8e05840b48b750a7e35145b750e39aae3e340984fd78dd20bdc8df4db98d7e4f3a6afcdad1aa91486290943891070f146ef436b8dd20bdc4418d5f29ee50f41b54d899a9e1af47094bb1835a49e2592c0e10a4a36e47eb49ed93da03d253ec6350c6229f2586c63110d929a65cd908f15a9152e38586d300162c94586854b0c6a38346c48a68968b1c2c0058a7d164a18d42a54a7194e22ed45d881e516892d0e35c91fe94bb0c1c1868a5c94df29bc1848b42a1af216c3dc8266a18b4d9c6258b4ca16f423c18a9159156542ae35c91ff074a506284ace450c9a169c361818c856b1b4c2c7865525360ad42dd418da6da508203ec1131abe53dc049818d00f926e61878307137141e6187830d134140ce55291f516dd362618a91588a533624294921c908b21141c8887523ed3de649091f5127d23f647e89ba9def10941fd81cf0d86050269ecd3d258648e45e543298d8a0ca24b0c30712c1138627090e29b8b1b3c6e24e1d8da238726c4c6311b11215e05888569aff02c46bf4eef8be64d6252dc5fd14b50b7e2f982de8ed71c443b54cef8bfe33ba744c3631ddd37d62978df49a6f008469b4e598b2a3de2703c04d1cb1045616b81149b3311546cc4de7a2d2005409e87230e2600cc01a926082ab1c3c0aa43a1860e0e822a5c51d0a9503ee05680fa908f116442340e5805e03926d2c0af23d104060be810084a309448e4481b8a32206a42bc41b10ad35fe0be95328d23190c34843fb9c8a0fea69ec9e9121206b451048fd938206b447e4d1b807a21aa688cd1106164312688c9cd0612269a4ecd4f7293204424d8c9b106220c244ec4b61861626824d8ca67061626c2489c30d060e244a52fca5f14e20c245a24a5f861a0c1c52f493992722d842648d0992020c4448a47098e12279a5b0ca730622278a5a7cad9061626ea5a4c9e706162d2253dc93b14f60c245a7493b861a0c1c5334939861a0c3c47d84c91351130649c84c1099e24ea49cc93909922d8267ec30716d133e65ec8ceb860e2e3a66dc30f060e276251fc00b133228fc59d8bdf07422e5a287c8b12596143a66cc47b07d602846a1859a999b22fca1c4c9b981a50e2649c6e1075a114426d93e096332c647094c5b86720ccc62d91de98ff25445da94ef13dd2c365da8b0d18be2a6c8478b6698e7382c572d34315fa2b9262dc1a50c25314e660851d18c53126ab285150a3628a261fc51b21b1285e28a8521142d307e3628d99065130764e1851b16392fe6584851d16412e1e6498b86972b4d9c5904329853e51cc1949418972350ac1994b87987e31225c1cc631fae28fa45fc00b0e1e1a84354870b13b22d9445f894092af14844ab492da872436436886d3266613444964b19871a0deca39906b2af5264e70f90d880f311fc03c848684970eb437084510fe6345203cc45528e5002e00580791632) (ReplayFast.packedGroup 6 0x18d425e838b1a7230fc4a5422f8292263a0eac30f061a23ea0c0c1812ace146c4aa4181920e483c481415380fa12f437481808293068c03e800b099213440ea814902a608bc299957d00fa068c26484d103aa05240058153045e1b4c37688650fa2216c42e870b097a1b241c58d4b1a721b0468f828512720aac31a90d9056a0694ab3851b23fa2fb215aca0f241e21144fa42ab8e162a844d48aa70a362c32142c07d097a1ba49ea422f80161c2c25e8b6d049e2a1c1c5957d1306144c9b3830f061a26aa0a4c1d500fa134426481a30da61c2c25e800b029214ccabe86d30dd21b24539838b1a9634e43608bb91a3e2f04376885d0302278c28d888682931c2c0058a75029218d4289853b0e1243620eac07d03461b4c38584bd00161ba436486ed10b606040ea822f11563aa442f837b182a312c5a68746845f01f4369800b17b21bb442d84c903461ee481941d58dd201f425e818109a2068c0ea870b0016217c60a88ab26162e520eaca0500f9068e369800b0d92068c11781d5050a193415586ed10b621943dc87d125b623fc18782b52ace18c449b8943057f17f43a142b58da6002c376885b0e164c344b642ab845e254a0eac07d097a1ba40ea82ab050b08bc4c741d58dd207547228ef707060e5ca0d41d5845e068c03e800b12a6281436986ed10b61c2c364885f03aa243c18790d92ace255a117c00b00fa0a140a9822f099e2da2142c22f034201f2117c22f00fa12f43748285055739149238ef722064f3a142c6d300160a14376885b0d920aac1879567056a217c60d42b580fa132464142ab80160a1403e8153045e13240d1870b097a0aac4e78ea910be0dec96a90c48557068c56d428584ce002c36981a313d21bb442d86c915b6559c142885f17490a1603e84c9177908be03e822f099e1344627422f80fa134426481a3001608bc0a982670e160a145b6885f25b24c2c9b34285861e274a117c07d09a213240d186d3001608bc5dd426787163bda117c85f13c22e8c319870b169243620eac63312b1068e03e84bd0dd206040d181d5045d068e0d1898e83ab391490a81d5279d08be415807c8347068c005807d02a6133c37484bd03022da20d1c1a312a5075607690aa83471ba403e84bd030206862678bb6830314ec07893cc82a71b4c37688590f5e0c1c14d8315057e046c5aa4149aafa2eea03ec07d02922cea0a8c7130a5619ba0a4c07d133205440a4807d19b628fa0a8c00b0da61bac43287d100fa1ba417b814902a6060449d81a302a206820d1c00b0da61bac43287d10346464c9a781ad062a2e020d1ca6717622ada0d0d42b269e2b341994181801601f436986eb10ca1f440a4815315824d3c18a8b8882a7052400586d30dd621943e8885b10021ee403e86e905ee054c3268e45175e48548db91ad25b603741b9838116ca2d64291847082a701f40a481530302002c36986eb10ca1f4467182791721060603e8149060e2e220a9c07d02921ba417b8153198206b493c8b9682a7488c3e383231bad05463228d031106376a0a4cbdf00fb01f4499800b02a21bc443287d102a60524139934f1b56184a0a4c00b00fa05240a9815120f22684aca82fc82a7052403e86e905ee002c0a88153052206040d0827303aa3fea0d0ca5504f21f7490e85f314a5060600586f110ca1f445289597269d054e0a9863505f218cc2518a4a82a71c2c0058153175e191452394390bfa128c6ef8d030a3d054e385800b237e2964186943917f2173458487130a460e8c580415180fa2bea0a4c6e905ee05240a89215236e39140d14151801605440a4807d02a61bc443287d1138e36ac13c8b3e82a7002c03e814902a21bc4431877b02a6270c58481a502d3038409141538c92002c0a886f110ca1f440a4807d0dd20bdc15581c702a626e41d0833882a7069447e4151829201f438586e905ee002c364889b1376054457c86f10c62216c1548b4f15b250e4ab3919515da2bcc6fa83290ba1054603e81490dd20bdc0d08af6829301f437482f700160524378885b1002054419a8baf1c8a48548db91ad01ba0dcc1c081530e2e11c45f74153a36e0dcc378885b1022200438586c908e233f43a3415180fa2cc20a4c07d0dd20bdc005889b0de2216c57b8801175e48548db91ad15de03741b98381050a11c203ec70b0dd20bdc00586c90da61bac432885d0fa205a4531807d04ce08bc1488953030218c4487830f10da09e419c814902a6054479b8e8b1d9a032c01c8081108a03d20c0c00b0da61bac42d86c9121a249c706930d2ac20602133c07d00161b4c37588650fa20dac133822f04f2173c62d426786d618c403e8a6302d2002c36986eb10b61ee411782b50b9e27c45928266856b1ba417b849b0a661b4c37588610f4e13941c5957d206e115c6a58b390be63c5422482b5177d126e14886310da61bac43087a710b61c2c36481c705d2126c28785f31ff63db413a81a714e9143e5e6956114f1126e4d289eb04ea17cc7fd436b86d601f40b4822f00161b4c37588650fa2216c3dc8ba122ea36aa1b5c07d02d208bc3f48a6300161b4c38589ef14fa14845e78c7f0dd20bdc29984e52afa115c44c422f80fa298c37482f706d61ba4117436ba42a346c8db422f9c8a48548db91030551068e154803d28320e0c435407d94c605a400586e905ee)) (q (ReplayFast.packedGroup 6 0x9e48d74b35884a324a564cb4516fd28e69388cce82ab146c0aa47bf972628e46428ca3166a30843df8ac8965f2d2c5bf81a913a9233e4678cce958b30646678b8d14622cbc64e8ac50f7e320223dccd922da11ea59ec211150d29066708c2b167a322c5698a41180632a43df8b9896cf39145e24b658c3607724c6ccb5193a32044c69325165d170e30585c30b3e0fa25adc63b0c7230aa1b1c5930c7e210c8d682a906c20d8c35c9198916334ac96988b0959b033c2958acc8abb12542ae802494cf0f0c23f484194ce51ca0d0c1a112a51c565ad885b0a261c542e78b8326e22102413c437104d2bb67108e3688af115c2928aec96b7319c2928a4294e329c45d94b599512386c54f4b4f89ee4c5c2268c328ed3475c3b4830096171b3c3698b0a969332cc31c8ab2968b0c545904b3f96fe2754a4b8b4a88f3114c29680f108f124f6386870f127a13245b549db96ce276c2354b3b96b6148c5b34b39940a4d12591c65f0b324d52589c53d07c2521c4234769840204943b4469ba3061a6a588cc1b0c762b1a586c64716130e14a70449f812a486424f42d3874a0b4a580c98f193e1bbc62c4affa1ce302c3764af980ee0de488e4af580e2003a579c6b9075a47fa578cafd26812bbe99f848095db145c50f441197f6148c61b406d8c8214f4049806d21aa10441f092b493e70deca39499b93e6266a573cee11e42045c7ba49db93b62d9c070894295b3323c4cf80fd168127ee31d89fa959b54a49ae8478956f3cac0e1858a93bb03cc53446198b42186209cd10b02711fbe4ee8920872f0e5c3f748cf971a080c5624619892a186402b88ce88bf42bc22f850a844b3fa47ce82251d352a9e0d68bd88b672a2428e936318a516c62d985b11f9129be38991c494433a8482683ff207d15762ae8a208ceb2e145e88315164d186633684950c3e186404d867494bb29745374aa18032008c02c916d1ada1c441f64a8998ce4a0c6314a87aac608e253ed367166129e6320887904c613d245ac893040622d253ac79f0c7e3e348cc4a73a0a2401c0fd8fcc839719040e549658d962592534d06b163129562b28582932f046c7894991a832157452a495b9362265c4c88d6f12b5299e1f3847a94c71c343878b7a94ab1b0c510941894a71c343878b74949737d42978e010049291e8d38c9e947f0c2447946758b3e233c85c867494430f7c43c4a0fa696142a504c4b9078d27d685d899e93e31c9c3928d9f078210521a4c727069205ba4f7c70f171d27ae4f586390c6e2a224f5cac30c76305a4f4c84d20c627866628cad0a82323a4eec6391315273e2a08bfc896b12d41dc84ba938f4d2437649bf846e08fc32194a293733d4408b8eca927740647ee81f71f5121ae39187130e421c4402e953110d5219e433893a9353470c34e89dc934b08941614999981e26cc57049598dc248ec2f04957855a1b0ca9c493b8e22166449d49559266078c4ca493ba5264fac0124939a302209a49bc7110b32561a120c63d0d3d08be120822e926311fc39485aa925f534c1954925820642c41a849078b520cec2cb85952561226e44d81c503d9240e32f93729203077486785e0881f0cec079840e91ff1b1447ec45528e60ab2090c92b25fa048247dd5050b8a52e246dd03520620ffc74c40ff81fe182a131c2630429233e30585c300b2125245ec2f50a95226e8c68d7706a1226601e8f00911302a488748839362326a436c9970c722492435c41507d920ce010801901e91fa643582ae8fcb1c5c23892508f8f03741538ae68eef344439f41c5812a027c0e24709855a1b1424146718146025c85e909e8cdf33140d38a448cbb09743384659871617462f993568b9b339417a8cd10bfe152eab490dc8a3f46dc287cd1b055d0d4e403877d02410d3e1a987e5069d128e3bb83d2876b14cc275946508a2341c36e9331076a1fca24dc4df1c2d115e506851b18850f5e69d8e168743320c264898e870350cc61e851b14110dae6ec88890a36236a19ac3d718750ca64f48127178d0bf65878525138d0bce02b80531b950ad638793668557132ca344285a3ca482c06e8832849f17cc467424b8e2e0e62122c315227508bea279341072e50320eacc910a3628820d1c0950439060672291b705520df41c7941882a739140fa82ad0d860a7c0a4d0f3039d01f60a48999029201f42678c6302a601f42688149198214ccabe8cd082a701f42648c8902930524499814900fa133c587815300fa13442648149097a002c0c081d5045e068c127870b13820bcc57f830f071618cc12590d90d9e2c8a117c4d109921c2c25e89bf16260c3c1c58d391a962c44360851b296224c4318899283ab2bc457a81a38a6655f20c0c15300fa13440a4800b15f624bc59086c910be28649a486ed10b6270c1228b0082a701f42678153161e05260a481a30da6002c0c086ed10ca1f4449591df269d06064a981498292068c03e84cf00161b4c86b86ec8293068c385807d097a002c0a4822f02a60a140ea8181049e0aac9b385132af90aae31a8633122d0606369800b0dda216c42e81d50e1612f43649107071634e4155863526ce3e240c042ab897a34e4369800b0dda216c0ea870b0d9223ec48d891d2ace131428d8917123e4d9c1d186311c190a160a9822f0292068c369870b00fa002c48a89011a12) (ReplayFast.packedGroup 6 0x387c9848b38827351b4486946a824302041508121160a4852090c07d019e020414f86b90d7e048431e92151082353c3df81ba824301f40678081053e48544208b4d0271033e04082a1053e1b14067897921e62ad43cf81210b76280c54581d114c20f2412589b3138a26bc17489b08497002ca36899282431b0c150829f21e616ac39487250b521e7c55a86c5090a24c44ee82a728e60ee4338834f06e2094c0ad924907d9033e150829f0d861ae435f86c500fa1e7c01b8a74810304842c280cf055a335c06480150102007c2cd821b03cf29146178ad715b250940308e3c836b45ec8519157226e02546fe40cf8b0a048401082ad0196033c9e781b501ba0e0c39a81e70a2627e412583931599079e70f8b1103cd0e0e09080210b0a0ab406580cf279e06d406e8382836b037470f859b28da002c1ea85ef1ec617cc545872926ae06d41b9839921b226cc68884c116e50f562cd800b28da037470f85cd0c8a281c39a85fd13921aec83793530a260dcc1ea86eb10b620042388d1115321cfa1eac4bd07a9166e38888990d1a17cc3734585884a04860908b05055911ee2cc93cb2b1225a223cd0e7268a216c40081c4870727ac70f8a0303cf20ac36490e710b620045998747038b1c3c354846b16d104e62e789eb1221048615681c5117e0e0c66b8139038a0ab445f847b08f21b3429687132a8203749e78c6b0e6a17dc31e8cd900164b2c600802312ee1bac44d821b10c6176c3bd868f0256048209cc1c5055a22fc23d83830d9a4f3c5c7870f0b3614b4229873703ce533409c85848b3727ac9848b331671079e2cd92490a5a03cc39b8a6909ca154c32881e727050e0e2f9868d26ae0e0c66c48bf917e335c45f8b331205246e32f93cb1b02541425c85da9207387ca358b11169a240a488ce1f28d6240e1d09344917f19640e247bf920612e46c041c58dce0714156847b16091736545946d1c3e002c5018a1b21b111ee38980f305c2125423d41c5855a2c140e28af7055a1b9c07993cf0b9a1cd43df88bf140a246a45fcc15122222fa3dfc39308ea09922e6d3cf055a03cc0e28af70dce180c2e68711092a0994a548e89150517364f5930b199251ac599892d0f7e1732132c71125d1071657b82ad0dce2c1407993cf178a0e2c3cf85ab0e421c94363826520d6468410c94632232071257bc2ad15ee2c1601a80f495ef4f3c39b82ad0a6613946ba4af18bfa4d4a50dc9b3138a286c4d8486d9c1a18c44364ae195c250e2470c6d111c1075e0eb8bc5013607ba569c0531aaa2b4a574c29d225a1684a3949ed8c9a19844f692bb1ed527b63308c4713da068e0d1807a92474364367892295c34d1c15c49ed847208dc326803913d922662c988990f3d2b4e02b80530122026c7324ac98c86125402b8a86958b192c93f4a9b80163332264c4c926752a4e32285fd088528be5178a2c951f024c8254a83808e025c9c583c694ff00dc851858a94af0c3c74949a1a2c22f848b089a0949f306464e83cb199d293631c86a694830dec1a0401181be004250ec70f0612287251eca3d17e218ec54d4a3d8c7218dc5414a378996354a3d8c7470f62415a50eca1d287128ae96b8cce943b2c2c86c4a1b8f4626ba509c6d30536371a4edc43d09a22caa4e2d19706122d824d0c27514fd266e6638dc5171526664cc8a1d0a3228024ccc5270a36301239fc6c90e7e2b8440186a50da21b4c2358b04931b17cca9d4979864217cc5ab4969a0ea0852174cd4922120ba23d1d52d0f460ba228fc2f70a3d2576a9f81f092b74b3c62b483b84023942194c3870f3d0af60f194aa837706ec56d832912b60af414d883b16962cbc5aa495b83aa2bdc4ae8b20857b2b6c4ad82bd098a2ef45b78dc518f50af687388590f5e0af40f18bd324f628aa4adcbcb195e37145bf432983aa06ec4ad832915ee25764e18b1d27e22c52194c329098a25a2194d0e710b21ebc4ae832912d32ef418a8b6e8653218c3eb885b102e15043158b3f062a0ca24aecc9916ea415c5e3495b95922f2a486c29f0a5a210457847e190860e5c3cf47bf9352290448687bf0bce1f8249ec63f03e223eca3e44c189822a4a48fc1e31ce1246e4c68c9d171a049c51844c989921344262891a8993247c2648aa29223002c6068b33261650e2328c42501e611e48ea8651108212545b24265a4ca07cc13281c4917f26a45a68ac48fc330444d48a410f7e163c32a87e114ae2aec2518a8e8f7f26a43df47e184ea19543448849109620fc3f081e505d22ba2441c68d07861e7a3d3c0611cdd1a9e13a86a68eef14bc18d45bb951627e412f86c90376002c375885b10c2217440087a7117e1ddc9a28999135e26c432a858f0b76078c90e82751222293486689a0838b07141a841d1849606ec00581d1152613044cd41d1801606ec5458c0d0dd6216c42c8801102e1ebc44181d1127a256c4bc83cb12b924f650d893d1c3228f41e589fe927b317c1e58bf0910706ec00586eb10c21d2c3d3885b1002303444193451a2226bc174865526ee24444d08e19149d130631c893d267a13024a1c1e301fa3aea486cb5b151e18dc56941d183a225a44bc8943254a24320e8c1bb1436074461a8e191425074622789db09f6049c4e281d1146d286e6378c412316286a50bc63b0c7225720eaca1703a921464288adc968b))) (q (q (ReplayFast.packedGroup 6 0x844348425b8ca633fa01ec16d007a096c14090751abd068e0d18a868503099c0b6425b8c1e00f60b6803d1dee1e7c0e785910dd21aec36186b50b2e096c3268dad0501096e3268963055a147c4f6825b05da032407a8039188e4aec11e41d7976e318c62e8c6704f248720e2c8d52346350a01ec16d007a099c1c394d3131a4d240e28a0305a2133c4af890f128a075c4ce42d194062da45fa8a0d18ce075e387830b1bf5071601e816d1c8a0e3c1be834104ce0374a69898d26920e1c1b981d10dd6216c4008a03038a11c45b48bf518ba28349898c66807b1ba40b69215007a19340eb86bb0d861ad42c88b670b26165c13380c900fa258c4f682ed04b720e4a2383cd04b60a520ebc16d078654e20dac2e918b905b60b685d105a206d426584cf02da3d8c3928729097a29fc4c241b583ae25cc0b681b505a20a7415680e71056234c87981e905bd0b461c3837303ae06d414e82ad01ba25cc0b685ef05a20744a6986f110b620043f282fd23e211246b587211ec50bf6633946d14be50e4378885b0f522da46318bb7153e2fd41018ae308024e02168c16d03cf17cc34641b582da17446f8816d03ce3d8c19089790e4a06d214cc2030ba5077654f830916d105b60ee8af103ba1e7ca3681d712e607440b6829d29a64db415680dd05a22a2c14c882b06a634ac2ca8dbe85a314f43258ac52926092a14cc39728da0a642918c2d0de22a44430874b1756308c9188c2885332a2c37888610e96216c41f880108e211aca1c86ab14f629743b083f516a105b60ee879f03ae25cc0e88df104962b140b684bd06c601f2125c6c30b2a165ca0f416d83ba1e7c0eb897303a216ac392872905fa0b449ec885b0f521ee47ca871b05322a2c03e81bf069e0a9c125948302da148c02d812515220e6459d830518490e6613a869904590b46545946d28722de49a485cb05a20c245268655172d0e0e26f88e285fb07742d587250f3e075c03e936d036b06d415642d18b962b443d18a58849f137c71241dd83ae0bf414e936d055a039c0ee8383140d07760eb82fd053a0ab4073936d29a625cc1c181dd158a20ac695946b05a2093c1a9d1550437275c97f821a85a3074417e829d03ae0ab49b680e729a60e0c562897303ba20ac3728d2b097a03741b986c9108618fc13289390146028407f83271b4e0bb42548353099e0b445cf8951126a251c4a5891508de0c24a1442d1a8d6244c1cc82d107aa160c0cf91932396249a1ccc6c90e2e285c2378917124e50a448e4353a8d612f451e8a5f05a20d4c1cc819f0b060f565f48ae08733464ca9a833886a71a1c5cf934685a31b243e492ff0e8d07760eb82fd053a4db415680e70706077439083c30b4d07761b981d705fa0a7415680dd03a2534c44586f110b620044b98353072e11b4224936d01ce0e0c36382d103b90e5e37888610e96216c41f8a7116b2319a1c1ce05178907760ee8df921e507760ee8219012a455a17ec1d71be20e3c1be9419055a039c5e28a0703ce075c4b981d105fa12f41a9836391c64d248e789191af60ae452687a327ca2a2217ec1d71be2079c1c7837d28320ab406e838726920dcc4b981d10dd6216c40083531516092c2388f950e6e06d2125d3491512319c3538a9e83cf075c37493cf00fa0bdc35f836283af0bf42c8824b0dc6075c14e81e71ec50dc6399957685fb092ca6985cf03ae074417e879f15e251b41b8824f10560e5c3728ac50e861b044eb86cf21b2144c22b8aed0a9e0e621b8c2fd15e21e7c0eb824b29a607441b8864b07050e6671384b4870751b42e78cf70de22a6c42d871514750bf612594d30b9e075c1c382fd070651b44eb8a03264e086a1cbca031516275c10dc6cf04350e0e12581d705fa0e3c14e87111086164c4159075052d0bf61c3824b29a6075c0e8835305f90dc62e78a0315162a6a1a9c3c30d190bf6a3685cf14064c9ca1c424f90da133c92841d78716174412594d307162114067932728da173c0e886c903ae3aa4a7e9309287243643a389230d9e1f248c98bda83af092c14e94d307160ab407980eb108a033c993946d0b9e07449f781d70b561c9439490d92612139412741d7853a1ad45e281d7013255c489842e9961e319c3d18c62849f35d4984424b9be21ba40e88081108a093c95082bf070e4d24562879f0d7649bc376885b28da1b241258cf70e8e28ec5c182fd0f462c5a127c6e91be20204194807c829f196c3ba40818102053c174824f0015092e125842713bd0ba65888b3313ee0ad65c782b51661093e2f185590bd62c8c66a41e786421c8478082ac83a3178c346800a829f02040a781d10e1e092c5019075049e4d240f3821a84970c2418589b6843743649a285e913ad079e441932683a3280c5b48aeb13be2d7c53686d3062218ec4a284cf01c211e20ddc88300f9053e0408451084a345c1c584db01e62f1449840cf87161e7a040c0cf19ae033c0408c8f18d229144cf8ad901c2433409cc4c306a502060678081053e1b0c36287e1072e24c410d814f090a5504a7b81e6824318f432f85f7253d033e04080cf024204e40dd89ef03a2387c599822b12e24d120e8c9eb182a1cd42fb847a83770a7c0f882a1022206ec15395411996107c48f8b3083773164665898f190628cc4a18b308273020406781390d8a0a7c58c8b111666) (ReplayFast.packedGroup 6 0x4d42195c5e107721762134c3bf1aad09863928350833b0674195826104d235e2190cf110cfe3c9a17ec65f279617dca82902f279d068682285b71fa104de69d84e5034101be2cc86410a5e06ec1f08df5010a05d41088025026e01bc8c742b58a6a0e148e984e51c26449c2c59545222e1032147c5350b7d07163e9881e837701d41c4911083430f84320845310be0e145bb94f9032e158a0c3c65f030d05560dc81ba82a3054c60d815302aa05440e281a1190632dc4f791da838b02040a98ada8343054c4fb81530342508c04081c500f906860a989f70342036c0a9815102aa320c36889ef21b106860a989f702a627bc0a9815102aa320c15a8d61034250720e2c0db02a24cbc0aa81531905068631e87111a9e31620a8c1550102054c38c862f0e2e068414e815117b228cc5888c83196e1b440d484c508f505460d0829d0c6e18bc0aa815309322c446418cd50e221b440a88d4f2785068631b8155096a06840a98a33171e2cc46418cb70352131493c41a1810201f4388862f02a62e3c5988cd51b8a353c665897110764f2a0aac4b5034207141478153010201f417e94230016055456d84b128710556040807d053a054c15680dd0d920f5c519898f193e2e3c0d2815485fb2d341eb930a851f054c11581c501020684a11800b15b60c4a0e2c1a102a612620d0c4b50102054c38881c5051e0a74190912d069e0bf40d0434f8e220a74896859f06d612a4985432182a608ac14780db01022b6c4f78313959650e20d0c0db115606845198ac704e636ac4c7428f869e0a3c0a989f6851f02040a98adb2b2e27bc1909584838b1c440e28451051e0a74a1a850f05fb05042128ac8851f07140a9828f0bc60bf42ac428f82a612d4388862f0c6e02040e2828f2b2e1c64260846c851f12fc50c8d4f133507163178719096a02040a981c509b2036c372829d0a1e0ab469e8a4920ea454c378831310ca1f4419c826d001e08e401c820f01ea219c0f7828e8a1f18ec20144d9838a18ec38c84b50102054c201959709b21f2c42e8b31149241c226cc333064309b419044c1966238a465b440382a62b1a0e2c6e9096a02040a984030982071462c8c9f131e2b2ca4e8b8e838b0a74372862f28e234ac2d08599246e27ac90a8963038913060a98a3288071ba4040815305ee565c19187e9242a143c01c8403204911b60a989c3255e21943e8885b0f7218bc4e1846d25b6275225fcd4f165912d6040815317b1068e0d1896689531c445748e0883431b243e487cb03421d1a23dc2ad01ba2f9a23cc599285911be604863b156511b64fd89ac88bf14c422f43d789b20f5a22bc01706810ba614e8b42826f005409b419983320ba2215c7130eed109e2fb8b2286ff11541bf441f99de34fa200c737112d0b2e26182ca87eb146c40a43d5a23654721e6c0b117b904de04c813685d33634a7942ab8b3a531a13dc2e925f1093e0bb84be81f3062c92440818102054c07c85e30ab2002ca0e865f295903e612783cd055631cc7ca94d302a62cc460d88e711d2335465b8c59131e29245c786d31dca54b421e829b10c2218c28890c90e961f5c136826f04f603e41e98add0856067c44f876507aa03743ca86ef0a990f5615682a11b5a24921e6c081073336b46c342ab82a6093c1cc82ab29a60f5437688630fae4c2460d8a3319aa32dc4ed898e85570e6412794d302a62cc460d8a3319aa32dc62c843d2a5a218c3eb82ab034e263a144c0230681093e040815305120f3429b86e929a61a8c39b8b3118362b2c62c86d306a6148c06e87951602093c64142898bc60a24a0e43d5a6922cd470f43cda9a6054c3648b31146627dc369839919aa3b946fb885b0c422e3a1ccc0811396361a1cbcc591596478c70c43539b5a520a190c9cb001d0a2614491388103534c19080810bc6002c0a9941d0e6a041a17ec3ad237a24da040c6e901020bf47ca815316221b245638a490de221745c7870f26990bf6374835305f90d8e64190d124d50d3e374834e86430c8437480819be22b940404359aad60e721a9c6a3069f37c4040432182a6156417e8f9502a62c445638a1d171d0bf617e830582a62b2a17ec1531be2316417e8b31131e0e0c9358c830a7e03f422588e085fb1ba404042e980aa016428642a385462a42004c1090011068e01c81a285c7114c691815b141d073e0e783bf2a710b7e88f8d251a720d8466c42d1a7fe56bc17142a38c7618dc56a42818be60a8a12dc3bf0b0107463228d030d76281a0e0c1e318b906ee0e08358836b3e647da81f71fe10686350926c82db0f2412d415382da391401e8973212a07d41258a07039e0684a69898d0302054c87983bf054e238c0dd81d1036a086e26593b083a305b401e90951c8a092c0d094d303ea073c879818102a60a9c0dd898d2692281c1df88e312e62bfc42d880101ba0e1c1b981b51f2a11c20ddc8fb1f2d06860b6803d212a17cc0b6803d037607449598e450496073c50381f512e643cc14081a083af1b9436384b7059a01720d0d46d053a20ac0eb81a11a56133c4a2899d12be0c1c31b821a83a305b40dd829d055a037401e8e450496073c50381f512e6074495986f110c21d2c14e83731c8a0b446338bb717ea18dc13c86890ca6263487990df03ad0b46378885b100211c48f892ff0a46112c6958bfc8503)) (q (ReplayFast.packedGroup 6 0xbdc112835102061cdc38f84af075a12ac99c950314461bf2112cdad033e44dc05e832f008e0ab400a8225077e1d2437e88c70f4621ec0a58af30b064ce45114225a26e0ab405e8047006e0cbc1e283bb237a542c08b8699044a3e740fc8fc6844b44dc19782ad078a0eec8de80bd008e00dc19d950b022e1a646d682251f3e07e47e44699878a36b40cf8f211fa23a8482687a3054a42740a684df20a615b4511422586ae332c2da8f871ce654347e542159b5a3a5c0548215078240a4812802d07fe089476a8d5d0eae1f641dd902704830d5c1bb4225a05236b474b83c1204a0ffc01a83c50776011c8169027017a0d5c7f8868508821fe43ec922b1f310856815811d02363b54789917b111644a2102cdad040a0904112902b023a3b5487582150e0909061028241205236b405e945b1d2e3e641e09025115e0ffc3ab87d90776409c1ab922a848308146d68e971f32011c01b8035204a3b5408e902b077640a481383572a1908964cb902a842b0ef41e1902b1d2e40a48128c6d204d08161788241044a085410285e3055a0eec8de42258482081410a85e307824d5c37d86db0b5e36b40cf90fd22ae44dc1dd80950e1617742cc859d043a08dc11283510d311c2e2f190fd26ae16bc6d6819f2a0a08dc40f8699044b37fc1128fed1fd645e473e4241842a178c10286db1b5a067c37f87250e5e1cc4a838d3d020644dc8bd82410e1620ee7d187bf02360b3c77c470b83fa401c08d8f0505e244a2120c2150bc6081436d86ff1b5a1c940cf872f0e62541c69e8103226e0bc412087be842b08142fc82148dfb3f3408e8ec8842b08142d78dad1d423e9410a900b044e07dc7e882d90dfa0eec82242d9a0a20b6408d82cf1e411bf66d68ea1078241344fe903e842b067c89b8ae71dc2047482882f10fc9081610a86fd0df60bc43f2883b22ae44dc102424183f207f47d84205812a07cc04b824124322104385820510cf3e4c0fc8fb0840b08140fe8f8690833f447d281f7201520ee0cf82ad15ce20548ec81f91d92045c77e421585e208522afcfa11f3e399c7ce8c6d1f4508562af8dad0e920f3c8ab9137012a07cc10a86f5107508562af8dad0e92210433180f122ae025c43583cf0dfe0ef44158214908336b42af8749226e455c04a81f3079e1be441dc2d914e6046c77e883383f63c12415c4b70966116485f481f8e620d423a4c19f077e231c0b5455f8e9213ac3a4872f033e157c37f94650dbe1e8c1df915722f635d404b852b14a9157e3a4819f0e5e162c299855f0dea0ef440f83bf006a3c04178880f0429207e0cf872f0b1614cc2c190a121ea207a413cfa3023a3b1240fc24d10f51d260cf874929f9205676281171df118b67d08f8b1f3e399c77c8f9d0c5a37fc07d47bf8f7e3e8a008c7d9207a41041ba835700211fa6828811d1dc11f9627187a284830904a0843bf877e045c08d8ede877f3afc08e8f1e85b3414408e811b1dc20f3c790427b9eb207ec7a740ef8e4a0a4428d9243047903a622980ef077e009413d83b301d20b621cfc5f7073e1b8c48d47e1948e320a3eac6cb25ed1f4e191805c83a713940e947bf8236047477c83cf1d891e8e0888113002a44f23cac48b20391dde3ba87771229122e8098f0f09163c2228dc09f0a351dde13c8273124d19863308f091e1638fc6368f068cc3046c330477584ea09cc4a84215842a53dc37e86f90bfe0bd419191571b5a0ef41e1919f0cc60db43bb91df0ee91dde1919597267231e48218f1b1e3e390478e8c6d1e31198e29b8d748cc33d8472f8f5b18da3d722e1c90512dd146e0498294842b3774330883329ee1bf437c86f50c0217fc2fc82f5064644dc8ab8dad233e431c04a809724321b042d189bf042a170c1b6851b23be562c33a9595098e39aa28dc5cf26722d244c2851b1fde198c6ff811b1ea9146e28d89ab15460b2c54a45c3aa124f5ca2687290b851dd699c89848ecb083c11e4761aa2a160239fc15b22491cf60518df28bd305cc2f481708d53519c04f86a88e2b541493282368e173e9c0fe900c8ddf1cbc84043e9a2da0fa2354c0bf05291a9e04988c88d431c9c08181710316540234cca7721e22aca347c3c514cd1a1e45a88ee8cf717c4380467784e643ba338c67b1ef63e0c33f8f64863714f418d465b94622e3464e8a4f119e049c799462b8ca218ac7094655885e1582004c6c10d761654372941300120092328c64d260118ae360915b20d517a60c59466898314d427291d3056a3cac26085648ba71c4431f93048b9b188442445cb8b2603fa2d9c6530b6617262c985688b7f18e46d993768b770694508459b9992180c4d082910b0b19b442690228ac718ac9478d268a9b318428e8cbe8a3f1b8c9e5860929bd146e3878a6c8a231904589450fa5324cd226cd16d07dd094e55d8929034e26d207cc25301f103be077838d2a4d1316662851d18d11306320809707b63f9a25fc70f0e16250225ac52d096907660ec8a86896b114c50744b1957a147454f44a9a31e35e224cc7d506e911e6388847884771c4c2e4405380ae014c11d447b8e22489203ac07507124472236c0e721c50f5e04f80a10ced0efe39e94dc877314f4039927c86d7209c27a434f80ee190429e8cf926d247cc6ad816f041e0844065829520da45ac20a427b8a624fcc13d421b8436) (q (ReplayFast.packedGroup 6 0xe52103cfc107263ee405a8e71072a0f3402580431f7a1074053809702fa090c08091b50fea45cc21f83f307f20ffc05e8fbb1f6e081c7d74243879a3ef420e80bd1f5e090c7d684450ff21fdc8af92450eaa116c7dd835b07f2530421183d1092e3cbc27781931df5116e7de806707e60ffc86983611f6d11167de80a7012e10fc22295b107e60fe433c8fc308b63eea1e6cfc50882012c0218fbd049219fc1e6839488b74504869925d0b822a82220c0bd1f5d0efe05a8e70875f0ecc7df439581763d32113c2271f090e4e05e83bd1f350dde01f8efa867b3b1c1738fba865b05343b7944a840f0d8486983eb1f5a18141038f8485cf050c0a38f2f0196481a033c0671f090b1694c8efa857351f483942a584960b9a13bc39306ee0b1413b8203054a09cc3db427784ee0a9415882b9067a01f47ca8aed170e0cb42a6864729c509de1bb82a5058a0cf41c982770f6e080c62943938572203219ecf95054a0ae41628aed273e0b641bb880d08b61da42e487bd0ca61d2c1ca8e1b105e38ca172c72d21590a96152833d273e0ae41c9880d18a60b941bb439395da0ae47ca86410e260e4a172c2c504e62bb47ca821f0e260ae4148860504060b9439c920308b50b9636f829d05e20b947f0439391424eea19ec33d273d0dde5c2851d16d10cf619e8f9505722bb4289845b1c02191c72c8387105a0ee42cb80fb256204d49fd93f2867b17f422d42b99f2a0ae4950845a8573116c289939f0e260624719939f0a261c4c0c485b3067a0b142f5808f109621743788f6705710cf6262833d0aee17fc45e433d8a264e7c3898d510c96116a196cc5f0a3a32f218cc2f512e90b1616284b085b304d423094f8858b2bb47ca92b308b50b0e1f08130854b2c3c28e8b2684df17642ee843523f1055635f86bb0d661af41c3815484c74a8c8824253a8c208e2120c7270e4a01acaae959e84373704aa54215872651e43954205898e158a0aac5ab0e421b1a06bc6d71681004e2c187330b02467c61d8537139608142958729055e0ab485186b90d860a7c06b8013006e4b9c2d592151b0e0d0c0aa826325a2196a102c7330b0214dc61d8150839b141455440ab81560b1207dcbc50b4903de277855a81bf13fc2ad40af875e2b1a047c63926ed023636d867a806319dc5eb827514ed009e10d89f48023122c808400d801a037c6d683c5077a157c00881f7001a0ef41e280df0022023c10a8dad0062023405780f707fe009a07bcfcb20920b3c08d8f1c815f40f47e3811b059e3c62013c02b00ce1d74013878310ae40f2046c0f7212500c67e49041059e046c78d40278eae1f64120400d81be0044057808f042a36b4006903f1d424134510808d1f4a00c47e8822700ce0eec167875d208a3c843c180fb04de1102006c01103f607f406f80af04da023c10a8dad1f421a147338f9d004e3e1c1ff83bb059e3e7c31684411b4e1fe42d7800c81bf0f04008821501be07f40fd802681bf0f0c1e08011042a3e940fb8030811b07dc34c403185b23f42013c83b1f0d004604782150062004401b83c3008e02f43a4900b059e219a008c031011a44dc05e80470022412408e8edc8023037c10a808f077e0b3c37e8827039a01040138dad03f21fa41de8011000e3b6c6368ede8023047474f804b07fe00443ab8d5c81bf40f408e8ed8811b00c404782151b5a3a347ff8749200e0b3c7d8900518da40041de870a80630eec1e283c1042a023c6d680311f4a3e847338f931f3e3e7489b83ff102a3b146ae82cf0eae3e1c8af85b5011900c610a808f078a00c48269005226e3b7408b8f1d059e07e47e5403187760f141e08215011e36b4058803104a6037c89b8e8d1ffe400401583ff06ae45e41bb85af0b6a1f647d88757059e369c15288ae81bf081490a4031833e40fc822900b1d4228840188357226e012c7708ae7029a357416787730ea63f4406f873a84a7023c1778214844b1c9418c40f7859e39ca047c215040a36b40cf82f7044a0d44392872701ee0f3c04790051d1a1d241e083c5082a16b47ff808107fe3062047c215040a03dc17b819f044a0d443928dad047e0f3c39a87370e4e023c1e083c5077610540408253054a541416184af03ee399a161c2271f4a3e847cf8f9d1f0e16d48bc4253858641340fe8fa0811f085410280f705ee094c639819f044a0d443938dad02de050c8ab80950e4a08fc1e78737065a1efc849808f03ee089c3ac8a9d0ec63f348248d7f03e6413c1b6917f0679094e0cf8215040a0bdc11283510e4a36b407b823f079e1cdc38287bf21261d241138253007a26b40d38ab28e93401c08d8f048e0b085407b819f040a0bdc11283510e4a36b411f83cf0e6e0f041e283bb13e2054412982a52a0a12bc382870b9f2607e480547058e0a07ec7504705844e1a660fd8fa4895f3e1c73982271f610a966ff877f0c5903de10a820505ee067c11283510e6a1c9c3928dad020612bc1e083c50776105407b82a5055a46f48ec42a59f8e39cc7d88fcb1d923f440a6868507fe27fa07bc215040a0bdc25783c5033e08941a88dad02061cd439b80f715ce20cc08b81fb1d9d03de0cf80f7118e0a940a586990e0a07eca2a4705a00a15b480444af877e1e8c25782e905591a664e08a2713a628942f58a12895f36b40cf83bf118e052c3d18215040a) (ReplayFast.packedGroup 6 0x18bc38c8cb1034e05646fa805b0c39029e4ae800080cb231ca8a937f0a15006e29a853702a100266f88dad0012034405e8c4706fa1a343a1809707d60f041c783b70036054c0218d691dde01944d094d305d2034405e8093012a428c15683cf101e169c3928dfc80cb213466f85851d2a406c80a83f90159002600480430b52174436086bb0d861ad42cb8065242a0bdc01a91571e76042404a952110720bb2032c5ad0e4a01948ab833a80cb025404980bd017624bc1a840098036054c346804300ca00242d485ad0ba246c42cb940f2442510415b80a6801301946d6801b0e86054c3468043071e0f0406880bd0176311c31380090e4a1ca49b0858b13423fdc7c88fe1134a3a2a004c5a71d8251f400481f080cb019402380d1006a0cea032c0bd1f35006e5788a07076e0e3c1e086c3101e006c1358bc48037191400d8064818b1b3c06b40c18036007ca4640b7a8763da2056c5e71855029e42689a11ff9019e0e08b0e8087138c36e804300ce5364064824c80cf0d7439280658b5a169c1c780d101222f12031c27b1ee9010e1ae8725076e16b201cc5f505c9000600082ae8007106c1ff80028057214c01683ff0931000e056919b00c900068ab83bf00063f0405d8f4d1f7a15b420e80a7007210fc3fb8755000200ac032400180863b1c05d8f4d0002024c0a18147018900e67de83ff00723eda021cfbd00063f0405d8f4d0ada10740538029029a03047db80392752019201cc0011f7a025c1f983f923023eea000c4ef0086018c79780011ce2051c1ca40018006000436284ef00c6142c297872909e23cbc0218143012202dc7a681451d8e00e4aa09419053e0f9c0d140638002010c0a186a680870e5405a8e711f7a000c7e0841d0002029c049856d02fa019c7da80631df603047db80c70a8e1e6c3cc81b10236010a063c0031f82125c24683af1f7103061ff93a91079019e0018fc11f7a019c6bf83310881019e0018fc102fa3ef42b6841d0f2220842a4406381a63652001c06701763d340008093016a39c406080631f6e3ef405a8e7100ce000400180bb1e9a047441e8753025e031c08a867d27923bec2148f2e818f3ef405a8e7100c63edc41e87590ec602f47d780670002000c05d8f4d023a1b0c35c80a70126364c7da834b0662278c0d78e3b05a23bec055c0fd1375019e0318fb70002000c05d8f4d023a3ef4053814300ce3cbc05e80b51f5e39c46e8802d07fe20f487c87590eba1d8c3c18de11f8a02ac7da834b0662091c45c81b30bbe15bc20d8fbf07763ee2033c14300c63edc000800301763d3408e86c30d723ef405380931b2602f405a8faf1ce200b41ff883d00ce1d643ad875d0ec61eb43c18de11f8a02ac7da8331048e06cc13f843b1c760ddc0944063808602d4738800101763d340498063028603060a388c91e5d018e0638fbd018202ec7a68001000604742b780b51ce202f47d7822700c504760bd81791f6a045477d40c7816a39c4015c02b1f09030605d8f4d0006000436186b90126364c08d8e3b1df5019e00086b90d8a025410f82230181000e06380031f6e12240008fbd014e024c05a80bb00ce39c47a68fb9094212ac7df8efb0ade05e41968ec7023a1d5c3ac91510ec633d43b38f2f0286232208ecfbd107a050c0a392411e5d031e05d8f4d00ce3ee425084ab1f7e046c77d406780063edc05a8e71005a3ef41ff848910a61f7c922875502fd000e7de80030836019a060c3d51f59000e0218003097a000435c86c5012200dc06084b706be504c3a840c180021ae436282d701a612ac9f04003872a3ed40cf80bd006e0d2c001804387823efa001c0bd1f5e0cc4123817b016a39c4025848900023ef404980910ade000c08e811b1d8e3bec25591291f72504c021835506b1000e025887f111100060008fbf040e3ef40538093016a02ec7388f4d0ade03047db83ff0006050c0a681471d8e3cbc173813b1f7613bc20c81c52371000e05a8e711f7a03047db83ff00063ee40008fbf01763d342b780bd1f5e029c41e875d0f06111c34283bd1f8503060018067876e3ee2001c0b51ce2012c05d8f4d017a3ebc0008fbf040e3ef4053809100ce3edc01b800307e60fe47dd836122ee53eca8d81cd09de3cbc0a38177048604b406080c704ca3bec25695ae8487106c021856f0f0e1e140978783113e1e4470182710365000e7de841b01763d3405a8e7100023efc103809310ae1fe43fb915f248a1d546ae8ec702fe000c1ce8489091e0b120bfc0b51ce202ec7a68d5d1d8e029c04980650486050c0a384ef018b04ec797406781763d3405a8e711f7a029c1ff802d10ae1fe43fb915f0fb21d54a6283752976019477d84651d8e050c8504001840e0eec7dc80b51ce20f047db8fbd07fe02f47d780011f8a37843fb875500cd00060218fbd08360ffc0628fb5014e000492d93c90ace122421f909b10a5031605d8f4d017a3ebc0258da50ea6019a000cfbd07fe0d5c20d804309de031479785051f7642642448000818b00b47de83ff01763d3405e8faf014e051c2ef824f0ee6091c06080c508ca3ed476380ab1609000605d8f4d1f7a106c053809306da4f242b384ef087e1fdc89f92450eaa090c2108d5d00023eec763850505ce40e4797817f0259090e05380931aba0194210833c840f081c7e08fbd0ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1414955945d0e7e3644397805d2ae64b2c95585371a6a362c90d91ed0426028c1f182150439084e965804b07d60dbc96288ed0382235c1098d831c95084e025848d092e13ac75541c19cf63ae42db8eac837b4a8c95c8e0e80bb0144025804f0e26346402e8d010382343a02ecd1904121c4c03b9115037a511c10e805d01460fb20decd191b5201440278d2d1b621ff48328db680771cbc028804b009e00ec68c911b1a0236c488a90652249046614f82ac81cb14dc0ae95088077084c29b872f09d60914072803b023205742c541198a6e05cc0de80d081cb43f4122824f11da13ac109936f1a5214dc2b381430096013c5d68171000e231c07281191d0a186c31395ab259639e475b85b71d550466025804f049239fc721861b0c4e046473a81e310f9092623388d081cb01440258ea31d62391c08c80e4848b13ac1098d290a6e1cbc9eb8d850c8206f40688dad02e210341888ce884271cbc275866283834ae4126413d827a34620bcc8f70e620bd418c88a105ca23b406388a2821b0c1c122410980ae016404d809d10d100fe81d8f171d323fec7b6903111b640d401f8179049248fa05bc2f7038e34f47b6407b864602da00ec10d071a0dec6f8940d1be226f4086838d06f6217ca39801d0c862cf200ec9bd09b6217c0848451003a0704109807b012644a4138828705ee1b741da9388850f26f442f8151021a0e2c26d87e319ad09c64de84db04e1084e00e81c102122cd421289bd021a0e2c26d885f08a209c499183b70e2a05449f086dd05ee337c6c386030cda293c7ea410da4d21c9c26d8d391d5204242288355050e0d5c36e8adf1b6a109428d810d04250d5e08492690e5229941438e6105ee070626d80f303820aa2143c35514ca0a1c8ab4355a4d21ca44c1885f139608fa109c2f70dba4e22106c0230c8616841088358821326f4084418583d2084a084c10929a6136c42f829d06aa11440a8818508fe49341bd888b041a44b41ab83750b3a2b4a106c6e50e421c4c0d18a872646083402e9481059a2a5a1abc8a106aa217c1b0829d0dca1144896835f0c9219b4426860319920d5c24d81c7022a3e0a1abc4d9149e41720c2c10910be0d5437284510e521c8c1ad410989b6217c1b0829d06aa1b942288d0706ae29940c293c50e521c8c1c681091cc24ebc1af437588a204242e3435b86b6068a1b0c29d055a0a741b0912d0c9a398443a43618e4655f21afc5a306b7005c0ec43598c163bd4303435786f629921aad2110e221144a1a859f0b42190c73094728213042437283c1076e53621a6c5f30011084e37083ad002e088c10989590bee35a21a5ce1d191d0cf64c385e713150cee724848f1d590cd62ff8d32865b541493282388623008429e83dd1b5a498217dcdad047d0ba60638b3085cf416c82f85b71fb50b96618926506990b8e0a983a085af30e42918bfc85a33124606800b282a523c31a943906220b265148a150a82287a162cc552aae315a072c46701ca135c3cb876c815724140d380aa8573541411b417786121c3c0bb42b7863217c4a9e42af84f209cc55c428d8e1e0c1c409428b88a21fca142c30723950a0614082851e9607f47a8428583f207dc7b242819e7e3cf40fd8f4884a7164c12985ca84ff131c8d441658e52059213dc0db0dd909c6229910105bd09ae18387b084c717f484a424f89ce43a2060c4e5248d005600a80c0849b1c4c13142478b8a0ae2121c6430ec9089e1c5862a844b0f0c8a740d398ea1a8a03fc0d300fd088e2ce9396823b1b3c08e4215803a115a059c6690165084e2ce8900840f14b417141f18e6e4e0a0e8c4cf164907162f384a283830a7485541b38bde0a020d8c5990c3100b63238334800700b400141afa7361c9c546417f8be23b0a0bec58f1bd902b640088170159041e39685f5020d05de31c875e81930e1442f8e1309ca032411284532636445c8b1414792ba031a0a2c5f12a7504ee6d1823c825b0e1c95f41298e8a43846568c8f185e37ac67240bf817e13a44cf411198e6054205fc153131d010e2ff8042802719141b8801280ff0b240884013825a19142fe801309d62a4c03f83670516455c90a407f8c8a17f4549929f0c1e01fc2f7887280ff37c455a91bb02a602fc094812d0bfa2a4c39991250c8a004c275828d22ae01fc0038a4515ae0184617412d825a04ec30790fb0bde0f5a09dc6450e66183c2f785550bfa4702097c5fd001104b632285fd253d04a629a86450e66055439540138e66004c34a40bf817e17ec399864509d634ca08ec6d5191d02fe54988bb068602fc3228733242a44d41b881d1273a070c4388191023a15f417d8155042904763078645187651dc0d140b9817251d208acbe5198a06a452240d786161d02064c4e51a761302063c1e3000101ce16c83e10c8247ec098851100e612542ae821302e9016e31c8ac70c6e306c62c805b15961c5c33c80c710b6200440b80ad0c6233441618c9e815b1134142405b8cf2016c62c8acb018e216c400898f1466386464f405b931e316433c8717099e02b4063885b100211ac352805a818f5074378405b899e439c42d88010e2e016c1b98471015b0384519405b8896133c33c805b01c2432c517405ba1ce14bc38986310c5e1c648658a2d18fa457402d8aaf17aa06945a2405b8c6228b442d878b0e2e) (ReplayFast.packedGroup 6 0x6b45ff87c90146031c62481c71aca359c38e40c785e22c7c0438c97035a18e40638c4304ee1b2c1468b7c818f13a487440a39b7a36ec7ab8747038e46fc13b408784e6028c043870681470c3413982f1163e43f46528f7d16f9021e8428087194a17c464f4087911631c44bd8b1f01fa031c0438f0281432f2408384a521fa13a44bd8c0d194e325c13b8c430c6a4df2044c2b1011632b418c808903c63292045c153193d022617a8319014d021e089809f09f9020e9b681c280d353dc27182f680bb078c499405184ce25cc0288dd90722224c446884311ba232c34388b280a30e2c4b98267045e03cc52d80eb00a22f14229845108ea11cc3cf8f890cb2358c2d5866d109a26643928d75159e298c4f0855b20c23eac75c8e11099208a409440518716384c07980eb178a0144034805d13c101a61c5852d01d601a2028c38b01d6014429680698d1e103a028c0f3178a0e2c028805d89b624c2028ca5b0716384c2ad8973192a298c1338659019e2114567866d109a38444d48128809f10f431b879f0d1a0dcc2f1840502da230a026c6491aae04c416d869480971b2c4274049861216fa020c04103fd00ee318935a800f064c90d821d1c46007ca2882ec800b00140a988e8800b05e44608005000e2252002c005061e0134025804f04e600ec024822d0e2e055c3c787cf232500ee01d8004809312443e69192800b00144474007800e00140bc804d00a2012c46f888f11820c3c02e88d1089a012202ec005111e05e4460830f000e237c02680510096007446c844f00930fd401dc1a51109001e45b8005111e23dc002813d0092001c29688e50e5e139c377847b05bd001e02488f711ca234427088d9000e1eec40190cd1109001e47b8007009a475c01d4049800e0134025878911ee00ee45088a2800f05e4460400591ee05e401d8005114222dc44a88c122aa0134451831506061ee43e4934e800b028402e810f1c0e012c028804f1d06001474e883919e50016028810f009601740038eb500d2012470381931c8e03947598d0b1a1a001404580870112013409984890c52230445b88df119a4c3c468815d062a0c1c22681051fb241f40a740078142012402e810f1c0e064c072805100963acc0ca8e9d01461b7400384bb08ba51ec7318eaf0ada2392003c48900a2012c70381931c8e3acc0278e831a1e020c4128d3502c6057c0038e63022e3abc2b688808107020c0458051009616bc2ea82511ced028e02e804b00a2043c70380490326391c0728eb304262362050c04900ba043c70380e500a2012c0278e8301460284707801f043a190c0258051009e3a0c0518e070142383c00f821d01b235c40c98e471d66343c09a84350c3e3a9c36384970dba236209ace07032601440258eb309ea04cc27190a6821f0394024805d009604d405180a1086210b419381c1032e06f46b892330e220f6c31186c7021e1b7c36d819b11d904d609a81c18096017402780e51d0e35f46808049026601a4087413581ca012402e804b1a0a04d436e86df0db623b44a4819ba0ce04cc0e04135809204d465081971ae248cc0de87111c55065e02e804d0096395c46088b7062a228c1788e54826b01249518711026a1c449c9834e826b0394024805d0096510c25c9181026a064c08788d90266344c7248ead1d4a0cec24988e500a223140ae88290ae2230446688b711be0c1c1fe87b4826b0394024805d009a012c72e929702672364472854111bd0396024805d216a039405081970322066c70393d10ab6138c77140e58092017432a90b500a2012c6878e071c1e35c48bf801f0d8e15840258051009e3a0c0518437086620dc47689d103de39da024c04900d34acc47440498e2614c469a805d11ca012447a88cd009a012c21e8e5a80931c4c2988d3511ca039402888e5042a01740258133009e3a0c6508e9d026a398c0ad81f7009201a209ac8e511820cc40cf805d026a085638985311a6a461c03480e4826b14c40b98051009644dc74740498a0a01240258051009e0174741820f0462155a034c1f70c86017402480690eca211a034c1f7282e0f9c298805d0c8604d4024823d0422009410a85e900d10856a0b83e7009204d4076802483ef07dc1b68643026a0174024821527f20f9c11e8211004a00d4118c531048211ea10ac05d026614c4028804b0a0e3acc46c850f00a2012c7238213892e123475383bb1d6107de38985311a6a0174321823f04860a520aec8df230a43840268051009e13ec45b88c10d5e5002087c19309721b748f784bb07d2028491940e5919a23d447880510096101c3f887a5230a18dc026804f0c2e22dc46086ad280101760358071008d00ee0268051009e00ec6c8805d1a5207dc119810f1e6613ac072410f9b22017439795730a6e084c6c8872f00ba55cc9658d29046647b4026804f1a6e057428285530a9e043c7768f31009e01342758f35091e235a0aecd9100ba01c46948049042a06dc175815d0512117a10ac72f224907de3978d9100ba55cc29b804b009e07dc6be914525963a0410a85070a0a4aac743945d1c7a125c46c4215a28a1cbc109d379250107de02580510426364402e8d291cd208c4747804b00a207dc90d8e768427364402e8d290462013402582131ca6393490d81f71c9d084e6c8872f00ba55cc96581bd0a0e)) (q (ReplayFast.packedGroup 6 0x1c42f8009010e1f8466b943110b6218c40b87d7196e14543f5932b0ae5002600d81371a7613941c28d23000e217c0118009161a17dc01b803d1a3a0d9c01940098012006c9508cd6801304dc00d92a100124c7c69d84e5004612f4003800b2846011438d803f146501160059423263e32dc2908a32807f479c53e403d9a8612d201bc0f9040d008e1c28818803704dc29c801b00462c3408b86028047006c69d802307b213941c28d23000e217c01b80f1007a014201bc603006e4924078842b27fa00ca01bc16102b610ac019c07d05ee01ea011c539189a4aa4301401b9b5a34ec2728453070a348c38980070a72217c07880f301d61b9c00d864f0e5604ec525401b870a348c0798dd901d603ec07880071a7613945868cc9016e1c4c229885f0dce532c3368539017e01948cf917b218627c4584893b096a0d44542812b14a22a9407e83210c1900567a38f2909e63d12003c0070013193c00d400780460e1400490cb002a25ac2298d231bb21c4c14e884518e6534c07980eb038e34f42e386031992166c0038f6c80470024586838521960054691885f18e634748b284b48013228401b8033002a0e1429c8dad081a01141f880230032011c04a821710be0e146d6840d07e200640238a8f06fe02fc6cc90eb233e037429c84550d1e430c95690c1022e2c2458680cf199204ac01f800913d1011604b8047006a4d0201bc033006e00d46d68047161a35a201bc3850a72121435b86bd0d8a4e346d681148067190400dcdad161100566d780c8801304a4431877b10be1904171838502fe001e17781d7000e36b458487250c96193c15a80091a7631cc69e80e480132c243278725056a192c17781d7000e04a4431877b078a02fc00480dd024631cc69e400981b6348c90b855b1a7a0b447c04007800e00240a980150c82054c6d68b091491005625e8151001f43a452440099be236b4177829d0012001c01984bd0dd2006c00a81d302a2024c02280bb017a05bc2c18cb9001e485406580370a0a140c2e3849e806f36b40af40159b5a0bbc0e5864107121d3485483c3076e034486183e1012a003c0d49215002a45ac0d880f5044601b407f4009800e00cc25e863d1b5a00243998d030036054453f84148013054c6d68a05149226f45868150800f0b8c01b8451000e0b8c0048aca806f001c1718009006600dc1d283ad076e075ca1a8dad01b6168c0c281db218604ac11b93e6806f37c400382e3001200cc25e8015006e06ac0c283c706ca168c0ed90c31b5a036c0958237008e0bbc8c1857b00622afc561921d1581061600b80190b45001e17184bd0dd20ef41e18015000e054c0d08603030a075e42f898302a106866f886c3041648ea0c2c4bd1b5a0f0c37485f7004e423439981d3017602f4a4a869a800f0b8c25e8033077a00dc36280150dca36b40d0822503a6024404a8097008a02ec05e8297000e024c259882b0d8a1ba40a98151030a5244301400785c6116437282cf02a2468400382191ba208fa0e9c6e922ae020490a41a185c612f401b84590d8a1b948b78097056500de3728e310d8d00ce25e86bd0d661aec35f82e300660ef488681d7096e10bc6d682cd10d500ce17184bd0d7a1c4435d86bf0e2600cc1db910d0a12075a019c033214636b43918721082a1c8c389871102a206840af927502dd00ce39187211bce00dc019841502a1070e9a78ac68383022c598419b8c7e091c0cd41bd801a3da206cd1f30a7a11ec8d68345069d03363718479019a03640b841a9a146458c02341a1a64628220aec73702b9032606481d281172f640458dc5171d022e158807d0342178c6658a3302a250742cc82b11b024f2c32f949b07c232dc04581a91346320ca8293e283431b4c15886ed10ca1f440d08adb16c5068636982b10dda216c3dc807d199609e466a93cb04020c045c7419baa0a553a0cbc10b12b501365888746805b01dc389871f0e220134134802c832b0df41fd41938a62193c03b83dd06f2104a0bfc19f0245016631286092401015e02b805910f105e637494ff058a17942658cb282db248431a898882c714dc23d415f82de451c0b9415d9e5607c20a7c9c314a230744434115870a1032051c0a30bf622f205cc14f1fa5028e0bf80b9014617ec972868d10e502e62fd86450e5a1a7a051c5fd0c9a169c39685fd0c9a164c2c880a3022a391415285ad0172385208ac72d0bfa164c05186bb0bfa19342d691eb0812385203dc11500f5055e09489c6817302e451a41558bfa0d9a0a7c5b10341051629a81551dad04d6151863b026904f6094885b0d9251ac3a3412981b61bc409482e282670a7405088fc825304cc0948e0901e2217c0a841358c7230b2094c129026a0d3465b413581b61bc4268898f069a04a606d86f104f61b3c094413381b60c143784129997613444ca41178c9651ba002c00509a50406002810082270014a57410f800a227a082d17504ea09e454040e585a2156c7bf40cf8dc651fc0f585d6818f52140f740a3a3c21914953905905061a5a044c095012e452a043c08b195a22840518b1f0112022c6568087193d028e58f8ca512f602245e4808b195a2df418a830720ae1ecc3e5913b19564e646388961192e004c64f40a183d208448d04087828a2ac40508bc9043e0a446558087192e18e4186827312f6) (q (ReplayFast.packedGroup 6 0x4ac09b410f82a6002c388800f0b321b8c3639575022501b60059575001e166437187110d8e054c036810f022704cc4b8406d8016054caba85990dc61c44363813300da208a087c00b2aea166437187110d8e04a442d880102a604cc44582ad0f8e3162050cadb2872016c66a407d8016003c2cc86e30e221b1c224812902a601f408782770216044c036c5990dc61c4436384612aea0284036823a8227218c3eb885b102e021c3f084f70792360465b8c1b20ee3352087d5750b321b8c38881330d8d02de3f084f680fb002c00781532aea190c2cc86e30e221b1c224812910c61f5c42d88170dd2028409994d3026e09dc08580870fc213dc1e48d81277632dc5ec94971465003e00585990dc61c4436381532b0e34ac007805700fa028414b807529a64db452491a4813f166402b8095013e083c254407d80161c442cc95871a56021c0a98a53001e01f4005864101b6054c3888cb718b22b1c28b83f702422f645658cd5061a016ca1c407d810e04a442d880102a631647bb80dd0ace002c320812910ca1f440a987110dd2535c21393bb17b233542e78e391465003e00585990e22561c0a9800f00fa109c0578c5918362b1c51b8cd4815f054c65b407d80161664695871100f9003e00585991a561c44007807daaea083414b806da6da0542007c00b0e221664ac38d2b02a6208c09089eb027a003c1c18b32801f002c38881530b32561c6958121104627ac6c7813c8017054c087806d001e2ccc005807d015e508c18940af801e444a03ec0af00db003c0058a33021e316403682e319061b44375885b100243344c7406d801e043c036807d0252216c4008c591466263c5658e19010e260483a829d116101f60878c59001e01b4519800b00fa2cc439b86d3131e2b2c375885b100238640438da1016d043e007811680db3344005806d196e28cc4c78c07034e1344378885b10c61f5c65b8a330d92007400387e11836559c56e8adb01a7105c66a406d801600f665b8c59146600de4c7802d89961bc4431877b0047069c0b4400f821e00b40078cd119aa008c598952d10b6205c0678cb700da021c01e8c59000e007460d8037190500f6598952d10b602b401e406d91d600f429880f30c9e01dc0368891047d008ea69810e801f2e3c5638309263e508c00580d32846002c007943900464c1a069c98f0dd206fc39b80d329a62b2c62c8b3114fa1bc4369866510b21dc44048362821f00b400586c900fa0ac4094885b10c221943d487a10e961f4408a931f006201046688ac717b2070c66a898f011e41a41869193272a095432b803b04fa05ec089810f0f06474421f8299063d045601681150c9e0bcc003807d053a4db403b812910ca1f4442d880119a22f6466a8acb18b214a466586e31aae04c41b9920b010e2e3c389940b050a48f40cf850727a104560168c7300fa04a442d86c919a22f6466a866519d600ea016cb8f005a0204016814f037e05b404381610252216c40b88010a6e4f6c42a84bd0a7e13e463a8c58805b05b40b0814f022a488c094885b28461b2401680f91046060c3a3830717b104560438d8f02de02bc003811518b105be094885d0d92305407c920f022a2faa0b6c14f01f2053c38983a306e218bc91181610252216ca1186c929a6363c332874682c301f40b08087085602020b0c14f0a6e1ba403e8b31037e0e0c351926b131e320c6b98c58829f053c65b8161000e01dc8c4853d1b0e4eac06e807d06e604a442d8801251231620b0c081171e01f49838bd90252216ca1186c9060e060c3a3400f897a003a0a7c14f00fa1cd40b0862f182a0be40b690e52122001c36980870d7e4eb48a64161829e508c0058c7304ee1a4c53e414f8252216c0b08c75000e363c0a7416182c204a442d94230d9209dc3a394d31b1d058609488650fa205b40af94d30ccd057e65b815b835a464c563414fa8461b2460a93070e8d051e29f8781010d024e89b82fa8113024c04441418326084416c80248213260404340d98c9e042406c9074827714d41ef9488826f06ec6b6412b84221352056c515099602b2091c9eb0279045e0038150822b13bc28b813c81ff001c08840fb85ee06d207cc4e521d103d613b934502f24362079c721250e1c446d6914312cd039639187210e22259c104816e819f36b4a4180352186011c935912b22e202541778610819713ac3f140c98562051c66f40bf90ee379205bd4710a9e337446382d280f7038486684c325dd01b60c991ac80cb05041a0404582ea021a01fc42b010d00f6302808100f900de04387e11bd500ce9598cd68047001c13b4009a1fa321a003c00909d21f8c0118d85000e217c6a080f112d6107c87b80330fc20c8c0e3803723be184cac581a7098e3dfa01bc1c7006d00ce19181c7170a19d40198037a9fa3dca019c087280a0b24093800d1e59008e0048d4101e213a43f1896b0a72217c2ad93c90e5e2ada00dc6d90fd9002600380230066006c0048087070a14e442f8e1f006e211450281d50fc2439c42d8817007a193c20583c9262e320a01ece1f140a439c42c880910ba216c66a81d50d92021c3868b33029e1d1c64187ef26d62d2201bcdad161900ce0288cd68047008c392864f0c820ad2011c3851c261b1435e800707ee4f3a00dc0070d4625cc29c838501e212142248487097a) (ReplayFast.packedGroup 6 0x3c0058711199633545988b8f0c7a37141848bd91ece1cd418d885b113a00da017c40302a627bc016800f2692007400586791bee216c42c87af0c7231cc6658b31171e415c1848bd901ea1dac01b402d801600b4307801d005a002c31e87111a0600bc29e879d025221943e88bd902be263a01bc6c90cca0132017d4d31b1e27bc005802d0c7a03fc09488650fa2216c00e87110d92340c13b874708de566c017863b02b629da017c15f174900b6a698153005a03fc6c78665014100b60a9800f0dd2180c07f812910ca1f4443087a101b600740a1800b0e220fcc320909129a6363c1488031277601042b39019005a25c480f857f0af23d9481080b1083a10fc3fa87fb02021d8c6bf8333062e2e3a016c00b0c820074374871101fe054c007860329a64eec018829101b6137c565901e803b05440058711005a0e8c003801d01b6054c01e402d82a60074007800b000e1904094885b01b6316466a8a331996263c02d86cf251a00b40e88087196e4fa456d401d82a6003c9a4800b0e2200bc3218b3114661564045898f006e32dc0ab84d1034e301c43187d7005a3164003801d18361f8456e80d2806f263c9f48d4d072e021a017c151000e00bc0078cb71466156401b8c58805f002c374802f05ee1dac0a8402f801e002c38886e902a21dac1d1808b17b20a4430187dd1659003e02b8151001e00bc03582a10d721b1402c83ad09be4f82035c057001e1ba404093ce80b3054c005800f005e048458380f912e2016401780f902a6015c332402f82a600bc02b800b001e01ac21389eb075a1ba4040815113de31cc9e78277237a363c2f18a7c80d7015c088815300ae003c374819704ee2c1c005808105fa016602b8081005e054c4f589ef1b1e4d1202bc02f02a6003c00586e9000e01ac02b81972862216c43088170e9601b404286531b020162036c27707920f8404387e1169d015e0a9800f00161904388805707ee565a02bc53502a6003c00581210166190401785990e221ba402b860b00da335403780731c6a0c8c3a891230e6e161a039c401052101be1fb82f680db00bc005859900ae3e3c007812100d602cc0ce806f0ac9015e00580b30c82166402b866b00da0f848fd80730aa602d40524073801616640368175001e048432083e123f6366c01786090cd614d4374850d00ea448407d406d8016054c0078121005e1ba4039807506460a4403640758a6a166402b873719f6161c0dc918e80e7002c007812100d600bc2cc819d21f601be149800b02a6003c090802f0dd21dac036c03105ee3fc2035c153001e002c05986410b32015c01786e90dc20eb49b9866b00d614d426f815d03820ee44c893ce80d7054c0038a490016190401786e102a6003c1d693730ca6109ca1888610e960166a0e8074805f054c007800b0e220164035800705fe01b403e8b8f166232dc62c952d10b6205c017806f010e02b49968127146501beaba807300dd00be40b880109960fcc302853f0f02021c2a180ad24163ddc519802f024e2ab203ec15300b2002c0c38cd480db054c005800f00b201ac003871105fe1ba40cb943100fa09dc65b885b102e01b40438b4f079204c45c78c83296a28ca036d57500d901f60a9800b00b201ac38882ff2aea1f84036c2c300dd01ae040805980da01640058153001e0e7c106808900fa565c0358b070c86166427a84b90bb6178c37688650fa233545c78bd9021a2cc2044c5992a0a07b4335925880fb054c007959700161664960806b8ca601aa036c059001e0c8c0a9959700161c443748007038255cc03b806d0e724f2c32f85f7084e0c74a8285db0fc20ecc0cb855b209d01b603b809f2aea190c0908089052a08fa02cc00b2aea166402c817503760504037405982a6003cacb800b00b2194c32f806b99aa2e3c5ec941d1dca0c1c16e405982a6003c00595750c86166486f925909ea0804107950507ce0f9402c86b70d9a1b8403685db00d60484598808b01d2042c83f8b8e80d7003c0a980590d6e070400585990c8613d41f283e724b2083c86f95750dd201aa036d5970dd2178c2fb86ed10ca1f44036806b8a6229bc39c8b470ad6029403594a480b3002c2cc864309ea0f941f3800f24b2541410781532b2e55d438885d90bc20cac2f185f7075a2c1c37688650fa20164295806d168e160c28081cd0b7a17b4a0c406d81162f6456d913b16590166374873914de0542007c29d00da054c007805900fa023c50280af18362b1c6a98cd4814327ac094885b0d9227bc3a3408fa9a6054c03e806d00b2002c2cc86e313d604a442d86c913de363c3a3808f01f21992047c08f05c208aa047c8ab169a048a03ec06d001617dc28f4059801e002c2cc86e30e221b1c224812910b6205c0a9800700b2197c6c081211f1e0f2413b808e80b3001c005864100da003c2cc86e30e221b1c09488610e96036c0a980a1027601f42cc8d791f1e4b8423180d500b102860a9806d025221843a580db00161664050807d0ad102860038277001601b400785990dc61c4436384490252216c40b8153010e4b843f084f7079229e2047c0b7010d01f63298075958e023c66a406d80da001c087800b00fa01b400781530e220bfc14785352aea190c2cc86e30d8e036c09d80750226118c0668a5307020282066d5750b321c4403b80cc8227)))) (q (q (ReplayFast.packedGroup 6 0x1ac036806110164dac02b406188961b2c4008793239a16341b98d1f01b500fe01f803301b2133428e839901a2013400e8057016601b42268a3e807f00cc01f85f701b20bbc0d38061075a01b48de881d022e032c06d4061805a01ec035403f81a600cc059803f05de031406c86cb009a00b4036829b00ae11346f487ff0d62163c0744057822e04ac0c480da807f00cc1cc80d9099a147405081a7003a01b440e803f00de01840ac878d100611c406d837315e10116079833f068e0d14067403b9b5a04b2019c0d700e60164019804d007601d2020c127010100ee06880b3261a1f2413c80c88067035c068804100ae00cc02c806f011201b403a8045003a148c3658085007a00ec3e491fd033e023c3ea87ab03ca034c371801d01b606cc06c871d00b5022644180da808b01d403680b3060e1f543a5808b015e011434480b10112036a058c0ad014b263406d408983ea1a442c98211029100ce06b805701a2029401e80b701a602b4336803301620a440668dd30112179c1e49266816f4a8406d40a58652036a044c64b18ee4eea02bc0d700e50106036804100e901162f1909501b50106016804502020a6c1838277014a035c06c82f70082022402b8517016d010606c827701ae148c28c804104f202de00580bf021202da080c323014a035c06882f71baa02bcaa540458646029406b80d1008a00cc05882910435011606b8277008a193c17982f715f246b2022c0d70162016400e8517022a4e443db80d3007a08042cc804481af040406d82bf0c1e192406b41018202007402680590d9601d413980d100da55bc08ec05b0027004c06d410181b6022c32285fd156a063206bc5fd23c2098c0d1895681a3035c068806f00e618cc074c0db0c1e00f206bc0db057e01cc068c63700de036c31883290079033e130823e81970484402409f875a46f2028c051013b043c06d40518dba1374028809d05160edc9988727077a2a3204ec4dd035e0f0c68a40259cc207640124051813a107c028809d9142036a042c30d00e9020628b908a80fb01cc21e805a80af020413c8084806f242c4bf8a57129d008606d864d020202740a28e61044e008411c8201019600dc3cf8cff06fa411a01bc0db0c9a04040a280cf018200dc069803d0b1e1c3407d864d019602b404f861500fa022402b87ab0d96035a010c0db0c9a39841138101013a033c07d814501a603041368021006e197404f80ad010201f404480570bce1a2436585cc8043036c3268101013a008204fc03d027602b41e58ee720ea068a04ec0d101a6053c01e858f013a036c11381450a7e1554098809f015a03a2068c0d3029e00f42c7809701b605143268737015a19b40a886bb0b2a2abc091813708720e6c1d4811d01a216b42f185b9106a20fc0be806e82a31934a9c85ab1c5e096c1be8439026e048a0a7c09701b6051432680cf0e6e11ec2c9814f0b56073c51a8583274a0d0c0c0414f885e0daa010c0db028a032c67f9047004200640ca40cb8c9a19b441282528183030406580590196053c06c80e10099053e06e83528183037406041438e224b2c3e9414193e60ab209fc00f0252120209ec5e31992533c36f8b290bce2cb209dc4ef07d904de27783ee826713bc09f40878a16021a098c551010d04ae2988086825314b404341238a56021a090c459010d045e3898086822b0c1c7be4037873200da089c19b1279044605182b6821f107c028410d8d7e063a085c36f154104069f4808681ff420c100820301b652e401e40fb81fe001c07d40ff809a149c03740fb809a149402c40f5864603d433a958b0a821e5207ad0031e7213cc80440ed9eca3bc47a585b5190d03a640d806e819336ac06c400b80160322019c00b0065039e005866e81b7002c66b40518016014206cc00b133d0356005834a81a7002c66f40cd8016166a05bc00b082102d60058ad88167002c77540b180162682057c00b1cd902b6005884c814b002ca1d40a180161a7204fc00b278d023e005935e8117002c47c408980162fca042c00b175102060058c2a80fb002c500407580162f92039c00b19cd01be0058c2e80db002c5ce406b8016323a02dc00b198901660058c6880af002c5ae404d80162912020c00b18c900f60058ce4806f002c01b8145147100de0058a2b02aa309a017c00b06e6335c328824b029100b60058b40803b002c56b400f88a6021a005c153006e0074016800b001e332c7b3885b01fe316401780ad0586021a017c03701fe3164265856704ee003c6658f6710b62004475801d005a002c32187110dd200bc06e80ed01ce351c235849519061124a1a832d05d2020417b402f8dd248544c7800f19963d9c42c87af0d9e15645c7802f005a002c32186e90e6a535c301832d16620ba40f1829b068e26e41604037803a32dc07c801d001e332c01b88590f5e2e3c0168cb7019e2f6482b8b31053a4db443287d100161c449118cd5050a067c18386cf13de016c56593450cca2be406c846d1ab500de016801d001e002c3888f6702ae32bc9118cd2805f0074016800b02c632dc017801d005a002c3218a6f010e058c388889d04ee55cc4f7800f0d92332c5c78c1b17b231647b383070996216c431874710021f5c90583fd0aea2a9c4c7402f805a002c388801d2ae60202016c02f0806054c4f7802d003a) (ReplayFast.packedGroup 6 0x1608380048147028c002416d80823722034c04100d105a602085e88223044400240ab808202aa0b1c0410fa5058697a800482bf01043bb404380860012077c04101dd00c6020803082bb0104354415b8fca00120acc0410e79055e377800482ab01043ba41538082146a0a8c0410d41053e02085c282930104179414780824fda0a2c0410ce904ee020958a8273010455b413780823f92098c04122a904be0208612825b0104acb412980822cda093c04123bd048e020959482430104678411d8392001208bc0411149044e6c8800482130104a80410580822412080d4cf000903fea32800481f701048c840f5a76a0012079d2e7000903a687e800481cf4c8400240dba732001206ccced0009035e94a800481ab0d7400240d3894a0012068d0b30009033e2758004819b138c00240cb8dfe0012064c6f90009031e3978004818b1bdc00240c18de6001205fc6db000902de3968004816b180400240b380822eaa058c041137502be02089e6815b01045a940a78082229a052c041178502860208bb6813f01045d3409d80820c8a047c0411795023602081c6811701044a640898082254a043c5f1000902162fc80048107010414840818bfe001203ec04114ed01ee0208afa80ef01045f1407580822f62039c04117bd01be0208bda80db01045e8406b8df60012033c4e70009019687f80c680c30104082405f808234f202dd57302e61cac038823480b3179c004c00528ca002202bc0391415015602088ac809f010485180bb010500b6027800f02520144029813f005a455c8bd836d1a86021a029c4e90009013e00280f109d204fa019c0330d062ff44b08b5e806700cc646404980824e740c888a8807301040108b0f176e0124627803912da25845b44049808200140108b0f00722edc187896d21fa069407e8067007e0aec3d987cb22760cdc633826d04e6180489c8a9e807f0104ac6403b800a193439784eb066900e662c8005008630e2017caeb01fa2dc2000c88b000a000401f8322800300e4017804903e60014000803b036a014c1e287e319e100e6002802f009207cc000803b00710126002803b0bf200bcaa38053000100e63008052805f01041918005007600bc3008053000a00e4053402f800a00ec017804f0db60c642fc92850e0201243928053000209647f882fb0eed014e81681f91f31013e020802f250a01244aa80a6809b500c4c2404b92a609e44ce4049807606f2022d2850083001401fc7e3078a22f201ed315164d00ee002803b0fc60f14002854b007700840029597014606042ff8291007625747cd403b800a023401ac7251ec500ce4b08b9a805f001439784eb0e0500b6002872f1ae9007600284e30bf221ba009c00b29ee4dfc240400b800a1c9c00586ff0d6e14ec009801d0a661f8c0e386db0522107c1638047243253f43388cd48027001400587290e4e1a7c37f86b7058e430a005c0050e4e1c0c002872700a2002c87a87a280170f0c005917b0e11002e00287e30c02004c1488df1077a0f0c37a800b0eee00b4241803522ae0014299812900a2025c904853b0a721c9c3f190f5054e03ac1329519027603d2016c3c308ea1c22009cdf1078600b4009400b9be2002c016c6c508aa11d4032400b800a0ef429c853b13960f0c3f18533038e1804094805108ca0074241829122ae025c90480270cc2404480790171d223c34005901c804f00143f181048047131c2a08f7e80432284002401d800a0b1c00987e30e520bcc23e8a40802711fc39480930905002e24b802a800b0274019800b0042016401185e701a6036c00280c101b2534c1a6806b016a04e46f1400580da002c01185e701a6036c950806f0cf201f402d85910bc601643658013003a09d401080d10e1e0c240bb804b0e8e1f0c3e2874f10921a2c329805726aa03fc01680d500d602d402f80d9004e0784225827f24ae12742a28004804700bc02c86cb002600740108023001500be02b803301b600bc1a6806b011625e42f9802d0016004c00e827500b23d8c2e882a9055a1c94394837301b253dc05a80dd0986436c7888f250a7e0d0c2c384ec805f036c3298057005a01643658013003a0084019800b0cf2034c05681e3022652e4059806d06120ca4037804f005e174c02d402f80de002c009801d04ea013483a945f21da1e9a011c0b3009201b2010c277004200ec06d402180b2148c03740138066534c05280db001619e4019802101a637c4009864d065a00bc011802c805f1934069800b0cf2194c056806f004e164c03e8e2f039e0b9a011c0d904ee002c2f3801300b201bc02d802707a6071442888490d56039c400846903ea00ba009c0130d960162009c01301a201b4026805901660c2c011803d008200cc3b5805b00da013418580b300b2034406c8027034e0b2ca75814700d5008e0368013009a016407d80d1079200fc02d86210ef203640138022807f193c6d690a8807b013407d803d00da0c2c059800b01a21d043d58d49014a034a009c64f006603ccab980770a7a011449f80550692014a005c073007e004c005825f0066534c00589d909da02d478a400b8066534c1548061001600b2009c01300e5015ea698032807f0164039811d00e6015c01f40618bee027a02bc12f01b500fe01980d900e600fc07084cd0a3a0bbc06a804d005a)) (q (ReplayFast.packedGroup 6 0x78c6d687151fbe056c06680171dfd008e010807b004601bc2f381e31fa236b438a4023931a01d200fc0cd01aa3ba43928092802b00842f3812d2a7604a2009c0210016004c5c28145060e00545938c7904f229aa00ac043196d004e0038013002a010c62c40158042001c61c8b6912c22c3a009c1ad0042002c26680150026351c40387d10efa0a14017811e802b010c0668007099a1b2c0d682770042002c5c78279013a1c3c18393290d0204b48284013800e133436581ad04ee00840058b1b16e209e4aa6870f060e18c40198c8306523222005c02100020274008800b1b5a0034009919f05720a02005c0210022027419791372a15000600a800b0042020c00080ff019e03a4030801f027a016407e802309863b44a7b8f0c8047001c041802100463af40cc803f1d9d008e00380a101d204f406780c701060084a7b8d2f233e03d44f58d750a2614dcaa68038803f3b4c80f94f71e22046c8cf8f648003002c03a8083001601840038c59000e09dc0108cb7158e2cc426681ad0c720c340008035019a320a00bc0fd0149002e0038083004200540218017014202942618061001601ec07e801f0262000200fc0070142010c28982770a46031c0b080e9019e027c3b085e71e49005e09880150086020c0108061002e2964555812314d629b200bc0430c72005c021868d0e8651b401187a3003d008e0038b0f1022130c93b401f800e027407e8f05020e00fc2918000802f2c6c5b893910d1a3222000c0fd0896130c4798dcf1a6200046904015804202740088083001a004c8cf8f431eb207f47ba40139d9e3b840fe8ec480234fb403b400b80e601d2003c021000e159c0088053001648a40464011800e00440288567002900460298007013a4ce4008800700a204ec2a0802c8023001c04e8011024e0274003805100a6004c09f94f7002204ec263801f1efd004e0298007013a4ce40288053002e004c003813b098e008c00fcf23035a43a40554017800e0274093801180a64ce2007c117014d001e007801100ce14cc00380f9017604e2007c00f0021005607b802c8023043c65b400f800e14cc033858a800f0324035800f078e014403580c70192003c00b871f011e0e3400a8007011603ac23b80110d8d005e1b693de802348ec04893de800f008405b8007002a03ac1c6871f011e11dc03580c901e20dec00580510026003c063806500210056035807c8023020c013801101660052003c727016e1c940358149002e0e340038119274d001e1bd838d18e6001c38f808f0e4a03ac23b8024802f1c9c392806b0126121a00ac0ed1eb9003e393806b001e012c16a8097008d003e08780210192031c05b80050756003c04880990136382c0b690a500f1003e1d583a7000a001c08780210e4e1c7c06480c7011e02dc0358051002e020c1558069003e0a7c363800f01ee411c3ed9229175a0364a82813300be005403881fd1eb63d7c72f95231ea501c607b8f81044201c206cc083000a01e602f828080d31c9c035807915fa050200bc3a7000e008439380c9011e02dc392806b18e60aac00b88ff2985005e00b8a872a0a084413740498e52036407380f303221ae4027403980722732005d19f071a0dec005808d028e0d02005d19f0016120435b813f00a2031c080825b01f20122000c069000101fe03f800081f7047400040c5a3b20002060c0c50001023e060800081170a9c000406b80d60002002c0850009015601c89a680633f8c495401180221e5424591dc800b0004045803100d612f40cf80e9011a01140028d9d00aa1ca4289853b0a7a04ac34f80210262033401ec70d13d603ec3a3803d0f9205140b7808e81f71b2c62c403d8e1a27ac843803d009a00cc03a40d7817e1622069cdad233e04240c5817080ab03a402a818b02110156074808d22ce428a002c001006203a404680bf01f6008402a806b01ae034c002936d214501c64e78c12800b00040468045017e1b1414f82a7028e042ca0c8071020a05740028d54821700841d391bc81a71afc069816281af355ca98957281a7042ca22408b8062022c074804501f6028c7b181e70e5219cc09b80d70766241a045c0bf02020232018c031017e032c063872501a602340ae808b02ce08fa045c0bf0196031c069815d011a00c40458af52145022e01080bf0196031c02280d301f619cc08682ac806300c405f80cb018e023407880bf019600c403ec72715dd00d66e68dcf265100c601880a1017e032c063803502ca034c02287c1004201f403b80bf0196031c02a8275011613340969006806302fc065803518b202fc06580c702ca034c02287c10042015413b819f026202fc065803501a604d401886cb00c205e499440318fde133456a86810062407a09ac6cb01a609cc19c87c902f21d1c31c8135254233520bccdcf1b861334093416581a602fc06580c7004209dc0cf8c4f0d9605945938abd198618e41468b8482cb02fc06580c700d9053e05082732a69041603889be816702940a781050b7501ce318863700e60ca4059405b82b2020c921816500b505a6394816882ef054c6ac40558ea20152043c0bf010e46aa0bac0391419041e0838b0281930324000416f855e0cda068c3bd07760342025c00b00a20ec4418845508fd0106020804a806f010401b41438082050a083c041094d) (q (ReplayFast.packedGroup 5 0x3d8c0a183ab06d21c940684005804200044aa8021013a00040938fd11f620cf44ab815e800700140008021133a265402085e700ba3eca000c0250002002c070802101ba000c0978013001a0334004400d80020374006807f0559003600080dd002a0084008800f001a179c096812912f20ab2006c0010042002c070812f002a037400980090182008409d83bb0042452415686c5237a532c09482bd00f5002606e8009002e032a004c0dd2419000e00a80010016038400180ff0202030435c8009014a00843d1800d1e3e3dc407e804f036e02c2001c0150002002c07080dd0006133400480d5015e005e6d681508007000406e80031b5a003400b400380421e8c00a80a500020084005807b01fa038406e8f211e3e36b400683c1077639047798f1d1e323c6c011815d00061a1400f401781aa03340a8808d1ee10056000800b01c2008406e801504f2006c00b8023004a007c6f8812f2b66241c096402580420272011c005018a0ab200fc8672015005e00d80210002037400f809d002e00846d689e502e6040c0b581450256035409281ad040a04ea00fc01504f2006c000800b01c2008404e812f001a3d6200dc0010016038406e808312ae006c00f8a328037000406e8022802b000406e80150036007c011c01302b9007e00080dd0106054c0ac8dad017a03bc072805b02d5006e0108011013a006c00bc0170042000406e82ad018a46f46d6810b0756040c068401b800e067c00080dd01f600846d695b3055a241c8a486c50d72040413b804501a605444df812b0a7a03540658b79097a00f200bc00d00c50056000800b01c2290a005c00700020374005895718b1002e00080dd0016004e90681008017000406e920d000e004c0508c4f035a020c0a78021000203746d6815101aa032c3d184bd07820eec00a80d30e46002a00ac17302d6397c7b08f5b1eba037c778802a8027001c0508c4f035a09dc0a7808300aa023402b8d671aca18e438e400b800e09dc0a780830142008401f809d188a07748038dc1212e3d64035862f147a42440464009800e028426180a4800300840058001002603a4080803b0d66055c00a800701fe027400b801b0d96130c052800902762fdc6f78b1b16e20b5c135401b800e027401f8175022619b45449054802f001c2f380590986314200ac013000203fc01d80cf01d2008404e800b025a3b7c82894f7027a1f9c02c4013800e008404e800b0002004c05086cb00da133403d80ad0e1e0a6c0118015002e02fc00f80a50896351c07e86d90ffe1ebc40486b10036077c24e4017800e00040058021013a004c050806d099a008c00a807b0252) (ReplayFast.packedGroup 4 0xd0006000400280e9196d00160018001196e002400580b5009203cc22186b9226e0ab2000c003000a000466540058006001c002800300ea002e001802119aa002c598400d800601d2003c00300ea000c0108007131d0006010800301d202140008cb700ea263c0038004801709e408a8b8e8013000c6654007966225845c7400581b6320a001c0a3010200060008003004a008446381271b5a0f3c3d1832502d6052c02189088007000401080032a0a049c04e80051b5a08dc0184005800e00840008127128a5414136815902a6020c9328d9701d2044411e827712ca18bcaa58088800700040108127000e0004001800512ca020c010817702b200246d68121017a430c12b825d048603bc00c82ad047a38b425f80d10d7240bc05c810102d200da004d13700050016041913712ad000e0008021000636b48ab8751000a0024623815f003d00260028021000600048ab875100120cf44204009800a0084001800122ae1d4404b8095233e03a400e80d706da0eec4be8f6f14e500160008021024d000e00180010042049c04e80631b5a0014074801d0012002c7708f211d42402c0618029029a02a40aa80e2801700046d6800300c6017c0b581730256037c026900903f63f3a004c0bf1be200844bc92a1010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33083 : (runProg 6 (evenMask 217) (s33083,get4 s33083 0) p33083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h50 h63 h64 h68 h76 h82 h84 h90 h93 h94 h100 h104 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s33083 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,Z7698,(R u1 Z5 1)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z1939,(R Z5726 u50 50),Z1939,Z1939⟩,⟨(R u100 Z2709 100),Z6664,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z298,(R Z4023 u76 76),Z298,Z298⟩,⟨Z1210,(R (R Z5246 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2185 u122 122),(R Z5805 u50 50),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2890,Z6975,Z2890,Z2890⟩⟩,⟨⟨Z515,(R Z4738 u76 76),Z515,Z515⟩,⟨Z1469,(R Z5458 u50 50),Z1469,Z1469⟩,⟨Z2332,Z6056,Z2332,Z2332⟩,⟨(R Z3119 u122 122),Z7227,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4886 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5568 u93 93),Z1744,Z1744⟩,⟨(R Z2501 u104 104),(R Z6360 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3443,Z7486,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3750,Z7730,(R u65 Z32 65)⟩,⟨Z1077,(R Z5036 u50 50),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z6889,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z331 71),Z4356,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5277,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2220,Z5828,Z2220,Z2220⟩,⟨(R u57 Z2938 57),Z7007,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R Z4778 u50 50) u76 76),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1600 u93 93),(R Z5488 u50 50),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2364 62),Z6127,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3197 126),Z7263,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z759,Z4922,Z759,Z759⟩,⟨(R Z1790 u36 36),Z5600,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2551 121),Z6440,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3512,(R (R Z7534 u82 82) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z7778,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,Z5054,Z1129,Z1129⟩,⟨(R Z2053 u36 36),Z5765,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2806 126),Z6908,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,(R (R Z4467 u63 63) u127 127),Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5299 u50 50),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,(R (R Z5849 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4822 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1640,(R (R Z5508 u63 63) u127 127),Z1640,Z1640⟩,⟨Z2402,Z6232,Z2402,Z2402⟩,⟨Z3321,(R (R Z7401 u28 28) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z804,Z4959,Z804,Z804⟩,⟨(R u100 (R u68 Z1859 68) 100),Z5622,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2644,Z6497,Z2644,Z2644⟩,⟨Z3610,(R Z7594 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z267,Z3862,Z7850,Z267⟩,⟨(R u71 Z1169 71),(R Z5227 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2854,Z6937,Z2854,Z2854⟩⟩,⟨⟨Z453,(R (R Z4648 u63 63) u127 127),Z453,Z453⟩,⟨Z1387,(R Z5424 u93 93),Z1387,Z1387⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨(R u121 Z3058 121),Z7143,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z683,(R Z4859 u76 76),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5542 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2451 u127 127),Z6300,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3384,(R Z7439 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z922 20),Z4980,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1905,Z5650,Z1905,Z1905⟩,⟨Z2665,(R Z6568 u28 28),Z2665,Z2665⟩,⟨Z3645,(R Z7633 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,Z7702,(R u1 Z14 1)⟩,⟨Z1047,(R Z5015 u50 50),Z1047,Z1047⟩,⟨Z1968,(R Z5732 u50 50),Z1968,Z1968⟩,⟨Z2723,(R Z6680 u104 104),Z2723,Z2723⟩⟩,⟨⟨(R u7 Z309 7),(R Z4100 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1223,(R Z5262 u50 50),Z1223,Z1223⟩,⟨Z2189,(R (R Z5813 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z2900 u64 64),Z6980,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z535,(R (R Z4745 u50 50) u76 76),Z535,Z535⟩,⟨(R u62 Z1509 62),(R Z5467 u50 50),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,Z6076,Z2342,Z2342⟩,⟨Z3124,Z7241,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4890 u50 50) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),(R (R Z5573 u50 50) u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2505 u104 104),(R (R Z6384 u82 82) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3451,(R Z7501 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R (R Z7736 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z1093,(R (R Z5041 u63 63) u127 127),Z1093,Z1093⟩,⟨(R u7 Z1996 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2769,Z6893,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z336 7),(R Z4380 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5283,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2228,Z5835,Z2228,Z2228⟩,⟨(R u57 Z2943 57),(R Z7017 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z615,(R Z4782 u76 76),Z615,Z615⟩,⟨(R Z1604 u127 127),(R Z5494 u50 50),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2370,(R Z6180 u82 82),Z2370,Z2370⟩,⟨(R u126 Z3207 126),(R Z7293 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z774,Z4928,Z774,Z774⟩,⟨(R u100 Z1796 100),Z5606,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6456 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3528,(R (R Z7559 u82 82) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z194,Z3827,(R Z7787 u104 104),Z194⟩,⟨(R u7 Z1139 7),Z5209,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨(R u126 Z2813 126),Z6914,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨Z2252,(R Z5855 u50 50),Z2252,Z2252⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7098,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z656,(R Z4829 u76 76),Z656,Z656⟩,⟨Z1652,(R Z5514 u93 93),Z1652,Z1652⟩,⟨(R Z2425 u63 63),Z6248,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3328,(R Z7409 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z809 u76 76),(R Z4966 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,(R (R Z5631 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2649,Z6512,Z2649,Z2649⟩,⟨Z3615,Z7598,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R u71 Z1175 71),(R Z5232 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R (R Z5788 u63 63) u127 127),Z2157,Z2157⟩,⟨Z2863,(R Z6953 u82 82),Z2863,Z2863⟩⟩,⟨⟨Z473,(R (R (R Z4691 u50 50) u63 63) u127 127),Z473,Z473⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R u100 Z2282 100),Z5902,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3071,Z7168,Z3071,Z3071⟩⟩,⟨⟨Z696,(R Z4865 u76 76),Z696,Z696⟩,⟨(R u65 Z1700 65),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6308,Z2459,Z2459⟩,⟨Z3390,(R Z7444 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z958,(R Z4985 u50 50),Z958,Z958⟩,⟨Z1919,Z5710,Z1919,Z1919⟩,⟨(R u20 Z2675 20),(R Z6584 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3661,Z7652,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,Z7714,(R u1 Z18 1)⟩,⟨Z1056,Z5022,Z1056,Z1056⟩,⟨(R Z1974 u104 104),Z5736,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2738,Z6705,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z318 71),Z4244,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),(R (R Z5267 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2200,(R Z5817 u50 50),Z2200,Z2200⟩,⟨Z2911,Z6988,Z2911,Z2911⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4769 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),Z5473,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2347,(R Z6084 u104 104),Z2347,Z2347⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7246,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4894 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5577 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6408,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,(R (R Z7512 u28 28) u82 82),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R Z7746 u28 28),(R u1 Z45 1)⟩,⟨Z1106,(R Z5045 u50 50),Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2774 62),Z6897,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4405 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R (R Z5291 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2236,(R Z5839 u50 50),Z2236,Z2236⟩,⟨(R u57 Z2948 57),Z7023,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z625,(R Z4810 u76 76),Z625,Z625⟩,⟨Z1614,(R (R (R Z5498 u50 50) u63 63) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2384 126),Z6191,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3303 126),Z7336,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z780,Z4933,Z780,Z780⟩,⟨(R Z1817 u67 67),Z5612,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2619,Z6472,Z2619,Z2619⟩,⟨Z3574,Z7579,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3831,Z7792,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5216 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5774 u50 50),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2821,Z6920,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4587 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R (R Z5309 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2261,(R (R (R Z5859 u50 50) u63 63) u127 127),Z2261,Z2261⟩,⟨(R u57 Z3021 57),Z7124,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z665,(R Z4835 u76 76),Z665,Z665⟩,⟨(R Z1656 u94 94),(R Z5518 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2429,Z6264,Z2429,Z2429⟩,⟨Z3341,Z7421,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R Z4971 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R (R Z5637 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2656,Z6524,Z2656,Z2656⟩,⟨Z3619,Z7603,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z290,Z3876,Z290,Z290⟩,⟨Z1191,Z5237,Z1191,Z1191⟩,⟨Z2162,(R (R Z5795 u63 63) u127 127),Z2162,Z2162⟩,⟨Z2874,(R Z6961 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4719 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1424 90),Z5434,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2304,Z5950,Z2304,Z2304⟩,⟨(R (R Z3097 u28 28) u64 64),Z7191,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4870 u50 50) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1706,Z1706⟩,⟨(R Z2475 u64 64),Z6328,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3425,Z7457,Z3425,Z3425⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z4990 u63 63) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1923,Z5714,Z1923,Z1923⟩,⟨Z2694,Z6596,Z2694,Z2694⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z7725 u104 104),(R u65 Z23 65)⟩,⟨(R Z1073 u93 93),Z5032,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1981 7),(R Z5741 u50 50),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2746,Z6885,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z324 71),(R Z4316 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨Z2210,(R Z5823 u50 50),Z2210,Z2210⟩,⟨(R Z2927 u104 104),(R Z6999 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z550,(R Z4774 u76 76),Z550,Z550⟩,⟨Z1558,Z5478,Z1558,Z1558⟩,⟨(R u62 Z2356 62),Z6108,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u62 Z3192 62),Z7257,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z5584 u93 93),Z1763,Z1763⟩,⟨(R u121 Z2544 121),Z6424,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3475,(R (R Z7522 u28 28) u82 82),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,(R Z7765 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5049,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z5760 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z2787 62),(R Z6903 u82 82),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4425,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,Z5295,Z1360,Z1360⟩,⟨Z2240,Z5844,Z2240,Z2240⟩,⟨(R u121 Z2957 121),Z7035,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4816 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5503,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6208,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3315 u127 127),Z7344,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z794,(R Z4952 u93 93),Z794,Z794⟩,⟨(R u100 Z1852 100),Z5617,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2634,Z6492,Z2634,Z2634⟩,⟨Z3591,(R Z7590 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,Z7822,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R (R (R Z5778 u50 50) u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2829,Z6926,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4619 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5418 u93 93),Z1381,Z1381⟩,⟨Z2269,Z5863,Z2269,Z2269⟩,⟨(R u57 Z3034 57),Z7137,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z678,(R (R Z4853 u50 50) u76 76),Z678,Z678⟩,⟨(R u1 Z1666 1),(R Z5538 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2440,Z6284,Z2440,Z2440⟩,⟨Z3376,Z7435,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R Z4975 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R (R (R Z5642 u50 50) u63 63) u127 127),Z1899,Z1899⟩,⟨Z2661,(R (R Z6552 u28 28) u104 104),Z2661,Z2661⟩,⟨Z3635,Z7622,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u20 Z1200 20),Z5242,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2175,(R (R Z5801 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2878,Z6967,Z2878,Z2878⟩⟩,⟨⟨Z499,(R (R Z4732 u63 63) u127 127),Z499,Z499⟩,⟨Z1450,Z5440,Z1450,Z1450⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨Z3115,(R Z7206 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z710 7),(R Z4880 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1739 100),(R Z5562 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2486,Z6344,Z2486,Z2486⟩,⟨Z3433,Z7477,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z974 20),Z5005,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1928,Z5722,Z1928,Z1928⟩,⟨(R u100 Z2700 100),Z6644,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3691,(R Z7693 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z7699,(R u1 Z7 1)⟩,⟨Z1032,(R (R Z5011 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1943,Z5729,Z1943,Z1943⟩,⟨(R Z2714 u84 84),Z6668,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4027 u50 50) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1212,Z5258,Z1212,Z1212⟩,⟨(R Z2186 u122 122),(R (R (R Z5806 u50 50) u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2891,Z6976,Z2891,Z2891⟩⟩,⟨⟨Z518,(R Z4740 u76 76),Z518,Z518⟩,⟨Z1470,(R (R Z5463 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2334,Z6060,Z2334,Z2334⟩,⟨(R Z3120 u122 122),(R Z7238 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4887 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R Z5569 u93 93),Z1746,Z1746⟩,⟨(R Z2502 u104 104),(R Z6368 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3445,Z7488,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,Z7732,(R u65 Z33 65)⟩,⟨Z1079,Z5037,Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6890,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4367 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5278,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z5830,Z2222,Z2222⟩,⟨(R u57 Z2939 57),Z7010,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4779 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5489,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u62 Z2365 62),Z6168,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3198 126),Z7287,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z764,(R Z4923 u93 93),Z764,Z764⟩,⟨Z1791,Z5601,Z1791,Z1791⟩,⟨Z2556,Z6444,Z2556,Z2556⟩,⟨Z3519,(R Z7535 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z7779,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5055 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R (R Z5767 u63 63) u127 127),Z2054,Z2054⟩,⟨(R u126 Z2807 126),Z6909,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4468 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R Z5300 u50 50),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2246,(R (R Z5851 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u121 Z2962 121),Z7073,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R (R Z4823 u76 76) u93 93),Z652,Z652⟩,⟨Z1649,(R Z5510 u93 93),Z1649,Z1649⟩,⟨Z2403,Z6236,Z2403,Z2403⟩,⟨Z3322,(R Z7402 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R Z805 u76 76),(R Z4960 u50 50),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z5624 u63 63) u127 127),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2645,Z6499,Z2645,Z2645⟩,⟨Z3611,(R Z7595 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z268,Z3863,Z7852,Z268⟩,⟨(R u71 Z1171 71),(R (R Z5229 u50 50) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,(R (R Z5785 u63 63) u127 127),Z2131,Z2131⟩,⟨Z2855,Z6940,Z2855,Z2855⟩⟩,⟨⟨(R Z461 u26 26),Z4667,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1388,(R Z5426 u93 93),Z1388,Z1388⟩,⟨(R u100 Z2276 100),(R (R Z5870 u63 63) u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u121 Z3059 121),(R Z7158 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z685,(R Z4861 u76 76),Z685,Z685⟩,⟨(R u65 Z1694 65),(R (R Z5545 u50 50) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2452 u127 127),Z6304,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3385,Z7441,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z926 20),Z4982,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1908,(R (R Z5651 u63 63) u127 127),Z1908,Z1908⟩,⟨Z2666,Z6572,Z2666,Z2666⟩,⟨Z3647,Z7634,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,Z7703,(R u1 Z15 1)⟩,⟨Z1049,Z5018,Z1049,Z1049⟩,⟨(R Z1971 u104 104),Z5733,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2729,(R Z6688 u104 104),Z2729,Z2729⟩⟩,⟨⟨(R u7 Z310 7),Z4105,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,Z5264,Z1224,Z1224⟩,⟨Z2194,Z5814,Z2194,Z2194⟩,⟨(R Z2902 u64 64),(R Z6982 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z538,(R Z4746 u76 76),Z538,Z538⟩,⟨(R u62 Z1510 62),Z5468,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2344,Z6077,Z2344,Z2344⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7243 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4891 u50 50) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),(R (R Z5574 u50 50) u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2506 u104 104),(R Z6392 u82 82),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3452,(R Z7503 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R Z7737 u28 28),(R u1 Z41 1)⟩,⟨Z1098,(R Z5042 u50 50),Z1098,Z1098⟩,⟨(R u7 Z1997 7),Z5750,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2770,Z6894,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),(R Z4392 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5284 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2233,(R (R Z5836 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u57 Z2945 57),Z7018,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,(R (R (R Z4783 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5495 u50 50),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6184,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7294,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z775,Z4930,Z775,Z775⟩,⟨(R u100 Z1797 100),(R (R Z5607 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2611 u82 82) u122 122),Z6460,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3531,(R Z7565 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R Z7788 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5211,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5771,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2815 126),Z6916,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4548,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5306 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2254,(R (R (R Z5856 u50 50) u63 63) u127 127),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7105,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R Z4830 u76 76),Z657,Z657⟩,⟨(R Z1653 u94 94),(R (R Z5515 u50 50) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2426 u63 63),Z6252,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3335,Z7412,Z3335,Z3335⟩⟩,⟨⟨(R Z810 u76 76),(R Z4968 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1879,(R Z5632 u50 50),Z1879,Z1879⟩,⟨Z2651,(R Z6516 u104 104),Z2651,Z2651⟩,⟨Z3616,(R Z7600 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z287,Z3873,Z287,Z287⟩,⟨Z1177,(R Z5233 u93 93),Z1177,Z1177⟩,⟨Z2159,Z5789,Z2159,Z2159⟩,⟨Z2864,(R Z6955 u82 82),Z2864,Z2864⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4692 u50 50) u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1392,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1392,Z1392⟩,⟨(R u100 Z2285 100),Z5910,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3092 u64 64),Z7175,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4866 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5551 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,(R Z6312 u28 28),Z2461,Z2461⟩,⟨Z3415,(R Z7449 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z961,Z4986,Z961,Z961⟩,⟨Z1920,(R Z5711 u50 50),Z1920,Z1920⟩,⟨(R u20 Z2684 20),Z6588,(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3663,Z7653,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,Z7715,(R u65 Z20 65)⟩,⟨Z1062,Z5026,Z1062,Z1062⟩,⟨Z1975,(R (R Z5737 u63 63) u127 127),Z1975,Z1975⟩,⟨Z2740,Z6708,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),Z5268,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,Z5819,Z2204,Z2204⟩,⟨Z2913,Z6990,Z2913,Z2913⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4770 u76 76) u93 93),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1553,Z5474,Z1553,Z1553⟩,⟨Z2348,Z6089,Z2348,Z2348⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4895 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R Z5579 u93 93),Z1756,Z1756⟩,⟨(R u121 Z2538 121),(R Z6412 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3470,(R Z7513 u82 82),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R (R Z7759 u28 28) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1112,(R (R (R Z5046 u50 50) u63 63) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R Z5755 u50 50),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2780 62),Z6898,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4408 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,(R Z5292 u50 50),Z1353,Z1353⟩,⟨Z2237,(R Z5840 u50 50),Z2237,Z2237⟩,⟨(R u121 Z2954 121),Z7024,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z629,(R (R (R Z4812 u63 63) u76 76) u127 127),Z629,Z629⟩,⟨(R (R Z1628 u28 28) u64 64),Z5500,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z6192,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3304 126),Z7337,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z782,Z4934,Z782,Z782⟩,⟨(R u100 Z1846 100),Z5613,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2620,(R Z6476 u104 104),Z2620,Z2620⟩,⟨Z3575,Z7586,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,Z7794,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5217,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5775 u50 50),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z6921,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4588 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1377,Z5310,Z1377,Z1377⟩,⟨(R Z2264 u36 36),(R Z5860 u50 50),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u57 Z3022 57),Z7126,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z667,(R (R (R Z4837 u63 63) u76 76) u127 127),Z667,Z667⟩,⟨(R Z1658 u94 94),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2431,Z6268,Z2431,Z2431⟩,⟨Z3372,Z7423,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4972 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5638 u50 50),Z1894,Z1894⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,⟨Z3620,Z7604,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z291,Z3877,Z291,Z291⟩,⟨(R u20 Z1193 20),Z5238,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2166,(R Z5796 u50 50),Z2166,Z2166⟩,⟨(R Z2875 u127 127),Z6962,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4720 u63 63) u127 127),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1427,Z5435,Z1427,Z1427⟩,⟨Z2310,Z6031,Z2310,Z2310⟩,⟨Z3104,Z7193,Z3104,Z3104⟩⟩,⟨⟨(R Z704 u94 94),(R Z4873 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1712,(R Z5559 u93 93),Z1712,Z1712⟩,⟨(R Z2477 u64 64),(R Z6332 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3427,Z7458,Z3427,Z3427⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5002,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R u100 Z2695 100),Z6600,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3677,(R Z7689 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3738,(R Z7726 u104 104),(R u65 Z28 65)⟩,⟨(R Z1074 u93 93),Z5033,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1984 7),(R (R (R Z5742 u50 50) u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2755,Z6886,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z325 71),Z4320,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5825 u50 50),Z2212,Z2212⟩,⟨(R Z2928 u104 104),Z7001,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z553,(R Z4775 u76 76),Z553,Z553⟩,⟨Z1564,(R (R Z5480 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u62 Z2358 62),Z6112,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u62 Z3193 62),Z7258,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4901 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,(R (R Z7529 u28 28) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7768 u28 28),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),(R (R Z5050 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z5761,Z2038,Z2038⟩,⟨(R u62 Z2792 62),Z6904,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4448 u50 50),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1362 u28 28),Z5296,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2241,(R (R Z5846 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u121 Z2958 121),Z7040,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z647,(R (R Z4817 u76 76) u93 93),Z647,Z647⟩,⟨Z1637,(R (R Z5505 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z6212,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,(R Z7358 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z798,Z4953,Z798,Z798⟩,⟨(R u100 (R u68 Z1853 68) 100),Z5618,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨Z2635,(R Z6493 u28 28),Z2635,Z2635⟩,⟨Z3593,(R Z7591 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z247,Z3859,(R Z7823 u104 104),Z247⟩,⟨(R u71 Z1163 71),(R Z5222 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z5780,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2849 u63 63),(R Z6927 u104 104),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z436,(R Z4628 u50 50),Z436,Z436⟩,⟨Z1384,(R Z5420 u93 93),Z1384,Z1384⟩,⟨(R u100 Z2270 100),(R (R Z5865 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3046 121),Z7138,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R Z4855 u76 76),Z679,Z679⟩,⟨(R u1 Z1672 1),(R Z5539 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2448 u127 127),Z6288,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3378,Z7436,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R Z4976 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R (R Z5646 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2662,(R Z6556 u28 28),Z2662,Z2662⟩,⟨Z3641,(R Z7623 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z295,(R Z3918 u93 93),Z295,Z295⟩,⟨(R u20 Z1201 20),Z5243,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2177,(R Z5802 u50 50),Z2177,Z2177⟩,⟨Z2884,Z6968,Z2884,Z2884⟩⟩,⟨⟨Z500,(R Z4734 u76 76),Z500,Z500⟩,⟨Z1455,(R (R Z5442 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2320,Z6044,Z2320,Z2320⟩,⟨Z3116,(R Z7217 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1740 100),(R Z5564 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2487,Z6348,Z2487,Z2487⟩,⟨Z3437,(R Z7481 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u20 Z977 20),(R Z5006 u50 50),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨Z2703,Z6648,Z2703,Z2703⟩,⟨Z3692,(R Z7695 u28 28),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R Z7700 u104 104),(R u1 Z12 1)⟩,⟨Z1044,Z5013,Z1044,Z1044⟩,⟨Z1945,Z5730,Z1945,Z1945⟩,⟨Z2719,Z6672,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1217,Z5260,Z1217,Z1217⟩,⟨(R Z2187 u122 122),Z5809,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2897,Z6978,Z2897,Z2897⟩⟩,⟨⟨Z519,(R Z4742 u76 76),Z519,Z519⟩,⟨Z1472,Z5464,Z1472,Z1472⟩,⟨Z2336,(R Z6064 u28 28),Z2336,Z2336⟩,⟨(R Z3121 u122 122),Z7239,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2503,(R Z6372 u82 82),Z2503,Z2503⟩,⟨Z3446,(R (R Z7491 u28 28) u82 82),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3756,(R Z7733 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,Z5039,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z5747,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2766,(R Z6891 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4368 u63 63) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1277 121),(R Z5279 u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,(R (R Z5831 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u57 Z2940 57),Z7013,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R Z4780 u76 76),Z599,Z599⟩,⟨(R (R Z1602 u93 93) u127 127),Z5491,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2367 62),Z6172,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3201 126),Z7288,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z770,Z4924,Z770,Z770⟩,⟨(R u100 Z1793 100),(R Z5602 u50 50),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2607 u122 122),Z6448,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3522,(R Z7537 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3823,Z7780,(R u100 (R u68 Z180 68) 100)⟩,⟨(R u7 Z1135 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),(R Z5768 u50 50),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2809 126),Z6910,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R Z5301 u50 50),Z1368,Z1368⟩,⟨Z2248,(R (R Z5852 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u121 Z2963 121),(R Z7086 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z653,Z653⟩,⟨Z1650,(R Z5511 u93 93),Z1650,Z1650⟩,⟨Z2408,(R Z6240 u82 82),Z2408,Z2408⟩,⟨Z3323,(R Z7405 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z806 u76 76),Z4963,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5625,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2646,Z6500,Z2646,Z2646⟩,⟨Z3613,(R Z7596 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z269,Z3864,Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5230 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5786,Z2136,Z2136⟩,⟨Z2857,Z6944,Z2857,Z2857⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4671 u63 63) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1389,(R Z5427 u93 93),Z1389,Z1389⟩,⟨(R u100 Z2279 100),(R (R Z5871 u63 63) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u121 Z3060 121),Z7160,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z687,(R (R Z4862 u50 50) u76 76),Z687,Z687⟩,⟨(R u65 Z1695 65),(R Z5547 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2453 u127 127),Z6305,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3386,Z7442,Z3386,Z3386⟩⟩,⟨⟨Z943,Z4983,Z943,Z943⟩,⟨Z1911,(R (R Z5652 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2671,Z6576,Z2671,Z2671⟩,⟨Z3649,Z7639,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z7704,(R u1 Z16 1)⟩,⟨Z1050,(R (R Z5020 u63 63) u127 127),Z1050,Z1050⟩,⟨(R Z1972 u104 104),Z5734,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2731,Z6692,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),Z4116,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,Z5265,Z1228,Z1228⟩,⟨Z2196,(R (R Z5815 u63 63) u127 127),Z2196,Z2196⟩,⟨(R Z2904 u64 64),Z6983,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4748 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1515 62),Z5470,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2345,Z6079,Z2345,Z2345⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7244,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4892 u50 50) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1753 100),(R (R Z5575 u50 50) u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,(R Z6400 u82 82),Z2507,Z2507⟩,⟨Z3454,(R Z7508 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R Z7739 u28 28),(R u1 Z42 1)⟩,⟨Z1100,(R Z5043 u50 50),Z1100,Z1100⟩,⟨(R u71 Z2016 71),(R (R Z5751 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2771,Z6895,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z338 7),(R Z4393 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5289,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2234,(R (R Z5837 u63 63) u127 127),Z2234,Z2234⟩,⟨(R u57 Z2946 57),Z7019,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,(R Z4804 u76 76),Z621,Z621⟩,⟨Z1606,(R Z5496 u50 50),Z1606,Z1606⟩,⟨(R u126 Z2380 126),Z6188,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3301 126),Z7298,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z777,(R Z4931 u50 50),Z777,Z777⟩,⟨(R u100 Z1799 100),Z5609,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2612 u82 82) u122 122),Z6464,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3550,(R Z7568 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R Z7789 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5213,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),(R Z6918 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4551 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5307,Z1373,Z1373⟩,⟨Z2255,(R Z5857 u50 50),Z2255,Z2255⟩,⟨Z3018,(R Z7118 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z663,(R (R Z4832 u50 50) u76 76),Z663,Z663⟩,⟨(R Z1654 u94 94),(R Z5516 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2427 u63 63),(R Z6256 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3337,(R Z7413 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R Z4969 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5633,Z1885,Z1885⟩,⟨Z2652,Z6517,Z2652,Z2652⟩,⟨Z3617,Z7601,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z288,Z3874,Z288,Z288⟩,⟨Z1182,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1182,Z1182⟩,⟨Z2160,Z5791,Z2160,Z2160⟩,⟨(R Z2872 u127 127),(R Z6957 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4707 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨(R Z2291 u76 76),Z5918,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7176,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4867 u63 63) u76 76) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5552 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6316,Z2463,Z2463⟩,⟨Z3420,(R Z7451 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4987,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1921,Z5712,Z1921,Z1921⟩,⟨(R (R Z2687 u36 36) u50 50),Z6592,(R (R Z2687 u36 36) u50 50),(R (R Z2687 u36 36) u50 50)⟩,⟨Z3665,(R Z7655 u104 104),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7722,(R u65 Z21 65)⟩,⟨(R Z1070 u93 93),(R (R Z5028 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1976 u104 104),(R Z5739 u50 50),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2741,Z6712,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4251 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),Z5270,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2206,Z5821,Z2206,Z2206⟩,⟨(R Z2925 u104 104),Z6991,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4771 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1554,(R Z5475 u50 50),Z1554,Z1554⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3182 62),(R Z7253 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,(R Z7518 u82 82),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R (R Z7761 u28 28) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1118,Z5047,Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5758,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2781 62),Z6899,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4416 u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2238,(R Z5841 u50 50),Z2238,Z2238⟩,⟨(R u121 Z2955 121),Z7026,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R (R Z4813 u76 76) u93 93),Z632,Z632⟩,⟨(R (R Z1629 u28 28) u64 64),Z5501,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6196 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3305 126),Z7339,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z783,Z4935,Z783,Z783⟩,⟨(R u100 Z1847 100),Z5614,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2623,Z6480,Z2623,Z2623⟩,⟨Z3579,(R Z7588 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,Z7796,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5219,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5776 u50 50),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2826,(R Z6922 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z428 65),Z4595,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1378,(R (R Z5311 u63 63) u127 127),Z1378,Z1378⟩,⟨(R Z2267 u36 36),(R (R (R Z5861 u50 50) u63 63) u127 127),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u57 Z3032 57),(R Z7128 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z675,(R Z4851 u76 76),Z675,Z675⟩,⟨Z1659,(R Z5534 u93 93),Z1659,Z1659⟩,⟨Z2432,Z6272,Z2432,Z2432⟩,⟨Z3373,Z7425,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4973 u50 50) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5639 u50 50),Z1897,Z1897⟩,⟨Z2658,(R Z6533 u28 28),Z2658,Z2658⟩,⟨Z3632,Z7612,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z292,Z3878,Z292,Z292⟩,⟨(R u20 Z1195 20),Z5240,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2169,Z5799,Z2169,Z2169⟩,⟨(R Z2876 u127 127),Z6963,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4727 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u90 Z1433 90),Z5436,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2313,Z6032,Z2313,Z2313⟩,⟨Z3106,(R Z7203 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z705,(R Z4874 u76 76),Z705,Z705⟩,⟨(R Z1734 u36 36),(R (R Z5560 u50 50) u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2480 u64 64),Z6336,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3428,Z7459,Z3428,Z3428⟩⟩,⟨⟨(R Z969 u67 67),Z5003,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1925,(R (R Z5716 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2697,Z6632,Z2697,Z2697⟩,⟨Z3689,(R Z7690 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,Z7727,(R u65 Z29 65)⟩,⟨(R Z1075 u93 93),Z5034,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1986 7),Z5743,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,(R Z6887 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z326 71),Z4328,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5275,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2213,(R Z5826 u50 50),Z2213,Z2213⟩,⟨(R Z2929 u104 104),Z7003,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z559,(R Z4776 u76 76),Z559,Z559⟩,⟨Z1574,(R Z5482 u50 50),Z1574,Z1574⟩,⟨(R u62 Z2360 62),Z6120,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7260 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2548 121),(R Z6432 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3503,(R Z7531 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z7772,(R u65 Z70 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5051,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2044,(R Z5762 u50 50),Z2044,Z2044⟩,⟨(R u126 Z2800 126),Z6905,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4452,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5297 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z5847,Z2242,Z2242⟩,⟨(R u121 Z2959 121),Z7042,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4818 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1638,Z5506,Z1638,Z1638⟩,⟨(R u126 Z2394 126),(R Z6216 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3318,(R Z7398 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z799,Z4955,Z799,Z799⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z5619 u50 50),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2642,(R Z6495 u28 28),Z2642,Z2642⟩,⟨Z3594,(R (R Z7592 u28 28) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z259,Z3860,Z7842,Z259⟩,⟨(R u71 Z1165 71),(R Z5224 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R (R Z5782 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2850 u63 63),Z6929,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨Z1385,(R Z5422 u93 93),Z1385,Z1385⟩,⟨Z2271,(R (R Z5867 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u121 Z3047 121),(R Z7140 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,(R Z4856 u76 76),Z680,Z680⟩,⟨(R u1 Z1674 1),(R Z5540 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2449,Z6292,Z2449,Z2449⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩,⟨⟨(R Z859 u82 82),(R Z4977 u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1902,Z5647,Z1902,Z1902⟩,⟨Z2663,(R Z6560 u28 28),Z2663,Z2663⟩,⟨Z3642,(R Z7625 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z296,(R Z3991 u76 76),Z296,Z296⟩,⟨Z1202,Z5244,Z1202,Z1202⟩,⟨Z2180,(R Z5803 u50 50),Z2180,Z2180⟩,⟨Z2885,Z6973,Z2885,Z2885⟩⟩,⟨⟨Z503,(R Z4736 u76 76),Z503,Z503⟩,⟨Z1461,Z5454,Z1461,Z1461⟩,⟨Z2323,(R Z6048 u82 82),Z2323,Z2323⟩,⟨Z3117,Z7218,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4883 u50 50) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1741 100),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2493,(R Z6352 u82 82),Z2493,Z2493⟩,⟨Z3439,(R Z7482 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u20 Z983 20),Z5008,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1936,(R (R Z5724 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u100 Z2704 100),Z6652,(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3696,(R Z7696 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3715,Z7701,(R u1 Z13 1)⟩,⟨Z1046,Z5014,Z1046,Z1046⟩,⟨Z1948,(R (R Z5731 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2722,(R Z6676 u104 104),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z308 7),Z4069,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,Z5261,Z1222,Z1222⟩,⟨(R Z2188 u122 122),(R (R Z5810 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2899 u64 64),Z6979,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z531,(R Z4743 u76 76),Z531,Z531⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨(R Z3123 u122 122),Z7240,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4889 u50 50) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R (R Z5572 u50 50) u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2504 u104 104),(R Z6380 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3449,(R Z7492 u82 82),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3757,(R Z7734 u28 28),Z35⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5748,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2767,Z6892,Z2767,Z2767⟩⟩,⟨⟨Z334,(R Z4372 u93 93),Z334,Z334⟩,⟨(R u90 Z1317 90),Z5282,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2226,(R (R Z5834 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u57 Z2941 57),Z7016,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4781 u76 76),Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5493 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2368 62),Z6176,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3202 126),Z7292,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z771,Z4927,Z771,Z771⟩,⟨(R u100 Z1794 100),Z5603,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R Z2608 u82 82) u122 122),Z6452,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3525,(R Z7538 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3824,Z7781,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5208 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u36 36),Z5769,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2812 126),Z6911,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,(R (R (R Z5302 u50 50) u63 63) u127 127),Z1369,Z1369⟩,⟨Z2249,(R Z5854 u50 50),Z2249,Z2249⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7097 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z654,(R Z4827 u76 76),Z654,Z654⟩,⟨Z1651,(R Z5513 u93 93),Z1651,Z1651⟩,⟨Z2423,Z6244,Z2423,Z2423⟩,⟨Z3326,(R Z7408 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4965 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5626 u50 50),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2647,Z6508,Z2647,Z2647⟩,⟨Z3614,Z7597,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u71 Z1174 71),(R Z5231 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R (R Z5787 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2858,(R Z6950 u82 82),Z2858,Z2858⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4689 u50 50) u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1390,(R Z5428 u93 93),Z1390,Z1390⟩,⟨Z2280,(R (R Z5872 u63 63) u127 127),Z2280,Z2280⟩,⟨(R Z3069 u127 127),Z7162,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z689,(R Z4863 u76 76),Z689,Z689⟩,⟨(R u65 Z1698 65),(R Z5548 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6307,Z2454,Z2454⟩,⟨Z3388,Z7443,Z3388,Z3388⟩⟩,⟨⟨Z956,Z4984,Z956,Z956⟩,⟨Z1914,Z5709,Z1914,Z1914⟩,⟨(R u20 Z2673 20),Z6580,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3651,Z7641,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3722,Z7708,(R u1 Z17 1)⟩,⟨Z1053,Z5021,Z1053,Z1053⟩,⟨(R Z1973 u104 104),Z5735,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2735,Z6700,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4119 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),Z5266,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2198,(R (R Z5816 u63 63) u127 127),Z2198,Z2198⟩,⟨Z2908,Z6986,Z2908,Z2908⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),(R (R Z5472 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7245,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4893 u50 50) u63 63) u76 76) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R (R (R (R Z5576 u50 50) u63 63) u93 93) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2518 57),Z6404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z7510 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R Z7740 u28 28),(R u1 Z44 1)⟩,⟨Z1105,(R Z5044 u50 50),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R (R Z5752 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2772,(R Z6896 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4397 u50 50) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5290,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2235,(R Z5838 u50 50),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z7022 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z623,(R (R Z4807 u50 50) u76 76),Z623,Z623⟩,⟨Z1609,(R Z5497 u50 50),Z1609,Z1609⟩,⟨(R u126 Z2382 126),Z6189,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3302 126),(R Z7322 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z779,Z4932,Z779,Z779⟩,⟨Z1805,(R Z5611 u50 50),Z1805,Z1805⟩,⟨Z2613,Z6468,Z2613,Z2613⟩,⟨Z3572,(R Z7578 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,Z7791,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5214,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R (R Z5773 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2818 126),Z6919,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4552 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨Z2258,(R Z5858 u50 50),Z2258,Z2258⟩,⟨(R u57 Z3020 57),Z7119,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,(R Z4833 u76 76),Z664,Z664⟩,⟨(R Z1655 u94 94),(R Z5517 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2428,Z6260,Z2428,Z2428⟩,⟨Z3339,Z7414,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R Z4970 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5635,Z1888,Z1888⟩,⟨Z2655,Z6519,Z2655,Z2655⟩,⟨Z3618,Z7602,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z289,Z3875,Z289,Z289⟩,⟨(R u20 Z1189 20),Z5236,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2161,Z5793,Z2161,Z2161⟩,⟨(R Z2873 u127 127),Z6960,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z484,Z4716,Z484,Z484⟩,⟨(R u90 Z1421 90),Z5433,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2295,Z5930,Z2295,Z2295⟩,⟨(R (R Z3094 u28 28) u64 64),Z7189,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4869 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1704 65),(R (R Z5553 u50 50) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6324,Z2472,Z2472⟩,⟨Z3422,(R Z7456 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z4988,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1922,Z5713,Z1922,Z1922⟩,⟨Z2693,Z6595,Z2693,Z2693⟩,⟨Z3670,Z7656,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R Z7723 u104 104),(R u65 Z22 65)⟩,⟨Z1072,(R Z5030 u50 50),Z1072,Z1072⟩,⟨Z1977,(R Z5740 u50 50),Z1977,Z1977⟩,⟨Z2744,Z6884,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z322 71),(R Z4313 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),(R Z5271 u50 50),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2207,(R (R Z5822 u63 63) u127 127),Z2207,Z2207⟩,⟨Z2926,(R Z6992 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z547,(R Z4773 u76 76),Z547,Z547⟩,⟨Z1555,Z5476,Z1555,Z1555⟩,⟨(R u62 Z2354 62),Z6100,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u62 Z3191 62),(R Z7255 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4898 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6420,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,(R Z7520 u82 82),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3787,(R Z7764 u28 28),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5048,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2023 71),Z5759,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2786 62),Z6900,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2239,(R (R (R Z5842 u50 50) u63 63) u127 127),Z2239,Z2239⟩,⟨(R u121 Z2956 121),Z7033,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z638,(R (R Z4815 u76 76) u93 93),Z638,Z638⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5502 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6200,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3306 126),(R Z7343 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z788,(R (R Z4936 u63 63) u127 127),Z788,Z788⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5616 u63 63) u127 127),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,⟨Z3589,(R Z7589 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,Z7821,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5220,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5777 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2828,Z6923,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z430 65),(R Z4599 u50 50),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R (R Z5312 u63 63) u127 127),Z1379,Z1379⟩,⟨(R Z2268 u36 36),(R (R (R Z5862 u50 50) u63 63) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u57 Z3033 57),(R Z7133 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z676,(R Z4852 u76 76),Z676,Z676⟩,⟨(R u1 Z1663 1),(R (R Z5536 u50 50) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,(R Z6276 u104 104),Z2438,Z2438⟩,⟨Z3375,(R Z7434 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R Z4974 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5640 u50 50),Z1898,Z1898⟩,⟨Z2660,(R Z6536 u28 28),Z2660,Z2660⟩,⟨Z3633,Z7621,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1197,(R Z5241 u50 50),Z1197,Z1197⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨(R Z2877 u127 127),Z6965,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z493,(R (R Z4731 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5437 u50 50),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2316,Z6036,Z2316,Z2316⟩,⟨Z3107,(R Z7204 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5561 u93 93),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2481,Z6340,Z2481,Z2481⟩,⟨Z3430,Z7466,Z3430,Z3430⟩⟩,⟨⟨(R u20 Z971 20),Z5004,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1926,(R Z5719 u50 50),Z1926,Z1926⟩,⟨(R u100 Z2698 100),(R Z6636 u104 104),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3690,(R (R Z7692 u28 28) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,Z7728,(R u65 Z31 65)⟩,⟨Z1076,(R (R Z5035 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z5744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,Z6888,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z330 71),Z4340,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5276 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2216,(R (R (R Z5827 u50 50) u63 63) u127 127),Z2216,Z2216⟩,⟨(R Z2930 u104 104),Z7005,(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4777 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1579 u63 63),(R (R Z5487 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2362 62),Z6124,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3195 126),Z7261,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z758,(R (R (R Z4903 u63 63) u76 76) u127 127),Z758,Z758⟩,⟨(R Z1788 u36 36),Z5598,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2550 121),Z6436,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3505,(R Z7532 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,Z7774,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5053 u63 63) u127 127),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R Z2052 u36 36),Z5764,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2803 126),Z6906,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4465 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5298 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,⟨(R u121 Z2960 121),Z7044,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4820 u50 50) u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1639,(R (R Z5507 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2401,Z6224,Z2401,Z2401⟩,⟨Z3319,(R Z7400 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z800,Z4957,Z800,Z800⟩,⟨(R u100 Z1858 100),Z5620,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2643,(R Z6496 u28 28),Z2643,Z2643⟩,⟨Z3595,(R Z7593 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z263,Z3861,(R Z7845 u104 104),Z263⟩,⟨(R u71 Z1167 71),(R Z5225 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5783,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2852,Z6935,Z2852,Z2852⟩⟩,⟨⟨Z444,(R (R Z4647 u63 63) u127 127),Z444,Z444⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨(R u100 Z2273 100),(R (R Z5868 u63 63) u127 127),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3048 121),Z7141,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z682,(R (R (R Z4858 u63 63) u76 76) u127 127),Z682,Z682⟩,⟨(R u65 Z1689 65),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u127 127),(R Z6296 u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3382,Z7438,Z3382,Z3382⟩⟩,⟨⟨Z917,(R (R (R Z4978 u63 63) u93 93) u127 127),Z917,Z917⟩,⟨Z1903,(R (R Z5649 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2664,(R Z6564 u28 28),Z2664,Z2664⟩,⟨Z3644,Z7628,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z297,(R Z3997 u76 76),Z297,Z297⟩,⟨Z1206,Z5245,Z1206,Z1206⟩,⟨(R Z2183 u122 122),(R Z5804 u50 50),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2888,Z6974,Z2888,Z2888⟩⟩,⟨⟨Z514,(R (R Z4737 u76 76) u93 93),Z514,Z514⟩,⟨Z1464,Z5457,Z1464,Z1464⟩,⟨Z2325,Z6052,Z2325,Z2325⟩,⟨(R Z3118 u122 122),Z7225,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4884 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5566 u50 50) u93 93),Z1743,Z1743⟩,⟨Z2499,(R Z6356 u82 82),Z2499,Z2499⟩,⟨Z3441,Z7483,Z3441,Z3441⟩⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),Z5009,(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1937,Z5725,Z1937,Z1937⟩,⟨(R u100 Z2706 100),(R Z6656 u104 104),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3707,Z7697,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33083 ok33083)
