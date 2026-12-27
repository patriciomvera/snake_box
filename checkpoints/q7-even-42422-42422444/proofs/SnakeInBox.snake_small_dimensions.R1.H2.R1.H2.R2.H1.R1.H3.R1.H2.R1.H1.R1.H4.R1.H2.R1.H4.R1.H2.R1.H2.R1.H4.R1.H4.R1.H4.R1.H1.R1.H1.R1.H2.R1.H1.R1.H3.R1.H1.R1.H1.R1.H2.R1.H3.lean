import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s20005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084324429206577840156) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 6124994647185017716744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107619411) (lf 909831590682116158) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 81000833945388945089052676) (lf 918844280247222312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607889) (lf 693631310845132812) (lf 132504104607889) (lf 132504104607889)) (lf 6510321755) (lf 3277079)) (node (node (lf 1220741) (lf 9150449851752004452406) (lf 1220741) (lf 1220741)) (node (lf 1441187619047702576) (lf 6494001593950499291158) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 59930430972003) (lf 3424613)) (node (node (lf 990879889489084556) (lf 125357748158536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 1044926379994693668) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 136348770959400))) (node (node (node (lf 1204359) (lf 7527136358968959959068) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 792708304429416456) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 7969876249829001691198) (lf 65426780905495) (lf 65426780905495)) (lf 1153058410315186392)) (node (node (lf 1187979) (lf 14630469672) (lf 1187979) (lf 1187979)) (node (lf 1507476) (lf 7010510422517748121612) (lf 1507476) (lf 1507476)) (lf 1826911) (lf 3522857)) (node (node (lf 14563942551) (lf 8855464076158700388406) (lf 14563942551) (lf 14563942551)) (node (lf 5033746499) (lf 111060741341206) (lf 5033746499) (lf 5033746499)) (lf 61029942616135) (lf 3375481)) (node (node (lf 14966579355) (lf 126457528238156) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147913) (lf 15570108452) (lf 128106595147913) (lf 128106595147913)) (lf 7584194637) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 8265105201110486532124) (lf 10000343173) (lf 10000343173)) (node (lf 11611226252) (lf 93467615510536) (lf 11611226252) (lf 11611226252)) (node (lf 66526426882121) (lf 122058944790596) (lf 66526426882121) (lf 66526426882121)) (lf 17248821441)) (node (node (lf 1140957193) (lf 7084369473998944649260) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 828747003763834900) (lf 16711622839) (lf 16711622839)) (lf 1008928926440472734) (lf 3375425)) (node (node (lf 972878684649324680) (lf 8265105220901695832128) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6778626117) (lf 972878684917268506) (lf 6778626117) (lf 6778626117)) (lf 9076870068535266394278) (lf 3383707)) (node (node (lf 123708011454623) (lf 123159932829786) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698537163) (lf 8560145025396877279270) (lf 14698537163) (lf 14698537163)) (lf 13577312605488510992432) (lf 1117010364392734806))) (node (node (node (lf 9740061023700435124228) (lf 918828887084204072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 8560172030501967134728) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 3227913)) (node (node (lf 1812127763) (lf 8265105209906579554348) (lf 1812127763) (lf 1812127763)) (node (lf 4362575901) (lf 12349243412) (lf 4362575901) (lf 4362575901)) (lf 9445746397716005191840) (lf 3490125)) (node (node (lf 18143888236557) (lf 9150666030031676768320) (lf 18143888236557) (lf 18143888236557)) (node (lf 56629748359235) (lf 891813892027105312) (lf 56629748359235) (lf 56629748359235)) (lf 62129454227529) (lf 1116978478823964700)) (node (node (lf 15235113123) (lf 126459138850916) (lf 15235113123) (lf 15235113123)) (node (lf 990904631520952460) (lf 855785096081817648) (lf 990904631520952460) (lf 990904631520952460)) (lf 1666396739890462770) (lf 15436177510)))) (node (node (node (node (lf 155659) (lf 8412490002516081475612) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 5903651732698609958920) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569875) (lf 13154844740) (lf 14698569875) (lf 14698569875)) (lf 16577650871)) (node (node (lf 112711552868493) (lf 1117002666804314152) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564880016) (lf 7305604284502109274124) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6510321741) (lf 3244315)) (node (node (lf 10256777031044682629126) (lf 8486421108292781178934) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691323553) (lf 96767089967126) (lf 106115691323553) (lf 106115691323553)) (lf 59930162274341) (lf 3457383)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 972874282441244708) (lf 57730333745223) (lf 57730333745223)) (lf 1080992019110461640) (lf 1035922481355735084))) (node (node (node (lf 1597579) (lf 8412580074508629049372) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 9127100424) (lf 11745452195) (lf 11745452195)) (node (lf 9076798002144061571270) (lf 8191246185913173721150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058409375531192)) (node (node (lf 1695889) (lf 1117015860944044072) (lf 1695889) (lf 1695889)) (node (lf 65424633159703) (lf 96766418878476) (lf 65424633159703) (lf 65424633159703)) (lf 53332690001999) (lf 3211569)) (node (node (lf 10805747849) (lf 131953610063926) (lf 10805747849) (lf 10805747849)) (node (lf 13624713411) (lf 6125039693076896153626) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798886) (lf 3473785)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1044945627757707400) (lf 96768163708966) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315497005) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 119857237147676) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 7305703361494888349704) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 127556637229126) (lf 66526963769417) (lf 66526963769417)) (lf 3195139)) (node (node (lf 3288473609) (lf 7379562415175108132908) (lf 3288473609) (lf 3288473609)) (node (lf 1581241) (lf 7969687075554907602964) (lf 1581241) (lf 1581241)) (lf 1585320401457348696) (lf 3506497)) (node (node (lf 6107144219) (lf 119859653066816) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311491) (lf 108861986488346) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 126452897726475)) (node (node (lf 123705863938193) (lf 131956025983066) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 108862791794726) (lf 42336231399437) (lf 42336231399437)) (lf 132507192074417) (lf 1117015861950873696))) (node (node (node (lf 13490004101) (lf 1116987273641295912) (lf 13490004101) (lf 13490004101)) (node (lf 35737416605737) (lf 122054918258696) (lf 35737416605737) (lf 35737416605737)) (lf 12765561280206010400794) (lf 3195149)) (node (node (lf 14161191059) (lf 9150593961442522431532) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 111060607123476) (lf 4362592303) (lf 4362592303)) (lf 1859683) (lf 3473749)) (node (node (lf 18143888187405) (lf 112163608428616) (lf 18143888187405) (lf 18143888187405)) (node (lf 98530627489893313900199942) (lf 108862389141536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731139051561) (lf 100064886702120)) (node (node (lf 88255274378863047984037892) (lf 9150666050922397696102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6375989319) (lf 7453340386469849055280) (lf 6375989319) (lf 6375989319)) (lf 1859795) (lf 16644104312)))) (node (node (node (node (lf 548883) (lf 7084369465202851627036) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 84671522357256) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531274456747098132) (lf 1044943977549987910) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 206716307161192)) (node (node (lf 112711552966797) (lf 1080976068271767592) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499315) (lf 828750301761896460) (lf 1499315) (lf 1499315)) (lf 6241755165) (lf 3244321)) (node (node (lf 14429708439) (lf 8412679167994082541622) (lf 14429708439) (lf 14429708439)) (node (lf 869299194036617376) (lf 12349259798) (lf 869299194036617376) (lf 869299194036617376)) (lf 13134568226422339960868) (lf 3408241)) (node (node (lf 4228112407) (lf 117661435084876) (lf 4228112407) (lf 4228112407)) (node (lf 48933166948361) (lf 1507364) (lf 48933166948361) (lf 48933166948361)) (lf 16040878251) (lf 864791193341919286))) (node (node (node (lf 7158066364012550996100) (lf 8043681221830785957916) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 6494001586253917896712) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 122058542137406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 208914457788476)) (node (node (lf 1302663) (lf 1117018059967332392) (lf 1302663) (lf 1302663)) (node (lf 105015777091763) (lf 107761535320076) (lf 105015777091763) (lf 105015777091763)) (lf 123710025162959) (lf 3522871)) (node (node (lf 14563844233) (lf 9150485886046581620800) (lf 14563844233) (lf 14563844233)) (node (lf 14161600707) (lf 7969714100451206758426) (lf 14161600707) (lf 14161600707)) (lf 135805726957799) (lf 3219847)) (node (node (lf 53330676293661) (lf 9150593984532266614870) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 891813892429758502) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 1008916276754251848))) (node (node (node (lf 188423) (lf 8855464061865049227292) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 855785093397463048) (lf 7449600047) (lf 7449600047)) (node (lf 136903762043081) (lf 8781650087062056714310) (lf 136903762043081) (lf 136903762043081)) (lf 3285391)) (node (node (lf 11879456909) (lf 9150449846254446313516) (lf 11879456909) (lf 11879456909)) (node (lf 4228210715) (lf 7010483405318030360596) (lf 4228210715) (lf 4228210715)) (lf 123710025212121) (lf 3162439)) (node (node (lf 120407194820755) (lf 123158187999296) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311429) (lf 6494001599448057430048) (lf 125907840311429) (lf 125907840311429)) (lf 57731273498697) (lf 819740903416971292)) (node (node (lf 123708011454609) (lf 125359358771296) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827939107644646129676) (lf 118758396592166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1153054011731804336) (lf 1035953267949748324))) (node (node (node (lf 352267) (lf 12214255656) (lf 352267) (lf 352267)) (node (lf 62126769446953) (lf 666609713080860684) (lf 62126769446953) (lf 62126769446953)) (lf 122610245066955) (lf 3211535)) (node (node (lf 12013756563) (lf 125355869110316) (lf 12013756563) (lf 12013756563)) (node (lf 864796144030826654) (lf 130851816718356) (lf 864796144030826654) (lf 864796144030826654)) (lf 15369789635) (lf 3490139)) (node (node (lf 85837127663781805736230924) (lf 117661166649416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 127554087092256) (lf 127008023060679) (lf 127008023060679)) (lf 66527500509225) (lf 123154362794024)) (node (node (lf 30239724216359) (lf 5460866824533992112136) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 8560172052492199690288) (lf 14966972619) (lf 14966972619)) (lf 2023543) (lf 864776894657396764)))) (node (node (node (node (lf 1204357) (lf 8855256896282189807644) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 6493974564656153624584) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232775721031) (lf 15570763880) (lf 52232775721031) (lf 52232775721031)) (lf 136905775456473)) (node (node (lf 7527046286980775231620) (lf 1080981565829988392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416606357) (lf 855760899175383052) (lf 12416606357) (lf 12416606357)) (lf 15101305037) (lf 3162407)) (node (node (lf 10134659209) (lf 119858981978166) (lf 10134659209) (lf 10134659209)) (node (lf 1153027619828400288) (lf 7969849206241004863510) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 127558718603460) (lf 3359091)) (node (node (lf 12819112095) (lf 123158993305676) (lf 12819112095) (lf 12819112095)) (node (lf 99135754527523827993837576) (lf 972881979022753828) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15973761194) (lf 1026920779927552054))) (node (node (node (lf 1409392645) (lf 8265060165114212745244) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307602444) (lf 91268592222216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973401673) (lf 8781695118660283990078) (lf 5973401673) (lf 5973401673)) (lf 17249018081)) (node (node (lf 1695903) (lf 15435874344) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 127552744914956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1008928926708973774) (lf 3473723)) (node (node (lf 14564139169) (lf 8486421113790339317824) (lf 14564139169) (lf 14564139169)) (node (lf 8338874188302428700867) (lf 7010555466210603302938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608413863) (lf 3441021)) (node (node (lf 10805829789) (lf 9150621006130030886998) (lf 10805829789) (lf 10805829789)) (node (lf 13893214411) (lf 999900283486847014) (lf 13893214411) (lf 13893214411)) (lf 16040911023) (lf 1117004866834595916))) (node (node (node (lf 1237127) (lf 9150666010240467468316) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 7305766411889671651336) (lf 16040468655) (lf 16040468655)) (node (lf 15101272265) (lf 127557845188696) (lf 15101272265) (lf 15101272265)) (lf 3547567)) (node (node (lf 792721505079361672) (lf 8412634126500250615852) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 532541) (lf 91269397528596) (lf 532541) (lf 532541)) (lf 123709890961569) (lf 3424585)) (node (node (lf 981870491076804746) (lf 125357211287616) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026930679425286276) (lf 91270202834976) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500755017) (lf 1008892087498440732)) (node (node (lf 11476983971) (lf 131956428636256) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 8560289140584953397286) (lf 121509793800333) (lf 121509793800333)) (lf 974947) (lf 15301959780))) (node (node (node (lf 1400971) (lf 1026926274868150312) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 7305577262904345001996) (lf 132504104607919) (lf 132504104607919)) (lf 999920078253801626) (lf 3195157)) (node (node (lf 1220755) (lf 136350985551916) (lf 1220755) (lf 1220755)) (node (lf 864796144030826654) (lf 87970996813846) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007331) (lf 3490145)) (node (node (lf 121506840682637) (lf 123158724870216) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 855775192826560548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803303) (lf 126453166161960)) (node (node (lf 56628540137507) (lf 5682263782215928414216) (lf 56628540137507) (lf 56628540137507)) (node (lf 16040845519) (lf 122057602613296) (lf 16040845519) (lf 16040845519)) (lf 7986798679) (lf 1080949679992406044))))) (node (node (node (node (node (lf 155653) (lf 7379472334386467536924) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 6493929528659879837704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 12752191550) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 81000834017446539126980612) (lf 1026930672914726952) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 6125012663782550487052) (lf 864788446912544912) (lf 864788446912544912)) (lf 761947) (lf 3293463)) (node (node (lf 10537312389) (lf 105565330604086) (lf 10537312389) (lf 10537312389)) (node (lf 1441187619047702560) (lf 91269531746326) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 57731139264581) (lf 3457381)) (node (node (lf 990878240020267148) (lf 9150620998433449492552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 101166881308708) (lf 48933166964805) (lf 48933166964805)) (lf 136904835899593) (lf 1105960))) (node (node (node (lf 1597575) (lf 7896071240443822080028) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 101164196855816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 122610110882003) (lf 8560172060188781084734) (lf 122610110882003) (lf 122610110882003)) (lf 1153058410315186360)) (node (node (lf 1187975) (lf 1026943867054456872) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 91268860657676) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3195179)) (node (node (lf 12416376969) (lf 125356540198966) (lf 12416376969) (lf 12416376969)) (node (lf 5570617411) (lf 118757322850326) (lf 5570617411) (lf 5570617411)) (lf 61029942616103) (lf 3408249)) (node (node (lf 12819095703) (lf 9150666036628746534988) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906181) (lf 828759099599880230) (lf 128107668906181) (lf 128107668906181)) (lf 7584194605) (lf 963875882433953856))) (node (node (node (lf 13221568645) (lf 9150548916650155622428) (lf 13221568645) (lf 13221568645)) (node (lf 11812577420) (lf 8191120055436793167880) (lf 11812577420) (lf 11812577420)) (node (lf 6510288969) (lf 127556503011396) (lf 6510288969) (lf 6510288969)) (lf 1157561459784024256)) (node (node (lf 2214731789) (lf 7527091331768779194412) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 7010456383720266088468) (lf 12953526455) (lf 12953526455)) (lf 1004422578034032798) (lf 3408193)) (node (node (lf 972878685320429704) (lf 9150548936441364922432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 97926681079912863791333380) (lf 999900282681540634) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8781695141208057757862) (lf 85770966892555)) (node (node (lf 10805813393) (lf 125358956118106) (lf 10805813393) (lf 10805813393)) (node (lf 14698504387) (lf 8781505954281794551846) (lf 14698504387) (lf 14698504387)) (lf 1657386792662138928) (lf 14362402902))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 108860778528776) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3260681)) (node (node (lf 10134659219) (lf 8412679162496524402732) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 8560145015501272629268) (lf 4094009373) (lf 4094009373)) (lf 1153045214564941984) (lf 3375445)) (node (node (lf 33537319477275) (lf 131954281152576) (lf 33537319477275) (lf 33537319477275)) (node (lf 47834058006599) (lf 12349341728) (lf 47834058006599) (lf 47834058006599)) (lf 62129454227497) (lf 10470088732)) (node (node (lf 1017911383730471075) (lf 9150666049822886068324) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 120960037978252) (lf 12349472816) (lf 120960037978252) (lf 120960037978252)) (lf 2023651) (lf 1117024658312331376)))) (node (node (node (node (lf 286731) (lf 8486276978811053899804) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 6125012661583527231496) (lf 26940786663461) (lf 26940786663461)) (node (lf 981902380672499858) (lf 1044942878038360132) (lf 981902380672499858) (lf 981902380672499858)) (lf 1117028512710705334)) (node (node (lf 95118293049477) (lf 13422362664) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564863632) (lf 7969687071156861091852) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6510321693) (lf 3391773)) (node (node (lf 10256777044239291965446) (lf 8855355989767643299894) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288670369) (lf 7969786155846221561878) (lf 106115288670369) (lf 106115288670369)) (lf 13134568226422340206660) (lf 3244399)) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 1044931877552914468) (lf 48933166964745) (lf 48933166964745)) (lf 1117020816129425608) (lf 1080958477629521964))) (node (node (node (lf 1335443) (lf 8486367050803601473564) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 972852292208590856) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8191327264458147414166) (lf 8560181067388035842110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 893021)) (node (node (lf 1302667) (lf 15033172008) (lf 1302667) (lf 1302667)) (node (lf 11437512784544503578662) (lf 855785093665898508) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025195735) (lf 3359031)) (node (node (lf 12416458901) (lf 136351656640566) (lf 12416458901) (lf 12416458901)) (node (lf 14161584323) (lf 828750302701420570) (lf 14161584323) (lf 14161584323)) (lf 108203214755541699262988326) (lf 3506553)) (node (node (lf 1318945) (lf 8412724221582542372950) (lf 1318945) (lf 1318945)) (node (lf 8560262138234951729288) (lf 7969786164642314584102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1957999) (lf 12886040640))) (node (node (node (lf 882786900221427845) (lf 8486511165991677591580) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3154468903) (lf 96766150443016) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509769) (lf 130855172161606) (lf 123709622509769) (lf 123709622509769)) (lf 3219847)) (node (node (lf 3288604689) (lf 7527136367765052981292) (lf 3288604689) (lf 3288604689)) (node (lf 16711688377) (lf 720657306655916052) (lf 16711688377) (lf 16711688377)) (lf 12986944728738600517664) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 8486511185782886891584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840344261) (lf 747685501624156192) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 131950455947275)) (node (node (lf 12953329809) (lf 136354072559706) (lf 12953329809) (lf 12953329809)) (node (lf 59928551710733) (lf 8191246172719034187814) (lf 59928551710733) (lf 59928551710733)) (lf 141303419363505) (lf 15033491552))) (node (node (node (lf 900799099506311300) (lf 11543085096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672361) (lf 127552476479496) (lf 62125695672361) (lf 62125695672361)) (lf 122610379350227) (lf 3244301)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (node (lf 4362592287) (lf 118757188632596) (lf 4362592287) (lf 4362592287)) (lf 6913040483) (lf 3490133)) (node (node (lf 33537319477269) (lf 8265105225299742343240) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 111061412429856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66528037642313) (lf 105562176487464)) (node (node (lf 10773348921001831055364) (lf 131956831289446) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449731143) (lf 7969849220534656024624) (lf 7449731143) (lf 7449731143)) (lf 1859763) (lf 16644137080)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264961085922410414108) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 8191047997842755108872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531274456344330260) (lf 13557497930) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 206716307161176)) (node (node (lf 6346382602072256233604) (lf 1117004865827602472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466531) (lf 7010483400919983849484) (lf 1466531) (lf 1466531)) (lf 15101305051) (lf 3277089)) (node (node (lf 14429905047) (lf 8486466144289054965814) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119024) (lf 972878684648833046) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108474425541) (lf 3457393)) (node (node (lf 6375596055) (lf 8265123241897275113548) (lf 6375596055) (lf 6375596055)) (node (lf 57729259970569) (lf 127555697704996) (lf 57729259970569) (lf 57729259970569)) (lf 16040681643) (lf 963870384875814966))) (node (node (node (lf 872488965) (lf 9150485866255372320796) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 828753600028393480) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 127556100358206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105565)) (node (node (lf 1433735) (lf 15301640232) (lf 1433735) (lf 1433735)) (node (lf 105015642841255) (lf 8560172032700990390284) (lf 105015642841255) (lf 105015642841255)) (lf 123710025162911) (lf 3359035)) (node (node (lf 14564139157) (lf 109964048269376) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 855768595756777498) (lf 15235342531) (lf 15235342531)) (lf 131407277777095) (lf 3375485)) (node (node (lf 53330676293649) (lf 123159664394326) (lf 53330676293649) (lf 53330676293649)) (node (lf 99739700883462732043010058) (lf 909828290939273254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194319) (lf 1117002667811340360))) (node (node (node (lf 319495) (lf 125354795368476) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 12349145096) (lf 11879702699) (lf 11879702699)) (node (lf 14564384969) (lf 127556905664586) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (node (lf 1414164371881738282) (lf 7305631310497920057364) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 141302345490649) (lf 3227975)) (node (node (lf 711654513434574986) (lf 8486529200181396406336) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026932878649893058) (lf 828753601639006240) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 57731273498665) (lf 864776899690758172)) (node (node (lf 8265006124671624773776) (lf 9150621011627589025888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 121509793849541) (lf 122056931524646) (lf 121509793849541) (lf 121509793849541)) (lf 132507124957360) (lf 1080989264223535204))) (node (node (node (lf 614411) (lf 918839882200645672) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 6124985642184786214924) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 122610245001371) (lf 3244303)) (node (node (lf 14161240211) (lf 126455380754476) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550638) (lf 828747003898052630) (lf 105565935550638) (lf 105565935550638)) (lf 15369789603) (lf 3318163)) (node (node (lf 88521223397517) (lf 9150566955237920948296) (lf 88521223397517) (lf 88521223397517)) (node (lf 127007486173379) (lf 8560262115688654241824) (lf 127007486173379) (lf 127007486173379)) (lf 132506789404901) (lf 125353386082344)) (node (node (lf 56628540153895) (lf 5682227753418909384712) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 108863462883376) (lf 16040714443) (lf 16040714443)) (lf 8121147495) (lf 981870486713860124)))) (node (node (node (node (lf 1335429) (lf 9150404801462079504412) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 828750301493461000) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232775720983) (lf 1044953873154637912) (lf 52232775720983) (lf 52232775720983)) (lf 141303956185305)) (node (node (lf 385055) (lf 1117010363385823272) (lf 385055) (lf 385055)) (node (lf 1507506) (lf 882782497342259212) (lf 1507506) (lf 1507506)) (lf 15101304989) (lf 3211559)) (node (node (lf 12416376981) (lf 8486511180285328752694) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 8191210135125922136086) (lf 1597507) (lf 1597507)) (lf 15369781444) (lf 3391859)) (node (node (lf 14966595743) (lf 8855464088253328293964) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 1044942872669356068) (lf 119310502125765) (lf 119310502125765)) (lf 15973564586) (lf 1035927979182309430))) (node (node (node (lf 4630618117) (lf 8412634117704157593628) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 7969741112153366380552) (lf 97318390292621) (lf 97318390292621)) (node (lf 8120901719) (lf 108864805060676) (lf 8120901719) (lf 8120901719)) (lf 17249018049)) (node (node (lf 1695919) (lf 1117024657037197352) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 82473304375316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8265145767599913156766) (lf 3506491)) (node (node (lf 14564139145) (lf 8855355995265201438784) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 855785094605422618) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3473789)) (node (node (lf 123705863954589) (lf 126458199326806) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 1044936279760633894) (lf 120410282221763) (lf 120410282221763)) (lf 1080995317645164718) (lf 13691347020))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 104462731952136) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 130856380121176) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 1543675923) (lf 8855355984270085161004) (lf 1543675923) (lf 1543675923)) (node (lf 499757) (lf 7969759133148945661972) (lf 499757) (lf 499757)) (lf 141302345441441) (lf 3457353)) (node (node (lf 981871590588432522) (lf 8855473088855513284672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 8191102054232423186464) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66527500754985) (lf 1008892087766876188)) (node (node (lf 12013854883) (lf 136354475212896) (lf 12013854883) (lf 12013854883)) (node (lf 120960038027460) (lf 8781650069469870669862) (lf 120960038027460) (lf 120960038027460)) (lf 974931) (lf 1080990363735162982))) (node (node (node (lf 1663115) (lf 1035933474257109032) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 81373255860236) (lf 106114751766673) (lf 106114751766673)) (lf 990912328639266970) (lf 3162391)) (node (node (lf 10537312403) (lf 7379562420672666271798) (lf 10537312403) (lf 10537312403)) (node (lf 105015575691422) (lf 747680004066017302) (lf 105015575691422) (lf 105015575691422)) (lf 1859779) (lf 3514795)) (node (node (lf 121506572181645) (lf 8486529204579442917448) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 891803990382395428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789404873) (lf 131950455947304)) (node (node (lf 56628540203047) (lf 5903624711100845686792) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 127555160834096) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 1116978477548240924))))) (node (node (node (node (node (lf 286725) (lf 7527046286976412385308) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 7305586267904576503816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 972881985465417790) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 95118293082253) (lf 1035937872303685672) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880044) (lf 828747003226963980) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6241869853) (lf 3326231)) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 1441187618913386528) (lf 828759098526138390) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 59930162520133) (lf 3506533)) (node (node (lf 990879889489035404) (lf 126457259802696) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 891809487940616228) (lf 57729259987013) (lf 57729259987013)) (lf 136905372803273) (lf 1138728))) (node (node (node (lf 1204363) (lf 8043645193033766928412) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 855758700152127496) (lf 11745468587) (lf 11745468587)) (node (lf 119311441748167) (lf 108864402407486) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410315055288)) (node (node (lf 1302673) (lf 1035951066443415592) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 8560036924712169029644) (lf 30239992635415) (lf 30239992635415)) (lf 53332690034767) (lf 3457325)) (node (node (lf 14563860617) (lf 8855473083357955145782) (lf 14563860617) (lf 14563860617)) (node (lf 6644359235) (lf 8560262110191096102934) (lf 6644359235) (lf 6644359235)) (lf 57731273252903) (lf 3424633)) (node (node (lf 14966579351) (lf 131955086458956) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 7010555472807673069606) (lf 128106595131529) (lf 128106595131529)) (lf 7315693645) (lf 981890281211904064))) (node (node (node (lf 10000375941) (lf 117658213859356) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 828759097586614280) (lf 3288719403) (lf 3288719403)) (node (lf 8120967257) (lf 130855037943876) (lf 8120967257) (lf 8120967257)) (lf 3162371)) (node (node (lf 3288473613) (lf 9150404810258172526636) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 7305604288900155785236) (lf 136902151184567) (lf 136902151184567)) (lf 1843297) (lf 3440961)) (node (node (lf 972878685320413320) (lf 117660629778496) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 112713432342723) (lf 107762474844186) (lf 112713432342723) (lf 112713432342723)) (lf 9076843046387410583718) (lf 9060024331)) (node (node (lf 12953329821) (lf 8855473103149164445786) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 107763280150566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1657386792527921200) (lf 14630838362))) (node (node (node (lf 9740205152082650513412) (lf 1035922479140667432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 111059801817096) (lf 16040583343) (lf 16040583343)) (lf 12765570287955625001034) (lf 3293449)) (node (node (lf 10403094675) (lf 117659287601196) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 107762072190996) (lf 1564735) (lf 1564735)) (lf 1153045214564909216) (lf 3391829)) (node (node (lf 15944730714125) (lf 136352327729216) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 107762877497376) (lf 56630151028807) (lf 56630151028807)) (lf 66527500738633) (lf 10470121500)) (node (node (lf 55528357437477) (lf 131956697071716) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 972878686393663536) (lf 5302214727) (lf 5302214727)) (lf 2023635) (lf 16107233392)))) (node (node (node (node (lf 548875) (lf 9150359765465805717532) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 7231817306008113594376) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973254165) (lf 13289062470) (lf 5973254165) (lf 5973254165)) (lf 2039929)) (node (node (lf 112710479093893) (lf 963882476215304232) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 720652908609404940) (lf 1466419) (lf 1466419)) (lf 761933) (lf 3490077)) (node (node (lf 84023517546408279781031942) (lf 112162400469046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197695665) (lf 855785094336987158) (lf 141300197695665) (lf 141300197695665)) (lf 13134568226422340206628) (lf 3285391)) (node (node (lf 4228112411) (lf 8265105227498765598796) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 104465953177636) (lf 57729259986953) (lf 57729259986953)) (lf 1117024664621465800) (lf 11543085063))) (node (node (node (lf 1597587) (lf 9150449837458353291292) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1044909887320260616) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 8781541996272953114686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 892989)) (node (node (lf 1433739) (lf 1035953265466703912) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 12349177868) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025195727) (lf 3408183)) (node (node (lf 14563942549) (lf 8265042170506912530496) (lf 14563942549) (lf 14563942549)) (node (lf 15235326147) (lf 7010483408616565243930) (lf 15235326147) (lf 15235326147)) (lf 131407277777123) (lf 3539321)) (node (node (lf 35736342749213) (lf 8486511197877514797142) (lf 35736342749213) (lf 35736342749213)) (node (lf 1044953874296258696) (lf 8560081975002093977638) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1648379043718479918) (lf 918844284475113544))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 7969786148149640167432) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930391) (lf 8191327255104513048646) (lf 136904298930391) (lf 136904298930391)) (lf 3227907)) (node (node (lf 9731940489) (lf 8043645201829859950636) (lf 9731940489) (lf 9731940489)) (node (lf 2039993) (lf 6125039689778361270292) (lf 2039993) (lf 2039993)) (lf 1585320401457315872) (lf 3547567)) (node (node (lf 120407194837147) (lf 8855446067257749012544) (lf 120407194837147) (lf 120407194837147)) (node (lf 112713432342661) (lf 792721498568949792) (lf 112713432342661) (lf 112713432342661)) (lf 62129454243941) (lf 774704907143184412)) (node (node (lf 15100813457) (lf 8486529217773582450784) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 8560181054193896308774) (lf 59928551661581) (lf 59928551661581)) (lf 141303419314353) (lf 15033524320))) (node (node (node (lf 106507) (lf 864791188308672552) (lf 106507) (lf 106507)) (node (lf 62126769446957) (lf 130851011411976) (lf 62126769446957) (lf 62126769446957)) (lf 122610379350219) (lf 3260685)) (node (node (lf 12013723795) (lf 8855464070661142249516) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 122055723565076) (lf 35738356211759) (lf 35738356211759)) (lf 15504023779) (lf 3359067)) (node (node (lf 85837127663781805736280084) (lf 8412679177889687191624) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497987) (lf 118757993938976) (lf 118210990497987) (lf 118210990497987)) (lf 66528037642281) (lf 109960491499560)) (node (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 8191210149419573297200) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 774704900767809564)))) (node (node (node (node (lf 1106053) (lf 8412535038512355262492) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 720650709586149384) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531274456746983444) (lf 14497022040) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 206716307046488)) (node (node (lf 7526974222789667537028) (lf 13690830888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466515) (lf 7305631306099873546252) (lf 1466515) (lf 1466515)) (lf 14832853197) (lf 3195173)) (node (node (lf 7896026205551422750854) (lf 9150548930943806783542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1153027620231119008) (lf 999900282413105174) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 127558718603460) (lf 3482023)) (node (node (lf 10805829787) (lf 119860458373196) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745161) (lf 130854232637476) (lf 57730333745161) (lf 57730333745161)) (lf 15235375275) (lf 981884783653765174))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 7010510420318724866056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 8191327250706466537534) (lf 1777753) (lf 1777753)) (lf 2097372)) (node (node (lf 1695879) (lf 1080990361923141672) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 108861046964236) (lf 105015642841239) (lf 105015642841239)) (lf 122610245099727) (lf 3391803)) (node (node (lf 12416458889) (lf 7896125303430559924288) (lf 12416458889) (lf 12416458889)) (node (lf 14161633475) (lf 7010510430214329516058) (lf 14161633475) (lf 14161633475)) (lf 131407277777063) (lf 3391869)) (node (node (lf 10625612834976808796176) (lf 9150611998930776129622) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175202411205714526218) (lf 12349390886) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194287) (lf 13422878792))) (node (node (node (lf 581639) (lf 8855473069064303984668) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1044936277747367944) (lf 11879702695) (lf 11879702695)) (node (lf 16711885015) (lf 130855440597066) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (node (lf 1414164371881738266) (lf 87970862596116) (lf 1414164371881738266) (lf 1414164371881738266)) (lf 123710025179297) (lf 3260743)) (node (node (lf 8043492070650799079562) (lf 8855464081656258527296) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 918844288368394372) (lf 7305658338692754096160) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528037642343) (lf 963856091224653852)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 127554489745446) (lf 112713566560397) (lf 112713566560397)) (lf 140753663541424) (lf 1117018060974129252))) (node (node (node (lf 1155211) (lf 963875879145439272) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 828743704692031500) (lf 106114751783085) (lf 106114751783085)) (lf 999920078253867210) (lf 3260687)) (node (node (lf 1220629) (lf 9150666019036560490540) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 6125039690877872898070) (lf 105565935550622) (lf 105565935550622)) (lf 1892579) (lf 3408225)) (node (node (lf 121506572230797) (lf 119860189937736) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023044291) (lf 792724797103849508) (lf 127008023044291) (lf 127008023044291)) (lf 136904835916005) (lf 125353654517800)) (node (node (lf 30239724199971) (lf 5903588682303826657288) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966972615) (lf 111062486171696) (lf 14966972615) (lf 14966972615)) (lf 8121147479) (lf 1008892084880736284)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 87970057289736) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106488855) (lf 7305793463174249873470) (lf 48934106488855) (lf 48934106488855)) (lf 141303956185273)) (node (node (lf 647215) (lf 14362001448) (lf 647215) (lf 647215)) (node (lf 12349489300) (lf 9395535884) (lf 12349489300) (lf 12349489300)) (lf 14832738461) (lf 3227943)) (node (node (lf 14563860629) (lf 9150593966940080570422) (lf 14563860629) (lf 14563860629)) (node (lf 4765294659) (lf 107762206408726) (lf 4765294659) (lf 4765294659)) (lf 15571132612) (lf 3506547)) (node (node (lf 10671579287) (lf 9150611993433217990732) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147973) (lf 13288128548) (lf 128106595147973) (lf 128106595147973)) (lf 15168258218) (lf 12214255623))) (node (node (node (lf 4630683653) (lf 9150503880653881835548) (lf 4630683653) (lf 4630683653)) (node (lf 11812577450) (lf 8560036922513145774088) (lf 11812577450) (lf 11812577450)) (node (lf 53332287348809) (lf 111063828348996) (lf 53332287348809) (lf 53332287348809)) (lf 17248952545)) (node (node (lf 7600842271574581133446) (lf 16107044904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526455) (lf 693635708891643924) (lf 12953526455) (lf 12953526455)) (lf 1008928926708973726) (lf 3522875)) (node (node (lf 828750302433935496) (lf 9150503900445091135552) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5167980613) (lf 882806692369694746) (lf 5167980613) (lf 5167980613)) (lf 135805189808295) (lf 3506557)) (node (node (lf 12953329823) (lf 9150666042126304673878) (lf 12953329823) (lf 12953329823)) (node (lf 13758980291) (lf 7305766428382346068006) (lf 13758980291) (lf 13758980291)) (lf 1974385) (lf 1008923973335646294))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 8560145008904202862600) (lf 12819226795) (lf 12819226795)) (node (lf 16711885001) (lf 8781695136252470034526) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 1812111379) (lf 9150503889449974857772) (lf 1812111379) (lf 1812111379)) (node (lf 499741) (lf 96766955749396) (lf 499741) (lf 499741)) (lf 1153045214564942040) (lf 3162443)) (node (node (lf 1286173) (lf 9150620994035402981440) (lf 1286173) (lf 1286173)) (node (lf 1026932878649892996) (lf 96767761055776) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 57731273269289) (lf 1026906486007955484)) (node (node (lf 15235080355) (lf 8855473108646722584676) (lf 15235080355) (lf 15235080355)) (node (lf 112713499443340) (lf 972878685991010346) (lf 112713499443340) (lf 112713499443340)) (lf 811091) (lf 1117019160754192486))) (node (node (node (lf 42334217805837) (lf 1116998268757737512) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607917) (lf 5682272791614206427148) (lf 132504104607917) (lf 132504104607917)) (lf 999919527894007962) (lf 3211543)) (node (node (lf 10537312389) (lf 7527136373262611120182) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 792716001010810902) (lf 1581121) (lf 1581121)) (lf 1859747) (lf 3375461)) (node (node (lf 720662262378037388) (lf 8855464086054305038408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489772093574) (lf 11140382756) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136904835915977) (lf 131950724382760)) (node (node (lf 88858040197222780681601030) (lf 81372987424776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 712787) (lf 8560262124484747264048) (lf 712787) (lf 712787)) (lf 7986667575) (lf 10469310492))))) (node (node (node (node (node (lf 548869) (lf 7895981168451274506268) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 82472499068936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698569923) (lf 999903583229689918) (lf 14698569923) (lf 14698569923)) (lf 16577781943)) (node (node (lf 112710479126669) (lf 1080973869248479272) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080961229026328720) (lf 7010456379322219577356) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 794717) (lf 3195163)) (node (node (lf 10256632915856606773254) (lf 109963377180726) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 7305703369191469744150) (lf 106115691389105) (lf 106115691389105)) (lf 59930430971973) (lf 3539301)) (node (node (lf 2214846491) (lf 9150666034429723279432) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 11811553316) (lf 40136939708425) (lf 40136939708425)) (lf 1117024664621465828) (lf 819749699509993516))) (node (node (node (lf 1335435) (lf 8265006121918684200988) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 891787497707962376) (lf 11611234467) (lf 11611234467)) (node (lf 122610110881943) (lf 7969885257028256448574) (lf 122610110881943) (lf 122610110881943)) (lf 1121531562716496056)) (node (node (lf 1433745) (lf 1080987063388209192) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 7969759128750899150860) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034719) (lf 3522861)) (node (node (lf 14564139159) (lf 126456051843126) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 720660605190799386) (lf 13356277955) (lf 13356277955)) (lf 61029808136231) (lf 3449251)) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 972888033719779464) (lf 7305703377987562766374) (lf 972888033719779464) (lf 972888033719779464)) (lf 7315693613) (lf 1116998269764829248))) (node (node (node (lf 13221601413) (lf 8265123215508996046876) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 7010555456314998652936) (lf 3288719399) (lf 3288719399)) (node (lf 8120901705) (lf 118760544075846) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 84672327663636) (lf 16711622839) (lf 16711622839)) (lf 53332690018337) (lf 3473729)) (node (node (lf 1269787) (lf 8265123235300205346880) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 8560172040397571784730) (lf 125907571876035) (lf 125907571876035)) (lf 9076870068535266164902) (lf 105562176487435)) (node (node (lf 15100813469) (lf 126458467762266) (lf 15100813469) (lf 15100813469)) (node (lf 1679437) (lf 8560172046994641551398) (lf 1679437) (lf 1679437)) (lf 141303419363561) (lf 14630871130))) (node (node (node (lf 9731907717) (lf 1080958476085461032) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 118756383326216) (lf 1450033) (lf 1450033)) (lf 12765570287955625000986) (lf 3178765)) (node (node (lf 12013707411) (lf 119858310889516) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 108861583835156) (lf 4362592311) (lf 4362592311)) (lf 1153045214430691488) (lf 3424597)) (node (node (lf 33537051025429) (lf 8265060189303468556360) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630687899719) (lf 8560172043696106668064) (lf 56630687899719) (lf 56630687899719)) (lf 66527500738601) (lf 94567060045864)) (node (node (lf 10773096719422698307588) (lf 136354743648356) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6375989323) (lf 1044936280431722544) (lf 6375989323) (lf 6375989323)) (lf 2023603) (lf 16107266160)))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 7453178234893030866952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531274456747098180) (lf 999907981276201030) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 1693419988264484952)) (node (node (lf 112711552835717) (lf 1026932871938015272) (lf 112711552835717) (lf 112711552835717)) (node (lf 450611) (lf 6125039685380314759180) (lf 450611) (lf 450611)) (lf 761885) (lf 3178785)) (node (node (lf 14429642899) (lf 8265105215404137693238) (lf 14429642899) (lf 14429642899)) (node (lf 141300197630113) (lf 909828289865531414) (lf 141300197630113) (lf 141300197630113)) (lf 13134550210374361710628) (lf 3309935)) (node (node (lf 6375596059) (lf 8412679180088710447180) (lf 6375596059) (lf 6375596059)) (node (lf 57730333745221) (lf 108863999754276) (lf 57730333745221) (lf 57730333745221)) (lf 1117024664621449416) (lf 11543085067))) (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 59926672416811) (lf 6272640657369000624136) (lf 59926672416811) (lf 59926672416811)) (node (lf 9076770979996205891734) (lf 118760007204926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 761917)) (node (node (lf 1695883) (lf 1080989262411497512) (lf 1695883) (lf 1695883)) (node (lf 11437512780695877238806) (lf 7969849200743446724620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123710025195679) (lf 3424567)) (node (node (lf 12416360585) (lf 8486403099391829803072) (lf 12416360585) (lf 12416360585)) (node (lf 13624729795) (lf 7305631313796454940698) (lf 13624729795) (lf 13624729795)) (lf 128108608643271) (lf 3187075)) (node (node (lf 35736342732817) (lf 8855446079352376918102) (lf 35736342732817) (lf 35736342732817)) (node (lf 1044953874296242312) (lf 855785095410728998) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 13503521126143398363182) (lf 963880280480464968))) (node (node (node (lf 73735) (lf 8486529180390187106332) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 8560081958509419560968) (lf 7449468967) (lf 7449468967)) (node (lf 15101272279) (lf 8560289158177139441734) (lf 15101272279) (lf 15101272279)) (lf 3252619)) (node (node (lf 10805715085) (lf 8486367059599694495788) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 828750302298767380) (lf 16711688377) (lf 16711688377)) (lf 1585320401323098144) (lf 3227973)) (node (node (lf 120407060603027) (lf 9150593972437638709312) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571875973) (lf 10737713184) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755045) (lf 819740903148535836)) (node (node (lf 15101075617) (lf 9150612004428334268512) (lf 15101075617) (lf 15101075617)) (node (lf 12249124504285601153092) (lf 111061815083046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 140753663541480) (lf 1035953267681312868))) (node (node (node (lf 221195) (lf 1116992771199516712) (lf 221195) (lf 221195)) (node (lf 35737416572945) (lf 8560262102494514708488) (lf 35737416572945) (lf 35737416572945)) (lf 121510733439179) (lf 3162383)) (node (node (lf 14161207443) (lf 9150611975841031946284) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 127553281785876) (lf 35738356211743) (lf 35738356211743)) (lf 1876195) (lf 3391835)) (node (node (lf 85837127663781805736280076) (lf 9150548940839411433544) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007083520195) (lf 122056528871456) (lf 127007083520195) (lf 127007083520195)) (lf 62129453998121) (lf 117656804573224)) (node (node (lf 30239321546787) (lf 136355548954736) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893198023) (lf 107763951239216) (lf 13893198023) (lf 13893198023)) (lf 135255098540210) (lf 819740897712603164)))) (node (node (node (node (lf 1138821) (lf 8486322014807327686684) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 6125039683181291503624) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 14899675230) (lf 1761367) (lf 1761367)) (lf 141303956300009)) (node (node (lf 7527046280383705464964) (lf 1008923970718318632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 87970325725196) (lf 12282388627) (lf 12282388627)) (lf 14832853149) (lf 3309861)) (node (node (lf 10805764245) (lf 117659958689846) (lf 10805764245) (lf 10805764245)) (node (lf 1153027620231053472) (lf 7305766419586253045782) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15571132642) (lf 3539313)) (node (node (lf 10805829783) (lf 9150593979034708475980) (lf 10805829783) (lf 10805829783)) (node (lf 12101532535098123534404) (lf 882809985133166628) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15973761226) (lf 1008906381418037302))) (node (node (node (lf 2483101701) (lf 8043699236229295472668) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 7305658325498614562824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510288983) (lf 8560262132181328658494) (lf 6510288983) (lf 6510288983)) (lf 17249018097)) (node (node (lf 1433759) (lf 1117019159478976552) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 122055186694156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122610245099679) (lf 3440955)) (node (node (lf 14563942537) (lf 8265060184905422045248) (lf 14563942537) (lf 14563942537)) (node (lf 15235375299) (lf 8560036932408750424090) (lf 15235375299) (lf 15235375299)) (lf 135805324288199) (lf 3416479)) (node (node (lf 10625756950164884652048) (lf 125358687682646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 120410416455883) (lf 972878685722574886) (lf 120410416455883) (lf 120410416455883)) (lf 16040911055) (lf 1035940073541779532))) (node (node (node (lf 1122439) (lf 126454307012636) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 7231979435594699227144) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930377) (lf 122060286967896) (lf 136904298930377) (lf 136904298930377)) (lf 3514795)) (node (node (lf 11879587985) (lf 7896125292435443646508) (lf 11879587985) (lf 11879587985)) (node (lf 1414163271698956314) (lf 9932406804) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 141302345490593) (lf 3342663)) (node (node (lf 981871590655615114) (lf 9150611986836148224064) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412634141899923931268) (lf 7453232291282698944544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454243881) (lf 981870490002604060)) (node (node (lf 2886000675) (lf 9150666047623862812768) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 8560262118987189125158) (lf 121509793849485) (lf 121509793849485)) (lf 140753663492272) (lf 1117018061242564708))) (node (node (node (lf 1269899) (lf 1008911876090232872) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 7010429357724455305228) (lf 132503030849709) (lf 132503030849709)) (lf 999920078253867162) (lf 3293455)) (node (node (lf 1243008891726479364) (lf 131952938975276) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105565935485086) (lf 828750302432985110) (lf 105565935485086) (lf 105565935485086)) (lf 15504007363) (lf 3440993)) (node (node (lf 88521223348365) (lf 9150593976835685220424) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 101166210138148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 128108608659657) (lf 126452897726504)) (node (node (lf 56628003266595) (lf 76974940848136) (lf 56628003266595) (lf 56628003266595)) (node (lf 16040714439) (lf 118759067680816) (lf 16040714439) (lf 16040714439)) (lf 8121147447) (lf 1035913683047612444)))) (node (node (node (node (lf 1138823) (lf 7379562406379015110684) (lf 1138823) (lf 1138823)) (node (lf 10920940892388331929636) (lf 747672307484622856) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 52232641372183) (lf 107764890763326) (lf 52232641372183) (lf 52232641372183)) (lf 136904835801273)) (node (node (lf 81605370723245044590002182) (lf 1008926169741606952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1458324) (lf 6494001588452941152268) (lf 1458324) (lf 1458324)) (lf 1008927827197264028) (lf 3309863)) (node (node (lf 12416458903) (lf 123157516910646) (lf 12416458903) (lf 12416458903)) (node (lf 5033730115) (lf 108861718052886) (lf 5033730115) (lf 5033730115)) (lf 1892455) (lf 3252619)) (node (node (lf 12819095707) (lf 125358016593996) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906183) (lf 14496235556) (lf 128107668906183) (lf 128107668906183)) (lf 7584194661) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 112160655638556) (lf 9463472261) (lf 9463472261)) (node (lf 96768634470540) (lf 7453250292487068925960) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526963769431) (lf 118760409858116) (lf 66526963769431) (lf 66526963769431)) (lf 17248952513)) (node (node (lf 1187857) (lf 16643981352) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 6125012668180596998164) (lf 1515703) (lf 1515703)) (lf 1008928926708908190) (lf 3350935)) (node (node (lf 972865490509791368) (lf 112163071557696) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6778593349) (lf 12349292570) (lf 6778593349) (lf 6778593349)) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 15100813471) (lf 136353804124246) (lf 15100813471) (lf 15100813471)) (node (lf 14698520779) (lf 7969849215037097885734) (lf 14698520779) (lf 14698520779)) (lf 1657386792662171752) (lf 1080981567373705302))) (node (node (node (lf 1122313) (lf 864785690750451752) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 107761266884616) (lf 16040452267) (lf 16040452267)) (lf 1117015867454570696) (lf 3211529)) (node (node (lf 5570207763) (lf 112161729380396) (lf 5570207763) (lf 5570207763)) (node (lf 4362575917) (lf 855785094202769428) (lf 4362575917) (lf 4362575917)) (lf 1013431976714764448) (lf 3244363)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (node (lf 47833655337027) (lf 855785095008075808) (lf 47833655337027) (lf 47833655337027)) (lf 66528037642341) (lf 1116978478555529244)) (node (node (lf 12013887651) (lf 9150621013826612281444) (lf 12013887651) (lf 12013887651)) (node (lf 120960038027404) (lf 127554758180906) (lf 120960038027404) (lf 120960038027404)) (lf 679987) (lf 15436144742))) (node (node (node (lf 80999653353768227677749252) (lf 12885426216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132503030833297) (lf 82472767504396) (lf 132503030833297) (lf 132503030833297)) (lf 1810525) (lf 3227927)) (node (node (lf 1286293) (lf 8486367065097252634678) (lf 1286293) (lf 1286293)) (node (lf 35738356162593) (lf 10066624534) (lf 35738356162593) (lf 35738356162593)) (lf 1876069) (lf 3391845)) (node (node (lf 990879889489084564) (lf 9150611991234194735176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466157489704943750) (lf 972868784883023908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803301) (lf 136348502523944)) (node (node (lf 88859811084653856798556166) (lf 675614713312362504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 745555) (lf 891817192172601406) (lf 745555) (lf 745555)) (lf 16712130791) (lf 6715389547731715719196))))))
set_option maxRecDepth 524288 in
private def p20005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4e03686d28a6f017429b468183121a0238fc32f191919e61f38cd481bb037433c47158a960e22387c18919b91c360c48d0c8d3f062434f469b80da343a030c24b0d35013e027806080cb013c0324063809e018a0fec05303f9020e0368082844701c4111414b80de052a03fc06d00fd0ed603983b486d301541b4436b80aa0daa0ffc05303fd0426028810882170144085410780a2041a1d9c0730765020603680808db31c9c36c46af8e4e1aba380c7270e011bee39b87348d171cdc34540138e3e004a36ec72f199d191639786448d9b1cbc36e46cb8d9a1b2a35ec6cd0d791a9e36686a68d431b3435046f98df61be2378c6fb0de11bae37d86ea8dc31bec370468d8df61a32384c7150e111b6e38a86da8e071c54381464d8e821932379c6f30e1d1a5e37986968d271c3434946498e62192234ac7310d2918c639f86308e731cf431847358e6a18c2399c7330c611c7639d86308e331ce431845e18e3a1782326c7190bc1004e32680128c93192400946458c8a004a681c0c7009e340a669c0e100a2334a678c05b19e1329603c8ca4995718dc65543c580f60f1204cc0750131025e03a80968403016c100420980b60822102c05b0409080e02d8202840f016c103422b80f208aa637c07918dd0de602e8378822b016408a409580ea0252049c075012501ae02b806a82ab01dc0aa415380ee054a0acc07702b10dee02e837a86fb01741be437780ba0dda643c32f190d340e68180609a3313ec0184cd7819203dc66b4d178192335a67fc6010c4133de3208c6a89b7063426d8cf70369136e0c68053054e33fa26cc4d909b618d21bfc05d06fd345625f84c11a27100c23d4bb38c660c4a587cbb3054e2c3a66ec0db020d1c5e22c84e68da7337404146758d0e1972339c7170d9a1b2c182466f84fe02f204fc09f0cea0422003c09f0cde19cc397871f0cba1b4c031800706d1001615380049a2302a41444d0f8066020a686c04f0211342e17e82829a130d2428d4cd184d609b443f4ccf8cde027a38dc7370e36178236bc04f041a00dc030469f818e08441238004801f0b9c0da4005809e1b5c379869f03fa003c0028cd08daf013c3328683199d1a2633f86888d9f1c7c36746bf8d7e1b5a66eccdd013d19c6338809e8cf300d402780c702be018c07bc67901ed341e67983049a0b03441414d0399c206d2680c6610cd533fe07081068803120420084a308cd33f625189d099f70b7c13483048d6b1cdc35a4cf9809e031c0c481b5020e33de33f869099eb073c2734cf38e4a1b12678c255040133be3088ced8c621c8c39b873499d710cc090842899d3046c08b83148caf195c3754c9d993a132a673c2c905351bbe39b86ee8d8309c418046b38d661d0436047258e4e1c9233bc677013d1b9639b86e499cb03fc14e465b8602196c3594ce3833e0bea636c54f18d919e633c87310cbd1a7638f869c99c31a44330c71f0cc1335e029821119ad0436028809f0cea0432354c7410d651a8e05c82fa84e71a8c354827299af00d403046698e6219a2638c5e10c6231c438c4ca18a1a178465086fc8d3701c402981d719ae088c34d8cdf8e621a8a66ec66f0e5e199a66dc673013d336638f86d299af075c0ff4cd58642107c1b54ccf80c2000c08346a98e621aa2389c675013d1946328809e8cff1c7c33f46758cfe1c7c33946518ca219d233dc72f0cf5191e02886468d03014401b80c700c2027c389865c8ca3194434081068d33333c34c4cd38316041a368c72f0d311a1e39786d082af01dc0ab464f85f6095c18c464b814a0a0a323c0e1013e19bc33886730c8e192c327868f0d0e19fc0db814b09460422668c10700c219ec667c72f0cb932863a0871882b701dc075815a8e271cbc33746b18582188a32ac6550e250bd603b815a85e70bd405b82f28cb311242b58ca083bb196435841db83b607742f74ccd8afa188232bc6570e551b063608302999717cc2ac860e82db05240b64caf995e1aca329c7250ca61b141804cc985220a72663c62f0605196e32d86c0998b132c1fe86f719871b9c2084cc186060ab465fc6c10d571d043554cbd859a0a7265dc1f317a132e626486e50e6e1bd265bc1b1060532d624a86349967180422a863b19630b2c31246e78e4e1b9a35dc6f10df61aea376c7410dd932be3a08720995b035c1414cab8b0a1882654c6530d5e0ab2653c28104f202f2652c25d0455328e24a83bf07b532863078c9f8992327639287270ded326e21c8c9987fa103a64bc019005a0d52218c32f08610e261c48a66992b18e4314438994d60e245314c93814a02a425f4c9180ba0de43028376991f1c343404c8d80ba0fbc29bc3790a5f14bc29b85ee991702bc05a8030991318c438087270e71321e02e83ef06ed321631d8628990717fc3134c8189320f8a63fc0a30162074a63ec057074a01aa63dc0d706160a2225ec2590b7510c603d83ef078910ae21885e5085512e625e80b9097131e62f6829a98ef18c418087350e6e1b0a63ac49d0c6931ce31886ed18e31d043994c6f83b208aa636c6110a1a1c8c37fc7370dfd08d611a86a58c621a9438a873a98d7126431a4c698902119a633c639058e116c31249af888a10ec4d74c658ae2112430a4c638bee184a630c5a304da171262fc28f05ce0b64169421f83e6087a1cbc367072d) (ReplayFast.packedGroup 6 0x1e9238ec7a109d3048401280ab022a1c7427484550fd51c7631d87ea89d302ac0128115024232c43f5412182421e52213c71d0e06142a090c7ab19820484274876505ca11fc03d80790f9a1d4454984270b3617243c344278156009408a807b00ee05242134787815a009c10082dd00ee1e1c3c28a8b0b621f823c3c07b00f21e1c3b48da30e3a1c0c379859d09ea1e643cd854f03ca35d2549c6331766047c18b4a8b8ab607cc59b47cd8f4213a23d5c4e90f2a1d343d0c7ab0f411e5603c80af015a01ec5ee44278f8e1f343ca8403084e11f23e6c07b1a4a11143e64757815a1d5a3c8c0ad00f201d411f875781420a22274ccc109d21d923a9c2ad03ba18423a6c07500f209f411f44e989d2048405580ad05f61d343a8c63319d11d363d2811f00ea01dc55546ad8ace157c3be44e98242330405680ab05e213a43a8879105ba11fc03a80770d5a1bec361830303561e9408d8d9716751ab603a80791b4609043c344e9824211fc660810500ea01e414785f709d21d4c16c82ad0d5a1abc35a86fb0d8a317c1808267045e08fc3a644e9815602b41788cc1004a0454050807b00ea13a43ab8d2503a61e9408d8d9700ee2cea3d2c07500ee1d6e3ad8a8a8eaf36543ab44e985ba17dc147810516610486660876509d2047409387a5024232a2274c4e90f4929de2fb8da68f4b02ac01281151b421f1a3cac07500f20b44553816515b51d6e53b8ad102ca2a4a3abccc10eae0b743ca85f7051e041405680ab00ea0bc43d282e7180a0ab453b82d50d371ad435644e981561a6c66080ad0eb60bc43d084e90f570b9c3d544e9820a13a40a4807500ee2b0c5438169180a1eaa274c5f7051e01ec03c875307fe0b9c15686ad0e3613a42ce475b8eb6190467a4a8b95be2cb23cbc5a10e711d6e34d875b023e0a823adc69b19821e5c680875a8f2f1d443cb814915151d6e08282c90eb52b26190809e951701d403b8a8b15911d6e6b5875a9953052403a807716562a140b48ac08eb717dc1478da919521d6a6d4c28f0bee11146d3c2ad0c2607760ee872c99530b74598c14905aa32a435b4a8b966205a4545469b815602b417d869a9b4b1bac3958c629b4701ec03c85a71b451a6e34d86349b2b045c08d8cc10f2a36543ab469b8d3636926cacd950f49369608b811b19821e843b28d950f5619043e6469b82361a6a6d0c07b00ee344a680c0af015a01ec03c863f17bb34342cd469b888a2f72031c03300c6340434d4cc19b4233026d1c6f30f31330603d807901fe0a742f5859c980b0b646604797888a1e5a5eec07900ee2d045ee82d1180933062fb828f05ce33026d0c07500ee047c08d817c9b3f195c2084d9d8c0218926cdc6550e39330e66187189b3335742074adf958605a45434a7782be058453b4aab96762aac0b28ade9b2b01d46ca82e71b2f2aac0b08b5e9b2b01dc1738b3a9b27096c0ec820283bf077c0f085ee8c8b014c0ea86449a3f0c9c68f41e7841a07540f34d9182020a826c7c0d10476025a6c6c19f02a5362e0cc80bc9b13035c0cd80bc9b0f0fdc1be4d8380b2360a6c2cc6305be33b233ac2df04da31da1b4c67506d1360e02e842a9b031be439c4d7f84c2080204fc6490cbd0146028809e9afb02ec0548203003601aa075c19d01d604521aec3ef06b91c4e0c4871302150a2e24384c90dea1bdc3728725082a10441c285db0c1d0a1614580a7050935ee24e8091030935e612b82fa9aef0fe425e4c9588b63252662c62f086e33126bac4eb0a1935ce1fe8437082132862758ca099cb0b346724d718c6e188a6b7c40308ed35b607281529ad70b9418a4d6987f216ea1aec32f06f10d4e1a9801d06b9359e38e86550b89359602383d51ac70ca41aa4d618afe34fa6afc5eb0a35357637587389ab718e431a4cb18c0232c26acc3bf1a49355e37286ff0a1617742074d558b0214526a9c2c90541354608986090865353e31e84e69a9b18f431a4d4b89de165a6a4c495077e11d2346c68d0e71351e27980309a8b1bac39586129a8718fc31a4d418dea1bdc37287250822176c3094cf389e613c4018466f84ee19ba671c48319c507266798302837707240dd80bc9a7f13bc28b4d3d99da183a69dc2e1036205ba69cc7250c25338e1ff846884bb0974671400b99b6002c0ff4d37892a11ea69ac32707360dda699c0470129031627a8596807703141e4803b0da534c624d81848ceb19d40314d2f807e0252696c4b5080611d2272c45909bf139431984de9a5703c40a94d29990a32540e94c7d81aa010c63e4d2783220a9c0834d258806124c255847481e7054c0ab80f308e9346627e8d1898031184261433380ea060a198c333066217ba34cc49907b501961c6852500ca1a640ff4b0f961e3002186c30d0c6907f60ea86d70d3207f2691c29105353486143863f0629347e1ce83789a3b01640d180bc9a37173431a4d0f997e0c02686c5bb19c313d42ce4cdd8b6602f266ac0e30229333e39a8358991b00cc0b08d028de713bc2ce468999c206da0a5c1090d12052a33bc6770b5b1bcc2d6474185460bc2139c3f7064e0de2122c24504e6088a39fc59f0df51cf619383588e7718c436583028e6f12640e94735865a0cac2f74731845a024a397c26505f11c9e31b86288c8f1b8439c42bb8c3e163215bc2b70bce0aea0c7c18f0c8d)) (q (ReplayFast.packedGroup 6 0x127424a813902aa2b540088ac681070304019805b15b20134108808315ad07ee02e81fb15cd0a9618385c919b507ee004810b82661eba008c0c70549002602b87af0516016c02c804d18ba0fa45708a5316222ed40c9841f025a2e445b18037041a031c027865d0d0e19ec085870d001200440fd836a95db17d43094aeb8cae103a152c0e105491ebe14584a11b0601745768aeb1b7a370462383810f5d37062508dbd1b060e043d784a11b06016c02c82a917a22c8c20f8b9f041a1dba6dec12b09bd36ee02e805714c5315e05980b10c820be2001c0c90422091c36e80510cba000c0274b6d883e08443b747a38f461dba575c05d13fa2b9c1c58aea95db01745ec8c0d071630521c4c05d00ae0e2434ec38b1b750aa602b8a6685170e041458aed1b86315c1c3838b055208c461f42a99b86315c154828b15da2db41c5869d1829315e154828b15da370c5b6838100ba37041c88c3b1b7a30323b5c77b04da1daa5b6c6410c7a2db462b805d19b62fca62bc63d0c820e2c66d8bf696db016c6e2838b17a2315c32080b30162016426b8b6d16461a7c15182a705f230ba6e2c4d504221e0a6e1caed05160aa402e805714c6015c5338bd900ae0e0402d83831472297c5148dbd0c8218f466d8a4b04161e0a6dec2310d3b04ac27342318046005424c83548107091c0ea82310da6020c1b2866b0d3a07fa66dc0b301460a22274c48309d12bb614582a915da33662688c1789a618d2576c133182d2a560998db485170a2c3e5432386462e7a4fdc2a71849135602e805b17910c96623839518910aa62a389fd05160aa456b805b15b20c8e106877085530e044fe83870716016c011801515da2b645728aeb09aa2b54063835915ae13fc4fd42a582c22a52086c527049e336c66c836b00220c94191810d05520a94307864d0e4127f602b89fc8517015c262828b13fa13146de4dbf870a297a6dec28b1b79293e2f485e3085d28f65278a3c8f4f1d7c0d887a69b7b015c6de844314cd36f602b813314a5340e2c7858d09da146a145cdb1051604cc6de854b1b7e0e2c6e284cd8c2a1cac39686f90d96001626684c90c5e122c02d8dc3018e016c02c8b2317a22e7c0c4803703aa013c681865d05fa1b446e38301049a00126e3c05b17a2016459182470d3e313e0ff82a3189d37166df838b17b6016c3bf8dc3973e08345e84dbf888637026dec28b1b6236f46df8133072a370602e8c469b7f01746244dbd871636c414581331b770e3462c454780ba2b9a2a1c5470bc6150a145c05d15ce0e2c02d8ad917b62b5c106828a9b632b846d8812d182a01741c58c0c9b732f6c22f4db780ba36d66068387181136c61c0805b0046005462e8387176a2d8c60480c706b213fc5c889fb806e27ea145c28b0efd317602e8c0c965f105c22f4a9580da00cc040866b0cce198433f86dd009e07c40834a8995122cbc0b28a94951305a40af8a8898b7195c64d4a0987b218d24fdc1d5041a1b5c32f869503d527e61df85968e270a9c126871293eb105c26049f193ea27ec4f8816113f127d662d89f502ca282262dc16902be27ca628c1ab02792e9e13e831896fb02d405884c0858b180c1628cc083f71b5c32e81fb0db92bee30182c105711efe20e8afa8f471e8c13887be96f72dec10b8ba68f63016c02b8a3916fa085c5d447af8f6210dc22187ae8f631ec421c87bc949b082c1068a4c989f02c402e80591646311c1538527185e1cbc62d4c0f8a4e082c3bb4bdb859a303c60b80b50162017402c84c1097e1804201842e97b3015c5294bcb989e2f645e5852117b5313e62e8c4f0a46314262ec5250a4e3172607cc0f0c3e02d405884550982305a607c2cd1b6a02c405a8455098211746d88c0e9b6b017402d85ff1b6713d42a24db18f6a1f7c1b387c2981f01746074a4f8416293a6d7c4970c6936b602d80571b5a36bc5be8215145136be02d8057041e086c51c4dad80b6015c5358bd5041a2e825c1c211041a2e0a36fcd5f05350ae602d805905220ae22cac5930b2a14fa367c6cf0dbd36ae64583789b530fdc1bc4da786520f126d1c1db040105ce067817301250cde19b85ee876f12541db8d2c8297062c070815f02953686066806a9b2f072430a4d9583a2138a6c0c1811a62039417a4d6b80b2015c0e7813e9a831c8c37f850a9a730afc6644d258b3e121c2218561067e355a388c7110b8934061df83e0991b13b4646423f812208fa67ac347069e00c2674c0470131338603d807919c1330631d8622960b2c145d182a717c132c6224848b0f4132a603d80790bc61672646c5770a2930165678516830f061c6464bdd804e080259bcd8109952cc62268d9c8ec312643b04b2d839e0c6256fc1cf06292b6e2ee82a101ea104a568c2c900f601e42ce8acf8bd60a6a2f0c5e115871bac2074aab893a0f7a553c5b10ba12a4e03d80790de52a2e2768516950f1af40a482d494eb2b3c560816114e929f66a084ca94e301d403c82408f9b2b2c0b08a708f571eac3ba854f0ef11eae2ad85670fa11e9653e8a83054e2a1a3d0cd390e311e6e05780ab00f601dc6d084c108f11d8603d807507bd1d46676871d8ada1842274c3ff08210486274871d0242330401280ab022a02b4178879b0ea20b343b0479b8fd602bc056807b00f211546ce87878c6e2f723a8c11f0236) (q (ReplayFast.packedGroup 6 0xd402681d509b60f540418b6b16ba01cc190809f1a2d026e0ea820d00da030436b865d0cf61b44322810906c2026c0ff4003801207ac040800500220e1c01a813901b60e0402d804d004600540018b6516b211041aa8a97169e0f4c03680c10dae07545648b6a800707ac002800901b60e040018441021a064c3868bdb165d0436011801506aa0f1c063803500b619f464786690cc61a1c0278aa3041a2a72001c47f03d60e341c38005086a0204004838101620084621861f0006127424a815508be2d1420b814b02be1d7c30a83ff15d50326372840e8007001404081eb070e0e34621861f00b62f140c480c708fe002401a80db070202d402680230006125c1e2845f187a105c03983e506421c34028867d0d0a192435f81f706d5000e002808103d60e1c1c68c430c3e016c5e28189018e10d400480a3009a005404a8ab100da05a43ac875f0c2a1cac37c84c907d2107c3898003021a307c5f782a5188900461c38139070202d405880230042004424984990462126c2688155078a2d946208b45187a107c231814a802313141c08387071a04e406481e90022020c621401187020e34051805b002a020c5ea8b71002205740b48ab91aca024c629823b1b5a2e8403983e50d022f7a008c189018e00d46d6801083d300d4051805b004600545ae8bef1752031c0c4835909fe2e1c10686d703aa004432f815d02d21a54554873103d10326064826704221ec2064c13901b6032401a804f0cba19ec0c9805b03ea305c5e941f58326349c60b81f483fb102c2f741f589c62dbc618869f0546315a002c009010207ac07a838100b607d41c58387000a0e245e88c3f046235ac0418bf70192345c10882470cba1b445cf81fd03aa313a002c1eb0102001418384a1083e360c187430783d600141c081f507160e1c004803501b6020407a80b10146016c02c805717b604fc1c48bd1187e0c2c0e9830702ba020c66b8bf68617016c5e8830b17ee08443bf4307804600541838354800b07d40f5838d0716017402c800508561284266805b06462f42002c1eb03ea0e2c02d8bd1071a12a420f84210c1e1cac39686f90d962e7c10680050ee112a600481f503d60e341c580f500b2015c3de8615027e1cac0d586f90553121c26741f583d60aa420e84a903ea1ef4224830f010112a60f582a90706015c52f8389001210740408381046212a426a863909ce016c02b8a39016a02cc011801506b228a42bf857518f616ec5258c0f14d91356118805701ea017402c87c1027e10ac26b86348953111c154430f859a1f020fac05d00b210ac2508bdb0886111c3e44107860a133c37c86c8810302045ec4013807201b406d81890d0e030c33586670cfe004c36e81f5020d02060f5838d183202040648be3010203041c0805d1b6a2ab42208d1b00ba36d404080c1155a031c1878b628883008c00a83d906a90c3e05980a3002a0a240e2830f14120252040c05b01022ed436b8b908103197c6db844100120e043348035004600541aa80b100420f1c1ea8aad010205740b28153167d110600481eb00b22c4406d805b176a197401a8c1300e60c843228b90849b01640a041938326107c08441eb80ba30341268dbb00ba11045f98381095200246dd803500ba008c00a84d50422345c32f8695173a07541ac84ff03d5136e011801506a912a61268dbb00ba04e42544441888204e41c0805d004600541aa84a9988e0e4461d444186160c1c041805d02720c92183c0b10146127439b424d849a01745b4424d80ba0164531824d060e062458f43079b76002406380350702017402d805917922c7c5f980db1a2e0844123865d002219ec262870d0882311c3a284a8849b136c5318dbb0012017402d8059181a2f2458f80db049a0bf418389fb19f1093602e824d169203d4387805d070202cc0518023002a0a0c1448d7b0e8231241c9835518751d0602d805d179217240418c4b02ea093c55a806d15291c3e02e83810166028c0118015188e0e441418c3b1af60d52126c05901ea0e0402b806f049a04fa26dca631b76002406380f50702017402d805900ae1d0c09e813f15762f2458f8b49049a0bf418384db1849093602c805d163e016c5e480b30162013453d865d095219ec12687410e1d29ee02e805b1792031c53d4abb9b7600241c080210e86017402d8bc9152a09346c68c24952b016402e8b1f00b62f2406384a914f71b5c5ce44a98312036c063804d0cba198c33d86dd0d261c340db8417098a12a46dc4a63801202c402e802102ba057c0a98b4893fb12541ef468184961a023a0c741184907be33f80db0e1e07bc00947af841a2e12343c1690d0d1a2601c868781860202220c41b087a11045ed87c88a8f171c31a430d80ae2872085c05d00ae298c6df8a6a8013002402b810b14a50a2e02e805b0c0a15120fdc05900ae281a085c0090f5e04cc4fe40118d12013a004c0091b62042c2a34009870e00243d7805d152a2b92004c381004600541aa80090f5e04cc0fd828b00b2004420f8aba80230a2c0fd83e900121ebc02d805913fa0e345778abb15b2064c0088a7b07b20f54574808315ba01cc026800281070c3468d8cda80230f1c01980c101062b74008830d00b62b6405980a3009a336c14185c9045a2bc412786d28023016c56c805915760f1c058804d0042) (ReplayFast.packedGroup 6 0x33fa344c609022610b2343c60506e210a2342c57b0b9d197e2f9865e89c3073c2704337866a0cda340c43b088a26aa1e8c07d0e721b841e8467b8a36145c2c083548cf31234243848f107119c60d8873a8cd3099c11e46678af6150a331c4ed0ae6145a330c3f30ba9197e2a786108cbb16940044653939e10dc4da46518c0a14fa324c91918c6272a322c43b108116be644850c8adf09942ea45598ae21564456456b8c0a15222b0c2e706bd14b600187b489f3000c3d943078bea0c1a26dcd070c25135e302842889ab1bac38244d198e6338a01cc0390da513360f0851689530d2c646442388761e82210c6f9099d0f9637d87230c2905c6346817082bb17fc29f415582aa05721ebc9cb13da262c4df8367094631321d9cd570e450ea631e84e28713111420a41b7836e050a1b5c33f1935013e2fa860f04e2013a1b4c34b0a350d8e1a683e286c306c41afc1c918c50c961a8851a864716041a583a88643065405e409d84fa027218ec59f0c610c5e1298288861f1c8c307430d83622582185c443088a10dc4b74307887e1e82161c49b1b01019610a80648013153c00440c385ba030a152c38d1b7d097624a8d0083cf00dc0f3424f8c7a175a123c0550cf108c631f8ba683ff121c6b941fb8c722cc20fbc0ff1a7107d601f8da083df096c63741eb88a610aa006c55303ca169c6ba400784aa081a000c007000200341b441e98bd615120dbccd5028906d61fc81a7097d064e16e88448313120c247848d106d05b62fc85f513d9042e2b0810a82ab055438a415d94d6055634e8324821b042c4bf856d1105042e2b7856b116103de1a0833f1101036e0668d2e819306846b640c3890a05b204fc4f90061027631f85d4813714cc6d4408196f608443d740738c6e0b34311407189f60ef42cb406d89363532028c047012500d62d2850a801317cc2758d410c21000e02c81eb000600240fd838b1645004624e81848013000c0fd838103d6000c00880590102002402d8023002a00d4581813915f2031c1aa83c715fe1b5c32e865f0d9a19a43438a7f1aca2c841f283210769004602c81fb070e2c72005c48307fe103a002c72309060ffc0644003800a002404081eb0006002c0288010809f1c8c39486e50caa326c31585c0809b194c30a401182720e0402d8057009a008c00a80111472287402783c706a9013e01c806d01b60624061804f0d0d00461c0813901b6016c02b8a65147228744fb83e5064206242208011149601c408486850d7e0dac292808314d501c602b8417083e29a45be8441182d00461c084410312015c53283e500e6016c51c80db009a032c12380110ca2105c20f82a3054e29a452d8b7d18ae18d2028c00b0702008c00a8355000a002c00180810272002406d81eb00b6015c02683c707aa01440388a39143a06240b480c30d12013e33586690cfe013c084809d06be004a038c00300ae27da028c05700da27da010c43308bd00460c480cb00a1002e0f580030016015c0088a4b048e00140408139061a032c0c4800901b601340108a5f063a00f404d8071009e19240ea8a2880e3015c038806f0e8e2904508863f0586097418b409b816602c402b82fd05fe0bdc52d404f8cfa013c338402183d6000c02b8011149600140408009013e002c1238139061a032c0c480db0162015c010809b1a4e19fc34881b502ba057c0a98a108137015c09c830d14b60b240c480db009a1d1c04d81550369027e02b8003002207ac525810b000a020409c830d05fa0bfc07b83e914b629a466c809e81ef015c001801103d6292c0028081001204e418682ff0016091c065810b0c3e062406d838100ae013452d810d013605540db84c501ed055602b802102ba057c6c68a10821b1d2c138874481ef036c5978050813f015c05a80b301620fac1f48a6d14d235a439785310a5a0ac426084230bdd026e348868f0cfe1b74027c36302110046001800501020e04085861f1a06015c0018a5f00ae000c040800502161724536800b0b7a04e41868083009e15cc04d8011067e1dca04dc057002a01c40368073148227dc53283d71b1d004600481eb009a0042027c1eb000600240408005001604e41868057009a149c3a4877714be0046127852707d60c7401e81ef0e1616ba005c05b00ae28e2001c1eb071a002401a8005010204e402d80110006027c063809b00162f5407b8155009d03de1c3805b178a036c1c080b50162197433d86cd03261c3426d8bd3082e0d7c1b183c707aa12ec5e784610765002e0638387009a002c07b810d03d2020c5f7410d8dae04320f4c0f7009a002c1c0803501b6197433d870d09b60d7c1ea808317ea2e1c039864481ef031c1c68387006a036c1c0804d188636b45d0804f03aa197432f84db0cf60f543868c5306be01cc324400b8312031c06d8d170422091c32e86610cf61b44386836706c6002a04dc0c7071a00d406d805b009a07a407b8bd501362e820f4c0c7016a02c402d8aa3153a1b5c32e867b03261c344fa8ab681ef187c0638381006a036c07b8155009e197433d8b2f0e19055604187b081ef031c01a80db009a026c07b8d17021b020c5c340f782d200d406d80f6813701b404d409f87020e1c1c6803501b6016c0268b6516b22dc40868a9700da03045a7809b83aa026c36b835f013d04365a7805b16b2)))) (q (q (ReplayFast.packedGroup 6 0xbc33d417b84fa090a011c0231a8605ec6a944418882269a19ac3350789185e27786168e930b7c3a449ab814a26aa537c0ff02811a7e5b98a6f17fa2c9434f8bd6956f0b9c4954ab5886a10ac1854ab189de146a555c4f10a352aa624e83bd07b506a60d480048047008c2f588388047008c28d4a95829a11da53fc5a9112929a627885168047008c69f4a65864e1922522c29310711f2643882e710fd1d0637b8d4a80ab01545118b8316ed1bde2ce85b504551b6628b85eb09e213cc14f86bf81f600c2011cd6500451a2641c864985260a5401843d78e8e1e82011c5130046352c2ce85c70b6a31d4115802f008e0d5202ac3d700a9185e5328598899f098c10144059a36145a011c091004635946a543d7842e082c519404f8d7e013c48f89db072f0b9c16c835e809f013c37b84ce809f1c9436c8615131626fc1cb89ec804713bc0118517092e151a011c04f09de008c14bc5810a2d06e652a81a597ce08445dd4023809e358427780230a2d05d60c2818303720bd2011c04f0b6616c4532822509de171c2e4863502ea008c1214179852e185a077c1130d1210ac20283788047126c23f854b00f20884042808b03ea05ec0bc851b0cf60cec68f8023017a0a7c148813f034a044418580ef021e1c8c53483d713b505d602785c902ea090a220c33d131506a6499833d127d05d602785c70c6a126c21a847f0a9616cc2d88a65044a01e42778085011605e40ba851b0cf60cec68f8441065602f40d484a10e8106a622f81110352192417947418e8218544c589cb134e1f244ed47418e461cac37286f9001613244e046e781fe0a82324cd5108bd187630e89310886253a30ec447088a24b230bc98b0886276a14bc447088a25e2087c6b50dca002c62f8918800b25944af89331292001466540ef952a2542027ca650b26089c11284ef0a36145c0be804f0aea160c2dd80a907f20fdc14482430116325c2c181f50172322c19580ef02f605dc31a861d0c2e186c214864919aa050a077c2cd054101565d18b831489013e14b8a65044a164c277851702fa146c0278c970aee0e741d185bb07f2015407180e70856182a02aca65044a13bc28d859302fa013c64b829701dd000602a800081df13bc28b85770a361b9c08780ed01de182c2f74649809219241aa4297809e03ec14b829e8dcf0e8c1d28141027e31ec0e382430c8605e431a417d81222aaa027c0ff14ca01e4112822709de146c28b8ab10b6e05f40278531011615dc29680310c930a4439a44d385b20b5a0bec22500f2090c14480a3014a035c554817d092e0bd2027c4ef0a2e299403c8225044e146c55885770b6e152c2c982210b560244042808b03ea0cec14f82a10bda134c321863508fe125c0ba817906aa008c05e804f0942069409f84350dce1d0462f86b70e4a18543248a7f13b51d064838919121a1f2448f46e79206259449989510e82258a027c2f3035204440938ab50616013c1738c2e89a7126c0e3863502fe1b9c26981a1027e016405e46e7838e2a5c26f8435089e2adc02786e70d6e317a373c7250dce002c324404f9256241c4388917009e24a255bc6d1156b240c4b28933128a17dc62d8610956316ec2c680b519e903a624d8d5a81cf039c07485ee955318d40c281bb0c85292e5258ba3042a2912551c49d07c12a7617a817c952f125c23a4a95928a24cc49f894909461f22532c4ef0a2e08f42e48a6494ff269c3e4898a94f722a40f989d2858706ec05e8085058529b6204847694d318442fa85f313752996120823d010a298e12c82889497084c10e8a3294730ca428d49b38c7a126c4d94a29802a008c02b805d06b60e9a50ec1c709c928261ff8483104927ee302854081d703ac09f49f7814e029417c49f5864e0dea443c5650ace157c44349cf838e137a4dac4591a9d26ce0e384e69363079445f4825904a1cca339c6730471115e2ff863908ae33324d5c0a90985264e4ac82df11e113de31f8ca70631027e27b809e90eb10ec4d946fd8ace21d2326c64d0df9259e2d38674914b1bb43b847078a9e159c45246a186820cfc4b3421f8e0e1a8410f40118206023400844518c021144655497788a2189a339c6a70e0d171633985c48d8f1b1c180452983e614a24b7c11b023e05fa4b5c02f08152206198837e908f098c6d1484181521302363c6550d8d20e607f829e906f09ac2e048258dda119a3f9c103053d1f2619e84431972002a167c45d059e32123dec2c70c4d1ed613885c08f6709b42e04519869e14623d8c33d19351cde0a387368ca30dc432844238bea108a3d7cc9f0c251dc61ff8c688eb3006c01783548e9309a4180430b86161d221c4c48707111d263a4843b088e25aa3a5c3770a851d264bb843913611d1e2fb85f3124d1d1612980d1050d0cce03b83328387070c0c280cd027d1d0e05d80a9050d1d062fb865888d3051c2344737835605fa398c45d19051cbe37d86c306091c5602280d101251c4e24087f28e1f209424088268e1b3274309470b84d231da382c5a70df51b4e561870480a7123c369401380a6004a370c4f30a35140e2818c708dbb16941a08d988da7120c24388468da3120c24689948d9b1c0436246c98682355a35fc483091a121c4c9469d8906121c4e0464d87fa193234ac4eb0be631b2348c51d0a2e0d446a3468f88aa) (ReplayFast.packedGroup 6 0x1d4090801f05830a44160829a859f1f3455e405f951a2c9c0b28aca803f0b3400f80ab015e028405683f115a2152c02f8ca90c45017e2a580ad014218dc144805f0f090abe10a821d04362dd2090c1210f010a9624582dd03621cba090c079152604843eb4075952601d2104c165151d057654489e880eb01d40ae82090fd507a62f381e88413028400b854b041218dc035845d048f0b343144209815e02b4055801f01420fc4123854b1b660822123c5ff0411057603a854b02ba180c050801700d611743de42098efa1f820aec7d700f21e04090c5530ac61f741e787e280eb048403a815d0fa21f7410487db0ac61de2104c6030a960aba0aec1210a961f642a9854d0f02180c15787e6824301d41678121015a009c10480ab00f201dc5178a0b05f60b4451a41218a4a1f8203ac075015a02ac17d82bd05ed01d616787eb02ba048403a8247140d01d60ae812114b601e4520854b0bfe01ec03a8029002e01dc16889f3141e11ac22b8359141a0f74152845088d701dc03d86d5015e02ac68a84c108d6115421746d5815e02ac25f844d0985091e52d807900ee091c50982d11485091e03d807900ee091c50782d1147d091e28f8077048e2842228c3c90f59091e0c580e1083e1b54123415d8bfe02bc056807b00f2152c16086230c6e3434567815c859f33842a587e1165e1e1c3be87990aa6154405680ab004a009c101876d146e114416381150ed228141538a59059e0be23ccc787015a009c3ba8203146e07cc16087988efb2cc42a9854d0ef92cc63e985570ee92cbe3eb85530f012c8e201847c8f0f01e403d80af015a152c65487870c452c862f3829a928f00b42038d3715f211d2387c70f091612144a34b1f84822b56068809495a70b8c24586fa839317dc0e4456b93f615ac1b8858e958b13d42cc45298bf614a2548c207000e1742334c2d905ce317c18082210cd128f61738a2d85b231da130c2611b4527762368634909f34dc06484748567355c18741db8bde15240ed82610566080204cc04501311b3e149829a866b100c19a43b583e62b521a1c343147a28b21a1c343042208345c543439702085c5d6431f8abe213a04bc31f076a1b3c1a1403f807e025a38ec5f70e390f3e27a83ce916b2a4445a89dc957f16c40624a9182d22772541c16902be2a0a542c5fb03e62a7253ccc5f05ce196a539c48f0df527a64f48a7893c7278c53949e995a6058456249e3957e058456649dd9522057c54248b582ca2caa456c8ad13c622c445d854d116d22b64ee88b5115e155445648b58a9e157c45a49dd8ab6159c2b689dc93c727a44f1855713bd27a62a9856313d12c762b489e287e32f7405e410981c204220efc1df04550d5e1f88da6865b0cb41ab4b0383be329257fc28f05a92be60d0815295e32ec41538bfe909718e4273481390261fd40f9884a84b713b42ba851683b3076412d8200897b096468884bc85770e8c15d4aef8a9e14aa575c3bf1a6d081e13182068227044c0a14ae98cae2bb2226c63908992b9e2458b3692ef18044bb4ae58c9200c407c829c855f0b046b8419185560abc0c8810895c30fc41e2442d8bda179c21641c381fe070a35dc4f50a81198633085b30b2d119e1e1847487db0b7437d42bd857a348a0d2c6bb08cd017e02f8a4b03490f9e1f383ed18a906560ca815295bb076c10241e1845607842cb4ad989de166236ac6d5191e0422304c6090f85132624484c8880305242004ad5851e0aaa386c487088a1c3255cc48f1a792ad61fe8aa39b3e183a54ec28f05ce0aaa54bc63f04fa1742226c601089929b60488aa289f3124c27c4a69892e29b20c7c60318cd01be037818e8c431924672444d889a188251cc27118ed1ec624687b086ab01241aa4647822a0a5414e41c983921842202c1b10916132a0d4c59903de152208fc2e70601021e04383de812f033404b4023892e008a027c3ff0825008e54b847b1a5a068405e4005804600140278243093a1012027c023000a29a4011800515620cec12186631586125c24d86470a9617242898d4b06ba28e42698da70fe60a8405c83f105222a7408f81ab15722ad402781a8957713cc28b4ab7956e259255cc139023e10aa528cbaf041a2942534cd3f1a36090a4d9c4f3157100160028435136605e400246898b6a094c2ea44f9895635ba220c367137d00160368004879f16c42cc4005800a13e43318ac312ca23e445f82691316276c3f58abb004627b42ae83cf07c60d241a88688879f23e44b282df134e11042d483cf0c6a0ec42028d4b0b8e2fea323ca6915b1012e07e804a879f121c32383ce89a7146c0248a38821f121c2468998800b2b5400285730b62174a002c4ef0a2e2b0c55d863509de008c2a585c70c2a16646a587230e56088437c86b509de146c19d84d3077e00140fb810e89a70ca41aa80490fe6060c0c2828d028e06ac2698adc959301ec5644a39947219ea56ec2a912a12b6628b851d0bd61fcc1aa4ad78a8627ec6434a6d829e29b23a5c9fb0e95094e12982590b312b5655d840589de1012563c25304552aee24e84970c662b0c56a84ef15762b1c28d4aa78ae62a9a325c0b70c952a7600c80fd15392b56277851b0a2e17246a585990652094c1e280a905052b261948030958f0ca433083c495870b243734abb9a9613bc37b8ab98036)) (q (ReplayFast.packedGroup 6 0x165c2ce825f03bd0ed62758569135d077617383b503ba2a22457c44508762382190c04100d50b3e22782ae80bf017c167416980ee0c8202fc05f02d2057c540488788be04361858c1a8217042c443810d12fa15c4457410b8216261c58e88ba8217042c086856311112b4e134827111e91d162fa874488372b4c20f841b184d2b4e614841d1869030e16e80c2959710245654acf838e126c0bf4acb880e00c244bc43b088a225a4ebc2c9062126f645d886904da21f226ec3f90985066e273819b09b926be38186db0e12143c1cc820d0a551a4e1ec8d32849726bc4eb84371379088e0eb824b044514e65fc841f17e50e8627e82270b31080e2c1897681830e843498539005e03040538202957b067c6954ab597660c640e5872e907b123c246883c895b0f0424984ad08f103c605b80a50346065c690864a81a334ac07880b1092a156432440518c7a12642eb83df01a20142286c2df0b4e09a40f2850c8833106420d8b16933b179c2f5854080a30f7c02883da91df2ad44ce85a911dd2ad62d385a511b90fce1f98da69547089c0f14a95877e0312506ca0d06052a362cf83ec8d370b9c6878a84898f28fc34d8a8481870ffc0a48a091986131c06146b385ce1acc51f46858b621a12545c44509d12a262f9855b0c2129e62bb8a8a94eb0fcc1e247c58f3e1d8c3e282e703492996223883494c716842cf899e94ab08942cd4a4b84420f3a521c5b901890696247814907fe069457f4947928e20ba338c48b0ce129064f788bf04e2259251fc2e715fd251e173881c904f123c24388269063121c4ec47dd8d6a2bfa3d9c1b103910c364eb830d10b10ac62f3842e832b0ac417940ed81da0fda064c0c9032a137a3a5c83108f503c607881588e8b17dc48b45fd8bfa24aa38bc5a30f651b262d286c88ab30eec4a344c18be6130229ec48b1a7508ee11d874488af01ec29e44258af2115a0cec499084905de0bb87dc82b706740ad453b89321c5a29bc5650ab110963208d9487df033c699418b87de0d7464384250a7614dc3a54109831604222f1c5e30bd61f62165c63b059528e669481b689ab13ac2a7843b09a90ace2448341088a0aca1d9c3b30c29041e0d8810694671ccc3548afe946317ec1da4a2f8c7e0a042c085d6944717cc510c54f0b4e34f250fcc9d15d9135626a8c988d9b00343668cfa8b7f16842df4825890a052441246c9891a1b2250cc4eb0a5128561708a3894270b8438c44d589aa142a42dc55d03e62f32398c57d0e611a964e4814910b511ae302842e8047008c1e080bd096e11aa11cc2e300fa12443528238942316a45694a0f89de00141a58d548deb16742cb825f0b750a1e12b8287014a35e2165c2cb0de30a6c2f38624899713ac3c3416b8de21bbc39c86f502d6132a506ccbf0555282e1728afe8e370a3c38d4a0788063522502c7690bd22baa163c2c713e711546ce49e9886e1dd210dc20d04362f1a4dac3fd0bea2a8a2e5c5cb0c69081e29a8206924f0d2c28e480185b60b64400488f80ba2992418c15302b2068423a40f781ee20c444748b586620dda418c0f7067a220a3f1c5811a7d1f861738932808b0604022817e896312c426f468d99e6146a061c2dd0d1a030a3eec0cf0fb7011404a47d986620dea3ebcd5f053d1f4e257846a8fa300bc115825f00e119ce33987d1143208345a847d1842e082c50b4673969a28541088b4a8a1b19cc28647cd85ba1e823dec63d18d5165655f83cf086216523d6c63f04fa175a2dac5b519b91eae2fe856708762ad23ccc649053d1e1e1a080348a3313b42bb851887c716c4342863307c51b1e15f8d228b831b1c2e04785891e20c217ac1a105e9133e2678598865b352c196859681f70a5407d829e87a30b8c2d483d08f032f5c1538b248efb15ec54b477988761dd61fe8341091a103a3b6c2df0e091da61df859c8e5f09946c546d58c66061235dc04715911ac61dc80c48d2f172453146658d2e1992060c06b1afa030229ec3f304b219fa1cec327073914ee29d853d0bdd1ab616c8a7887ef068c08a409b84ca026c1fb802901791a4e1d085391afa0de233fc05701aa02f233ac0a7015216ea1cec39d013519b604281848cd7169c2d288de8c5322d453a462392be0b9c493460392460b9c4ac454d91a60b9c463453f98c6248a260c4eb15dd11b647c844511d511ae24b8a94818300741bc40638182018a083c2e10916041a22bc5ff042b16c435d420f841e2e4c5dd820d14a9083e22b8215041e288a22bcb77043628ca1a1c00703b20f3a157c1bf09bd06e652581b882c312fc3cd80bc81c30d0c0b082af01c20d0c0b082af1441114648b82e7128905861a182190436083c51840e18426287a03fc2d9126500ce30186b0801f0384063803302c2003c03f822d1a1633e2007c66b0cda19fc349800f19a50d5e1e9846d06ad0fc600d802f06b10dfe0d880c28667126c0e389b4803f03fc1994017803e2a4c00b401f9526007a17bc07b00f21672057c3fd08761042013cc63195e317a00bc079079e1eac00b401f802e007c3ba856d0fa5007e35680178fd6007c0578029004a005c013854b05ee36ac1bf82cd12ed0bde00f80af0052152c2ff83f106ee115417b43f188ba17fc2a582f7859a189a0ffcd5d03fd0b462f385eb0a7d04862cf8a930fad01d62d18674803f) (q (ReplayFast.packedGroup 6 0x16d204dc00101350f2e00086ba877300043974161800205821d6c0010c410e9e0008ae48713000436c433380022b22191c0010c910b0e00082c2862f000427b430f80021a42183c00119e90be60008d8885e3000433741bb800206ea176c001194d02f600080bc8063000401842b98946287a079c0f308f10ace2fa83fd051e0acc28185010a0e1782159c5f507fa34f430787230dca1c6c2828c98856336642ed87a0851703fc6bd4035891a0d0415985d90bb61b4c01a42778d920c3a126c1f3141906a60488a6d03060ec4234416b89ea06a20b3c4830f09058e251816709d2331437181631149059e0b3816b0ee108de173867083d71c6c282800a83d317dc67741dd8ace153c44241d5805625aa0e9c9dd1a9506be0008acb08ce00c20d6c0011a3105a613885c082cb088411b411f8002040c35f40dd8002024401b827704fe12746bd818302d20ee40be40d781ae0c5a05ac63d0b9d02ce22e82ca81630ff466140838592190456f400180021e0a032c6330631015e2f682b080030004164805680b7179c673405780ae294c02d8b9100c708345da405d8926353202cc20d1601005661c8bc30a4a30b2000c24d057e0004296400388362c6a000c79f00020054031800300ba016407f829f0bda179c0328435087610bc3d140658bee184c39686cb0e461ad43d480830ed60192041c72d0d961c8c35a87a904e209a4334878a80071e7c03185f7002a099c00087a9016602c419987cb088a03fc14f82f10bd60a5c001857b01061dcc0ee87ce810717dc3d484450c261cb436587230d6a121c0418269014619a43c440a38bee0772041c5f70f52184c39686cb0e461ad43bb82d9144201963348766800717dc3d486130e461ad4001805d00b6015c07081e90ee61ddc16c82e70a9e28fc1af8a5d01ba2b8a01bc091048500562f8879f00021fa4126805d00b2015c2fb8015035604e40e387cb090e1114386861309421c8c0f586e5074e0cec64c87c2802b17dc3d480ff00b2015c09f84350c261cb43658609023d00063cf801500c6020c05a876300ae01740b284350f5217dc1708001060a1b1439282b90c21000621a85f70166028c02e805b00b2015c14480010c22152c070877b0ede1554527828b0eed000605980a305121ea40d681af05c2000c02d87290e5a1954365830105da2ea402e805900ae0a9c5018b0715fa000410681d5006e0fac3bd80650b8505963d482e10bee02cc051805b00b2318c26d872d03621b2c3e5830108b20a245d582a7161502d60418063002a1e7c05a843b0f96121c2fb8cdb0f5e017402c84a10a722c2205ac0630f3e10ec041801508b2336c05980b100b601645d58b0b054e0be45f54083802a1e0c3d482710fc9018e2f887e8802b17c43f4879f002a018c0b280b10146017402c8057016a15ec04187b682cb05943b140b580ba015c1d640638f3e1d8c03180b502cb1ea4247843508b2318c3e5872b0362108205ac0b10146017402c80570f26020e1d3833b0106059409f408381ea0e243de87ca80c71d8c2f880150f3e093400187a90146017402d80570f720c8c3ea877f03e602d41d683a703a61ef43e581b10d9a285c339806301061a4c54741d38162028c0b2c7bd03a502d612687a900b6116409c87cb03622d6200ac7a905b2005402e805b0fbe16c43334015891a1e7c12682cd0f8a10d422c8453026604e43e580b50f061ea463187230dca17ec00a80a3078e0254246805b03e6156c0b281b10eba1d542c08c99154a0f3418341659472318a05ac7cb002a028c1e38095016a02c402e805b00b21f043d3875f0efe07cc57a8b55151e2b3420f8b3702ca2d6c1e58b29097611cc5ab47c5878e1e4a1c4c4451b4a0e223aec7a903621e9c3ae82b38b4a0aca3c9c05d00ae0eb42c08a288e9f10ec5748657891e25fa2f8c2cd0499140e2818d98856f0b6451f424d935e1fa42f887cb0f5214b402d805900ae1164126814301ea03fc0d582b70f2610ec576865716262edc39182a70dca277c3a747938a5a116412680ff00b20174304879303d61f0a3c9c7a90f86128425587c48c130b643d442b98a960eb215bc05700b214b42f887cb08b2050c0d5824d01ea1ea402d82b705720b94304865788762bb4391872d0dca1b2c66380ae8be31ea4296805900ae121c22285f1035606c4540813d14de03d432b45f18f261114262852d14fa07dc15c85f10e1a017463f8b6100b22bdc20f8a1a8f2711143d4852d14762bbc53e88470f26184c39686cb05b20b9c1814a1b8f52017402d805900ae31fc3aa8af716c22d4c50d82e116da136a53ec445090e017402c845303d6093425080f514f92bbe51d87a90a5a06ac0d88a6f1503016402b8453028529be02c80570eaa03fc09e4a3b888a121c02c805715da0ff439186e5082203d46288487088a2bb451cc4210e55195e5768657015d277e24780ae935f2bec4d7498393062e3a4d7c52d016626bc2c280a305121ea4058805b00b20be43f2879f0f0609c458249af8a5a25dc05880a300b2015c22e8a6f1471261e5788b169307149c5ca4097812e338a4bfc43b193125f610b8a3a916f106c58c48478bea17dc3c9455185b60b7440645458a8a15444ef8569130515462ae855312fd151644488b10aa222da168c5eb0bce17b42a2884705a1093602b824c91c3) (ReplayFast.packedGroup 6 0xa1c18a47f58fea121444f4883868224da43dc48f103921d63fb8a710dbe0a6c08087f283d71b940f5485f8dfe1b9428585dd08251ffe21d87fe89d303fc3fb41a989d2002c07a81a890ab123c41747f7853e1fdc2f58d08883f03d408080f9083e10523fbca71053e10842f583248e0f13a43fb800a895734ac383413f9a6205fc01f813f02b6113c25589ce90a30b744174095814a0252427c43b11c9211e0e3828a81d7071c24d80ff1a6203ac0bf4841887626da41ac5f710691ffe3ff8c98906b184439686cb0e461ad433440eb807e03aa414c2e70d81202e0fa8c7d048514162238504900329c436f829b068e0d3c191441f8676107a3ffc0af0fef0cec07a87d68fe70d24191451d9a0614723f4c43b12891f96183851a8fc3160449347df86460a6a2fec58100090e5e1cb82b68ab3190c65a454585b6232a263ca710a2e17ac1c4c7f307110e5e0af839682cf18340b344b385b2131a01ac445006907760ee8544859f17d42fe42b589660b3a0c6c4950ab103b615a80ec801f0634007418b865e062a1e8c49107a1008e20180228fab1254427441f94e2107a322c4450c891f3e16e87fe870f30ac52e838718451ee630285eb0f720c8a1adc73500920d6a3e5c1bb02fd1f1639a83548f87180c2d3854c8f83111c21d89708f730dd42a447b7890e27423d7ccaf05ad1ea63a28cee8427084c5f241a9867606a23d3c2db05ba20223d1c2d905ba20a23c9c44b0f251e7e0d38d7887ef25542a7895a81c7050c07183f68f33005c2a5878a84c7098c55d82008f170b441b78322863f1e2c2aa831e8f27100c25586868a7719040e7853a8ef711143bd478b90aa153c42847898d8e24842a789248f0b0d043a747838bea17dc48840e3828a038c0a1477f8bda179c6d1899c8ef710ec4874777888a21d23bac0f9053d08264f18a8304122ca235dc5f30d751dce2f58293052a0c1c6aa455b8ab6153c2b3887a8edf11144e846918d221fc416f87ec8ed71dac40582df10551dae17082e3119d13de22284f68ecf2af40cf87079ada0a7227bc70709ed1d8e246875f921a1d76173893e8eab121c4a8474b81e20c540d384328e5f111448f470d823e0a7a371c2db05b2234a0d1c1a7034610aa36cc48f091a20fa369c48f091a20ea366c10106451afe1a0893e8d7717d42fb89128d5f0b8c3fb469382920b5a348c2e305c2217a346c48f090e2132338c4930e95054600081511a6d19be16e82db0fd9199e013895885db18fc1898315037a0bb2324c12d02660c52310c08907bd182621d88988be329fc43545e1888a10ec4c644cf9b26133a2e7c5b31b4d170e222843b12810c3e00b854b0a3a0d2418745c1802e152c17885d68ab7254c2ad88788b6b0b7440044f789ee228a2b0c5371166156c4f045378a9e159c45c44f78ab627320eec53703ba14dc27b88828a7307842cd40e58e96039423d4215879e16c410a8a9703dd14b605288408a4b011c0c24505887625b227cc11f0309139e65684e683a3074405e42b989020ae2172c2e506c3159c2af88bc847316a411c435f81ea34e2172c9e50ada22ca159c2e114e506064c58167920e059c1598ad10302170441a89810bee18fc24782e502f2184c3e687230b4a1b944b48cb512ea07ae1ff81ea862f141438d42e5906a26041728435087625c40e7836106a625a41a0835f039e020c16484b1062e067c59e42e589f20b9404144f9906a17dc27c87230a4a183a27cc6b50dca2bfc1af89710eea1ef44b443618c7a14e2159c9070bee0acc0c0807f02ce260441a893302f210ec4b8835f147e1adc39286af0a5a197c54e854b130a07b4302821486bf051c0a484f912e90ace0c0807f0a06059c48382b3106a24cc1b089788567241c281863d0bee01fc4c088351266123c1af87cd056606ac2d2897112d2113c29cc49909cd14962b3888a8303059c0c08525120e17dc4c0817912f2121c30987230a72235413e888b0ace00d401b89688a730b6c38245258302059c24d8d4289c30f0c2cb4181920e140c0b385f7130224cc16c806d02f225e46318561090e1c8c0d587a10d6a1c142d28aff11aa25a40a38091093a060225dc64318e908fe0ec8ad6838b190459641679316042c0e285c302ce08fc21a81790876124c25d84e112e108fe4c08907131220d42fb859f157107160858167092e08fc21a8525038a03fc164818503ea0512292c23f0b86059c25dc907126605e421d852d12e21c8c27c86b5097508fe0b385c3047e26044c4859f120e17dc13b8d3d12d2121c4bc8641196908fe2e185031302262448389330bee0a3c63182770e461cb44b486b50d960b4c180822104ce09b411f88d489c3190425584e082cf262c08585c30b6a149429c81671302241c4c4897502f220d42cf81490e661aa450580828a73241c2fb85391301170e2da85c185ba20d22dacac30a4914e64c489750c1e167c2418cec835312740d4452d8c2217dc48345258b1e042c28182f3186514362db85b90179140e21f87e111f5140624d81c71a6205fc0fa815b027d10fe173890682e301f40b8421f843e003215cc43f057113de2ad897a89b7169c3d043c9955a304c1e48c088977051c51f41d183a2139a234c07d0a1900060008aca88cf000455a40238002008a210c0010f31107e000868c813f000404f441b8002))))) (q (q (q (ReplayFast.packedGroup 6 0xcc4645888084eb0d14554426585b22342130c5230a422ef212fc5ed0671096627d80958fa20252056c95105ce247a04dc1ad0b2202b404d423f89f604b2119c2d90a890856170880c841f2c7c11e41df83d2248a0edc447156d072e4ed89bf13d2269a0dcc55f006906de2ce825f0b2d06d65cc8aaf184208cc1e6850911b1068e558833311c1066617182df1059044e19187d10225050e1bc8da906ba02ec29c412d8dee165a094c3330dee0cb208ec3d30c69044e2f58095064503c622289d881cf33f44e140cf878619c204dc4fb0772322c2dd4095877a1672032c0650b4616842cf88d880cb019447685a9133501962d285a711b5016e4ed89cb094626fa014c80f11ee2a34478400f82522b0c00781cf0052003c164805b089e044a014c00f0592071400781cf00522b441408279001e1904164805b062a113c0a184b11a3900a6007864105920a840328c6b00520c640bb82428053003c320806518d60b2414d805b03f609d401481b70dbe29c422782f90346079a032c2c9001e0714164800f0c820c24014c083001f016c65982bd001e0b2401480650c7e039c10a83190626066404a835d019e03c404d85d481e318fc2eb40cf819e0f72073c2c90542019413e871501ce00a41ae8ad1001e0b2414d82f907b9039e03282c900b6181413e8279053617b40ef83ce80cb00a400782c901ce0254150858d06ba2b44164829b0bd60be428a818103960f6c0968064812b2b4416480950541039e16482a1001e00a4568809506ba0b2414d85eb05f20f7411d859c812b00a402d837505921b3414d4029801e0b2402d80950c7e32d4014831906260a1c31f81b50ba900a600780950c7e32d4164827d00b60a8414d85ed0bce0ca401483150e9603c204acad1012a003c164805b05420a6c2f685e7065204040148323031a039c18881a701e31a8c25f40e79aee01c204ac2c9012a0a6c02d86050bda039c19482a081cf0b442f5863f06320c542e4889e812b003c164829b05a2233c2c7400f857a016c659800e80530474219400f812a003c078858d059206e40ed400f85920a8402d82c9041e003c1ba83550dbd003e04a805b059203c4302820f053617b411f810115aa0a4c27680e70a920ca436f8355066600a4130827b0a1a044421981a1034e152412c8b3f1622294c6018aad176a2d8c153800e84c309643a18ac71a19083e04a80f1036f0b242c781b703730a6c107829319e1025616482a101e202542c682c9053617b42f38add0372076e60281b782160d4c07b8c42812b03c4164810105360a4c0db829b052617ac2f6810101f2016c302837504c2163c194831103b60bb41328243012a0bea194c12d022e10ba176c6051606038a08ec11d085109861ba82d081e318fc164805b01e2098418a82ed07ea0a8408b812d05fb10b414d42ed81e218fc1648261062a016c14384b505f90a1e143829d0bda179c6754287822e04b4215426181e202e4130827903cd067e302809f0a9103c61648ad105da03c41308279050209f456880bd00b6069c0cf8329066a0cbc1438c91160503c6130827905022b4405e82c900b60bb40d3819f01e20ca659182fd893e350a078c2c900b618fc13e827915a20a0405e8335164203c217cc8b9111d0a1e1e7835c81e303c43a582f90865098615e863f05920c6418981990ade0bea12ac29f0bd6145a11fc2551b45017e02f89f0839708fc0e58395071e297a11fc1cb18860e4453542158bae0e742ea4209805a0d6202dcac300b5079e15e82fa839730fc533839318b106962d88abf047e0f3a0c3c5b102d504f661b87810d3d017e02f820d041104366438d871a9503b60ec820715b1038e55883330de5031e0d2897480b704a402d4093879e2b642c5405b818e18fc17e82c901c603b408082bd04c2339c02d8d3f0f5a04f418c83150bda179c2f5829315a21d9c22f828119e2085447083a719ee024c10781dd065203dc0c340e38592031c31f863519ce354c2f582950526040456883a701c6072c0e781bd0836165c03883c3093d038e31f82310632172456383b8818f0af417e82c919ce354c149810103ce031c69f810b021a038c678820f110e33dc041835315aa03dc3b38186818f079c16482bd110a079c2c78ce70bce17b42f582931aa6040414a8ab1066623846a5822d1aa6163429a80c683cf354c165863b025a0af41648287045a339c14982bd1aa619246bf80c78592226452980c7176a2e4436b866503cd097e12f822a877316642cd807b03590dce1b98a4d145608445c44373975625f45bf426183960b2414d829301da040415e8ad1074e17ac28b85e700e617b408681dd05a20dcc1768261077226720c3cb67168e2acc0c38a6081db0b2431f829d0bce01cc07681bd039e117c32340ed859203b418a4885910a2292323ccc90c8d23966038b15054e2ee2190c3210541191e323814082530b24094410d839e04b408640e3859207144eb845f01c5233e16482a102020a6c14988ce827b038c09e83108253348c1508041025201ac05380a501aa0bec4eb48cf8a3a0d240dbcad1074d04f60a180f1036d03b614e80ed02790c2618482869173012415043398bd60ce2452c30b1829227e63c81da80b70b2402d8cc08d4702ec3514899825a2d8a442c2c9039e038c04140639722018c52942878632) (ReplayFast.packedGroup 6 0x240c40e88c700fa09a41e885a9076218c437986a702c904062fb828f0c2233bc39187210e5a1ad435586cb020e0f4c16982d50556042433e8cdf04461d2408041078a9a0b9c080c5a9127d026643885f103d100a6083855100520a5414985eb10ba269c47c883d00fa06d44f3812b0682073c6a9811b013204040e58a9b06661bac096879713dd073e1798ab7153233a45cb41b5820e269c47c85a9107a26fc2a88029052617ac0da8d53023603d40ff89da836b21744d388f900fa16a445f883d12560bcc55b8965142a27bc331851b040a27b467481f31541046e164800f039e0714041879f09c9041e08d8d530202003c0838029036a1e642b041b58236354c07a81070db206d40f187a88237041c0f1874502361b640fe856710821f3442941fd91661ff444a8785113907862a581a5021507562d8857b0169046e36c85b50f51041e0148295052617ac08387e5001d041e014829505262ac469f83070a960cec2da87450db21f0430787230e5a1ad437286cb19de1f0436c82a70be210b4071c4150cae25141cb8916815f29445c640298eea00a204fccef09ee0f5a014c0af053e00a4673810101c602641798ab710ba269c47c812b00fa2a62014c29f015e339c080809f01c616d43a286d903c600a42d883cf157e0764083857b016a1ddc3d041078b6a2b5c2a587a880531b640f185b50e8a00a437d81070d86046a071cab11a7e29e407687590f8a038c1998531148607820dac3cd0f4e19bc3d581928053184c39180290df506262d883cf157e07642188542805318bc16d8028827b1ff424288a08257279c4d888f882371fa442780750e921822083c42308a1032656c8d4b045602ec6d340af99ce0a7c08d80c9020e02bc15d805d156e20f447785b5046d02be14d809905e616d40ea87450c160d6c07a8133025e07f402e83af0cf2152c67780af073a06d2083c5b503110326673860b02360a7c2778ab10bde1f1414d87e3156234fc1d184ef0256041c06484e5095a04f211bc391046e09a41ca41fd8c161f640c081dd0b1608fc6158c2302760e0c61b41d58c0607541a0875e83ab180c3e1862308a21b6426a4189831220f4171418980ca22b43a286110e461b6437d413d88e21bd208dcce703fa0a7c305811b020206b419b411b853e182c2c388ad050a0d6c08081ad0bde075410282790536019417985b5023604ac099812f031204f41d582e3062614120fec60b03f90cde2f7840b03aa0cdc09643b9877226f20fec4ef03f90da61b48516895316041274467824e10ca232c081146e082c524439598ee0e52216c4650e9210b2232c805100e1ec440143b995a6258456983b8888303e4080803086d30da42c6442d903e208c3d8882087ef12a40cc83490a390f6e1ed887887eb0b6435943db90e600d443b43d38bee0a3c3a943cd85b61f3a1dcc26b11a10e564ab894f127a250c1fe84370db90e4e28c85770f150e461ce8394871f07942d743878592119a1c2c6cf04090de6110802686bb0b9c50a43358b4a167c48543318e4605243ee42bb92ae0d7443e40af815e1a042d285e0815f184c39186e5015e0aec47188d70ace1b2215dc5a70b52263a0b8c20501da2aea083c5b501ea2ac469f858d01da0d2c04c867905760cc41c281710722041c41642bb956234fc2c6834b01da152c14286bb0c221c8c39487250d6a195419a82bb06f2191219ac6790b6a0e741c783351a790d761dc88d0820f0cc433c828504e2041c1c3835d0726155c21b89b887270a141c94107850a09c41988679020e0e1a19ac335114e219c5088890877324044ae8943051e17ec275864d001908de2da88c5101a234411b88e8873b225c454843711350e56458889b11260ff436e410793de09c4083835c87230a1469f83910a9603b41c98943086e253a1c9c24b066209c41ae81b10b890d76474891d13a60d744cb438590fa0e1445d43919a7e03b415d438f8ff21fb463087f085772ac415d83a506e50de633c85c304960de4509438d86ce216a1c3ca3d10350e1645487fb10d226f42d182a486f319e42d185a1119622bc46188d7100a0e5c4da435d83e601f454f4355829212ca19cc4951a850cc619888dd0b4223d219ac5a30b422182192c2d905ba20b20bac29f093a17b42f385eb052a044c470808d077e05d2186c441131507f60fe851a833317ac192832282e3066442c89a302e223d20abc0b902ad05c61868170866316a42d189a283fb1cd40fe41e38cd6078a04ac1ad012a00c203cc3b900f206b42708030865317642d7431f87f21bd2176c48f05d90c661ff846486270c6418f83130abe153c3c48631138a0a3c1738a86863307a438c8cef0e0217642f9850b06822422188c2b70622317a189c3f70abe15544a940878b6213d43284023893a0efc0438022862308840a38a04842b188c2a682871445078e4cf85a911e106660cc88d103320852071c4ef03c6038a171c9ef156e279c17188f886130b6437d86310d861af433442fb851e240a17cc6110e4633bc382859f11ed0bb6241884885c7259c4b242a7928e11443a78ab684e70d741398596850f251c242894905ce2462132c2db04c90a062d4883a847f0a041c3414386ba050c017823e85030a0452b838d18390a061c9838514b1026e27e809a84f70d443f9409b835a026c03c83b884f3)) (q (ReplayFast.packedGroup 6 0x664248882e8333065c2d281990bee159c67741998106240a0cbc895032e157c2b2804d117a1584445808703f9065e0cb84910ff9065e2d281e910e1064e67785d9084d06460fc8244830b05243d74177850220220a8c0f510bd052e2a98a188157006405540878af6021a0a2c49b0f95046e16e8824815702ac0a840d1823606ba03bc07701a104262d2859f1349020e084804d0106152c2b082e50b622a5a041cac3010504ee1f6884c810705140bb80830cf20af40268d5301ea04ec4868999134a052c41f413b8b4a04ec01a834101e21cbc455885f0e461c720bbc0830cf20af4026892310a627944e8814b8bee298c22287cc828b04240bd82c91aa605dc1184083801e020c0a2845904ae079c0d382ae828b0b240e24141865233ba084c2bd021104ee01a82770bee247a096c371089611aa093c3410a21048e431854f10c9046e03b807b08f103de0f280f682132b443068d5301fe00a2025c08b009503f607e8524820313bc2ce85cf15b103ee0408465144d03ce2448d6681db0efc4fc84950dea0fe405c80f281c7114428183670c45037e5c68baf04162f8206bc1bf039a106a067c63d04a6139a063c1450282065c08a404d809a033c03f81f7009a29c403f81090a36183408d80fb098e20e452285ed060e163406b84350c1a05e424d80ff025a14043e980c681af183403f804d14e2042408d8839098e03ec28d8a45060e16341fb86170bda0bcc076833b0202185439181930dca1c1c0c28daf0c861f4c063824318fa035c36a80f5053210543b180ae818f021404580798a1a01e203fc04d14e2040403f8663032217b42f385eb05221dcc28d8273018e09ec06f40c78c1a003c06384350f82111c2178907020a0f4a06fc199009a064403f8a710ee617ac28b851b01c618d423f82a1036a037a010c1270041038e2e385cd1a96359412140df80fe013453881910ee6003c33182910e8e040430787230dca1ad42f5851b04e60cec2f685e715ba068c0c987ff082a1c1c20785dd01be038c09c842f085212dc09184b505e20dca09cc917128a0e5c42240e38c1a003c14887470c1e1c8435587290e120bcc2f3828d0bda16f409381390276117c21984b7096a34ac178867301c6072c0af814b14ee20720e5cb331672082c59a40e3928e02b407181b1120506d603f805d034701fc331819105221d1c080860f0e461b940268a710ee6003c38381848323013403f829f0346198c3f186c70322111c48389851116028c49941a3801e05ec51787e10fb50646026829b053e040455886150e461b940c88349057e34fc277829f14e203b4551844080ff0134538807f0a3617ac27884f302cb110414f407f809a01fc067c00f0592200203fc04d0d8e34fc27781650aee03b430682f300fe068c06780c70532300a0d1c07f009a145c0b2860d14e203b406783f70333013408086150e461b940c8c6d9083d033e07c80490a2e29c4551844106661cd42988d4a80ff1834026851702ca15dc69c8191018e0bcc14f8a7102f229943e0807f008e090c12080d7056a34ac3ad40c783b6140a03fc60d0f8229940bc8435052a17b4210888f019e135c25084470a06241c03f80c68323040402682a10c2a1c8c35a8d390a2e03b43fb829f02ca15dc53881910086011c121824101ae094c1448221014a34ac0c9805f105e317c40e41938e5a1b2c39186b510e219a443f41918c1a1b6430a872b0df21ca432a87230dca1ad414a82930bce0a342f6833b041e223c19982210a9216ac0058c99081e176c0c286710322064c25084670851064e0c989d9099226920c9c5bf12d219644cc4191854e064c16941858e5a1b2c39186b5123219a44a44165809a145c538860d06d216341a783470842083c1138440809b183402680ff0dce0b24549829f148a04242f685e7052a2ac469f8175060e046c0d188e10b1a011c0968497019216dc6d3412d8c6a06140e3864282370a5c00241098bd613c4279870c809b1b1c026407d88762272026ca930c1a00a4026800f06960b2436f4075888e002a026c1010c1a2a4c0148ab106760d2c03a804d00fa240c40e88c7120e111c30a87230e5a1b94365800b19f624640d88d59123d01f6080860d152600a4558834b009a0cec03a8259033213bc2fb86110e461ca4390872d0dca1c2435586cb00fa042422388d5126610fc3a4407d928e01f2084c417091e103c20a83fb0bba177c06f85ef0c0a0da42de80e3055607cc4af874911e5038e311850303e614a4295819104a20d942d68682809b16d443f886b0ffa21c4445848f0bee0b9c2238d3d009a08bc01340758e8a1844391872d0d6a1b94365860d054e1f0403a807d091e038a03ec80f0e9220ba03ac89d0e9e1ff2014c02900fa01d4084811b0132078c084812b0db233bc2ec85f70b5e0794463412b83c61e9c36981de8213003c33781e311661ff444a8871092217dc677854b0ac2157c04388bc80eb01d408d86d90b6a042208dc54b0ac215c42b3856d02ce021c4f2410983c633bc2ec85f7121a240c40e892308d2231a03ac1e30b6a21ac43f88b30ffa225443884910bee0b9c67780750a9615842b288bd010e059a083c32319cd04062a58d3e80fb00a420b807d001e339c1648293052a0c1c36f409985b60b74407407d8db216d45588d3f0676152c04c8101121a) (q (ReplayFast.packedGroup 6 0x9e31f8c74802f065c4d0400189fe005c17280170c1a00040148039004e156201cc001034e005c01c803b0bee1844391872d0d6a1b2c028859f00e21bea028c6a5056d00ee00081a70072005c4948871103a24642cf8271090a359a01cc0170002240c2fb803a804f000401384f5002e00a44fc8d590b561d1430887230e521ad432a80390622258c4178855151900e6494890310e2167c3da40278072000400b87470c221c843558723034e009c03a8053007633bc2cf805080eb000430680170072190c65a8028807300a400080170e8e184439686cb0e421aac39181a7004e00e401d80510b3e33bc038c13d050e1b02028c8bd150a27aa01dc96310fe20bc4a4859f090a1d4201cc499077e03b42f485eb01ca0a7a013c929103a21ec5464017804e1834014800109fe152c00b85670a6e16c427a80b513f207840df8087007221ac438887f00fa169c6c2403989ea16c42e9825300e20e8403a4027805200041e384ff020e014411687bd007633842d883cf00e20e84110822500ea059c0d380cb019e112430a80270071033e306891f02f2009a065c1a710fe20bc4a4895105f6061463240758af61dfc0b2403b8002069c3a386110e4600a402887bd045a041c2de80cf00761cb436587210d561d1c00080750196188c65b885681971cb436587210d561c8c35a80ca80eb01d44ea403b8e5a1b2c39186ef0dca1a2c116891f12321e7440e81b106060c14124872f02920bac3b88ce3001614f4252803a819f00044af894909d6240c3a383ff0e35032e17383010606032c0674075815a28c4455403980a61cb4365872b0df21c8c345891f123221c43ce881d089206c41bf8149080a365c182816f094a129c174826f0071014630680290002014403a85b109ea0f3c0ea80870af607642e9899d04a6341414d82f3053e0f8c099833b0eee0a9c61b4075800216d403a87470c221cb436587290e121c8c37f81070b7a0004029812302561db447588f310d6203c3c6878f03e6052c0d884c103920c141f582ef04a209bc33b412b92be21fc00688d2819f317c54e8a31025501d63de802880a3041c000802900a20f3c0ec8075019e16d411081d700a6184439186b518be048e38288c6819f00042da80010e1e234c0eb81ce80eb0f3c55f84f50b62338424c863d0d1217541158cad0506033c00d802b05260ea40c5819f1355014608387470c221c8c37f86e500a2048c02986e50eda235403a88e6827330ac2938bc082471d1c000812302c204ea091c8cd00ea2322028c4ff0c1a162c0838029000202d412780510b6a059c17981430c96115c0aa8c33086a0852083c00100520efc55f87470c221c8c35a86e5020e328c19d812301121ddc3468c9902721052091c02919460cec3a386110e461ad409183110002209c0c680090ed6064a0c6c0010b4e234a091c7470c221c8c37f800102450586348800d0ed504ee2d3887f001a24bc4158cb11295048e09188c70e8e184439686cb0e461bfc438800d19f6205c0d8891a824723fc460800d10d902261df84950f36100c1db8d131a9206841ef808902c2106c52a41078c7a32d2000c4ff00020b94000802919ee003c2b3854f0a9613fc31f83390f5a1a14029874709ee048c0d784da815713d424a81cb077e06340628769044e00c405586210a190006014800f0002176c2fb887b0a761cbc30a87230dca06d4208409999ce1b346a94001805202640e680010c5a18bc3088723020e04ec1f686e510922a2c0dac0f51aa500063088723039a02640da800103c5041e00784950f36072c078c18d020d000635a800f0052167c0788929000207ac4e440018fce072c1df81c50b3a0a3c110822705ae00040a38aea836b026404ec63f0e9a09f404e81b51a8502660e6809903af17642fb88c7123e20741e688710b4e122c1c74099813207340eb81db03c71a3467741db8c560be20ebc1cd00520ce402986110e461834677870508da231c0f588e6839f169c67741cd99ee00a20e5c08f069a09720e2c3bf0bd217ac3ea829e837f1fd42458712836b16cc1c341af8d5e048a0d3c2d910a1065e01a89d482ef16c43be4075867e01d2014c04d032e267c0148083009a065c3d14029832e0134369804d032e05dc0148423136d05de36385a10052069c0cb804d1166248c4f280a313c221041bc83ce8257075c1224029834e05dc363804d032e1b4c0148083009a065c3d1860318ee099c121823d01b607640ef854b01c222ca014c60d0256005c014412b809a065c09541778d8e05dc2d4862d034e065c041804d035e180c1798853036a06fc362872512461dbc63141bf86060c040d882671146090c10c821d01b628920dac04d0106065c0d3862d02ee214c30189230f6627420d7c197009a23c20bbc6c70b42065c0268177035e27942a5863d016a0ad42d985c0835f005c306802882ef168431681a7032e020c0268177124627942fb805d0c22180c19889c282ef065c0268815106a05da0d3c083009a065c4ac41a38682104a0cbc6c7032d06662d281a2832f065c16c8197010621420cbc1a70332065c2b3890d0bee1844391872d0d6a1b2c3dd890d0c1a06ba0d3c199010624fa0ccc1a7092206640cb85670c1a20742fb86110e461cb435a86cb0eca06be3348028834f16940cb856703470d040c941998106) (ReplayFast.packedGroup 6 0x144306861d001a004449b8883125a16942b283b2802f025400b801100a203cc49f401780a2005c04a8011126a250437e803480c30b6462f8a9d1052018204ac017002202542b380f70bc2223457687230dca003416c86fb0a0e326207bc55f0a9e03cc2d2800d0c1a0d0416c863105621af43bd84450496317c52589ac81e717d43bc843b1a89025600b82d9001a00443a286110e461b9408185e107ca24344c88c9907fa0c5a00bc09501e603dc00b80870212247c0dc892882130b6427f82e50bee0034081c5a519dd03de1a0865c802f004427f8561002d03ce04a805112a200d42a7855f12be021c4b1409580a2004449f80f3002201d400680f70e8e24344d084450cbe1c8c390872b0e5a1aac37c86cb0d6a0b641738a9d150a317c39f809503220c0207bc0870022042416c8087001a00441b081e9121903ce0088998813f1b1c0084075808608b4371804301ee08b436380010022027c07981d10b620f3c0ec88390bce01d44ce40f78d8e00342d3822d09fe183400081e703c6060404f84f50b620f3c670883903c207643dc810302ea064c07b81408303014430682df0c3a00342d384ff013e13d40c081e1067e0eca0f3c05103a2004407982df12a201440dc893e81e7157c00685a70282079466888ab01e622520f1c087013f014400881e30e8e00342d384ff013d078e2d384ff05be078c2a7869503ca0f6a0f1c4ff129624e42ad803483a3014400685a7117a159c0f2801102820b7c4a68035127507163638000836b06d44c541bf805e13f4113859914ea16720d4c2cf137d055e3c385dd02ad012602486e88127163c2c585b10125069e0a483f48347167c692871082a31694246834102a20a7a0c4c02d098d058e22383b282bb081c1314157891a068a097c2a30021013e241804e825316dc358410b8906058a080c64103a103ee1d2880a81d707dc07540c38906030a04dc4f50135036e22d884a81b30b3437840cf819e042a06bc1f70021032e53d891c81931b9437781a8817315cc065408d870a023203fc2cd0dcd017e31b85790b6210941a185d080930cfc1da4043857a0142016c57f0bf900763638ab6803718f4635807f0c7a2a4c2ea80d7019201fc254863d154e13bc330837d01723584026801b099e27b428d80430a2e17f408080470092007400c8a9301b2017c01683a90926056202fc05f03c6057205cc07f0172036c121807f095204a2072c04d131502e605c857f00fe12a431e8aa7019213bc330837d009a26cc26780e501f622fa080c7fb038a03ea05cc24f00ff040406484ef0c7a01b4097857f0b0217240078c870312069c00d8019003a01fc55883cb009218d402e8157053e0d5c6d3829101721a8c08a8ab710ba1d6c26c81bf000625c20d3c12f0b0204042778d630a3504be08084ef0a2a02d402e83f28203352c2e48d3e8193113c36384ef0cc6146c14b8273001e079c02689ed0a2e01b402e812f020226cc064880b037e07aa097c66309de0a5c00781e7009a2adc179851b04e627b4036805d05360a7c0978c2f034e07ae4b98931106624141aa888883cf15fc22641e393da226c1b38888839f08344c141b392ca276c0d8885c835b1ce421386eb15b502560d982a8811b07cc5da402383ae0efc4fe817d004602340d6809504521da20e2c84306ce20ca0d4c3ff0351047e1c28bb4821f0b345da40dd8932126c014402585920092016c1a1035e106c6a54025805a009401583a681b701b406d40d18736321a006c10f038a073c068822d0d1a003434e83bf03ae1d543db8311023e13bc37986b90b5606dc32a84cd061e1c5c418857f141d003634e81c5021e073c06883bf03ce2afc3aa81e306221adc380800d01b9079e41881c5021e073c068862f0eaa09b40edc2e70cb60c420e2c1db0389078e24389d483bb09ac0f2821e839f2b0c34640d1839e03420edc1f70d19075e0a7840915d5073e34e868d021e07361df817c838b121c48f41bf8702003c14882f3156e06d661781a7834e296a02cc05906e5000e00188b6835f11cc57041a7871630920d2c4610971067e00782f2828711540a141978b4620da0c6c2cd03f501ce2bc8072831717b465e415782ae0f120c4c51b18fa17520c3c42f0856100c649418585be1c2a0bcc36f05a1048e0ec899d1071032609180c882df15ec2ca86070311039e07389b682cb0ff4650416194f2003a0aac1e510dd052e2a984eb0a55050e3008626810314cc6c3405980b202040a1820b08ca10745004143944e10744ff40818102085c10887be827702dc0a140598276107457e80591405000e20c80028287029414440bb8176344209ec019041104ee2328b8482670d44558412989de26cc33d851b005a04a2095c2210469048e2c885930e81047e27789f88227168c6cd883680f7178c4fa851480eb15ec03d4053878601d4029410788ba003a076c341134d039618689ec81bb121c45540d1890e23aa03dcabf190e061a01bc50d0b31007e047834d19010046000801f002212740be807b077a00dc2e583a1023e0372067c1dd019713d40d2401f8002127400f80ff02e901c624e808d06c500460008011108e01c2008c0710ec200040e3801100fb044c41c4075863e165a038c0510002183425d4053892e29a406840519586000201dc549073e150201cc64f0629)))) (q (q (ReplayFast.packedGroup 6 0x1d7201fc4ff0ace17dc09782a30096014430887230dfe1ad439686cb003e02bc2d28126803f17dc2b382a300a2000400b849b1a9a184439686cb0e421aac39186e50d6a1bfc09781e5107217b414a803f003e02bc364877902ae132c21a845101ea188c0748686815f19a449f401f893635343c882a3107217ac14685f70c221c8435582f305560ab40f6820b020a007c5f080af017604ec129867e803f126c6a6879110720a54149829908b2071c0e18acf003e00be018802f05ea287201fc2a310720a3417982850a9a0aac0f6820d0416037c5238299007e04d469840e98f260bd4567408f800203ba046c14910a501ee151808d13d901763b4803280b703a4048849d12ca03fc0fb81831256051c1fa401d92ca22fc42e82e1003a32d41df805b0366190c03d8abf137e27b40b686c712562adc147824c80b72594170805d1482076c02d401d92ca217445f8033090a023c24c8d4d13de167c00e8a14811f21740198965036605241fa805b8d8e24aa00cc7eb00b603c400c405b801e2174247834d011e0af40bd892b13de023c120822102660b7414789e704ba0c7401986bd0d250066007803307fe21743f58149059214ec00c8049037a21d41188159068a279c4f78b3d0b3e017c08d840d00b6114c5a0400385e6000c22880ad0c46128c5e540fb892a00ca079c26904e2236a025c60d00e6003c04980010aca005c079804b0b1e00441a980b51816071c07f8d3116ce07d45308b9b10720a4c0ca8c230f920bfc10d8cf117e103ce0398093001e111c0678565002209dc49f40cf8bee240a049c00f12b2003c30680cf1246024c30185f70c221cb436588f10e9222ca049c2d9001e183406780ef01fe248c30181c905e606ac6bd83530c1a01cc223899f067a308c1bc809281df002449140cf8a96033a072c15d01c903a60d5828a816b0cfc03940478c82011a051c00112b10026151800112b20a8c0008009014622ca004c2a3000203a42a580ef10a600a417284f505462afc1e785b1016a0efc4e8800903620ae44db81d913f503be151800113c103a62fb82a30002184439686cb01d21e8c301830081d317dc15180010c221c8c35a88b313c209c44f283cf0442317a06cc1f301b103960ec8ac481bb1a0432940b1892e02441dd834507c10226098813703ea18a2039c0b1011201cc31c82cd08b618942ff898480e71b1c007893301ba02242ff8073001a03944c0888b120e2624138859f1479039606e825b0111037605889848197169c0c240b18a3e1b1c445890703e61b1c084808981ca262c3638166802b001c00a407b9ab20222034c49b0c69018e2518a090162057c573404783360402010c8bf03ca279a00acabb04aa145c27884408007000c4dd80690029001e010800701ba090c558827f0d2e173408e8d4a8043001c55883d907aa151c6a540078d8e160407480070b8e173412180471aca0cb2003c01b0afe160406e8063000a03a4003827f0c6a127c34b80fb0a2601342b982f3156e352c13981d309a611bc14f85e7004206d2003c0e901ba15fc07d8573009a1604002801b000e090c69983ef13ee2adc45f867301962de403d8ba4819727b406581f3120206c440d40638ae6001c07480fb00c5001e6c980070479018e031804d0afe22fa074c51b09e21b8453884410fad037600785810f5901a6130813880971b1c0368000803f0374034804b003e00a2025c0fd0095025622289d100ea23aa03dc2171469017e4ed80c310b901266c887de804b1afc4ac401980320092021c0a701520b0a019c00913960b0445089190012272c0198975059a1cc40814009809a270c00480431291002602689c30c1a0022019c049138600cc1c0800f00122522024c033009a272a019c381001e252402f89c304b600cc02483810b12025403d8918812b270c162805f1291012601989c3138e228404a863700f624640c782c7001a26a42fc836700920daa03dc8a1138e07cc15181088067271c450838101d2272431b857f00661a3c5488919135201ec1c640e99142271c07489c1031e24640f98171021d03a607489c7070203bc4d48367021a0254623861f181903be26285bd138e228404a8381196611544a4827117ee04ec05d84bf01de24640038cba81d322844e3855d012a03a44d4845518b103a645089c70aba0e0420b836700f6312204ac095088e272a04ac443087227040c689a880bf228402f800981d2041c4e5809f132a16941a080f3012a00244d48975010e271a02fc1070582246402f89c703e60426166811e81d31b44074809f139503a617680e90019041e08389cb02120bb406b86d08213041c4e58109013e2652084c9c9020e272c2af859f06820b640c94107939222842b189c9114209c40838109109203a44e081a312ea1f1c13a8071075904264e488a104e2167c247835d1232063c15289c0820f272445082710da2167c1608a3d1231040e04689c681b30b2408f409b85ba06b203cc2db0225014e31c845b01b100be0a7809b029a00bc03c805281ef041c1654035941e12ea00bc011006a26640088035002e1a8400684ff0b4a059c04ac56502c500d600b8095006a159c2b2888a812b005c00889690aca111430a8723012a1cb436586b5002201d446f86691219025600b80950022014449f84ff006a15940b34095802e) (q (ReplayFast.packedGroup 6 0x33201ac04b00ea00d2046c04b006d01d600d80368013012c01b801b0fc2117c185800904b201d4363800f0172013404680c505e601c45df8c2703e602ec022400995260022025c5a10062012c2cf808501ca002606e8008804b024401240e58b7a0332004c7f70012110206ec4ef0dc2089c06e40e18046037e164800081bb09041ea859c807318fc01c409581ae03742d280950109037624e803081af11fc01d80d7007a002c0c280d983ee013206bc47f03ee025e1848022812b16a42d0800b031200da021c48309a100fe04a80970155004601f804304e20042068c0210015033e04a80aa819b002c2d1803681930524519402b95e6118c58a4025813e03ec0db80ab004a00ac57c40c59ac200f2039c39900e502f62b4807281770d9c03940b7887a01ca058c44300e502be23084be806711dc01940ab88f600ca051c47d0065027e1df8032812f0f0c0194095880e00ca049c493006502462018032811f0b6434d408d81ca05c2045c55703b9018e240810b00c5021e247801680f72fa459c846317d90006000807a810b00044f3405b8002016a00ec00100390066000801880430004010405f8002017a041c001035101f600081b280e300044f6406980020552032c00101d90186000832480b30004132405180020ee2026c001156d012e0008120808f00043f5404580022452021c001127900fe00089a2807b000445f403b8002259201bc00113dd00c600089a6805f00044df40298002276a011c0011255007e00088c4802f000442e40118002224a005c00111f100261a48aaa8003013400880010016278454487210d5600240fb892303e628c408f82c90c050026363804d00160044000892313c20364004400b802e00a402680010d8e024c00f80230bda126c0058793025a056c4b786e6804720e4011400b809a002c00b80010d8e024c00f845901d5008e00b8028803f0134005801700021b1c049801f010e01941b88083005220e400682d11326152c0ef401f809a000400b86c70c1a03740068783012600a400f83cf0b6215ec091401f802e020c005804d000201944c987a0802f002c02680010d8e0044306801f0046037429f87230e521bbc32a802f018a16ac55f8016805f00341d883bf0066039c18c4023809a1b1c0118001012614ec50e80ee804700bc54a801f0252130c05b8022805f013400086c70126075400f812909ea0bdc00580110b7200c41df8769194627f40db81ef047600ac01784af017a045406680e10a660e8c02c89b6805f00c402680010d8e024c1df89fd19460d340058499005e11e2018c04d00021b1c0498031006e28740474037893213d417b8641033a138c0e0850c806316e400f84dd0047068402686c7025213d417b8cf7011e03fc0a2401f809a00043638093025213d417b800b0c0a0dc40b585b9003e12642258047011e01c403e401f8016013404a800b0c0a013400086c701260dc40b585ab010e004429f87290caa005e172801e8017013400086c701260e040088017006233dc01b803b1246274438e87230dde002c0118033007e02343b8402399c2008c055400b8dde1b9422283c7000212845038033094a00fc0058a8b10a600f40a480968077013400086c70126005c0bb89e4806f013400086c70126005c0188cf70c1a037429f803b001a274439186ef006e00cc18c83b102fa26dc2008852806f338401b403b809a00043638093002e00c467b8ce101ce00de0e680aa8063020c00bc0170062013400086c7012605bc0df80430076180c01b80010f0608b427a851f0b2e10c42a1854b0c221cb436587210d561c8c35a800113ca25640308922808713d40ec82010b72166201dc04d00021b1c30184f50c1a15ac01bc5ab0075005e01886c705e601340008603012618340478c750122005c32183cf0b622afc2bd808707c607642a180e701a2037425c8c34802f024400b8ce103aa010c14482428063338402680010d8e024c27a80370ed2072c01880aa806f013436380010c0600dc2d585b10077004400089e512b20b9453182d902d100de02680010d8e024c27a8599044200dc302803b03aa01143408666808b0004491403b8d8e013401b85e5000203bc27a859707820f0c2cc82250742338430684971b5e190c0dd87d3017a021427c403789ea165c1e083c30d8e16640ec8225009a00043018ce1012600442a085490076152c2bd83710f06184439686cb006e124c02581bb09be11c40d7852f008a0c8a025c0010012028c3d186c1124100de30686431b5e00a2017c17309c9007e478819713c9005e27a82f7014e02dc11280368023000402688b280031b1c00b800100da0d84017809f0d8e014400888fd003e21ca008c02f0d8e004404f8835121900be36380010022005c02884ff00961234057819905b2033c30880ff00d2071c36a808b093605fc336806d0f2a1c8c0a88293052a00ba057c001002e01b41b04043814a010a03ac37b190e2afa018c0b1044e075c018403f89021114064402588ea00ca008c03f015e01d40088024815f02bc26286c7002d02be0e288eb01ae00960e28025007f07dc0e2402589fe012c24d8459038e03fc09f80ea803f159c27f82a30bee04bc0258051002e000400f849b1a9a1844391872d0dfe1b2c01f80650a2202bc1a08233004a03cc18040af8682) (ReplayFast.packedGroup 5 0x429686c7024a186421a80d501a607d400780a9014a0bcc0608c87116a0df469a8377010217b469585750af20f7418d80a300160024056860308a2251c19a806280171b1c00782f311ca2c3c1f384630f4a2ed41e4802b1582004c595400380060a82004c75b00f61fbc40882711031000e0008143192a003c3638119008203e4098806b048e1c9c3138c83014a02a429686330bca19d41c2815306fa000c01940078c06154c3e44005859a000601e8001000e155c03880050ac602140088016800f001c01e80150016002403c8000800f0014007800714f20044011803d01be0012003c011004600f400a800b00020214003808b00e1001e00a80d1007a0004005826b0012001c16d84f5025616ac2cc4017801e2b441c98ce6801300240434015807a001415e8001000a00640b080850ac600540188065091a001400382c91586026c00b401981c2001200ac009000e005c16e801b002a0014023801901f6027c00e401b800a002400b82dd008e0064043800f000e0ec429d80290e661bb400d80fb003b0b2402484ab019d006e0238005001e001c061840101ea00bc164804906da0a741a2825e80132b0c0024001806e002401e8005001e027415e8ad105361dcc042828d0036020c000801d0131000600380710002154c022801f00d2059200ec57b02f1006e002800f08a60af45688d5319ce02641b680570222045c01c4011857a0012004c2c9000b001401b8009002e004401d40158292010a008c2e1000e0acc36186c7009a1b0401e400983ee00ec0118009002a003416c804d000a03fc5678147056e1ad43618301091a004200ac04d012a03fc00382d914661cdc39d4009809a0014003800900b601445164009801a211c0028051007a120c04786ad00e2088427a805c800b006c0fb801b0012001400a808500c2001c04387390dd6005c0a4835f0086017c02783b106761a64032401b8012001c026801b010e018401180c9002d006e036803b001a001c06b804d05b21cec39986a9035603fc0bf8147056e008a004c0050012003400386c7012e00ea004c63d012618d2002c0050f7a002c01d8059001a001c01e86fb030a1b0c67d80d900f90016002803d0016005c018803b04d2001c15280290036008411c4005807a00c4005848d000a021401d80d9019500160238005005a1dcc1c44007800e00242d4800a8013002401840078012012c0188007006d00560238014800f169404280071a7d00260468025013a0024042805b0039009600480850b4e002a004c08d0036009c00487e1001e1b1c0238015004a00ec00b807d034e008a012c4ef0049009e2748035004e))) (q (ReplayFast.packedGroup 4 0xd4c39e8359199e0ccc19582d1001e01dc00280fb015500160048004801f000407f8c750c36031a006c001000e002405680b108aa3052005c001000e147c00585890c6e27cc00386030f92002422885f9015a02dc28f80e309d602f400680b507fa103c37487030db61c242878073041a052a005c0010f92180c00380bd0286038c05a8c1113ea302a003c0010c061f2400480070a9615f42c28623001a047c0f989031252002c16c859f1acd002e48182711251001e000897708a20024056800708ba10dc60d40078002001c39886228013014c0004005834a003c363894708a202b425181491685000e002800100fe0c84000800303ea028405380a501a6019c004845513e618cc25580110016004c08c82fc8027000422a81fb0c021b1c0c5829d1b4610a419183750025004600080a5095607ec30080a90142345405780910022061c08c829d007e0c8a009c6c7001e0bcc056875b10262ed2008c32f06461c7a004c00101a602a405280090a5a300404980da8013002406986c7001e0bcc26f800b015a300a005c0b11829002600080d3017e029405380030c3204c422d852d00120a7409886c7024a07d400782f30bda34ac6d1800b0eb60044472898707d21ff45da8b3b16be2c340f8806e80231b1c40e400b801e1b1c04489468013) (q (ReplayFast.packedGroup 2 0xbca001cc03000203dc3638001000a096c000800314a600146b087c90c46001c3ab84bd00921b7c0848327039d001e3e48003070a0152001c001000a35843e48009015a000c40082030b0629e422e828508a20e1421b8bb50426306a002c603000e02d46048001000e00346c8800b0c4617fc00183f1027a) (ReplayFast.packedGroup 0 0x82cd1a460004001819f0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20005 : (runProg 6 (evenMask 217) (s20005,get4 s20005 0) p20005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h40 h42 h63 h64 h76 h82 h84 h90 h93 h94 h104 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u106 := (R u42 Z2136 42)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s20005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4924,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z6751,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2095 57),(R Z7735 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨Z269,(R Z5127 u84 84),Z269,Z269⟩,⟨Z1228,(R Z6918 u82 82),Z1228,Z1228⟩,(R u62 Z2351 62),Z3427⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5441,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1628 u28 28) u64 64),Z7216,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2561,Z3778⟩,⟨⟨(R Z702 u94 94),(R (R Z5697 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1818,(R Z7499 u82 82),Z1818,Z1818⟩,Z2704,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4980,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z6795 u82 82),Z1023,Z1023⟩,⟨Z2209,Z7772,Z2209,Z2209⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z6962,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,Z2401,Z3515⟩,⟨⟨(R u76 Z579 76),Z5496,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1672 1),(R (R Z7278 u40 40) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2619,Z3858⟩,⟨⟨(R u71 Z746 71),(R (R Z5746 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1854,(R (R (R Z7559 u40 40) u82 82) u104 104),Z1854,Z1854⟩,(R u62 Z2786 62),(R (R Z4368 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5022,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z6824 u40 40) u104 104),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2250,(R (R Z7809 u40 40) u104 104),Z2250,Z2250⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z335 7),Z5209,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),(R Z7058 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R Z2452 u127 127),Z3614⟩,⟨⟨(R u76 Z596 76),Z5618,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u42 Z1729 42),(R Z7358 u28 28),(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2661,Z3881⟩,⟨⟨Z794,(R (R Z5822 u63 63) u127 127),Z794,Z794⟩,⟨(R u117 Z1911 117),Z7603,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2900 u64 64),Z4614⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5062 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),Z6861,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2295,Z3353⟩,⟨⟨(R u1 Z398 1),Z5278,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1516 62),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2503,Z3677⟩,⟨⟨Z654,Z5650,Z654,Z654⟩,⟨Z1768,(R Z7446 u28 28),Z1768,Z1768⟩,Z2678,Z4116⟩,⟨⟨(R u65 Z856 65),(R (R Z5856 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1975 u118 118),(R Z7688 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4708 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4931,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z6764,Z969,Z969⟩,⟨(R u121 Z2128 121),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z289,(R Z5136 u84 84),Z289,Z289⟩,⟨(R Z1233 u84 84),Z6925,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u62 Z2362 62),Z3445⟩,⟨⟨(R Z515 u12 12),Z5459,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1640,(R (R Z7243 u40 40) u104 104),Z1640,Z1640⟩,Z2579,Z3789⟩,⟨⟨(R u7 Z710 7),(R (R Z5706 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,(R Z7518 u82 82),Z1826,Z1826⟩,(R Z2715 u84 84),Z4234⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4985,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R (R Z6801 u40 40) u82 82) u104 104),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2236,Z7779,Z2236,Z2236⟩,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z322 71),(R Z5176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1361,(R (R Z6987 u40 40) u104 104),Z1361,Z1361⟩,Z2406,Z3546⟩,⟨⟨(R u76 Z583 76),(R (R Z5507 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),Z7294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2635,Z3862⟩,⟨⟨Z754,(R (R Z5795 u63 63) u127 127),Z754,Z754⟩,⟨(R Z1867 u104 104),(R (R Z7583 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u62 Z2792 62),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5035 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z6832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R (R Z7825 u40 40) u104 104),Z2259,Z2259⟩,Z3319⟩,⟨⟨(R u7 Z340 7),Z5235,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z7064,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R (R Z2475 u40 40) u64 64),Z3618⟩,⟨⟨(R u29 Z609 29),(R (R Z5631 u63 63) u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1744,(R (R Z7378 u40 40) u104 104),Z1744,Z1744⟩,Z2665,Z3955⟩,⟨⟨Z799,(R (R Z5836 u63 63) u127 127),Z799,Z799⟩,⟨Z1931,(R (R Z7613 u40 40) u104 104),Z1931,Z1931⟩,Z2911,Z4666⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5071 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,(R (R Z6875 u40 40) u104 104),Z1193,Z1193⟩,(R Z2320 u61 61),Z3373⟩,⟨⟨(R u65 Z422 65),Z5296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1555 29),(R (R Z7158 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2507,Z3712⟩,⟨⟨Z663,(R (R Z5662 u63 63) u127 127),Z663,Z663⟩,⟨Z1787,(R (R Z7469 u40 40) u104 104),Z1787,Z1787⟩,Z2682,(R Z4132 u84 84)⟩,⟨⟨Z887,Z5866,Z887,Z887⟩,⟨(R u7 Z1995 7),Z7699,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121),(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4953,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R (R Z6774 u40 40) u104 104),Z976,Z976⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z7752 u28 28),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z293,(R Z5145 u84 84),Z293,Z293⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6936 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u62 Z2368 62),Z3471⟩,⟨⟨(R u76 Z526 76),Z5475,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1653 u94 94),(R (R (R Z7252 u28 28) u40 40) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R Z2586 u58 58),Z3827⟩,⟨⟨(R u7 Z722 7),(R (R Z5724 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1833,(R (R (R (R Z7526 u28 28) u40 40) u82 82) u104 104),Z1833,Z1833⟩,(R u117 Z2758 117),Z4320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z6807,Z1088,Z1088⟩,⟨Z2240,(R (R Z7788 u40 40) u104 104),Z2240,Z2240⟩,(R (R u62 (R (R Z3194 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z5181 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1368,(R (R Z7011 u40 40) u104 104),Z1368,Z1368⟩,Z2432,Z3579⟩,⟨⟨(R u76 Z587 76),Z5596,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1700 65),Z7303,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2644,Z3868⟩,⟨⟨Z774,Z5800,Z774,Z774⟩,⟨Z1871,(R Z7590 u28 28),Z1871,Z1871⟩,(R u117 Z2852 117),Z4486⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6839 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2276,Z7831,Z2276,Z2276⟩,Z3324⟩,⟨⟨(R u71 Z363 71),Z5245,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1461 29),Z7073,(R u29 Z1461 29),(R u29 Z1461 29)⟩,Z2481,Z3642⟩,⟨⟨Z638,(R (R Z5637 u63 63) u127 127),Z638,Z638⟩,⟨Z1757,Z7412,Z1757,Z1757⟩,Z2669,Z4064⟩,⟨⟨Z804,(R (R Z5842 u63 63) u127 127),Z804,Z804⟩,⟨Z1949,(R (R Z7623 u40 40) u104 104),Z1949,Z1949⟩,(R Z2926 u118 118),Z4676⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1200,(R Z6887 u82 82),Z1200,Z1200⟩,Z2332,Z3384⟩,⟨⟨(R u65 Z430 65),(R (R Z5302 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1600 u93 93),(R (R Z7166 u40 40) u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2541 121),Z3739⟩,⟨⟨Z678,(R (R Z5679 u63 63) u127 127),Z678,Z678⟩,⟨Z1799,(R (R Z7481 u40 40) u104 104),Z1799,Z1799⟩,Z2686,(R Z4162 u84 84)⟩,⟨⟨Z922,Z6713,Z922,Z922⟩,⟨(R u71 Z2018 71),Z7710,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018,(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4963,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,Z6782,Z983,Z983⟩,⟨Z2194,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2194,Z2194⟩,Z3105⟩,⟨⟨Z298,(R Z5162 u84 84),Z298,Z298⟩,⟨(R u90 Z1317 90),(R Z6950 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u126 Z2388 126),Z3498⟩,⟨⟨(R u76 Z574 76),(R (R Z5487 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1658 u94 94),Z7261,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2610 u82 82) u122 122),Z3833⟩,⟨⟨(R u71 Z739 71),(R (R Z5737 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1842,(R Z7535 u82 82),Z1842,Z1842⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4348⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5005,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R Z6813 u40 40) u104 104),Z1102,Z1102⟩,⟨(R u42 Z2244 42),Z7796,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R (R Z7029 u40 40) u104 104),Z1391,Z1391⟩,(R Z2448 u127 127),Z3594⟩,⟨⟨(R u76 Z591 76),Z5603,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1706,Z7344,Z1706,Z1706⟩,Z2649,Z3876⟩,⟨⟨(R u76 Z785 76),Z5809,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u117 Z1900 117),(R Z7594 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2864 117),Z4546⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5054,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z6849,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2286 76),(R (R Z7844 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3339⟩,⟨⟨(R Z386 u104 104),Z5262,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7102 u40 40) u104 104),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2493,Z3654⟩,⟨⟨(R Z650 u93 93),(R (R Z5642 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1762 u106 106),(R (R Z7418 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2674,Z4094⟩,⟨⟨(R u65 Z849 65),(R (R Z5851 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,Z7630,Z1968,Z1968⟩,(R u57 Z2939 57),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,Z6894,Z1217,Z1217⟩,(R Z2345 u125 125),Z3413⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1604 u127 127),(R (R Z7197 u40 40) u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2548 121),Z3762⟩,⟨⟨Z693,(R (R Z5692 u63 63) u127 127),Z693,Z693⟩,⟨Z1814,(R Z7492 u82 82),Z1814,Z1814⟩,Z2697,(R Z4172 u84 84)⟩,⟨⟨Z932,Z6732,Z932,Z932⟩,⟨(R u71 Z2023 71),(R (R Z7724 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57),(R Z4918 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4925,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),Z6753,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z270,(R Z5132 u84 84),Z270,Z270⟩,⟨(R Z1229 u84 84),Z6919,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u42 Z2354 42) 62),Z3428⟩,⟨⟨(R u90 Z483 90),(R (R Z5442 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7222 u40 40) u104 104),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2563,Z3780⟩,⟨⟨(R Z703 u94 94),Z5700,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1820,(R (R Z7512 u28 28) u82 82),Z1820,Z1820⟩,Z2706,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4982,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u53 53),(R (R Z6796 u28 28) u82 82),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2216,Z7774,Z2216,Z2216⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z319 71),(R Z5172 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R (R Z6966 u40 40) u104 104),Z1341,Z1341⟩,Z2402,Z3519⟩,⟨⟨(R u76 Z580 76),(R (R Z5498 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1674 1),(R (R Z7283 u40 40) u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2620,Z3859⟩,⟨⟨(R u71 Z748 71),Z5750,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1858,(R Z7578 u28 28),Z1858,Z1858⟩,(R u62 Z2787 62),Z4434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5027,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z6826,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u42 Z2253 42),(R (R Z7810 u40 40) u104 104),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z336 7),Z5211,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1426 76),Z7059,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2453 u127 127),Z3615⟩,⟨⟨(R u76 Z597 76),Z5623,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1735,(R Z7359 u28 28),Z1735,Z1735⟩,Z2662,Z3899⟩,⟨⟨(R u76 Z795 76),(R (R Z5827 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u117 Z1914 117),Z7604,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2903 u40 40) u64 64),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5067 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R (R Z6864 u40 40) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3355⟩,⟨⟨(R u65 Z415 65),Z5279,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),Z7143,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2504 u104 104),Z3707⟩,⟨⟨Z655,(R (R Z5651 u63 63) u127 127),Z655,Z655⟩,⟨Z1770,(R (R (R Z7448 u28 28) u40 40) u104 104),Z1770,Z1770⟩,Z2679,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z859 u82 82),Z5860,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z7692 u28 28) u40 40) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z2955 121),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4932,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,Z6766,Z971,Z971⟩,⟨(R Z2131 u106 106),(R Z7746 u28 28),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3069 u127 127)⟩,⟨⟨Z290,(R (R (R Z5137 u63 63) u84 84) u127 127),Z290,Z290⟩,⟨(R Z1234 u84 84),Z6928,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u62 Z2364 62),Z3452⟩,⟨⟨(R Z518 u12 12),Z5461,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1649,Z7244,Z1649,Z1649⟩,(R Z2581 u58 58),Z3821⟩,⟨⟨(R u7 Z716 7),(R (R Z5707 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R Z7520 u82 82),Z1827,Z1827⟩,(R Z2716 u84 84),Z4242⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4986,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),(R Z6802 u82 82),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2237,Z7780,Z2237,Z2237⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R Z6992 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2428,Z3572⟩,⟨⟨(R u76 Z584 76),(R (R Z5508 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1694 65),(R Z7297 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2637,Z3863⟩,⟨⟨Z758,Z5796,Z758,Z758⟩,⟨Z1868,Z7584,Z1868,Z1868⟩,Z2825,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5037,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1141 7),(R (R Z6834 u40 40) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2273,(R (R Z7826 u40 40) u104 104),Z2273,Z2273⟩,Z3320⟩,⟨⟨(R u7 Z342 7),Z5236,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1433 90),(R Z7068 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2477 u64 64),Z3619⟩,⟨⟨Z621,Z5633,Z621,Z621⟩,⟨Z1750,(R Z7398 u82 82),Z1750,Z1750⟩,Z2666,Z3963⟩,⟨⟨(R u76 Z801 76),(R (R Z5837 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1934,Z7615,Z1934,Z1934⟩,Z2913,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1195,(R (R Z6876 u40 40) u104 104),Z1195,Z1195⟩,Z2322,Z3375⟩,⟨⟨(R u65 Z424 65),(R (R Z5297 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u29 Z1556 29),(R (R Z7163 u40 40) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u57 Z2509 57),Z3713⟩,⟨⟨Z664,Z5673,Z664,Z664⟩,⟨Z1791,(R (R Z7474 u40 40) u104 104),Z1791,Z1791⟩,Z2683,(R Z4138 u84 84)⟩,⟨⟨(R Z888 u26 26),(R (R Z5867 u63 63) u127 127),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u7 Z1996 7),Z7701,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121),(R (R Z4732 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4959,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,Z6776,Z977,Z977⟩,⟨(R (R u42 Z2161 42) u58 58),(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z294,(R Z5146 u84 84),Z294,Z294⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6937,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u126 Z2377 126),Z3472⟩,⟨⟨(R u76 Z529 76),Z5476,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1654 u94 94),(R Z7253 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2589,Z3829⟩,⟨⟨(R u7 Z723 7),Z5725,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1834,(R (R Z7529 u28 28) u82 82),Z1834,Z1834⟩,(R u117 Z2761 117),Z4334⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z6808 u28 28),Z1095,Z1095⟩,⟨Z2241,(R (R Z7789 u40 40) u104 104),Z2241,Z2241⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1378,Z7014,Z1378,Z1378⟩,Z2434,Z3589⟩,⟨⟨(R u76 Z588 76),(R (R Z5597 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),(R Z7311 u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2645,Z3873⟩,⟨⟨Z778,(R (R Z5801 u63 63) u127 127),Z778,Z778⟩,⟨Z1893,(R Z7591 u28 28),Z1893,Z1893⟩,(R u117 Z2854 117),Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2277 76),(R (R Z7835 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3333⟩,⟨⟨(R u71 Z365 71),(R (R Z5246 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u29 Z1469 29) u61 61),Z7075,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,Z2486,Z3645⟩,⟨⟨(R Z646 u93 93),Z5638,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1759 u106 106),(R Z7413 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2670,Z4072⟩,⟨⟨Z808,Z5845,Z808,Z808⟩,⟨Z1955,(R (R Z7624 u40 40) u104 104),Z1955,Z1955⟩,(R (R Z2927 u104 104) u118 118),Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5116 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,Z6888,Z1205,Z1205⟩,Z2336,Z3385⟩,⟨⟨(R u65 Z431 65),(R (R Z5306 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z7178 u28 28),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2542 121),Z3756⟩,⟨⟨Z680,Z5685,Z680,Z680⟩,⟨Z1803,Z7484,Z1803,Z1803⟩,Z2693,(R Z4166 u84 84)⟩,⟨⟨Z926,Z6715,Z926,Z926⟩,⟨(R u71 Z2019 71),(R (R Z7713 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3020 57),(R Z4913 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4964,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z6783 u28 28),Z986,Z986⟩,⟨Z2196,(R Z7764 u28 28),Z2196,Z2196⟩,Z3114⟩,⟨⟨(R u7 Z314 7),(R Z5163 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z6951 u82 82),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3500⟩,⟨⟨(R u76 Z575 76),Z5489,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1659,Z7262,Z1659,Z1659⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3835⟩,⟨⟨(R u71 Z740 71),Z5740,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,(R Z7544 u82 82),Z1846,Z1846⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5006,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z6814,Z1105,Z1105⟩,⟨(R u42 Z2245 42),(R (R Z7798 u40 40) u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z332 71),(R Z5190 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R (R Z7048 u40 40) u104 104),Z1392,Z1392⟩,Z2449,Z3595⟩,⟨⟨(R u76 Z592 76),Z5605,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,(R Z7353 u28 28),Z1712,Z1712⟩,Z2655,Z3877⟩,⟨⟨Z788,(R (R Z5810 u63 63) u127 127),Z788,Z788⟩,⟨Z1902,(R Z7595 u28 28),Z1902,Z1902⟩,(R Z2876 u127 127),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5055 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z6851 u40 40) u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2287 76),(R (R Z7845 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),Z5265,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7114,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,Z2499,Z3656⟩,⟨⟨(R Z651 u93 93),Z5644,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1763 u106 106),Z7420,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2675,Z4096⟩,⟨⟨(R u65 Z851 65),(R (R Z5852 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7631,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u57 Z2940 57),Z4700⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5122 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R (R Z6896 u40 40) u104 104),Z1222,Z1222⟩,(R Z2346 u125 125),Z3422⟩,⟨⟨(R u90 Z472 90),Z5431,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7202 u82 82),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 (R u117 Z2550 117) 121),Z3763⟩,⟨⟨Z696,Z5693,Z696,Z696⟩,⟨Z1815,(R Z7494 u82 82),Z1815,Z1815⟩,Z2698,(R Z4178 u84 84)⟩,⟨⟨Z935,Z6733,Z935,Z935⟩,⟨Z2083,(R (R Z7725 u40 40) u104 104),Z2083,Z2083⟩,(R u57 Z3033 57),(R Z4919 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4926,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z6757,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),(R Z7737 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z287,(R Z5133 u84 84),Z287,Z287⟩,⟨(R Z1230 u84 84),(R Z6922 u28 28),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u62 Z2358 62),Z3430⟩,⟨⟨Z493,Z5452,Z493,Z493⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7238 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2566,Z3782⟩,⟨⟨(R Z704 u94 94),(R (R Z5701 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1821,(R Z7515 u82 82),Z1821,Z1821⟩,Z2709,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4983,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z6797 u82 82),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2217,(R (R Z7777 u40 40) u104 104),Z2217,Z2217⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z5173 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,Z6969,Z1355,Z1355⟩,Z2403,Z3531⟩,⟨⟨(R u76 Z581 76),Z5500,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1675 1),Z7288,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2623,Z3860⟩,⟨⟨(R u71 Z749 71),(R (R Z5751 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,Z7579,Z1860,Z1860⟩,(R u62 Z2789 62),Z4440⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5028 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z6829 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u42 Z2254 42),(R (R Z7811 u40 40) u104 104),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3317⟩,⟨⟨(R u7 Z337 7),Z5220,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z7061,Z1427,Z1427⟩,Z2454,Z3616⟩,⟨⟨(R u76 Z598 76),(R (R Z5624 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1739,(R (R Z7372 u40 40) u104 104),Z1739,Z1739⟩,Z2663,(R Z3903 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5829,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1919,(R (R Z7607 u40 40) u104 104),Z1919,Z1919⟩,(R (R Z2904 u40 40) u64 64),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5068 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z6869 u40 40) u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2316 u61 61),Z3357⟩,⟨⟨(R u65 Z418 65),(R (R Z5284 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z7147 u40 40) u104 104),Z1553,Z1553⟩,(R Z2505 u104 104),Z3708⟩,⟨⟨Z657,(R (R Z5652 u63 63) u127 127),Z657,Z657⟩,⟨Z1771,(R (R Z7463 u40 40) u104 104),Z1771,Z1771⟩,Z2680,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z877,(R (R Z5861 u63 63) u127 127),Z877,Z877⟩,⟨(R u7 Z1990 7),(R Z7693 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121),(R (R Z4726 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4935,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,Z6771,Z973,Z973⟩,⟨(R u42 Z2151 42),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3071⟩,⟨⟨Z291,(R Z5139 u84 84),Z291,Z291⟩,⟨Z1235,(R Z6932 u82 82),Z1235,Z1235⟩,(R u62 (R u42 Z2365 42) 62),Z3456⟩,⟨⟨Z519,(R (R Z5463 u63 63) u127 127),Z519,Z519⟩,⟨Z1650,(R Z7248 u28 28),Z1650,Z1650⟩,(R Z2582 u58 58),Z3823⟩,⟨⟨(R u7 Z719 7),Z5718,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R (R Z7522 u28 28) u82 82),Z1828,Z1828⟩,(R Z2717 u84 84),(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4989,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z6804 u82 82),Z1076,Z1076⟩,⟨Z2238,Z7781,Z2238,Z2238⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z325 71),(R Z5178 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z6996 u28 28) u40 40) u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2429,Z3574⟩,⟨⟨(R u76 Z585 76),Z5591,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),Z7298,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2640,Z3864⟩,⟨⟨Z761,Z5797,Z761,Z761⟩,⟨(R Z1869 u104 104),Z7586,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R Z2849 u53 53) u63 63),Z4472⟩⟩,⟨⟨⟨Z88,(R (R Z5041 u63 63) u127 127),Z88,Z88⟩,⟨(R u7 Z1146 7),Z6835,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2274,Z7827,Z2274,Z2274⟩,Z3321⟩,⟨⟨(R u71 Z361 71),Z5239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z7069,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R (R Z2479 u40 40) u64 64),Z3620⟩,⟨⟨Z629,Z5635,Z629,Z629⟩,⟨Z1751,(R Z7400 u82 82),Z1751,Z1751⟩,Z2667,Z4056⟩,⟨⟨(R u76 Z802 76),Z5838,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1943,Z7616,Z1943,Z1943⟩,Z2922,(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1197,(R (R Z6877 u40 40) u104 104),Z1197,Z1197⟩,Z2323,Z3376⟩,⟨⟨(R u65 Z427 65),Z5300,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R (R Z7164 u40 40) u104 104),Z1558,Z1558⟩,(R u121 Z2535 121),Z3733⟩,⟨⟨Z675,Z5674,Z675,Z675⟩,⟨Z1793,(R (R Z7479 u40 40) u104 104),Z1793,Z1793⟩,Z2684,(R Z4144 u84 84)⟩,⟨⟨Z917,(R (R Z5868 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1997 7),Z7702,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121),(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4960,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R Z6779 u82 82),Z980,Z980⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R (R Z7759 u28 28) u40 40) u104 104),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z295,(R (R (R Z5147 u63 63) u84 84) u127 127),Z295,Z295⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6939,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u126 Z2382 126),Z3489⟩,⟨⟨Z545,Z5479,Z545,Z545⟩,⟨(R Z1655 u94 94),(R Z7254 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2607 u118 118) u122 122),Z3830⟩,⟨⟨(R u71 Z733 71),(R (R Z5731 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1838,(R (R Z7530 u28 28) u82 82),Z1838,Z1838⟩,(R u117 Z2764 117),Z4340⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5001 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,Z6809,Z1098,Z1098⟩,⟨Z2242,Z7791,Z2242,Z2242⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z329 71),(R Z5184 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,(R (R Z7017 u40 40) u104 104),Z1379,Z1379⟩,Z2438,Z3591⟩,⟨⟨(R u76 Z589 76),Z5599,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1703 65),Z7323,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2646,Z3874⟩,⟨⟨(R Z779 u12 12),Z5805,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1894 u53 53),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2855 117),(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z6846 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2278 76),(R (R Z7836 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3335⟩,⟨⟨(R u71 Z366 71),(R (R Z5257 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z7077 u40 40) u104 104),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,Z2487,Z3647⟩,⟨⟨Z647,Z5640,Z647,Z647⟩,⟨(R Z1760 u106 106),Z7416,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2671,Z4086⟩,⟨⟨(R u1 Z814 1),(R (R Z5846 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R (R Z7625 u40 40) u104 104),Z1957,Z1957⟩,(R (R Z2928 u104 104) u118 118),Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5118 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z6891 u28 28),Z1210,Z1210⟩,(R Z2342 u125 125),Z3386⟩,⟨⟨Z440,Z5310,Z440,Z440⟩,⟨(R (R Z1602 u93 93) u127 127),Z7189,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 (R u117 Z2544 117) 121),Z3759⟩,⟨⟨Z687,(R (R Z5686 u63 63) u127 127),Z687,Z687⟩,⟨Z1805,(R Z7490 u82 82),Z1805,Z1805⟩,Z2694,(R Z4168 u84 84)⟩,⟨⟨Z928,Z6716,Z928,Z928⟩,⟨(R u71 Z2021 71),(R (R Z7718 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3021 57),(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4965 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R (R Z6788 u40 40) u104 104),Z989,Z989⟩,⟨Z2198,Z7769,Z2198,Z2198⟩,Z3115⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z6954 u40 40) u82 82) u104 104),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u126 Z2394 126),Z3501⟩,⟨⟨(R u76 Z576 76),Z5492,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1663 1),(R (R Z7267 u40 40) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3840⟩,⟨⟨(R u71 Z742 71),Z5741,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1847,(R (R (R Z7547 u40 40) u82 82) u104 104),Z1847,Z1847⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5010,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z6816,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2247,(R (R Z7803 u40 40) u104 104),Z2247,Z2247⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1421 90),(R Z7054 u82 82),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2450 u127 127),Z3596⟩,⟨⟨(R u76 Z593 76),Z5606,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u42 Z1723 42),(R Z7354 u28 28),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2659,Z3878⟩,⟨⟨(R u76 Z790 76),Z5814,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u117 Z1903 117),Z7598,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2878,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5056 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z6854,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2288 76),Z7852,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3351⟩,⟨⟨(R u1 Z392 1),Z5266,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7123 u40 40) u104 104),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R Z2501 u104 104),Z3661⟩,⟨⟨Z652,Z5645,Z652,Z652⟩,⟨(R Z1764 u106 106),(R (R Z7439 u40 40) u104 104),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2676,Z4098⟩,⟨⟨(R u65 Z853 65),Z5854,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7648 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u57 Z2945 57),Z4704⟩⟩,⟨⟨⟨Z267,(R Z5125 u84 84),Z267,Z267⟩,⟨Z1223,Z6901,Z1223,Z1223⟩,(R Z2347 u125 125),Z3424⟩,⟨⟨(R u76 Z477 76),Z5432,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1606,(R Z7204 u82 82),Z1606,Z1606⟩,(R u121 (R u117 Z2551 117) 121),Z3775⟩,⟨⟨(R Z699 u94 94),Z5695,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1816,(R (R (R Z7496 u40 40) u82 82) u104 104),Z1816,Z1816⟩,Z2700,(R Z4180 u84 84)⟩,⟨⟨Z938,(R (R Z6743 u40 40) u104 104),Z938,Z938⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7728,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z3034 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4928,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z6759 u40 40) u104 104),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2126 121),(R Z7738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z288,(R Z5135 u84 84),Z288,Z288⟩,⟨(R Z1231 u84 84),Z6923,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u62 (R u42 Z2360 42) 62),Z3443⟩,⟨⟨(R Z514 u12 12),(R (R Z5453 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,Z7241,Z1637,Z1637⟩,Z2572,Z3783⟩,⟨⟨(R u7 Z707 7),Z5705,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R (R (R Z7517 u40 40) u82 82) u104 104),Z1822,Z1822⟩,(R Z2714 u84 84),Z4196⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4984,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R Z6799 u82 82),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2222,Z7778,Z2222,Z2222⟩,(R Z3121 u122 122)⟩,⟨⟨(R u71 Z321 71),(R Z5175 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z6978,Z1358,Z1358⟩,Z2405,Z3534⟩,⟨⟨(R u76 Z582 76),(R (R Z5502 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),(R Z7293 u82 82),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2632,Z3861⟩,⟨⟨(R u71 Z751 71),(R (R Z5752 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1866 u104 104),Z7581,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u62 Z2790 62),Z4462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5029,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z6830,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u42 Z2256 42),(R (R Z7823 u40 40) u104 104),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3318⟩,⟨⟨(R u7 Z339 7),(R (R Z5221 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1430 76),(R (R Z7063 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2461,Z3617⟩,⟨⟨Z599,Z5625,Z599,Z599⟩,⟨Z1741,Z7375,Z1741,Z1741⟩,Z2664,Z3923⟩,⟨⟨(R u76 Z797 76),(R (R Z5831 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1924,Z7610,Z1924,Z1924⟩,Z2909,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5070 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1182,(R (R Z6874 u40 40) u104 104),Z1182,Z1182⟩,(R Z2318 u61 61),Z3372⟩,⟨⟨(R u65 Z421 65),(R (R Z5291 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u29 Z1554 29),(R (R Z7153 u40 40) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2506 u104 104),Z3710⟩,⟨⟨Z658,Z5656,Z658,Z658⟩,⟨Z1773,Z7466,Z1773,Z1773⟩,Z2681,(R Z4122 u84 84)⟩,⟨⟨(R Z885 u26 26),(R (R Z5862 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u7 Z1992 7),(R Z7695 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121),(R (R Z4728 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4936 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,Z6773,Z974,Z974⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z7751 u28 28),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z292,(R Z5142 u84 84),Z292,Z292⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6933,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u62 (R u42 Z2367 42) 62),Z3469⟩,⟨⟨(R u76 Z523 76),Z5474,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1652,(R Z7251 u28 28),Z1652,Z1652⟩,(R Z2584 u58 58),Z3824⟩,⟨⟨(R u7 Z720 7),Z5719,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1832,(R (R Z7524 u28 28) u82 82),Z1832,Z1832⟩,(R Z2718 u84 84),(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4990 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1080,Z6806,Z1080,Z1080⟩,⟨Z2239,(R (R Z7787 u40 40) u104 104),Z2239,Z2239⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z326 71),(R Z5180 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),Z7005,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2431,Z3575⟩,⟨⟨(R u76 Z586 76),Z5593,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),Z7300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2642,Z3866⟩,⟨⟨Z772,Z5799,Z772,Z772⟩,⟨(R Z1870 u104 104),(R Z7588 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2850 u63 63),Z4478⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z6837,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2275 76),Z7830,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3322⟩,⟨⟨(R u71 Z362 71),Z5242,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1439 76),(R Z7072 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2480 u40 40) u64 64),Z3635⟩,⟨⟨Z632,Z5636,Z632,Z632⟩,⟨Z1754,(R (R (R Z7406 u40 40) u82 82) u104 104),Z1754,Z1754⟩,Z2668,Z4062⟩,⟨⟨(R u76 Z803 76),Z5841,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1945 u40 40),(R (R Z7618 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R Z2925 u104 104) u118 118),Z4674⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5100 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,Z6879,Z1199,Z1199⟩,Z2326,Z3382⟩,⟨⟨(R u65 Z428 65),Z5301,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,(R (R Z7165 u40 40) u104 104),Z1559,Z1559⟩,(R u121 (R u117 Z2538 117) 121),Z3735⟩,⟨⟨Z676,Z5678,Z676,Z676⟩,⟨Z1794,(R (R Z7480 u40 40) u104 104),Z1794,Z1794⟩,Z2685,(R Z4154 u84 84)⟩,⟨⟨Z919,(R (R Z5872 u63 63) u127 127),Z919,Z919⟩,⟨(R u71 Z2016 71),(R (R Z7707 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4961,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,Z6780,Z982,Z982⟩,⟨Z2189,(R (R (R Z7760 u28 28) u40 40) u104 104),Z2189,Z2189⟩,Z3102⟩,⟨⟨Z296,(R Z5158 u84 84),Z296,Z296⟩,⟨(R u121 Z1277 121),(R (R Z6941 u40 40) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2384 126),Z3495⟩,⟨⟨(R u76 Z573 76),(R (R Z5480 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1656 u94 94),Z7258,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3832⟩,⟨⟨(R u71 Z736 71),Z5736,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1839 u40 40),(R Z7531 u82 82),(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4344⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5004,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z6811,Z1100,Z1100⟩,⟨(R u42 Z2243 42),Z7792,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z330 71),(R Z5185 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R (R Z7028 u40 40) u104 104),Z1388,Z1388⟩,Z2440,Z3593⟩,⟨⟨(R u76 Z590 76),Z5601,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1704 65),Z7330,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2647,Z3875⟩,⟨⟨(R Z780 u12 12),(R (R Z5806 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1899,(R Z7593 u28 28),Z1899,Z1899⟩,(R u117 Z2863 117),Z4534⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z6848,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2285,(R (R Z7843 u40 40) u104 104),Z2285,Z2285⟩,Z3337⟩,⟨⟨(R u71 Z368 71),Z5259,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R (R Z7090 u40 40) u82 82) u104 104),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,Z2490,Z3651⟩,⟨⟨(R Z649 u93 93),Z5641,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1761,Z7417,Z1761,Z1761⟩,Z2673,Z4092⟩,⟨⟨(R u1 Z823 1),Z5850,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z7628,Z1959,Z1959⟩,(R (R Z2930 u104 104) u118 118),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5120 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,Z6892,Z1212,Z1212⟩,(R Z2344 u125 125),Z3388⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5311 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7192 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2547 121),Z3760⟩,⟨⟨Z689,Z5691,Z689,Z689⟩,⟨Z1813,(R (R Z7491 u28 28) u82 82),Z1813,Z1813⟩,Z2695,(R Z4170 u84 84)⟩,⟨⟨Z930,(R (R Z6726 u40 40) u104 104),Z930,Z930⟩,⟨(R u71 Z2022 71),(R (R Z7723 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3022 57),(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z992 u28 28),(R Z6793 u82 82),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2207,(R (R Z7771 u40 40) u104 104),Z2207,Z2207⟩,Z3117⟩,⟨⟨(R u7 Z317 7),(R Z5165 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z6960,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,(R Z2396 u106 106),Z3505⟩,⟨⟨(R u76 Z578 76),(R (R Z5493 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1666 1),(R (R Z7273 u40 40) u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2613,Z3854⟩,⟨⟨(R u71 Z745 71),(R (R Z5742 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1852,(R (R (R Z7557 u40 40) u82 82) u104 104),Z1852,Z1852⟩,(R u62 Z2783 62),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5011 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6823,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2248,(R (R Z7808 u40 40) u104 104),Z2248,Z2248⟩,(R u126 Z3305 126)⟩,⟨⟨Z334,(R (R (R Z5192 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨(R u90 (R u76 Z1423 76) 90),Z7055,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R Z2451 u127 127),Z3613⟩,⟨⟨(R u76 Z594 76),(R (R Z5607 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u42 Z1726 42),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2660,Z3879⟩,⟨⟨(R u76 Z791 76),(R (R Z5816 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u117 Z1905 117),Z7601,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z2899 u40 40) u64 64),Z4610⟩⟩,⟨⟨⟨Z141,(R Z5060 u84 84),Z141,Z141⟩,⟨(R u71 Z1171 71),(R (R Z6858 u40 40) u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2289 u106 106),Z3352⟩,⟨⟨(R u1 Z396 1),(R (R Z5267 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u62 Z1515 62),(R Z7128 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2502 u104 104),Z3665⟩,⟨⟨Z653,(R (R Z5646 u63 63) u127 127),Z653,Z653⟩,⟨Z1767,(R Z7444 u28 28),Z1767,Z1767⟩,Z2677,Z4114⟩,⟨⟨(R u65 Z854 65),Z5855,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7680 u40 40) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u57 Z2947 57),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5126 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨Z1224,(R (R Z6912 u40 40) u104 104),Z1224,Z1224⟩,Z2348,Z3425⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5438,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1614,(R (R (R Z7210 u40 40) u82 82) u104 104),Z1614,Z1614⟩,Z2560,Z3776⟩,⟨⟨(R Z701 u94 94),Z5696,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1817,(R Z7497 u82 82),Z1817,Z1817⟩,Z2703,(R Z4182 u84 84)⟩,⟨⟨Z940,(R Z6750 u82 82),Z940,Z940⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7734 u28 28),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z3046 121),Z4922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20005 ok20005)
