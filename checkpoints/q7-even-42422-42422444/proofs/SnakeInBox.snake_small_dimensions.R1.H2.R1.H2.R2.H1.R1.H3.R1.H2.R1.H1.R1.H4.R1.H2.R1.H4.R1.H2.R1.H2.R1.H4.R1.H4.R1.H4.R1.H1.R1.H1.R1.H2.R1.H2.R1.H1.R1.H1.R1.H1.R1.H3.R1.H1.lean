import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102263910350906) (lf 15570599972) (lf 155653)) (node (lf 2886000675) (lf 1053954473460580428) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 123153356161078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3162383) (lf 123153356210272) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 123154362843232) (lf 13557497930) (lf 1269899)) (node (lf 97318390292621) (lf 1008908577555300392) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 1053944574500454458) (lf 123709085556937) (lf 123709085556937)) (node (lf 3547567) (lf 82472499068936) (lf 3547567) (lf 3547567))) (node (node (lf 46730922074117) (lf 7527109335172172431384) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307581975) (lf 864785690750533676) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 8633995070778330677320) (lf 14967070879) (lf 14967070879)) (node (lf 3359091) (lf 7305793435686459179020) (lf 3359091) (lf 3359091))) (node (node (lf 8043618172539944263818) (lf 837764099160358956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 8634058105779951190060) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507192090799) (lf 1080976068808933452) (lf 132507192090799) (lf 132507192090799)) (node (lf 10469818379) (lf 7453367393773962166294) (lf 10469818379) (lf 10469818379)))) (node (node (node (lf 1597587) (lf 1026926277485690944) (lf 7305793449980110340134) (lf 1597587)) (node (lf 15369281669) (lf 131951865233494) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 8633941019886220738618) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195163) (lf 101165137092630) (lf 3195163) (lf 3195163))) (node (node (lf 1187979) (lf 131950724448368) (lf 111063828348996) (lf 1187979)) (node (lf 7449600047) (lf 918844280247222312) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 8043699256020504772672) (lf 6107603027) (lf 6107603027)) (node (lf 3391829) (lf 7674593206973476683784) (lf 3391829) (lf 3391829))) (node (node (lf 1237015) (lf 8265042148516679974936) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 8412553061706957799468) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181492323) (lf 8634058121173113978952) (lf 7181492323) (lf 7181492323)) (node (lf 3375485) (lf 7305658332095684329492) (lf 3375485) (lf 3375485))) (node (node (lf 4228128799) (lf 112160655638582) (lf 4228128799) (lf 4228128799)) (node (lf 125908377247941) (lf 864793387331960886) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507124957392) (lf 8855446078252865290324) (lf 132507124957392) (lf 132507124957392)) (node (lf 119855827861544) (lf 96767358402586) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 11074117765) (lf 109960491892808) (lf 936849888971980842) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 128653330301030) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6376005711) (lf 8855355991966666555450) (lf 6376005711) (lf 6376005711)) (node (lf 3195179) (lf 882802292242808880) (lf 3195179) (lf 3195179))) (node (node (lf 1140957193) (lf 774702701744554008) (lf 15570911306) (lf 1140957193)) (node (lf 26941055115281) (lf 1080976068271767592) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232909840411) (lf 1008911876090413120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 1044949471886704648) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768329) (lf 1026904284635775000) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325103) (lf 7822320301741961707564) (lf 12819325103) (lf 12819325103)) (node (lf 56631493189671) (lf 1053952272021405768) (lf 56631493189671) (lf 56631493189671)) (node (lf 85772108652568) (lf 108861583835156) (lf 85772108652568) (lf 85772108652568))) (node (node (lf 14966579351) (lf 1008908581582143546) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 918844280247222326) (lf 56630687948871) (lf 56630687948871)) (node (lf 25233924212) (lf 1080983764853276758) (lf 25233924212) (lf 25233924212)) (node (lf 900814492534374444) (lf 828759099197227040) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 40133852274697) (lf 116557561659476) (lf 108863462883376) (lf 40133852274697)) (node (lf 129205167022243) (lf 1080958476085461032) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040845519) (lf 102262635151418) (lf 16040845519) (lf 16040845519)) (node (lf 3473719) (lf 127556637384774) (lf 3473719) (lf 3473719))) (node (node (lf 14026940553) (lf 7379472332187444281368) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 1080983764853276712) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843405) (lf 1008911877701107776) (lf 1843405) (lf 1843405)) (node (lf 3539303) (lf 7453232280287582666764) (lf 3539303) (lf 3539303))) (node (node (lf 828750302635278472) (lf 94568469332008) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115624272032) (lf 918828890037256236) (lf 106115624272032) (lf 106115624272032)) (node (lf 13355992209000575352874) (lf 8412697194487219961932) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 102265050841095) (lf 90170020102166) (lf 102265050841095) (lf 102265050841095))) (node (node (lf 106113677893785) (lf 105563586232384) (lf 106113677893785) (lf 106113677893785)) (node (lf 128107132035271) (lf 1008922871206674486) (lf 128107132035271) (lf 128107132035271)) (node (lf 3318163) (lf 1008926170144309338) (lf 3318163) (lf 3318163)) (node (lf 116557292929078) (lf 7231871364596804927524) (lf 116557292929078) (lf 116557292929078))))) (node (node (node (node (lf 1106053) (lf 900825487650652224) (lf 7453250308979743342630) (lf 1106053)) (node (lf 93469629776035) (lf 981901277469032532) (lf 93469629776035) (lf 93469629776035)) (node (lf 120410416439491) (lf 128649974825014) (lf 120410416439491) (lf 120410416439491)) (node (lf 3293455) (lf 125352379465828) (lf 3293455) (lf 3293455))) (node (node (lf 42334217707533) (lf 123154362990688) (lf 1900728) (lf 42334217707533)) (node (lf 96768634470540) (lf 1080966172666970152) (lf 96768634470540) (lf 96768634470540)) (node (lf 132505178579089) (lf 1080966173204283450) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211591) (lf 6493974564656153624584) (lf 3211591) (lf 3211591))) (node (node (lf 1243039678253408260) (lf 8633913979596758794264) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1396149973036613654) (lf 981879282806997036) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 193520556818512) (lf 8265096218100487585864) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506547) (lf 111060070252556) (lf 3506547) (lf 3506547))) (node (node (lf 88521223397517) (lf 954857689472204844) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 1008900881376870444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943791) (lf 1053958868151484500) (lf 16040943791) (lf 16040943791)) (node (lf 10470121592) (lf 1044943975268007958) (lf 10470121592) (lf 10470121592)))) (node (node (node (lf 1409359877) (lf 105562176946240) (lf 108862791794726) (lf 1409359877)) (node (lf 56628540153895) (lf 1053962170041974874) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495237412451287052) (lf 7822320309438543102010) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3211553) (lf 101165405528090) (lf 3211553) (lf 3211553))) (node (node (lf 1695889) (lf 864776900563173400) (lf 122058944790596) (lf 1695889)) (node (lf 16040468655) (lf 1008916274136809512) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 8633995066380284166208) (lf 46734814781461) (lf 46734814781461)) (node (lf 3539285) (lf 828759097586614280) (lf 3539285) (lf 3539285))) (node (node (lf 84022336846697872777953286) (lf 8855337958876459368472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575917) (lf 837764096744439852) (lf 4362575917) (lf 4362575917)) (node (lf 7181459491) (lf 1008916274539659336) (lf 7181459491) (lf 7181459491)) (node (lf 3473789) (lf 93468420816916) (lf 3473789) (lf 3473789))) (node (node (lf 6375596059) (lf 123155772080182) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 981886979388424246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 958563) (lf 8855464092651374805076) (lf 958563) (lf 958563)) (node (lf 9328967720) (lf 1044942876024799258) (lf 9328967720) (lf 9328967720)))) (node (node (node (lf 13221798021) (lf 112159246565452) (lf 8781505956480817807402) (lf 13221798021)) (node (lf 1400875) (lf 131951865299056) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 8265096210403906191418) (lf 7449731147) (lf 7449731147)) (node (lf 3326251) (lf 11812167728) (lf 3326251) (lf 3326251))) (node (node (lf 2214731785) (lf 900803493189976088) (lf 1071984268622544976) (lf 2214731785)) (node (lf 35737416572945) (lf 1008922871206674472) (lf 35737416572945) (lf 35737416572945)) (node (lf 12765696389844702937114) (lf 1080969471202082880) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473761) (lf 81373255860236) (lf 3473761) (lf 3473761))) (node (node (lf 88520954929301) (lf 981868289704280088) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356162593) (lf 900814490319781932) (lf 35738356162593) (lf 35738356162593)) (node (lf 1612345298024710182) (lf 8412670172889455689804) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 864774700399067160) (lf 1044949472692011028) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 53328528744465) (lf 1080966175620202554) (lf 53328528744465) (lf 53328528744465)) (node (lf 927851487757353094) (lf 1026930672914726966) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007675) (lf 1080987063388209238) (lf 1007675) (lf 1007675)) (node (lf 981879286095626284) (lf 936849888300892192) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 79791760605864921497911300) (lf 9060532310) (lf 114361021104176) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 109955995058216) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 8634058113476532584506) (lf 53331750395977) (lf 53331750395977)) (node (lf 3473723) (lf 130857453969518) (lf 3473723) (lf 3473723))) (node (node (lf 7674638256168252833928) (lf 8043555118842196099096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080961229026328720) (lf 1080987063388209192) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1679517) (lf 1026926276210622528) (lf 1679517) (lf 1679517)) (node (lf 3457387) (lf 1044928581433901068) (lf 3457387) (lf 3457387))) (node (node (lf 50031738707987) (lf 109961632350248) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 8412670155297269645356) (lf 4765294659) (lf 4765294659)) (node (lf 15973834922) (lf 8412724216084984234060) (lf 15973834922) (lf 15973834922)) (node (lf 109961632899144) (lf 1044926383081701398) (lf 109961632899144) (lf 109961632899144))) (node (node (lf 106113677861009) (lf 981894680399265864) (lf 106113677861009) (lf 106113677861009)) (node (lf 114912455598217) (lf 1080980466318344246) (lf 114912455598217) (lf 114912455598217)) (node (lf 3547567) (lf 8634103167064992415834) (lf 3547567) (lf 3547567)) (node (lf 9060532278) (lf 1044928583044513828) (lf 9060532278) (lf 9060532278))))) (node (node (node (node (lf 1597573) (lf 954868679756480523) (lf 96768163708966) (lf 1597573)) (node (lf 55528088969221) (lf 1053958871507091540) (lf 55528088969221) (lf 55528088969221)) (node (lf 8043708269824413548682) (lf 131949449314358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3277077) (lf 128650914381926) (lf 3277077) (lf 3277077))) (node (node (lf 95118293082253) (lf 125353654681700) (lf 107764890763326) (lf 95118293082253)) (node (lf 3288719399) (lf 105558888153128) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 8043681241621995257920) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195211) (lf 828752500516749320) (lf 3195211) (lf 3195211))) (node (node (lf 10537345173) (lf 8412580072309605793816) (lf 10537345173) (lf 10537345173)) (node (lf 34638710399003) (lf 1080958476085542956) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556703776) (lf 8855392028460266979400) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408249) (lf 828744804740546580) (lf 3408249) (lf 3408249))) (node (node (lf 88521223348365) (lf 1026915283510263852) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 8634103141776224976940) (lf 125907571876035) (lf 125907571876035)) (node (lf 202317723713616) (lf 8412697198885266473044) (lf 202317723713616) (lf 202317723713616)) (node (lf 105557411561479) (lf 1044949472826228758) (lf 105557411561479) (lf 105557411561479)))) (node (node (node (lf 2483134469) (lf 981894675969933319) (lf 114360350015526) (lf 2483134469)) (node (lf 95668720124038) (lf 123155772129376) (lf 95668720124038) (lf 95668720124038)) (node (lf 13758980237) (lf 900822188109135930) (lf 13758980237) (lf 13758980237)) (node (lf 3195173) (lf 101166210834470) (lf 3195173) (lf 3195173))) (node (node (lf 1302663) (lf 85772108218392) (lf 1044946177512521798) (lf 1302663)) (node (lf 12819226791) (lf 109959216431144) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685190164) (lf 8043735284817523802176) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3490135) (lf 104462731952136) (lf 3490135) (lf 3490135))) (node (node (lf 711652314142883974) (lf 918817893713018904) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576148527) (lf 8043645201829859950636) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604253569890156580) (lf 1026930673049174088) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 83571943604235) (lf 1044931880505704468) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 10805829787) (lf 131951865233462) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172896167501956) (lf 1080966172666970166) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007667) (lf 116556286443604) (lf 1007667) (lf 1007667)) (node (lf 131950724382760) (lf 6493992592248802672672) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 319495) (lf 116557292945492) (lf 855785096081817648) (lf 319495)) (node (lf 90068884532267569981440010) (lf 918828887084204072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 8855392020763685584954) (lf 14027448519) (lf 14027448519)) (node (lf 3457325) (lf 1071953476190060592) (lf 3457325) (lf 3457325))) (node (node (lf 5436088337) (lf 981868287690604568) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 116556286296104) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698504347) (lf 981890278728876096) (lf 14698504347) (lf 14698504347)) (node (lf 3391845) (lf 7674521151578461880332) (lf 3391845) (lf 3391845))) (node (node (lf 88520954912905) (lf 1008889887468552216) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047604256) (lf 7822338316140471222316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16108036324) (lf 981896874993303628) (lf 16108036324) (lf 16108036324)) (node (lf 83571944112152) (lf 5903651740395191353366) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 10625756950164884619280) (lf 954868684588482624) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113263053914246) (lf 112155958018102) (lf 113263053914246) (lf 113263053914246)) (node (lf 1958079) (lf 1080989262411497558) (lf 1958079) (lf 1958079)) (node (lf 1053936877918584839) (lf 7305793446681575456800) (lf 1053936877918584839) (lf 1053936877918584839)))) (node (node (node (lf 900799099506311300) (lf 1008926172358901850) (lf 130853695766576) (lf 900799099506311300)) (node (lf 26941055131661) (lf 125351036895272) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 1008908577958264890) (lf 62128917192777) (lf 62128917192777)) (node (lf 3309887) (lf 76974940848136) (lf 3309887) (lf 3309887))) (node (node (lf 1812127763) (lf 8855211858086892765208) (lf 1812127763) (lf 1812127763)) (node (lf 3691405347) (lf 1080989262411497512) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034767) (lf 1053947873974894656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309935) (lf 1044931879968833548) (lf 3309935) (lf 3309935))) (node (node (lf 102815008792731) (lf 119857237147688) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 954857687056285740) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1026932872072429644) (lf 1957999) (lf 1957999)) (node (lf 116558702215179) (lf 7305703369191469744150) (lf 116558702215179) (lf 116558702215179))) (node (node (lf 7084274890716363292816) (lf 1053952274437324872) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 936859236700815496) (lf 128649974693942) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3227913) (lf 119854821326938) (lf 3227913) (lf 3227913)) (node (lf 9329115190) (lf 1044931881579446308) (lf 9329115190) (lf 9329115190))))) (node (node (node (node (lf 1204363) (lf 1008911878707740736) (lf 909828290939273254) (lf 1204363)) (node (lf 125905692565667) (lf 123155772080214) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478159274122) (lf 8043645209526441345082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3277079) (lf 9127813128) (lf 3277079) (lf 3277079))) (node (node (lf 7527046280383705464964) (lf 8053899275) (lf 122058542137406) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 105559961894952) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 8633977051981774651456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3391821) (lf 6494001586253917896712) (lf 3391821) (lf 3391821))) (node (node (lf 10537312389) (lf 7527172385566955733016) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 7822257251347178405932) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101206689) (lf 109959216545864) (lf 15101206689) (lf 15101206689)) (node (lf 3506553) (lf 828750302298767380) (lf 3506553) (lf 3506553))) (node (node (lf 720662262378037388) (lf 94568469954604) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840344261) (lf 94566053888044) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507192074449) (lf 981901275053113428) (lf 132507192074449) (lf 132507192074449)) (node (lf 109955994943499) (lf 7010483408616565243930) (lf 109955994943499) (lf 109955994943499)))) (node (node (node (lf 10000343173) (lf 109960223309896) (lf 828759099868315690) (lf 10000343173)) (node (lf 26940786663461) (lf 125354795384932) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 8265060181606887161914) (lf 13758931085) (lf 13758931085)) (node (lf 3408169) (lf 101166479269930) (lf 3408169) (lf 3408169))) (node (node (lf 1695903) (lf 85772108349464) (lf 122059079008326) (lf 1695903)) (node (lf 1450033) (lf 1008918473160097832) (lf 1450033) (lf 1450033)) (node (lf 1540282755446358086) (lf 8634031095177303195712) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3440987) (lf 1044943974328483848) (lf 3440987) (lf 3440987))) (node (node (lf 86871553228934) (lf 8412670144302153367576) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 8633941012189639344172) (lf 106115691405471) (lf 106115691405471)) (node (lf 15571132580) (lf 1053952271081848904) (lf 15571132580) (lf 15571132580)) (node (lf 109960223064075) (lf 107762072190996) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 10671579287) (lf 918836589034569786) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 1026926274868150326) (lf 47834058006599) (lf 47834058006599)) (node (lf 991349) (lf 1008926169741606998) (lf 991349) (lf 991349)) (node (lf 9329115176) (lf 828753601639006240) (lf 9329115176) (lf 9329115176)))) (node (node (node (lf 1368199) (lf 116557293076564) (lf 127555698294832) (lf 1368199)) (node (lf 129205167038635) (lf 1008900880973791272) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 1026922976333447226) (lf 14966972619) (lf 14966972619)) (node (lf 3244337) (lf 15570763899) (lf 3244337) (lf 3244337))) (node (node (lf 11879456909) (lf 1053925882802274328) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 131948912230440) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794261) (lf 8412724209487914467392) (lf 1794261) (lf 1794261)) (node (lf 3359079) (lf 90169349013516) (lf 3359079) (lf 3359079))) (node (node (lf 6789122479188201341064) (lf 1080947480969658392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691323553) (lf 8412634126500250615852) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 1053954470104973388) (lf 1925227) (lf 1925227)) (node (lf 83571944390680) (lf 7305631311597431685142) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 106113677910169) (lf 1026926278626541632) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120453641) (lf 1053954470104891446) (lf 44535120453641) (lf 44535120453641)) (node (lf 3162371) (lf 8053899350) (lf 3162371) (lf 3162371)) (node (lf 94567060668460) (lf 1044943975939096608) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 221195) (lf 1053962168632688730) (lf 936856486981271620) (lf 221195)) (node (lf 11068316686594672508964) (lf 918836583665713192) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132505178595533) (lf 1026922976467779642) (lf 132505178595533) (lf 132505178595533)) (node (lf 3440961) (lf 1044916486537379848) (lf 3440961) (lf 3440961))) (node (node (lf 10403111059) (lf 1053925882802389016) (lf 10403111059) (lf 10403111059)) (node (lf 1507476) (lf 8053899304) (lf 1507476) (lf 1507476)) (node (lf 15101321435) (lf 8043699260418551283784) (lf 15101321435) (lf 15101321435)) (node (lf 3457393) (lf 12349177868) (lf 3457393) (lf 3457393))) (node (node (lf 120409073901723) (lf 128653330300968) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734143692867) (lf 94566053756972) (lf 46734143692867) (lf 46734143692867)) (node (lf 13503521126143398363182) (lf 1053954470105104460) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 125354795655268) (lf 12349259798) (lf 125354795655268) (lf 125354795655268))) (node (node (lf 8265006124671624741008) (lf 112160655720524) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1044949476249731208) (lf 1080983764853276726) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3195149) (lf 1026943867188707424) (lf 3195149) (lf 3195149)) (node (lf 954865384912748602) (lf 108862657576996) (lf 954865384912748602) (lf 954865384912748602)))))) (node (node (node (node (node (lf 286725) (lf 1053944576715079738) (lf 130852890460196) (lf 286725)) (node (lf 11208532131) (lf 1080976071224852556) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 1053967664244621366) (lf 129206509478091) (lf 129206509478091)) (node (lf 3211535) (lf 1053965466160939104) (lf 3211535) (lf 3211535))) (node (node (lf 1400971) (lf 123152148201483) (lf 127556906319946) (lf 1400971)) (node (lf 95119232770189) (lf 1026922976333217832) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579145) (lf 102262635282490) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178821) (lf 84671522357256) (lf 3178821) (lf 3178821))) (node (node (lf 1243006692703223812) (lf 7822257240352062128152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1396149973036711974) (lf 900814488306368556) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1008928926708908190) (lf 918844283200045128) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391859) (lf 107761535320076) (lf 3391859) (lf 3391859))) (node (node (lf 8043618171440365453450) (lf 864785696924631084) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 8855419034664868462636) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194319) (lf 1008922871206690900) (lf 16175194319) (lf 16175194319)) (node (lf 128653330571370) (lf 7674728322658879438870) (lf 128653330571370) (lf 128653330571370)))) (node (node (node (lf 1597603) (lf 105562176798784) (lf 7674728331454972461094) (lf 1597603)) (node (lf 1026915284114751620) (lf 10469965910) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8855301948771138011194) (lf 44535388872717) (lf 44535388872717)) (node (lf 3244315) (lf 909809595953266710) (lf 3244315) (lf 3244315))) (node (node (lf 1187975) (lf 85772107841560) (lf 1044946177378304068) (lf 1187975)) (node (lf 11879702699) (lf 954873077803057192) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 8265060184905422045248) (lf 6107619411) (lf 6107619411)) (node (lf 3424597) (lf 91268592222216) (lf 3424597) (lf 3424597))) (node (node (lf 30238247673875) (lf 8412616101106624823320) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550750362) (lf 837764095536480300) (lf 12550750362) (lf 12550750362)) (node (lf 6913024067) (lf 8855419050058031251528) (lf 6913024067) (lf 6913024067)) (node (lf 3391869) (lf 91269397528596) (lf 3391869) (lf 3391869))) (node (node (lf 6375612447) (lf 116558702215222) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 918836583665713206) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507124957360) (lf 1008922872817385556) (lf 132507124957360) (lf 132507124957360)) (node (lf 123154362794024) (lf 12349292570) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 13221601413) (lf 954875280248963148) (lf 12349423658) (lf 13221601413)) (node (lf 1333091880732508196) (lf 131951865233510) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449747535) (lf 918836586618650682) (lf 7449747535) (lf 7449747535)) (node (lf 3244331) (lf 909823889604427824) (lf 3244331) (lf 3244331))) (node (node (lf 2214731789) (lf 83566507917336) (lf 1071984268219891786) (lf 2214731789)) (node (lf 62125695672361) (lf 112158239719464) (lf 62125695672361) (lf 62125695672361)) (node (lf 50033349713947) (lf 1026926274868330560) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375457) (lf 122054918258696) (lf 3375457) (lf 3375457))) (node (node (lf 18143619751945) (lf 1080947480969527320) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325087) (lf 900814489246040108) (lf 12819325087) (lf 12819325087)) (node (lf 61029808136231) (lf 1080973869785677896) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571943735320) (lf 1044943975133790228) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 14966841503) (lf 1026922980091658298) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 954873077803057206) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 25233924212) (lf 119854821228630) (lf 25233924212) (lf 25233924212)) (node (lf 918828891312324652) (lf 7305703374689027883040) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 40134926082057) (lf 119855827861590) (lf 1044943977012838448) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 94566053412904) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 8265123232001670463546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3522871) (lf 14899175518) (lf 3522871) (lf 3522871))) (node (node (lf 11879587985) (lf 7527046284777389129752) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 119854821228584) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843357) (lf 1026926275002662976) (lf 1843357) (lf 1843357)) (node (lf 3359083) (lf 91268860657676) (lf 3359083) (lf 3359083))) (node (node (lf 828750302635262088) (lf 10469425192) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115624206496) (lf 954857684774584364) (lf 106115624206496) (lf 106115624206496)) (node (lf 13355992207350703931434) (lf 981896875798642764) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 102265050841099) (lf 6272640665065582018582) (lf 102265050841099) (lf 102265050841099))) (node (node (lf 123705863938201) (lf 918844285615964232) (lf 123705863938201) (lf 123705863938201)) (node (lf 114912455614601) (lf 1026937269984591926) (lf 114912455614601) (lf 114912455614601)) (node (lf 3449251) (lf 8634085152666482901082) (lf 3449251) (lf 3449251)) (node (lf 9060401206) (lf 91270471270436) (lf 9060401206) (lf 9060401206))))) (node (node (node (node (lf 1138821) (lf 918839886160166976) (lf 93469628776486) (lf 1138821)) (node (lf 1351717) (lf 1008922875233304660) (lf 1351717) (lf 1351717)) (node (lf 129206509461699) (lf 8053899318) (lf 129206509461699) (lf 129206509461699)) (node (lf 3326223) (lf 8855491123045232099428) (lf 3326223) (lf 3326223))) (node (node (lf 9887652990688889487364) (lf 123154631426144) (lf 15973417070) (lf 9887652990688889487364)) (node (lf 95119165653132) (lf 102262634922024) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353737) (lf 7527172407557188288576) (lf 132506252353737) (lf 132506252353737)) (node (lf 3227975) (lf 828750301493461000) (lf 3227975) (lf 3227975))) (node (node (lf 10268876947) (lf 837753101628162072) (lf 10268876947) (lf 10268876947)) (node (lf 12953526425) (lf 1008900880973873196) (lf 12953526425) (lf 12953526425)) (node (lf 193520556818464) (lf 8412670170690432434248) (lf 193520556818464) (lf 193520556818464)) (node (lf 3539315) (lf 1044949472155140108) (lf 3539315) (lf 3539315))) (node (node (lf 10805813403) (lf 94568469676076) (lf 10805813403) (lf 10805813403)) (node (lf 97926681115941660810297348) (lf 8634085127377715462188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080995317913600174) (lf 1080980466318360660) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 94567060045864) (lf 7674755344256643710998) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 2483101701) (lf 105562445381696) (lf 1044943976341749798) (lf 2483101701)) (node (lf 30239724199971) (lf 1080983767806247002) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724082885) (lf 8043681238323460374586) (lf 114912724082885) (lf 114912724082885)) (node (lf 3244321) (lf 101166076616740) (lf 3244321) (lf 3244321))) (node (node (lf 1302667) (lf 900805697582202904) (lf 15570862148) (lf 1302667)) (node (lf 11745452199) (lf 1026930672914726952) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685304900) (lf 8855355995265201438784) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3359063) (lf 96766150443016) (lf 3359063) (lf 3359063))) (node (node (lf 84023517438318590189256710) (lf 900803496411463704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8634085142770878251080) (lf 1876069) (lf 1876069)) (node (lf 3506557) (lf 7231916391796985692180) (lf 3506557) (lf 3506557))) (node (node (lf 4228112407) (lf 125354795368502) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1026922976333217846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958547) (lf 1026937271326900308) (lf 958547) (lf 958547)) (node (lf 128651921014824) (lf 108861986488346) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 1105927) (lf 1080976069815566412) (lf 111062083518506) (lf 1105927)) (node (lf 58827831877675) (lf 94561624227880) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 8412670162993851039802) (lf 7449731143) (lf 7449731143)) (node (lf 3375405) (lf 999895882152001584) (lf 3375405) (lf 3375405))) (node (node (lf 3288473609) (lf 918817891967893528) (lf 15571075166) (lf 3288473609)) (node (lf 62126769446953) (lf 1026937269984591912) (lf 62126769446953) (lf 62126769446953)) (node (lf 12765696388194831515674) (lf 105561170034752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3490145) (lf 6124994649384040972300) (lf 3490145) (lf 3490145))) (node (node (lf 101715094462613) (lf 8412724187497681911832) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738221944865) (lf 8633977040986658373676) (lf 35738221944865) (lf 35738221944865)) (node (lf 1612349146650951718) (lf 8634031101774372962380) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 900803497418096664) (lf 122055723565076) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 53330676293657) (lf 102265051349050) (lf 53330676293657) (lf 53330676293657)) (node (lf 927851487757353094) (lf 1053952271081603126) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007677) (lf 123153356161110) (lf 1007677) (lf 1007677)) (node (lf 1008900883591462956) (lf 12349341728) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 110511187435657) (lf 6845808651) (lf 1044949474571059248) (lf 110511187435657)) (node (lf 8633913991695749628042) (lf 112155286749224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843418185) (lf 8855419042361449857082) (lf 62127843418185) (lf 62127843418185)) (node (lf 3522875) (lf 5903588682303826657288) (lf 3522875) (lf 3522875))) (node (node (lf 1204243) (lf 8264916047727113371672) (lf 1204243) (lf 1204243)) (node (lf 1080969475564880016) (lf 123153356161064) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1008926177527169180) (lf 1053947873035337792) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3162479) (lf 828759097855049740) (lf 3162479) (lf 3162479))) (node (node (lf 10404224882845061103626) (lf 112160655638568) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033730115) (lf 954857685848326188) (lf 5033730115) (lf 5033730115)) (node (lf 130857655943338) (lf 1008918473562914892) (lf 130857655943338) (lf 130857655943338)) (node (lf 112160656121932) (lf 7453250300183650320406) (lf 112160656121932) (lf 112160656121932))) (node (node (lf 123705863905425) (lf 1008916278163537992) (lf 123705863905425) (lf 123705863905425)) (node (lf 128106595131529) (lf 116556286296118) (lf 128106595131529) (lf 128106595131529)) (node (lf 3383707) (lf 8855464095949909688410) (lf 3383707) (lf 3383707)) (node (lf 128652189450294) (lf 828759099465662500) (lf 128652189450294) (lf 128652189450294))))) (node (node (node (node (lf 1204359) (lf 954868683447631936) (lf 1044931881713664038) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1080980469271363668) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634004080183119200394) (lf 7527136375461634375738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3162391) (lf 131949449314406) (lf 3162391) (lf 3162391))) (node (node (lf 112711552966797) (lf 128652189450342) (lf 108864402407486) (lf 112711552966797)) (node (lf 4228259887) (lf 981890277923356712) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966728) (lf 8265042170506912530496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3244363) (lf 7231862342004387381256) (lf 3244363) (lf 3244363))) (node (node (lf 117108525703317) (lf 8633941001194523066392) (lf 117108525703317) (lf 117108525703317)) (node (lf 33539064487963) (lf 94566053494828) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101321425) (lf 954873080219074632) (lf 15101321425) (lf 15101321425)) (node (lf 3424633) (lf 7231799298206673846292) (lf 3424633) (lf 3424633))) (node (node (lf 10805813397) (lf 94568469807148) (lf 10805813397) (lf 10805813397)) (node (lf 117111747289283) (lf 1026915281094344748) (lf 117111747289283) (lf 117111747289283)) (node (lf 202317723713584) (lf 981901273845153876) (lf 202317723713584) (lf 202317723713584)) (node (lf 105562176487464) (lf 122055857782806) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 4630618117) (lf 981894675969933323) (lf 1044949473899970598) (lf 4630618117)) (node (lf 11208507526) (lf 1053965468576858208) (lf 11208507526) (lf 11208507526)) (node (lf 14027432133) (lf 7822338323837052616762) (lf 14027432133) (lf 14027432133)) (node (lf 3211559) (lf 936839989810561062) (lf 3211559) (lf 3211559))) (node (node (lf 1433735) (lf 981870490875019288) (lf 8781560015069509140550) (lf 1433735)) (node (lf 16040452263) (lf 954875276826345512) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 8265096213702441074752) (lf 14295802005) (lf 14295802005)) (node (lf 3539287) (lf 107761266884616) (lf 3539287) (lf 3539287))) (node (node (lf 711652314142883974) (lf 8855355973274968883224) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732417495893935505438) (lf 8265006130714777223212) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1603345245796859940) (lf 8634103157169387765832) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 10470088715) (lf 12349243412) (lf 10470088715) (lf 10470088715))) (node (node (lf 10805829783) (lf 10469965878) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 102262634922038) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 8855491114249139077204) (lf 811091) (lf 811091)) (node (lf 8053391367) (lf 7305649331493499338784) (lf 8053391367) (lf 8053391367)))) (node (node (node (lf 581639) (lf 116554004594699) (lf 909828291610361904) (lf 581639)) (node (lf 102816082665643) (lf 954857684640038952) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 954865383637680186) (lf 14966989007) (lf 14966989007)) (node (lf 3522861) (lf 108864000188486) (lf 3522861) (lf 3522861))) (node (node (lf 5436219409) (lf 1008889885857480728) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 119852807929896) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245001371) (lf 8634058116775067467840) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424613) (lf 82472767504396) (lf 3424613) (lf 3424613))) (node (node (lf 101715631349909) (lf 8634103130781108699160) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187618913386528) (lf 918828887755554860) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15638233288) (lf 1008918473160179788) (lf 15638233288) (lf 15638233288)) (node (lf 981868290710913048) (lf 7010456384819777716246) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 87046201075363972919787536) (lf 105563585953856) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 981896874993221686) (lf 1646665) (lf 1646665)) (node (lf 1827007) (lf 125352379449430) (lf 1827007) (lf 1827007)) (node (lf 1053936877918584843) (lf 107762877497376) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 900803497552822404) (lf 1026940568519524359) (lf 1071984266475061296) (lf 900803497552822404)) (node (lf 24741897609229) (lf 128649974431784) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 8634085135074296856634) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 1044912088490803208) (lf 3350935) (lf 3350935))) (node (node (lf 5570224147) (lf 774702706844860440) (lf 5570224147) (lf 5570224147)) (node (lf 3691405331) (lf 125352379449384) (lf 3691405331) (lf 3691405331)) (node (lf 53332690034719) (lf 1080969471739166784) (lf 53332690034719) (lf 53332690034719)) (node (lf 3342703) (lf 882806691430170636) (lf 3342703) (lf 3342703))) (node (node (lf 102814874558611) (lf 123155772080168) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 981879282807259180) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 8634103159368411021388) (lf 62129856929895) (lf 62129856929895)) (node (lf 10470088790) (lf 96767089967126) (lf 10470088790) (lf 10470088790))) (node (node (lf 8264866511433774596240) (lf 1080973872201597000) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 8560226109437932765320) (lf 8053768246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3260681) (lf 8855491117547673960538) (lf 3260681) (lf 3260681)) (node (lf 900822189115768890) (lf 882806693040783396) (lf 900822189115768890) (lf 900822189115768890))))) (node (node (node (node (lf 1335435) (lf 1026926274868150279) (lf 936849888703545382) (lf 1335435)) (node (lf 15369281699) (lf 125354795368534) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 8265006138411358617658) (lf 1679437) (lf 1679437)) (node (lf 3293463) (lf 792710508083281932) (lf 3293463) (lf 3293463))) (node (node (lf 7527046286980976582794) (lf 9329115238) (lf 15570812990) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 1053947873035026472) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906933904) (lf 900825486644019264) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3457357) (lf 828753600028393480) (lf 3457357) (lf 3457357))) (node (node (lf 14295474325) (lf 7822320290746845429784) (lf 14295474325) (lf 14295474325)) (node (lf 105015911211163) (lf 837764094462738476) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 8265123239698251857992) (lf 123709957996704) (lf 123709957996704)) (node (lf 3539321) (lf 7305631310497920057364) (lf 3539321) (lf 3539321))) (node (node (lf 1302559) (lf 102265050841142) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 8855491092258906521644) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507192074417) (lf 8412724220483030745172) (lf 132507192074417) (lf 132507192074417)) (node (lf 112159246352424) (lf 8191075029336124031002) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 11074084997) (lf 1053952273028038728) (lf 96768432144426) (lf 11074084997)) (node (lf 22542605918217) (lf 1053967667600113764) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 8412634134196832010298) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3424553) (lf 909820591069544490) (lf 3424553) (lf 3424553))) (node (node (lf 1695919) (lf 1053928084913078296) (lf 15570878534) (lf 1695919)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 1540282755446358038) (lf 8855392024062220468288) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3473755) (lf 7674755336560062316552) (lf 3473755) (lf 3473755))) (node (node (lf 1253401) (lf 8634031073187070640152) (lf 1253401) (lf 1253401)) (node (lf 12953575611) (lf 8855301941074556616748) (lf 12953575611) (lf 12953575611)) (node (lf 127558718357668) (lf 1080973869248725064) (lf 127558718357668) (lf 127558718357668)) (node (lf 123154362793995) (lf 1044942875622146068) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 12819095707) (lf 954865386053599290) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 1053947873035026486) (lf 56630151028807) (lf 56630151028807)) (node (lf 958565) (lf 1026940568519524438) (lf 958565) (lf 958565)) (node (lf 837764098019508268) (lf 7305658338692754096160) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1630343) (lf 116555078336523) (lf 1044939578966261808) (lf 1630343)) (node (lf 102816082649251) (lf 1026915279751708712) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 102261427191866) (lf 16040714443) (lf 16040714443)) (node (lf 3359031) (lf 130854232744046) (lf 3359031) (lf 3359031))) (node (node (lf 14026940557) (lf 1080947480969150488) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607919) (lf 8053768232) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794253) (lf 1008911876493148224) (lf 1794253) (lf 1794253)) (node (lf 3408231) (lf 1044925282898968588) (lf 3408231) (lf 3408231))) (node (node (lf 720660063086346376) (lf 83570937610264) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288670369) (lf 918828888829296684) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 1080976068271849548) (lf 61030076604459) (lf 61030076604459)) (node (lf 10470088744) (lf 87970996813846) (lf 10470088744) (lf 10470088744))) (node (node (lf 123705863954585) (lf 105563586084928) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 112158239719478) (lf 44535120437257) (lf 44535120437257)) (node (lf 3195139) (lf 128650914381910) (lf 3195139) (lf 3195139)) (node (lf 94567329103916) (lf 1044949473497317408) (lf 94567329103916) (lf 94567329103916)))) (node (node (node (lf 352267) (lf 119855828107354) (lf 13154844740) (lf 352267)) (node (lf 11068316686594672508940) (lf 954865381221548072) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 123709085573321) (lf 8634103149472806371386) (lf 123709085573321) (lf 123709085573321)) (node (lf 3473729) (lf 6493929528659879837704) (lf 3473729) (lf 3473729))) (node (node (lf 84672462880915) (lf 1080947480969265176) (lf 84672462880915) (lf 84672462880915)) (node (lf 1343636) (lf 128650914381864) (lf 1343636) (lf 1343636)) (node (lf 15101321423) (lf 8265060189303468556360) (lf 15101321423) (lf 15101321423)) (node (lf 3482023) (lf 127555697999884) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868947) (lf 131951865233448) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412128323) (lf 8265123224305089069100) (lf 46734412128323) (lf 46734412128323)) (node (lf 13503516619794991923246) (lf 1080976068271980620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 125354795368459) (lf 127555698081814) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 8265006124671490523280) (lf 981896879422521420) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1663051) (lf 119854821228598) (lf 1663051) (lf 1663051)) (node (lf 3244301) (lf 8634103170363527299168) (lf 3244301) (lf 3244301)) (node (lf 981886982677020730) (lf 111061680865316) (lf 981886982677020730) (lf 981886982677020730)))))) (node (node (node (node (node (lf 286739) (lf 1080966174479351866) (lf 6494019617145101828134) (lf 286739)) (node (lf 11476967587) (lf 112160655999052) (lf 11476967587) (lf 11476967587)) (node (lf 129206375243971) (lf 1080989262411497526) (lf 129206375243971) (lf 129206375243971)) (node (lf 3244303) (lf 1080987063925211232) (lf 3244303) (lf 3244303))) (node (node (lf 1663115) (lf 1053965467167572064) (lf 13960151120) (lf 1663115)) (node (lf 97318390243469) (lf 102261426962472) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724066449) (lf 8855491099955487916090) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227973) (lf 6051252706886319079432) (lf 3227973) (lf 3227973))) (node (node (lf 10182981044251920580612) (lf 8264979098121896673304) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1396149973036711958) (lf 918828887084285996) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1843297) (lf 954873077937373256) (lf 1843297) (lf 1843297)) (node (lf 3424627) (lf 108861046964236) (lf 3424627) (lf 3424627))) (node (node (lf 8043618172539877081226) (lf 900814493943660588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 981879284820557868) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194287) (lf 1026937269984608340) (lf 16175194287) (lf 16175194287)) (node (lf 131951865421936) (lf 107762206408726) (lf 131951865421936) (lf 131951865421936)))) (node (node (node (lf 7158066364012550996100) (lf 1053947874981527616) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 1026940572277702746) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495239061920104516) (lf 864793391090106426) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3277083) (lf 10067288086) (lf 3277083) (lf 3277083))) (node (node (lf 1302673) (lf 774704908015599640) (lf 114362363281476) (lf 1302673)) (node (lf 11879702695) (lf 109956934729768) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 8412634137495366893632) (lf 5839151123) (lf 5839151123)) (node (lf 3473749) (lf 1044926382142177288) (lf 3473749) (lf 3473749))) (node (node (lf 30238650343447) (lf 900803495203504152) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575931) (lf 8633913990591875072044) (lf 4362575931) (lf 4362575931)) (node (lf 6913024035) (lf 981894677983346760) (lf 6913024035) (lf 6913024035)) (node (lf 3416479) (lf 1044926382947483668) (lf 3416479) (lf 3416479))) (node (node (lf 2080595991) (lf 10469687350) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 954865381221548086) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507124760752) (lf 1026937270118940756) (lf 132507124760752) (lf 132507124760752)) (node (lf 125353386082344) (lf 7305793443383040573466) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 11074183301) (lf 112159246434380) (lf 127555698245674) (lf 11074183301)) (node (lf 1333088032240467976) (lf 10469965926) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5302214727) (lf 954865381355978810) (lf 5302214727) (lf 5302214727)) (node (lf 3260715) (lf 936845487368699952) (lf 3260715) (lf 3260715))) (node (node (lf 3288473613) (lf 837753097467265048) (lf 122059750096976) (lf 3288473613)) (node (lf 62126769446957) (lf 116554004594728) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765696389844703002698) (lf 105559962075200) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3408225) (lf 15570370568) (lf 3408225) (lf 3408225))) (node (node (lf 1261025489527685140) (lf 83570937479192) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 864796144299262110) (lf 8043681230626878980140) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1612349146651181126) (lf 954875276960628812) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 83571943850008) (lf 111060607123476) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 1318945) (lf 102265051201594) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 109956934729782) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007723) (lf 1026943867054456918) (lf 1007723) (lf 1007723)) (node (lf 954857688062918700) (lf 1044931881311010848) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794070) (lf 111062486171696) (lf 79790579942186610048679940)) (node (lf 8633859947400709554314) (lf 102258474139688) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 8412697184591615311930) (lf 1712209) (lf 1712209)) (node (lf 3359035) (lf 1900667) (lf 3359035) (lf 3359035))) (node (node (lf 14027071633) (lf 7822194189957278826520) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 1026943867054456872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745101) (lf 8634103152771341254720) (lf 1745101) (lf 1745101)) (node (lf 3391851) (lf 1044926382410612748) (lf 3391851) (lf 3391851))) (node (node (lf 1269787) (lf 102265050841128) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 8043735273822407524396) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407411765419) (lf 8634058123372137234508) (lf 131407411765419) (lf 131407411765419)) (node (lf 102265051504698) (lf 7453232285785140805654) (lf 102265051504698) (lf 102265051504698))) (node (node (lf 106113677893777) (lf 954873082634993736) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147913) (lf 116555078336566) (lf 128106595147913) (lf 128106595147913)) (node (lf 3482023) (lf 1008926171352268890) (lf 3482023) (lf 3482023)) (node (lf 119855827861558) (lf 1044926384021225508) (lf 119855827861558) (lf 119855827861558))))) (node (node (node (node (lf 1204357) (lf 954868679756480519) (lf 828759099599880230) (lf 1204357)) (node (lf 55528088969251) (lf 1026937273742819412) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314800843) (lf 1080992560946430006) (lf 129207314800843) (lf 129207314800843)) (node (lf 3195157) (lf 1053967665184194660) (lf 3195157) (lf 3195157))) (node (node (lf 9887797105876965343236) (lf 1080989263955099748) (lf 130857454469230) (lf 9887797105876965343236)) (node (lf 96768634421388) (lf 918839882200645672) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085524113) (lf 7822320312737077985344) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260743) (lf 87970057289736) (lf 3260743) (lf 3260743))) (node (node (lf 10537312403) (lf 7379562404179991855128) (lf 10537312403) (lf 10537312403)) (node (lf 12886417560) (lf 94564845535276) (lf 12886417560) (lf 12886417560)) (node (lf 1585320401457250336) (lf 954873079011115080) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3252619) (lf 122055186694156) (lf 3252619) (lf 3252619))) (node (node (lf 10537361557) (lf 981879287236476972) (lf 10537361557) (lf 10537361557)) (node (lf 112713432342723) (lf 8855446056262632734764) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974385) (lf 116556286312532) (lf 1974385) (lf 1974385)) (node (lf 9060139048) (lf 111060741341206) (lf 9060139048) (lf 9060139048)))) (node (node (node (lf 4630585349) (lf 954873081225707592) (lf 111061815083046) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 119857237393498) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027432139) (lf 8412616119798322495546) (lf 14027432139) (lf 14027432139)) (node (lf 3277089) (lf 792724801734443046) (lf 3277089) (lf 3277089))) (node (node (lf 1433739) (lf 918820096091717656) (lf 130855037943876) (lf 1433739)) (node (lf 12819226795) (lf 109958008471592) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685304852) (lf 918839885153534016) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3408215) (lf 1044931879700398088) (lf 3408215) (lf 3408215))) (node (node (lf 84023517546408279781031942) (lf 7822338305145354944536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603345245797105732) (lf 8855446071655795523656) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3539325) (lf 7305703368091958116372) (lf 3539325) (lf 3539325))) (node (node (lf 6375596055) (lf 10469818422) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 102261426962486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007715) (lf 1053958868151615572) (lf 1007715) (lf 1007715)) (node (lf 128652189450280) (lf 1044949473094664218) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 73735) (lf 112159246712908) (lf 1044949474168406058) (lf 73735)) (node (lf 90067113590792198824411146) (lf 837764092583575592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 954865382429720634) (lf 7449862223) (lf 7449862223)) (node (lf 3391789) (lf 127555160940592) (lf 3391789) (lf 3391789))) (node (node (lf 5435957257) (lf 954846689523728408) (lf 15973810286) (lf 5435957257)) (node (lf 62125695639569) (lf 1053958868151468072) (lf 62125695639569) (lf 62125695639569)) (node (lf 14967070923) (lf 8265123235300205346880) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349911) (lf 1008889886260592664) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047702576) (lf 8855337969871575646252) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789388489) (lf 8855392030659290234956) (lf 132506789388489) (lf 132506789388489)) (node (lf 954846692946640920) (lf 15570468884) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 53330676293649) (lf 900825489059938368) (lf 53330676293649) (lf 53330676293649)) (node (lf 109964519030918) (lf 109959216431158) (lf 109964519030918) (lf 109964519030918)) (node (lf 208915397509180) (lf 125351171489878) (lf 208915397509180) (lf 208915397509180)) (node (lf 1008900883859898412) (lf 7305766425083811184672) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 684626317392527492) (lf 131950455947350) (lf 122057602613296) (lf 684626317392527492)) (node (lf 1417261) (lf 116553870131240) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 981886981401952314) (lf 44535388905489) (lf 44535388905489)) (node (lf 3162431) (lf 7453115184498247565320) (lf 3162431) (lf 3162431))) (node (node (lf 1543675923) (lf 774702705636900888) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564863632) (lf 125351171489832) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1826911) (lf 105561170165824) (lf 1826911) (lf 1826911)) (node (lf 3244399) (lf 7305703363693911605260) (lf 3244399) (lf 3244399))) (node (node (lf 85232590957989897410068490) (lf 116558702215208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 8634031084182186917932) (lf 5033746499) (lf 5033746499)) (node (lf 15772237994) (lf 8855446073854818779212) (lf 15772237994) (lf 15772237994)) (node (lf 116558702215175) (lf 93468555034646) (lf 116558702215175) (lf 116558702215175))) (node (node (lf 123708011454617) (lf 1026930676673052744) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107132035209) (lf 119852807929910) (lf 128107132035209) (lf 128107132035209)) (node (lf 3178761) (lf 1026940569861783642) (lf 3178761) (lf 3178761)) (node (lf 131950724382774) (lf 7231916400593078714404) (lf 131950724382774) (lf 131950724382774))))) (node (node (node (node (lf 1335431) (lf 105562176667712) (lf 8781442903887011250214) (lf 1335431)) (node (lf 10773348921001831055364) (lf 116558702510164) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226456714) (lf 7822284280641524072506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3211543) (lf 1080992561483350122) (lf 3211543) (lf 3211543))) (node (node (lf 6346382602072256233604) (lf 131950724382822) (lf 111063425695806) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1008911876090232872) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 8412616123096857378880) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260747) (lf 90169080578056) (lf 3260747) (lf 3260747))) (node (node (lf 10268876933) (lf 8855301930079440338968) (lf 10268876933) (lf 10268876933)) (node (lf 33539064422427) (lf 7084387488397454164012) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321377) (lf 1026930672914841672) (lf 15101321377) (lf 15101321377)) (node (lf 3449251) (lf 82473304375316) (lf 3449251) (lf 3449251))) (node (node (lf 10805813389) (lf 1053936881274535980) (lf 10805813389) (lf 10805813389)) (node (lf 125907840311491) (lf 1053936877919060012) (lf 125907840311491) (lf 125907840311491)) (node (lf 1657386792661942320) (lf 8634058127770183745620) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 105557411561483) (lf 15570485270) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 4630683653) (lf 1008916276754251848) (lf 122056931524646) (lf 4630683653)) (node (lf 11678310534) (lf 1080987066341130336) (lf 11678310534) (lf 11678310534)) (node (lf 114912724033677) (lf 918836584336949306) (lf 114912724033677) (lf 114912724033677)) (node (lf 3309863) (lf 11141079078) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 1008892088639291416) (lf 114362497499206) (lf 1695879)) (node (lf 16040583343) (lf 112155958018088) (lf 16040583343) (lf 16040583343)) (node (lf 14295793812) (lf 8412670166292385923136) (lf 14295793812) (lf 14295793812)) (node (lf 3359067) (lf 1044942874816839688) (lf 3359067) (lf 3359067))) (node (node (lf 83573018345606) (lf 918817894920978456) (lf 83573018345606) (lf 83573018345606)) (node (lf 11732412989545260630046) (lf 8412580083304722071596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474179749) (lf 8855464086054305038408) (lf 128108474179749) (lf 128108474179749)) (node (lf 9060139019) (lf 104463537258516) (lf 9060139019) (lf 9060139019))) (node (node (lf 12819112095) (lf 864793393506025530) (lf 12819112095) (lf 12819112095)) (node (lf 43435608825923) (lf 918839882200645686) (lf 43435608825923) (lf 43435608825923)) (node (lf 811059) (lf 1053958869091172436) (lf 811059) (lf 811059)) (node (lf 9060679720) (lf 90170691190816) (lf 9060679720) (lf 9060679720)))) (node (node (node (lf 1122439) (lf 1008922873824018516) (lf 936849889374634032) (lf 1122439)) (node (lf 102815948431523) (lf 94563771711528) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 981886979388653626) (lf 16040730831) (lf 16040730831)) (node (lf 3178801) (lf 1507445) (lf 3178801) (lf 3178801))) (node (node (lf 9731940489) (lf 1026904284635398168) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 125351037157416) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122060489179290) (lf 8855419045659984740416) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457381) (lf 7305631306099873546252) (lf 3457381) (lf 3457381))) (node (node (lf 101715094446217) (lf 1026904285978066968) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 8043699245025388494892) (lf 106115691389105) (lf 106115691389105)) (node (lf 16108036296) (lf 1026932871938097228) (lf 16108036296) (lf 16108036296)) (node (lf 1008889888475185176) (lf 828750302432985110) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 88521357631641) (lf 981890282352754752) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535120453701) (lf 1008918473160097846) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040845503) (lf 128649974825046) (lf 16040845503) (lf 16040845503)) (node (lf 1053936880133685292) (lf 7674737335355692335136) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 900803498022609030) (lf 1026940568519524363) (lf 12752191550) (lf 900803498022609030)) (node (lf 33538124898317) (lf 8053506088) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 8855446063959214129210) (lf 62128917192721) (lf 62128917192721)) (node (lf 3375425) (lf 828743704423596040) (lf 3375425) (lf 3375425))) (node (node (lf 10134659219) (lf 900803493190090776) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 128649974825000) (lf 12416491669) (lf 12416491669)) (node (lf 53332690001951) (lf 7822338331533634011208) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408241) (lf 909828289194442764) (lf 3408241) (lf 3408241))) (node (node (lf 120409073885339) (lf 125354795368488) (lf 120409073885339) (lf 120409073885339)) (node (lf 111063963566275) (lf 1026915279752052780) (lf 111063963566275) (lf 111063963566275)) (node (lf 62129856897071) (lf 8855464088253328293964) (lf 62129856897071) (lf 62129856897071)) (node (lf 123155772399712) (lf 1044931880639922198) (lf 123155772399712) (lf 123155772399712))) (node (node (lf 8265006124671624773784) (lf 109961632743496) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1044945627757707400) (lf 1026940568519524406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3293449) (lf 1053962167626055770) (lf 3293449) (lf 3293449)) (node (lf 918836587893719098) (lf 12349374500) (lf 918836587893719098) (lf 918836587893719098))))) (node (node (node (node (lf 1597579) (lf 1026926277217255488) (lf 12349390886) (lf 1597579)) (node (lf 11611185285) (lf 10469818454) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 8412580091001303466042) (lf 44535388921925) (lf 44535388921925)) (node (lf 3490073) (lf 792710508485935116) (lf 3490073) (lf 3490073))) (node (node (lf 7527046286980775231620) (lf 128652189565034) (lf 108864805060676) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 1080969471201902632) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609772716176) (lf 7822338327135587500096) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490125) (lf 7231871349203642138632) (lf 3490125) (lf 3490125))) (node (node (lf 14295408773) (lf 900803494129762328) (lf 14295408773) (lf 14295408773)) (node (lf 12752216234) (lf 8043618180232095678508) (lf 12752216234) (lf 12752216234)) (node (lf 6913040483) (lf 8412697192288196706376) (lf 6913040483) (lf 6913040483)) (node (lf 3187075) (lf 87970862596116) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 105563585773622) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 1053936878858616876) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507191877809) (lf 1008922871609426004) (lf 132507191877809) (lf 132507191877809)) (node (lf 116557292929064) (lf 7231871359099246788634) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 13221568645) (lf 1080973870792310856) (lf 1044931881982099498) (lf 13221568645)) (node (lf 26940786663433) (lf 1080989265364385892) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 918836585410691130) (lf 5436465227) (lf 5436465227)) (node (lf 3457321) (lf 101166881873968) (lf 3457321) (lf 3457321))) (node (node (lf 7600842271574581133446) (lf 1080949682677350424) (lf 1044949476315889738) (lf 7600842271574581133446)) (node (lf 62125695688745) (lf 112157031759912) (lf 62125695688745) (lf 62125695688745)) (node (lf 1540278906820018198) (lf 954868682172563520) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3490139) (lf 111059801817096) (lf 3490139) (lf 3490139))) (node (node (lf 18143619768341) (lf 8855392002071987912728) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 864785694508711980) (lf 12953575599) (lf 12953575599)) (node (lf 15369535652) (lf 109959216676936) (lf 15369535652) (lf 15369535652)) (node (lf 85772108619800) (lf 8781532965983954173972) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 14966579355) (lf 102265051070522) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 1080969471201902646) (lf 56630687899719) (lf 56630687899719)) (node (lf 958549) (lf 119853613269078) (lf 958549) (lf 958549)) (node (lf 864785690750451719) (lf 91270202834976) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 1122313) (lf 1080980467862077524) (lf 107763951239216) (lf 1122313)) (node (lf 129204361715875) (lf 94564845453352) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966972615) (lf 1053944574500323386) (lf 14966972615) (lf 14966972615)) (node (lf 3408183) (lf 12751691838) (lf 3408183) (lf 3408183))) (node (node (lf 10805715081) (lf 83570937102360) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 1026940568519524392) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794205) (lf 8634085138372831739968) (lf 1794205) (lf 1794205)) (node (lf 3424615) (lf 828753600296828940) (lf 3424615) (lf 3424615))) (node (node (lf 828750302635278484) (lf 1053925883742339096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 869299194036617376) (lf 8633995055385167888428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13355992209000575549514) (lf 112158239801420) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 94568470110252) (lf 8191075027137100775446) (lf 94568470110252) (lf 94568470110252))) (node (node (lf 123708011454623) (lf 1053947876390813760) (lf 123708011454623) (lf 123708011454623)) (node (lf 1477224663142154308) (lf 116554004594742) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3227907) (lf 131949449314390) (lf 3227907) (lf 3227907)) (node (lf 102263909990454) (lf 15570567200) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 614411) (lf 119856096542810) (lf 13289062470) (lf 614411)) (node (lf 11068316686594672459788) (lf 102260353220648) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132505178595529) (lf 8855464078357723643962) (lf 132505178595529) (lf 132505178595529)) (node (lf 3506497) (lf 828744803935240200) (lf 3506497) (lf 3506497))) (node (node (lf 1220629) (lf 83570937217048) (lf 1220629) (lf 1220629)) (node (lf 12349374612) (lf 131949449314344) (lf 12349374612) (lf 12349374612)) (node (lf 15101321375) (lf 8412634141893413404744) (lf 15101321375) (lf 15101321375)) (node (lf 3506545) (lf 7453340366678639755276) (lf 3506545) (lf 3506545))) (node (node (lf 6862900449933387776138) (lf 10469965864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505150531) (lf 8412697176895033917484) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175194347) (lf 112158239932492) (lf 16175194347) (lf 16175194347)) (node (lf 125354795688036) (lf 104463671476246) (lf 125354795688036) (lf 125354795688036))) (node (node (lf 2617548835) (lf 1026932875696308300) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1026943867054456886) (lf 58829979623499) (lf 58829979623499)) (node (lf 3260685) (lf 1026943868396666976) (lf 3260685) (lf 3260685)) (node (lf 1008908580172857402) (lf 114360215797796) (lf 1008908580172857402) (lf 1008908580172857402)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 102263910498362) (lf 828755801064947750) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 116558702231636) (lf 11476983971) (lf 11476983971)) (node (lf 129207314784459) (lf 125352379449398) (lf 129207314784459) (lf 129207314784459)) (node (lf 3260687) (lf 1053967664244637796) (lf 3260687) (lf 3260687))) (node (node (lf 1155085) (lf 1080987064931844192) (lf 14899675230) (lf 1155085)) (node (lf 96768634470564) (lf 1053944574500093992) (lf 96768634470564) (lf 96768634470564)) (node (lf 132506252353741) (lf 1053944575440011322) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162439) (lf 6125039683181291503624) (lf 3162439) (lf 3162439))) (node (node (lf 10182981044251920580612) (lf 8412553050711841521688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1396146124410372118) (lf 954857684640120876) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 53332689952801) (lf 8043735289215570313288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473779) (lf 1044943974596919308) (lf 3473779) (lf 3473779))) (node (node (lf 88521223397525) (lf 918828892453175340) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150469) (lf 8412724198492798189612) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040943823) (lf 116555078352980) (lf 16040943823) (lf 16040943823)) (node (lf 10470088824) (lf 108861718052886) (lf 10470088824) (lf 10470088824)))) (node (node (node (lf 872488965) (lf 1080969472745799744) (lf 7674737338654227218470) (lf 872488965)) (node (lf 30239724216359) (lf 119857237246042) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495239061920104460) (lf 7527172404258653405242) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3178785) (lf 10067337238) (lf 3178785) (lf 3178785))) (node (node (lf 1433745) (lf 837755302798901272) (lf 1044949475913236548) (lf 1433745)) (node (lf 12819243183) (lf 981894675969933352) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 918839883945574464) (lf 1744981) (lf 1744981)) (node (lf 3490133) (lf 93467615510536) (lf 3490133) (lf 3490133))) (node (node (lf 47832447000599) (lf 8633977029991542095896) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 8855274919476792344620) (lf 4094124077) (lf 4094124077)) (node (lf 7181459523) (lf 8412724213885960978504) (lf 7181459523) (lf 7181459523)) (node (lf 3441021) (lf 7231889370199221420052) (lf 3441021) (lf 3441021))) (node (node (lf 4228112411) (lf 119857237147702) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 102260353220662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506722107568) (lf 8634103163766457532500) (lf 132506722107568) (lf 132506722107568)) (node (lf 9060532264) (lf 107762474844186) (lf 9060532264) (lf 9060532264)))) (node (node (node (lf 13221666949) (lf 1008918475777507404) (lf 7453340383171314171946) (lf 13221666949)) (node (lf 1333091880732491784) (lf 128653330415722) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989323) (lf 8043735281518988918842) (lf 6375989323) (lf 6375989323)) (node (lf 3309867) (lf 11812118576) (lf 3309867) (lf 3309867))) (node (node (lf 5435957261) (lf 864774695634141208) (lf 15570960464) (lf 5435957261)) (node (lf 62125695672337) (lf 981901273039798312) (lf 62125695672337) (lf 62125695672337)) (node (lf 12765696389844703002650) (lf 1053947873035206720) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440993) (lf 130851011411976) (lf 3440993) (lf 3440993))) (node (node (lf 1261025489527668744) (lf 8412697165899917639704) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 1612349146651181094) (lf 8265096220299510841420) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 837753102634795032) (lf 114359142055956) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 53330676293663) (lf 1053944577855930426) (lf 53330676293663) (lf 53330676293663)) (node (lf 113812943986883) (lf 981894675969933366) (lf 113812943986883) (lf 113812943986883)) (node (lf 1007707) (lf 1053965465221333078) (lf 1007707) (lf 1007707)) (node (lf 954857688331354156) (lf 891813892027105312) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082390) (lf 1044946176036126768) (lf 79791760533807327459983364)) (node (lf 8633913991695816810634) (lf 105557411676200) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192783) (lf 981886980193992762) (lf 62128917192783) (lf 62128917192783)) (node (lf 3391803) (lf 15972917358) (lf 3391803) (lf 3391803))) (node (node (lf 14027202705) (lf 774702704563159064) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880044) (lf 1053965465221333032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1745053) (lf 8855464081656258527296) (lf 1745053) (lf 1745053)) (node (lf 3441003) (lf 93467883945996) (lf 3441003) (lf 3441003))) (node (node (lf 50031738740763) (lf 105563585773608) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 15973834954) (lf 981896877006602316) (lf 15973834954) (lf 15973834954)) (node (lf 109961632866376) (lf 91269531746326) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 123708011454621) (lf 109961632464968) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035269) (lf 1053958868151468086) (lf 128107132035269) (lf 128107132035269)) (node (lf 3514795) (lf 1026940568653824090) (lf 3514795) (lf 3514795)) (node (lf 123154362794038) (lf 93469494558756) (lf 123154362794038) (lf 123154362794038))))) (node (node (node (node (lf 1335429) (lf 954868683179196480) (lf 7453277330577507614758) (lf 1335429)) (node (lf 55528357437477) (lf 116558702362708) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768067) (lf 128650914381878) (lf 129207314768067) (lf 129207314768067)) (node (lf 3227925) (lf 1080989262948466788) (lf 3227925) (lf 3227925))) (node (node (lf 81000834017446539126980612) (lf 125353386246244) (lf 7305793463174249873470) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 132505178546321) (lf 900825484362317888) (lf 132505178546321) (lf 132505178546321)) (node (lf 3408201) (lf 1044923083607244808) (lf 3408201) (lf 3408201))) (node (node (lf 14295408787) (lf 7822284261949826400280) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1053936877918666796) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 8634031099575349706824) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375481) (lf 15570403340) (lf 3375481) (lf 3375481))) (node (node (lf 10537361549) (lf 1008900885000749100) (lf 10537361549) (lf 10537361549)) (node (lf 117111478853827) (lf 1008900882584829996) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856716849) (lf 8265123246295321624660) (lf 62129856716849) (lf 62129856716849)) (node (lf 102263909990440) (lf 114359276273686) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1409392645) (lf 109960223178824) (lf 1044946175365038118) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1026943870812586080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980293) (lf 900822186901176378) (lf 13758980293) (lf 13758980293)) (node (lf 3178789) (lf 792724802137096230) (lf 3178789) (lf 3178789))) (node (node (lf 1695883) (lf 954848893110747160) (lf 111063962566726) (lf 1695883)) (node (lf 16040452267) (lf 1053952271081603112) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 954868679890862144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3424599) (lf 12349145096) (lf 3424599) (lf 3424599))) (node (node (lf 87421443301523) (lf 8265060162915189489688) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356211743) (lf 864785692227010604) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603345245797105700) (lf 1008916275747618888) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 128653330300982) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 1053944574500094006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007699) (lf 1080980466318491732) (lf 1007699) (lf 1007699)) (node (lf 131950455947304) (lf 6125057710773940551712) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 188423) (lf 112159515148364) (lf 15570649130) (lf 188423)) (node (lf 90068884478223274941366282) (lf 864785690750451752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8634031091878768312378) (lf 14027448523) (lf 14027448523)) (node (lf 3440941) (lf 127555160989744) (lf 3440941) (lf 3440941))) (node (node (lf 3288604689) (lf 83568655400984) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1080980466318344232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967070875) (lf 8412697187890150195264) (lf 14967070875) (lf 14967070875)) (node (lf 3375461) (lf 7453160222693544607756) (lf 3375461) (lf 3375461))) (node (node (lf 101715094462601) (lf 8855446045267516456984) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702560) (lf 900814491527741484) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 131957033566408) (lf 954875279242330188) (lf 131957033566408) (lf 131957033566408)) (node (lf 954846689523597323) (lf 130851816718356) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 10625612834976808763408) (lf 918839887569453120) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 113263121064070) (lf 954875276826345526) (lf 113263121064070) (lf 113263121064070)) (node (lf 1958111) (lf 1053967664244621398) (lf 1958111) (lf 1958111)) (node (lf 94564845453319) (lf 104464342564896) (lf 94564845453319) (lf 94564845453319)))) (node (node (node (lf 7379382255801213173892) (lf 9060679766) (lf 15570698288) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 5771804712) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 8412724206189379584058) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277119) (lf 7674476113383164837896) (lf 3277119) (lf 3277119))) (node (node (lf 1812111379) (lf 8633850929201975492632) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1053967664244621352) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034775) (lf 8855491103254022799424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 96766418878476) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 10469687336) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 8855392013067104190508) (lf 13356277955) (lf 13356277955)) (node (lf 130857655943338) (lf 1008918474770874444) (lf 130857655943338) (lf 130857655943338)) (node (lf 116558702633044) (lf 828759098526138390) (lf 116558702633044) (lf 116558702633044))) (node (node (lf 123708011454609) (lf 109961632596040) (lf 123708011454609) (lf 123708011454609)) (node (lf 1044949476249747652) (lf 125351037157430) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3211529) (lf 1080983764853375066) (lf 3211529) (lf 3211529)) (node (lf 9060679734) (lf 96768029491236) (lf 9060679734) (lf 9060679734))))) (node (node (node (node (lf 1597575) (lf 981890280943468608) (lf 882806693175001126) (lf 1597575)) (node (lf 11611185315) (lf 119857237147734) (lf 11611185315) (lf 11611185315)) (node (lf 8634058123378647646346) (lf 864793388808405050) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3227927) (lf 792708309462679560) (lf 3227927) (lf 3227927))) (node (node (lf 7526974222789667537028) (lf 9060679782) (lf 114361960628286) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1026926274868150312) (lf 3154468903) (lf 3154468903)) (node (lf 8855378520966094717072) (lf 900825485436059712) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293515) (lf 1044925282630533128) (lf 3293515) (lf 3293515))) (node (node (lf 14295441557) (lf 864774699392434200) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 7527109346167288709164) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 109958008586312) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473785) (lf 7231817312605183361044) (lf 3473785) (lf 3473785))) (node (node (lf 10537312397) (lf 1080958479038808108) (lf 10537312397) (lf 10537312397)) (node (lf 125908377182403) (lf 1080958476085936172) (lf 125908377182403) (lf 125908377182403)) (node (lf 202317723467824) (lf 8855419056655101018196) (lf 202317723467824) (lf 202317723467824)) (node (lf 109960223064104) (lf 130851950936086) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 9463472261) (lf 1026930675263766600) (lf 15570616358) (lf 9463472261)) (node (lf 95668720124038) (lf 123155772276832) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027432077) (lf 8043699252721969889338) (lf 14027432077) (lf 14027432077)) (node (lf 3326247) (lf 127554489901094) (lf 3326247) (lf 3326247))) (node (node (lf 1433759) (lf 1026906487148806168) (lf 1044949476047454278) (lf 1433759)) (node (lf 8781505959783715651750) (lf 981896874993221672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 954868680964603968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391835) (lf 108860778528776) (lf 3391835) (lf 3391835))) (node (node (lf 86871620378758) (lf 8265096191712208519192) (lf 86871620378758) (lf 86871620378758)) (node (lf 106115691405487) (lf 864785693300752428) (lf 106115691405487) (lf 106115691405487)) (node (lf 15571132612) (lf 1026930674257133640) (lf 15571132612) (lf 15571132612)) (node (lf 105562176487435) (lf 7453367392674450538516) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 14966595743) (lf 900822190525055034) (lf 14966595743) (lf 14966595743)) (node (lf 47833655337027) (lf 954868679756480566) (lf 47833655337027) (lf 47833655337027)) (node (lf 13651140117477859147826) (lf 1080980466855444564) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 8053391371) (lf 6494001599448057430048) (lf 8053391371) (lf 8053391371)))) (node (node (node (lf 1237127) (lf 1026937272333533268) (lf 12349472816) (lf 1237127)) (node (lf 129204227498147) (lf 981879282806915112) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 1008908577555529786) (lf 13893198023) (lf 13893198023)) (node (lf 3211569) (lf 1507451) (lf 3211569) (lf 3211569))) (node (node (lf 10805715085) (lf 83569729142808) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 128649974693928) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843419) (lf 981890279936835648) (lf 1843419) (lf 1843419)) (node (lf 3506533) (lf 87970325725196) (lf 3506533) (lf 3506533))) (node (node (lf 101715631349897) (lf 1053925882802782232) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389089) (lf 8265060173910305767468) (lf 106115691389089) (lf 106115691389089)) (node (lf 131957033566408) (lf 112157031841868) (lf 131957033566408) (lf 131957033566408)) (node (lf 83571944243224) (lf 7010483406417541988374) (lf 83571944243224) (lf 83571944243224))) (node (node (lf 106113677910173) (lf 1008911880117026880) (lf 106113677910173) (lf 106113677910173)) (node (lf 40136939708425) (lf 1026932871938015286) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973728446) (lf 131948912361558) (lf 15973728446) (lf 15973728446)) (node (lf 1080958477629521964) (lf 108862389141536) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 106507) (lf 119853613269003) (lf 909834889216999492) (lf 106507)) (node (lf 26941055082509) (lf 864793387331960872) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858317001) (lf 1008908579166224442) (lf 114912858317001) (lf 114912858317001)) (node (lf 3408193) (lf 81372987424776) (lf 3408193) (lf 3408193))) (node (node (lf 10403094675) (lf 918817891968008216) (lf 10403094675) (lf 10403094675)) (node (lf 1507492) (lf 131948912361512) (lf 1507492) (lf 1507492)) (node (lf 52232909938767) (lf 918844280918343752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3441009) (lf 936849886958714892) (lf 3441009) (lf 3441009))) (node (node (lf 102815008776339) (lf 10469818408) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 1080958476085805100) (lf 1613893) (lf 1613893)) (node (lf 110620845065368920025317422) (lf 1026932873280389196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 125354795368455) (lf 936849887629803542) (lf 125354795368455) (lf 125354795368455))) (node (node (lf 8265006124671624773776) (lf 954875281658249292) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1044949476249747592) (lf 1053962166686400566) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3178765) (lf 1080983765390327898) (lf 3178765) (lf 3178765)) (node (lf 954865381221548039) (lf 107763145932836) (lf 954865381221548039) (lf 954865381221548039))))) (node (node (node (node (lf 1335443) (lf 1026926274868150283) (lf 127555698212902) (lf 1335443)) (node (lf 15369347237) (lf 128653330301014) (lf 15369347237) (lf 15369347237)) (node (lf 44535388921869) (lf 864793389882146874) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162395) (lf 792714906532446228) (lf 3162395) (lf 3162395))) (node (node (lf 81605370723245044590002182) (lf 131950456012912) (lf 1044943978355015748) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 105561169854504) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 918839882871832640) (lf 5839167571) (lf 5839167571)) (node (lf 3375445) (lf 7305658325498614562824) (lf 3375445) (lf 3375445))) (node (node (lf 7822122132367603810436) (lf 8043681219631762702360) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12752216218) (lf 8264979109117012951084) (lf 12752216218) (lf 12752216218)) (node (lf 7181475939) (lf 981894676775387208) (lf 7181475939) (lf 7181475939)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 109961632350262) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 1080958476622889004) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789224625) (lf 8634085149367948017748) (lf 132506789224625) (lf 132506789224625)) (node (lf 9060401192) (lf 91269800181786) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 10000375941) (lf 109960223457352) (lf 909828291207708714) (lf 10000375941)) (node (lf 26940786647049) (lf 125354795532388) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 8633995063081749282874) (lf 5436465223) (lf 5436465223)) (node (lf 3522857) (lf 101166881923120) (lf 3522857) (lf 3522857))) (node (node (lf 1187857) (lf 85772108496920) (lf 122059347443786) (lf 1187857)) (node (lf 35737416605737) (lf 1053954470104891432) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 981890277923536960) (lf 1794139) (lf 1794139)) (node (lf 3539291) (lf 114358336749576) (lf 3539291) (lf 3539291))) (node (node (lf 13745439023113) (lf 954846691940007960) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 7527172396562072010796) (lf 12953575583) (lf 12953575583)) (node (lf 127558718357668) (lf 8855491107652069310536) (lf 127558718357668) (lf 127558718357668)) (node (lf 85772107710475) (lf 7674737328758622568468) (lf 85772107710475) (lf 85772107710475))) (node (node (lf 12819095703) (lf 981886983817871418) (lf 12819095703) (lf 12819095703)) (node (lf 56630687883331) (lf 105561169854518) (lf 56630687883331) (lf 56630687883331)) (node (lf 25233924212) (lf 1053962166686400598) (lf 25233924212) (lf 25233924212)) (node (lf 864785690750451723) (lf 1044926383752790048) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 40133852209157) (lf 116557293224020) (lf 1044942877501194288) (lf 40133852209157)) (node (lf 129205167055019) (lf 1053936877918584872) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1080966172667199546) (lf 16040714439) (lf 16040714439)) (node (lf 3424567) (lf 13288562758) (lf 3424567) (lf 3424567))) (node (node (lf 11879456905) (lf 774702702415675416) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 1053962166686400552) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843413) (lf 8855446067257749012544) (lf 1843413) (lf 1843413)) (node (lf 3457383) (lf 7231871351402665394188) (lf 3457383) (lf 3457383))) (node (node (lf 828746454143238280) (lf 1080947481506611224) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115624272048) (lf 8855355984270085161004) (lf 106115624272048) (lf 106115624272048)) (node (lf 13355992209000575549482) (lf 8265123241897275113548) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 10470088758) (lf 6125057705276382412822) (lf 10470088758) (lf 10470088758))) (node (node (lf 88521223381137) (lf 1080969474155085888) (lf 88521223381137) (lf 88521223381137)) (node (lf 128106595147973) (lf 981901273039798326) (lf 128106595147973) (lf 128106595147973)) (node (lf 3260675) (lf 8412724223781565628506) (lf 3260675) (lf 3260675)) (node (lf 109960223064118) (lf 828753601907441700) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 1155211) (lf 1026943869403299936) (lf 936859785516154954) (lf 1155211)) (node (lf 97318390292645) (lf 981886979388424232) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 1026922977675739194) (lf 132506252353743) (lf 132506252353743)) (node (lf 3522881) (lf 7305586267904576503816) (lf 3522881) (lf 3522881))) (node (node (lf 46730922074131) (lf 7379535382582227583000) (lf 46730922074131) (lf 46730922074131)) (node (lf 30239992635415) (lf 837764092583657516) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967070927) (lf 918844281992085576) (lf 14967070927) (lf 14967070927)) (node (lf 3539313) (lf 104463000387596) (lf 3539313) (lf 3539313))) (node (node (lf 8043492070650799079562) (lf 94568469413932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 981879283612598316) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192090831) (lf 1053954471044661324) (lf 132507192090831) (lf 132507192090831)) (node (lf 10470088806) (lf 7305793441184017317910) (lf 10470088806) (lf 10470088806))) (node (node (lf 2885984291) (lf 112160655851596) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1053965465221333046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3293453) (lf 1080987063388258400) (lf 3293453) (lf 3293453)) (node (lf 1008908580441292858) (lf 122056797306916) (lf 1008908580441292858) (lf 1008908580441292858)))))))
set_option maxRecDepth 524288 in
private def p31342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16da383c7090b6d1c0638385b68bbf1c042db40078bbe001a2eec5dd000d176e2ed80068bb317640034149809a06740658143047a00a40a45175855a15f419d826a8cdf0674337512381aa00dc8ad423180b208c2886c5c72319441e041912288230214208409d80fe027204cc07f0131104e0428412882f021420b423380b208ca11ac059046909ae041826a84c7020c131426581060992133c08304cd09a60418268826f015c09b413980ae04e2037c05500dd01d602a8074812f01fc04b409580fe025204dc07f013504d602b81348267015c099407180aa01c20bfc08102fd05f6040817c830702040c143cd80b60f321e7c05b079d0f261b983c8a1ff00ec87f467181c2441a103c059040d18ae31581ce829345e403241318366015c0a481308cdf01e4077816a856f162415b46518df6194218bc0cb22e9094603d81a7062e09440b546258a2e443230dc0790c4913de27b812d066b186c338833489ef13dc337833487a3016c1e8462582da094631282508c8b15f42eb46258c8a1892338c6c10ce1445e01d91168c3f1c7430f51a581da04f409451a380420eba8d0c081037a467a303c055007601c204fc607013d442601d9108a33f039c8cec4530179466e25b8d50a2e345c404746118dde1842343c6870bd9466637f86810cfe0d4a348c6890e3e1a428cbc083054602f220ac085082945ae17080bca2cf038c0f95153813e459c0954419810a1062001c30100054526013808e8c0b027c30285f100d1182e305809e8c03180404f45e18bc208ba337c66f013d1c0e39287030b6d19662cf82ea8c6b013411d802b00c917d62f88658800b0504064823d0522000e02685f50d8218d411680050006454a2fac04d0bea186c8b5466f8c0e1bbc33741d3813e45240e95159800e027c8ac85da8d0b1c3434250fb8b3643ea8b8d171013d180e301809ea32b0aa42d0460d8052013406480670c1a040a8c9c39121dd45e68bc81cea3230134060808b00ce463e2f885fa849b0c5c126518d894613bc263514380b2450a8c5c07b04994626121863d0e2d199e19482bf06a5191e39286668c8b1bbc32245ff8c8e1b042ff518781b20a14172517380fe03641429172a30b1c4c33c518384160bea118c2a5046117062e091818b9a1c4439287228c7b1bec31e406d814a02c403645c38b7212842e145e78bce1a9a8a1c2a522851ade39286b68e271c5438946098c12027a350c7250d41199608882f88bd70d342f58664a2ff11bc61f517d86ca458e06b91628c1b183438f85eea2f712848755147814a02ac8a351798c5617c638685f0a2eb014411e9174a2ef1cbc33251138072444a8bac02900c917e638f85f88cab195416850eb8b6e17348758700a29716dc8a586cea2e7010404a516d80f60144100916d049e18cc320c71f0c8145c6300871d0bed45be302809e8d171c34345516d840208ba8b5c065000204a2883c03b220d01b601c806ca2d3021422780bca2cb459404f46178e1a185a8b3c6170e1a18128b2c6070c3204a28b1c07f0322451a309c71d0c254586158915f80b208c28aec6ef0c49456e02a806c8d0f1c743434621813e18848acc71f0c051a5631286ef0d29189e31381d0a2af033c0e7809f229345243134181810206028aac0a505c904c607a8130a2a704a403286130e3a17b28a8c1cf229f040c314914d8e3e18328a5c72f0e011b9639286e48bc318d404f85e10c11061604080f90309195604f865522931c743005147807e02528a2c0590562450e101823080e7015403946f98b2617962f286f887d300f41f44663810206122f4c5e90cc5170e25686a70b86179e2f38718a28304440ad512ba25619922f1c7130bc619e41a6513f81ca07da33ac3bd097117ae2f58674a27b08140208222a27719d432dc72f0cb544e62378229206144de20e90d6a26b0c2c08b82f8a267049c18247058e0a16da351c7150d4544c607283648c3b179c30e512f8d3e1ad639786b4a25b1ad4895c72f0e1d44a607182e48d571cbc355512785c60b6c05e5125824e12ea891c2ad04c512762df85090e261c543634493892602a424e51218b7a127c255511f801a00841d4511d863e0c8c88dc083040a0ab4132511986760c7a88bc05501be01b287bc4e103ea07cc0da835e8cdb0dcc87b4333810a115c1b9841885a70a4c16983330caa1c743365115815202e40f943cb80b60f2a889c05501ba0544037468d8d1a18663778618a22316ec299910f8b9a1b4c38a87268793016c22b83c8a21b114c885c1b70a05442606e805502ae01b20fdc0a3016207da0fac1fb014a07d2883c05507da01c2882c4530935440e1759101816e07da87fc05501be01c287ec05507d601c287dc0e306b60baa87cc10b042e009287bc08508ae104287ac1b70a2a07ca879c08506e243ca1f4c05501c20fa403850f38856113c20850f18b9a0d3439187250ced43be110821b004943b62e383fd098a173435a90eb8e5e1c82874c5c707fa1582873c5b90b8214bc872c7110da31c9436850e38b8e438613c85cd0ca21bec39450df8b8e0ff426550dd88f6123405e50db99760ca45b750d993be0ca44cb42ab858a165a11bc5c905de0cb41928318840f081c1558236a1af171c27784a3098943561628278a1a708a412145bf8b7216fa868c46b08e235ba867c3bd07b9) (ReplayFast.packedGroup 6 0x7ca94dd2811ed54a6604280830ad9411e2dc85c0a0130ff42624f9389de3e4a7b5d267100e1e243f880ad003640248af807f010602047b587db05120d6c17a81989ed7137443e84e9109e021403f808301020bd40cc856d06ae227412583fd1ed6411a804d2910fb6139c26e886110fa16f48049297a52a03f417d5295894212b2804c3270b9248227b5cf6b06024022949c51f04960ff42b1529180fe020c145528f804e0192946c70b0bca164237cc6f90e154a2e38592898daa14b2943c20f24394a1610f828aa50748cc2df52818b72172419385c0a36f021404191b6a4ff147c29752618b92498293ec6cd0cb949ee18292798b7e17a438d5277a1fe0d9293ad1fd095949ce0138067231e1bea938c4a123f347e4384526fa41212aa936c57d0b4949ae2dc85bf0e2249a636886cd0b5a14ba933c019015604e2932c0430131498e5658ab307022a8a930c24b0e4245dc18c525fa1ae13bc35b86c50a15497607384988bb301440fe85d8a4b7038c1ad82e4a4b301f42238600a4af0a740d7916e9cd703140678e6a9dfb10742118efca4ab42a42838fd2a4a7038c928c1b50179493e83d83db2109493622f83cea4970a8c2b38264a4930a8c13f9247840a098a8c6c0dd2319491686690370a8642ea921c51f21cd490629990e5a1ca16fa91fc329069d48f628f8530a47748ac05e923981020c8a91bc5b9230316fc1949180a46b0ca416290f0a467164c7a7c5e50e2d3ca67a28f29027e3e5c2ad8f6c9e533ca42ad8f4e82d70694078816aa4630a9c1a2522f854e0b92916c6cb0e4d48ae04182ad017948a62ed85eea2a7013c8a95227837203e409c445d88ba0f3a912c1bb06360ab41a252238636441a910c32b243f092418e42ed81b20262173c2ed014e0b9a90ec51d0a5d486e24f84aca4331b6436752178a3a1b44297521586160be2909c0f702f90ec636986e6874f0e9c00883b0a4231c2c907c5e50b2d483606d8098a4170dc41d452098d4e1c9a903c6a10da214b42d984aaa40b087c17d52038a9a14da900c70b0dd2158a8ffc259064547f635391fb8e3216fa8fcc6a30959461638885bea2d74794363487785b245aa3c0c78110ee1ae244cc5850179220e8c2834e90b70b1413d47818f02216c44148778e2616fc44c485b80f201f426b84df10ee478442d51f785be0d8a8fac2590ad147ce34d86baa3e30b7c2d251ef855e47b61028264a3d701f403d91e290d716fc38986e68f0321ac44c80790f0221dc8f4d10d23cf479435c478189ba1e028f2c7130b7d478e28f8562a3c3128426551df80fa112430051dd80fe035c05e51db8a8e476636f8700a3af010c04b51d589c21052344c5f90d1146760db80e523391a1e01683d7078a1a1c03351d3a0c247461eb905ca39f0a9c1aa8658a39b00dc04b51cb8552167422a858aa393133c28985028c53022c31481d0a1fb037c01e90fca38f06ac1808128811f031c0198423011d47162ce82eaa38710dc0ca8096a3831bac35c84c48cb3039c32c51bf88ba0f428dec4410c0146ee01383db0846019c8c7808c8f0715b43c151b981be469a8dbc57d0ad5469e01c91a6a36b0aa42cd82e8a20705ac8818622a3670ce405e519f854e070c8cf51b186d20f0a8d7c57f017946b607a81388c5317e431446c38d6a1b0c284461988a20f2a003c619000d46ae06d8197086e025a8d4c0230755189e3008626a34f05548ad514fa29e07428d2c611000d46461b783d09e8b3d1409f8f8ca31b00ec8ad517988a20f428b8c48b0b4d45b624185a687bf0dbc1ef83ac8c3f14d41d645fd8d621c1a0e7c0f1033a17dc2fe861f0c5a05ac0e7830f068e0d128a4c08b0bf6440e3078102a1f30dbc1d550f78bd216da86ac0db086a0262397c0e503e51cb62e6867f069d1cae27081f682a303740a8803922b51ca639386cb0a111c96072849484a303bc12844f7835e13da391c07722e1178602885e08e3f045487c425185320942126c07b04991836077860c8e3b01dc8c8471589d243da386c0e322051c160cf91a4800b067c00246fb80ee4522379c29722d901a6026806880cb01340324067809a019a2b0c5c50ac1158e2e285628abf17142af455d8b8a1572264c5c7099113162e384c48a6316ec298416b80f205aa116c0510459023e03b808e849f01ec127416d80f205b21e2c0530789022e03b808a880301f420043c380a60f0a117c051045d04b6027812c8257013c0954129809e04a21ffc07d07fd023603b808c8de311bc21244b18b7a12c2257c5bd095d12b62de84ac8633172418c44cb8b8e132a263c5c7098d12ae2de84aa8ddf0ca486a45338b7614ca296c5bb0a5914be2dd852e8dd71c5438246dd8e2a1b72357c7150d5d197e38a865e8c771c5431d46d38e2a1b4a366c7250e451a6639286988c9b1c9432645dd8e1a1772307c70d0c1d180638e86008bb31c742ec46818e3a1baa33fc6810cfd19ae340866a8ca71a04329463f8d0218fa365c6cd0d951af636686bc8d631b3435846a78d9a1a9a34ec6cd0d391ba637d86e88dbf1bec36f469b8df61a6a36ac6fb0da9177e39785de8dc71cbc37146d98e5e1b62339c6730de51b0636086f08c5b1bbc31645db8e3e176a318c71f0c61173639685cc8e4f1cac2e647238e461732390c7210b991c2e39485cc8e131c9c2e645b78e16)) (q (ReplayFast.packedGroup 6 0x126c02c805b1e423cfc2cf8f2d047a457a32acfbf07a60f5c7a382c7816a028c24a849b0b3e190402c84331e3e3cf479580cb047a0b1c2168f36858f016478f8543053e112c02b8f13016a028c24a841b0936163405980b10096004c00a807d06da0b1c2ac855b1e4e09941368655113a0694274817f1e2d45e67df83d3016a028c02d907d210a0f5c24a843320f5187e00b80090c3d1a4e3428692a2bf12743da500780ee009c04685fb0bee17c430b860100ca089c0944fbf816a02c43f48fbf0a060f4c234900700b642ec1ed909d09b6016c02c9029002e00241d585351ff208ec3cd505182823c5278dc05b00ae3d6409f8f1aa083147c420c8410b7d40e62038566a033015402d8eb6a02f015476243ff86da0ffa80ac0b1002613a40bf500787b21fa63f48fbe9e33016402a8ea300963b1c78c829f253d1fa602c80551d46015c74085cf0ba63c643f48eb09fe748a40334feb85be0d9273ece7d0f393f16092812322b11fa618087e89e2308ec11e8f1106b63fba7dfc05b00aa3b0c1ec90b88d0f0da43434f6f847208ec7554f1980b6015476385431d6d0b462fa82d09e23015c02a8efb9ec23a540a08fb49dbb016402b80551d463a3e7b381411f7939f642c82290fc138e63f3888104521e8a44ac743112a1d12714c0551d85388611e906c9ae304f473e48a1914205040a18f1091433c6409f8f54913b02d405184db09291c5605180b5093612542cf8714913708e4756489584521d5a449c4e709d20ea2448c0b3014647122f0c5e11d1d1e3613f82e48de70cec1b146c18eae1d2c1de87508d2f1d0c3cf81270f191a4e02c80551d36403411f8fde8d0b08f411d8fea8ceb087c17b46498bfa19d2320c0b501464a8a31bd13b069d182634286928bc33f1411e8fbe8aef0dc420842c7880215dc360869685830d5c18e424f808e0fdc1d5422f80fa156c100824f0bc208bc3798637058e19cc2bb424f8582093c32486410ce6180c166857685830b0c16086090aed222e0e58883910616fa427c6e90d75210638886d10a59201628f85211ae1200e1fa917907f1200601c80728feb0e0c3f8c51f0a591fb61c0852c8fd706d491544a98b6612a429847dd8a7214dc024920a8fb7043c17d47b18ae614842ae47ad87220e7c01247a9801a468a3c7c043013902be00e87ff015e3b842a840af815a006c8af801d0ffe1d9405787ed0f621e2444a40af803a1ffc3b2808501061e3c2b687a9015e02b43d6858b0ae642323c7c01d0ffe1d9405780ad010a020c3c7904521064a642c588930ab642323c7c0ad003a1ffc3b280af0f1e4a642c5478f815a006c8af87890f1e42323ddc6d30ded1e3e04280830ae215cc2b587ea8f1308a480f475d84160bda30dc3770969007600e88070eba1d943ee92670f120cac2df85b901060204388870f0cb61e3c36685c70b62171471c8e211c520c0c14b8201034a03c430d478f900a1eec05680a100fe020c3c782e905863bac13a90388f1300743ae88050eca1f743dd9267015a028400d87888f730e741fa47898f1e0b0c8af82e90efb3dbc806830120a11d763b2801d100e16e43dd875d0b7e1c443be86cd00fe020c82282751df51df62e291b710051436276850c8ebb1d9400e87dd015a006c8af878f0eba08a4400475d8f76021403f800b0106006c8038edd203209c4139900d1fbe167c11185350876406c80b841d0fe919a62ad9014863307b41b0401d803a138c3ae8788803b1d7400e84e70f1100763ae87db064e1fc417785c910c216f400e83192532227444d852121d50c6625084db10f900763ae8765015e0284420877d09320c642a6801c86331d743ed87f10efa02bc0508499236e2274125884f10c216f419382ef0b921ee418c85a30572438218cc24b064e1d942b8859d0f120d7c195831909ba19a443e86e921d11ee63ae8765041614e400e477d8eca1d743ed8841111602140419041114200742b6854d0efa227200ec7b9109e21843ed801d0016006c44883af04460e141078ff2a083213c042808308de41042b6889ca083092c8204841909e218444580af01420074005928510813e0e10785329da314742dd90ea9d9b3e0c768841d1d993e0e20f84211f054a8e2cc849aa54311bc394529b85d20d92948d22d0a154a1624a83a908d20dfc83c47f18eba1fc27b5c1ed06c93bf627687fb8ae2175a3fcc3850a591f561c287cd8e0e1f2635384aa8f8f1a9c38347c387fa435a3c1c38509551d76940875c8efb092c822475d8eca1df43e3875d09c61f343c184a109ba1f223c1c08500fe16fc38887190d421b2c3c184ab038a144427487c30846107477a477d89ce1d723b2cf6b0ff21d943be875d0b9216e427184e70f9a1f1c2df87110e321a8435b86cb0f0607141ab85110d9a021403f84e909ba4a643e187c90faa128486f84ab06223bf23c1c07f0102066426e80fd252a1f223becee10ff6021403f80830516082c2df87110da21df493f87829dc301fc04192848fff01fc04182df05111d963fc87bb0eca1fee94882f500fe020c040819906b60a223fccf6b24ce02b400d929b0fba457c3b284e30ffe16fc27387110ff21a84042807f010216fc38c86cb09ba1fec25085c3095603f40cc81c506ae13a428887f5083a108c77e8ecf06023b8294fc5790c131b04304529d89ae) (ReplayFast.packedGroup 6 0x111e05a80a3086a3cdc24a4159a112056406480cb018204141ec844720aa3bac7808fc0888f0564060810507ae0f4c05a80a31e76167c24b8ef9086a41ea0accf3b020a0f5c83d82c70052056403283d3002e002484484470d2614d421983aa888f02d4051859f0866125a0acd0891e76111c0ac80571ef2015408282c701fa0f4c02b815f0e2a145c84384b9896e1d420acc5ed0c2617bc1638029020a03f41e9805900ae015402581590e62176c7e58f79203a3c6c382819f01da4204222836d0971176e02a82c701fa015c0ac87310bda184c2f7810507b200a402c804b1f923ddc80d8705033e03b409583b7077212e62ed822b0c01111e223810580b641f4082901900b618d483083d30e560b1c80c802900b6005c00484b9027e03b479086c1047a0c5c2f7914d0c623c1c7fc81fd1dda0eb429582149e37005c004842b21e613641d44f079dda187a780c0a30012470a395c1052032016c780872a86a70b1419483529e0318d4780835700b60f4c05a80b10146146424a84e903e604ec8e980cb00b6016402b8f872052424c001c23d0522000a780c3d3016a028c28c8ed5839e12523d5d09f07b642da31ac05b0c6a42ec1ad80b321f619641e980b500b6005c00486c10e560ea41d584d90a6a10447fc856704761eac3cd87a107fa42ba395d09d07b642d231ac35b039f02c405184e90e55041680c82c700b601640e78fc71f763c047e181050c6a3b541428fb30476028c004809700b60f4c05a879b09c612543d184691fa93b5602d843708723c1a31ac0a3001202542748098820b016c07e8f1b00523b5406081050bf6022c136805b00ae3d6402c8fbb0166028c172830b06aa1d141808fcc820b016c76a80c100ae3d6407680591f7603f478d802907a617c430786170c6a04148e38fb3094e3f347ec861f239e3c1e7e883db1fa93c061639019039e016c07e80591f7608f478d805500ae056c3a14eed894e04120e7c1cf0e6640641638143019200a425c80ed033e453a399c5051e8512e602d80571f0d073e0e7805b21690de627383a8844b12e435891fa839f40641638143019200a41e980b50162028c02d80131f56125424d841b0d823f5c27284e909b610cc0bf87330ede073c1bc82250bf63cfc783859f1dda08f43ad422582860324014805b00ae012c2f88065062e08947c4859f1ee1089630b80ed0e0a08942ee41cf816602c402d80571e023dfc7d28f3f01da073c2fd908f0c2e471a7ebc0b501460f4c21b84949f7f138c39e4faba0320b1c0a180fd00ae0154271815b0e793d0e2838fbe9e8301ec10085da9e7f030c0464f37802e002426f91789e5713a40f94f158e2e16fa782c59b1d7522761258236858f0b1c78a83d300b601547998eaf20fa42b4223c3d720f50b1e02d8059058e135c27084df113a111c73e8859077a40a2223c2c709ae138426f83d3002e00241d48447113a0bd402c8055093e12b435387190b7e21343da837f1d66409411d8ff6913b2144431886f108a12842df837f0bcf179c25542c79e2a0f4c05a80a3092a10cc163844780b6015473b8f4107ae3ce2163c3d31e2a02d40518495113a4054216843709d21394219841b058e015c02a915f1e6e04ec2238773096e3a041eb8f84888f016c02c805700aa012c75b8f8720523f5c78290af1f5606b4064844701e2401a78ac2c709da016c79d8f2b1e7e457c7a190190d8242d47eb85071e293d0e2768f3f22be016402b8f4307b240c47c782f5096e3ff411d879ea2bf02c4051819302a607ca79fc0130012146c27184df02a6047a795c05b1e563cfc7a04f3b80b63cec83e83d92109405e32a9016a1730f5c8554f4380ae01547468ebf1d02141c25b88648cab0f6486342c787a60b1c7a1915f0caa0f641eb91a32152144c8524655858e3d0c8af865500b60f4c85a83db2346427232ad15f00ae016c7c38f43058e42e428b8fd70282032402c902920fa195490586352389482e02b805b1f0e145c7eb819f028203242f9862d03a142e602d90b8a38b0bd47fc40038356000a8afcf43058e016c02a915f1d6e01541e98ebf07aa3acc8d1c017001212cc8bcc4e10751195e3188656a2bf3d0c2898e28a15b005c004843309660ea275dc0b301460baa737cebb084239ba7a1cf430caa3d2e44083bd10c93d1e2df87110d4212c27a1c655058e1b0402d80551d6e41f478ac2f51e2a3fe2360c05b00b240a2163c05b1e823d3479583d707a61b041638f3f87b23d1a78ac23b0f451b061e98f2b07b23d2c7a3805700aa145c78a8f1d02b605043604f3d8b7e177c3874f2b80aa39da752c1c502b5195602a85050caa39dc2828ea50caa3cac32a8f3b80aa3aba795c05505ea3a52752c6551e56405a44dc89b1d493cde009800909d2047a795c0b501460f4c32a8f2b0936167c7df805900aa3a8c755823922bd3cae7df80551d7d19567df849d0ca93c4e28e852c8cab19548bc8fbf07a602d405180591e26126c81882f51ffa08ec3da4f139e2619548bc8fbf1e553cb6852864121593cae02c82f50f6a3c9e793823b047e40c42cf90109e4f3f8c7fe823d0b3e3fba789cf131e43016c85d4f1387ae42ac1e980b501463efc78b90c68cab3efc1e980b50146195478983d71e923cec78bc43309293c4e32a805b1e8519567df83d3016a028c02d86551e7e))) (q (q (ReplayFast.packedGroup 6 0xe142de87270e121eac34e86d3085209cc30a50b9817602a485c50fb8da6185285cc2e51e5542be29e85390a9a0ea2856c041012d424e15c8286a12308e41a6508f81b6025a846c6a70961420e195834c9e57113c79550558b7e1c4436886a1095212aa822c44f0825406e1c28104a0334824258501786e6115c209403d87de00f41fb50158942127c6dd500789423eca7fbc323063a06ec0bf4fd98b8a3f5e28f8fd5a21e14ba7e6c0a51f993f468b5850a9f9b05fc054802108313f2637386d30fe13f1e067883e9013033c4044fc381c201c27e0c48501793eee0b291e083ab075405e4fb38b8a148479e4fab895e3e9635386d69127116c1578fa48d831b042d485ab0ac6213c26546c18e42224c35a86c09f4b09ac011841890d721ac3d84f89837203e40bf4f7f86ee14f27bbc0e5093518c619d86309ee305fc18f4f598a3a4a2a7a7c6e50dea16427a5c0e705d53d0e11483069e8312848f0912f09553cfe33f834c9e77481c3884f37a49e3aba796c4791e57116c2d246338c660582790d21d18e13c6e16e828c9e3345ac2884f17a3fa486a783c6eb0dce158a782c2050a793c061c191209ddb11942d24ed5a3fa12aa735c3990a7938a6241854d07320fca550c1b10179224e2e2920091230e0c9204767819e1d9a416c0cf105918c631885d68fd306c40fb47ab8b8a147c9004629818618a239ac05124ad1cce0de91c88c83038c32045fb88ca17ea163c1b1058d1cc685c90ba8e570a9c9294299818e46ea126c299049918360a1860c8e3b009c38e43bb80920eea38ac0cb1cd51bee06086fa8e0b00fc8d546c18b66132a230c4610d270abc05e468188de142233ed1e721ad195637a8592854b0a9411a464186b607da101c203046518d62cb8f4f0b7d18ce09b91ad02c518c622d82af0aca162a316c9bb064a274230fc32513a5185e841908d0ab6411230ac385247912f624f84bc8c27039c071851a8bf70f643d545ef81be0baa2edc32304fe44722bccec50caa42ea287c38507062a8225ccdb1070a35f2239c7bb0b2511b606a91cc888f261c4c8838513110eee13f85350773081411143b7837a484a1bcc0e107da01ba18bc4050acd0b1e0c5929d02fd08b612c8286845707f411682150c6218ca0e8c07901e206948ac41058a3a2102067c0b50146015c1e98105019e07441eb83d91f0a3e3c78b80cf020a0b1c02b81d100aa03f4115815b1eb6050c7df422b83a2015c1ec85191f1d074602b80551d0106260c48096820f04ac30a914d020d056625084aa81a712840694129a45a1442069c6a10955033e08283d3019e0f5c1ec80d302523cdc852412981a60b1c067813f020a015407e80570252056c25c851307a604141eb8f37215104a628c80d3820a034c1e980cf07ae0b1c09f83d902b203f402b80550eb2056c09490a503a20164818835b20d208f43da41d18162028c00b800903ee073c1bc412987a60f5c05a80a3092a01640e7843306ae409484883010fdd034e0828f4b07a602d405181d1092a106c08280cf058e04fc1ec8059009616fc38c86cb01a642e481b8f1b088e4304787844506da04a428840d3816a028c1e981d10936163416380cf027e04141ec83d700b2167c06991d1204a3cb418b82910896150c2f686810af1034e08280cf0b7e1c6436583d3016a028c0e884950836126c163813f07b203f405880590096111c11584d90a06034c1db84b7077240d478681290a1d08ae02c805700aa187c793874302b6071428841d1820a033c1ec83d7214a0164818901707a602d405880d3096e43142df85030e321364365861f1ffa08ec28487a281a70b1c067813f020a0f6407e805700aa21943a885bf02b61c640e286cb0a21033e163810501fa015c02a822b01a6056c06783bb0ead033e1158055058e03f402b80d302b61cc474680591d46056408283d308da0c0475881d1019e3b120e8c055058e03f402b815b1d1a04141e98ebf07aa1ccc7598f370ea9033e0cf805900aa3a8c05a80a30096473c7558291019e027c31681d1093619042c68f1883a314140e8446d8e62067c02a80591d4603b41e980b30146012c382861508da459406880c3019e3afc7388eab088e3acc1b480351e823b14753859f05020ba2236c05900aa3a8c148829d053e3aac7588ec706aa2244782901681a701542ed8ebf020a034c1e983d51e6e3aca069c159020a176c80b85fb058e03b411580551d7e10fc06980b5016602c4051804b03ee17bc2398eb108da0d141878613013e454c8ae84b71c5205ac88581751d05184e02a85db1d7e06b43f445fb80b2015475180b305220a7c75590fb1d8d11ce02a80b10146034c0fb85ef00b23a8c025829d060206ac8b2846d88e611b40e788468bdf01dc03c8e7103123a0a069c05900aa3a8c025835b06ae3aac758829101a60c040d5873522c9176e1158159020a0f4c2f785fb0616176a2fdc105014608ac2f783d3016a3b522fbc6cb0cf917be02a85171d8612dc3a881e30ee508ae02a8105058e0f4c09d813d1d1a08ac75983d51d7e14642edc0b50162028c795849484570154163813d1d1a04ec1e980b10146005c004822b112607ca115c3d31e6d0566163805502b208ac09f8eae8457015c7bc4129805e01dc076819f1e7e030c2fd85f70c2e1774300822b0251056602a81591d5d) (ReplayFast.packedGroup 6 0xca439086b5259e059488e8a93a6220bea35dc6bb122b446419d8171063a239c132820505f6061c8b2836291cf02ec15786c88d77158435d88e7122a3594669846f15322b7a48ac91516722d742378a9914bd24564788ca926022a6a478c5c7246d239e2dc8df3173633bc2e391808d7715842e286bb11ce16e44788b5523023282478c46f11e22cc454c8a5691e311bc98788f126022a4a473c6bb0b8a15842dc84e711ce24545a8918119392456273846f122a2cb45298a99859618d248ad20f122a4c04547491588de1714478c5b925f5239e35d856111e2239c5958a51059616fc38b85e50b2615cc5ad48e787fa11bc9518b2f07fa11bc95189151ffe239a48ac1cb1e3123c62b086bb11e2171491b8a8d0586479437b85930ae6329a478c3fd0ac21aec43588f126022a62478c46f0ac217142dc92ee8d7717142b085b90d7633548c08b828d7717142b085b909ce1aec6a690db07fa1c8435a90d71b151aee2e285610b721aec5af918119551aee2b083fd0d763ffc4788b3b0396497c5bb46bb977a158435d89151fff044417d911d02ca356e8f286b9259d1aee2b085958b8a48da2b0c4e70ac2165488c81651c0a380c6f28d6f1ffe0ff435d86e90f6238022cac56109ce4b2c7028b8f1b4633842de82c506521b3439086770d6a3ffc0b29083063d15862b08df50ac2356c88c833b15c605c418e8d67170a37dc161846f0b2a0d8c151916585d202a42c586c98a06175a2cac1c50a221b242f285950ae637c26adc5c50ac2139c6b38b851b3237dc66b846f0b7a4bba2b0c5611ab644640b28e151afe11bc95b8ddaa2bf1bf42844d5b8b8e139c70a8db5173a35fc67885bd08de4ab41948d5b12ba044417d820b21db43c491090e29ab716f48b2456189ce356c98491190676059418e824921da15846a7893517b612846ae92af09de4a122b0c33b063a092488c816526120ff42378561254636322b0c3fd09424b3c35c86bb0d5e1ba43d885610ae2175c276895b181644946ec50ed9b020ff48768db7109e4b3a876c5630a42384a6adc4e721da2dc48768d5b0b8e139c8af8cbd127e353c162832902220ff417d911d02ca1b04124831d06560d3487886770b564c1e35b90dea2bf43b46ad85c709ce32f46a782c507fa11bc65e8ad105ce4c1c8af520f858a0b0c54750ed9ab643b49868b3d16c223cc237811105f6298c88e82cb241d4c3687685bd1ab6171c9868cad126a0b1419481110b9a0bec329820b21e24884377530d88de4c3448b811105f62a7c88e82c3241f0594967920f0d754c3623785bd0b8e4bbe16292faa1db356c8768b6107fa11bc9518b78a1db43b456185bd0b8e11bc8b28a9ea1db16f42e3915f195a0ff423792a31995356e2738db70b8e36045cf8cf3261a2bf25dec4a10b7a356c5de8a9d15b20ca48764d5b8b8e32ac97b8d5a977b12842e383fd261a2ef466484ef25dd4c3615f930ca62303f42e1530f858a0b0c549530d8b7a4bfe194872121e21ad419592ff259d4c2e2a691928d871b0c262530986161992983ce43260639128afc3290396457c2e6519380364b1c90191930a714c1622c8414a32705cc8c95303889e1052980c46f058618d297fc165063d3eee1fd8fbaa5fb3664658923716c94bee19492108df30b1437c52f98d6a131a97bc32909de072c94852f582324bce11082faa5e332fc1948b72969b11bc5a652efa50a435a976c6b90d46056237ec6cb0df94bae25184ef22494ba61bb8158a5cf1eb429b52e587fa1ec2971c2c50b254b8625091daa5bf0b141618a949e0b0c8c18f82ad1e094b761bf9120a58f1534963518b8b0611f42d0464383fe1774321918aa5b7081495242758d321b94366842704ea158a96cc4a125b14b5e1bf846925ad4b661bf846907fa4b5e25584250d371a6c35252d582ca0662969d1fd02b14b4625084c69fff35bc7ff8de521be380a967c4a121bd3c167828265259b003c01183a8a58b1a8436685c70b5e171496284aaa597171c2e28de2a59332441bf8ca0a58f447429c52c59aca0dfc69052c38b8e17146ca52c18586484295fc2c304f14af615f834c9fff37942508da29f6b3ed47ff85071ff94aee24f91528e97033c3a552b9a18e3f7428390ca8037020400d9256a56f443427786c2a56b14842b9855ea13311bc84243218102020c1904fcf9f9e425c2839098a56702ec05482e8a5630cec1b052afa1be44346ae52ad9c2a0b145ce52ab8b8e17146fa50ed89de43b2954c5c70b8a334a953c2cb177d4a96151826488270dc420952a389de1b0c86b529f88de11a46914b4d88d22d3294ec3fd1af94a2e0f283628797117c1e541c383860c7a8e8c5c723a14a1635c86af224949be1b884168c6318c48dd51658652459292bc323063e0ab4132525388d21422927c0b902fd3c167828264a45b128c5b145e38bc616fa914c57105721692905c7c90fe1482624f920187061fd43e4c7c90dad47ee25090b9893e370a79fd0b908291afe79f86bea3c30e148a951c5889e47128e8c4a122a5473e1c29206a39b083c87351c986521c9a8e2c4870829470e12491e2a3770cec18e51ab893e177a846d08d0dad468e36c870ea32b14748735179a32a169a8b2c1cb0251457e33f8666a2a716f4937514f86560c728a6c5bb0b8144be23285710b491eae020809c8853)) (q (ReplayFast.packedGroup 6 0x4c240b2817512aa37b42508c071566374a31cc01b172638346fe85bd19d218e435386bd16a637b46e98b57a436443407e8165223a0bea5a9c175223a374c487c2fb01fa486a360cfa502b11abe2748bd88cfb49ac10582fb01fa49d2254cfc921b5109e213911902e205d419d831d01a608140c682fa885316ec2e28de2884f483c21384a909d210a433e92cb0b764794384832916ae2e2a33ed14f19b910a67018de5171e33842148d6e8bcf16fc38884c98da21a8493f910f095912a62138da31b3e147c5b391cd1591109e90784e9084e132408882fb041644740b284a916a64aac33e85e688530ca4214467d921e16ec277910d1be61af41c2872706522d822f3cdf50d82359a254d25f0b7e1c4436886a1244212a4255838519563282264c4c920aa16ec95585e7094219f40e5890f09de142c94886c706521abc8928b12921f35746b68dda8cfb24d46b6895c8bcf2e146e18d670652356a264d25f250a059426491e9193e35b466344c9997e328424f85bf070a179a213d20f09d216ec961890f02220bec88e81650cfa109c95791810b7e13245b144279b322dc46da84271a9d19f665e8caf196232e464e83fd0cf9243e961890f255a4abc96185bf23021c643658ceea55f46045b252ad927e36346cc92f716e1243e65e8caf1962243c5db84a309de16fc89286ab0e1d4156942816516a716ec91080fd05f6082c82a8385255a171c8f4918116a54ab65aa8d65254717148c05285a23a0bec07e9220a4bf335c6788d6d195948fe18682f8a44316fc38886a1243612b42d784a125e2411a90fc30d05ed483e0ba911d23e70bdc17d81110619472648a923ca3874a2c05e51999f4a18528c9cfa5247945968f98424885317142144473859611cc93f4b5796f62d5c6b68b66a29f33346b68ca2a25b1474381442987fa10a2887c0fd230504a623781288d8713bc36150fb8596164a876c13f1ee5436e28f855ea19f171488787f0a107171c2e28b809fff46642cb456186520b14155856106991eee3dd85969fb3171c2e28de89f830b2c5cd4f418a4215cc782c2290a8d3b5622c850288ef11dc7e0484f909e15725decbbd095d37ce97692d09bc743ec3844d8f841e21e26b6c3fd070a05647a086a502ca1ba48e183229ab70e1495d4d4d870a47426a3cbe31272049c6c24cef91ca2d8c0e58cd389de142a5dec6a50daa1fc2559c4ef250a443248ac6b50d9d23c62dd8fd890f30e140ac8fa50a651b062e285bd070a185436b86d50d4e1c2c255849f25e11afe1c2920a8d7708a4808469d855e099200dc4dd003518e62e291c8803713a400d45618bca19ea264d12d221909d605c84948037158427386bb02e2063417d820b0436034c00d92cb0992378c6cf8b8b19ba2b9c2de832904e9132627385610d7605c40c682fb0436034c00d92cb02ca13245b38d8f1a8e32cc56483fd06520afc6d186c10b7209248a790f08993139c2b086bb02e2063417d821b01a6006c96585bd09922dec66683290b823792264c4e70d7605942648b571ab62e3a264c5bd099235bc8c08ca2899316f496786bd0e4e0ca46ad8ce081a70cec18e88e704c9006e2b084e70d76063417d820b0036034c9618d9519722db45668329057e36d42dc90ec81a7006c2b085bd01a621e45c08cd3065237d42df871126164b12069c01b099212842b08b5d173a2ef42a685bf01a62d2a264c4e70ac2006c2e386bb031a0bec10584c90c7232a2264c561003612842648cf1177a15342df8c9901a71c441bf80d28993171c2de856109ce1aec0c682fb041623c41948afb04eb0afc876401b8ac2139c2e2801b25fa09d42738b5107fa1aec0b284c90a9a2d0423492b716c5132627387c523261f7486042758b8a139c35d818d05f6082c13a8d4f193a2acc2dc8329057e173487886530656487c13c427589ce1aec0b28427197a16e41fe85c5099215342df8cb7191a1c44290846904e9132640786bb02ca464c6468469256e32ba213c3fd0b8a0ca43608249063a0cac21385b90b562b4486f82bf0d7d109e19486cd0e421c9c87886770d6a1a74138923f0992141c213401b8b7a171448a801b19de359c8c08b5499df15846778b851a9a15342df8b450e220dfc350912116e5353629b837716e6334624f8ed48037158448a8cd7003615342df92c90e221a848908cbe8037139c35d818d05f605cc00d881721de464c29b8c9106de334465f83bd217533be1948cef0a9a16f436687110d1e16fc6928df106fe11a48678dc299df0ca42de86cd0e2214dc1bb9153093e16fc6e149158b8a158427386bb031a0bec1058165122a33bc31c8b610b7e1c4435b910d16a533be2b084e70d7605946568cab8b7e1c4435b910d193d2ef629b83771da918e62de83290d9a18e438885bf158635f45ed8a9b857e434a48ac56109ce1aec0b289150ac2139c35d8165259e1ae43898a9b0a9a464c2df87d895374b646ad8b4e922b17142de92cf0d7a1c9c35c871325b20ca448a854d232616fc41449158b7e326a35dd2c71e09158648a86bb2596158454d8b8b246e337254dc6bb259615842738a9b16ce48dc6594a9b8d764b2c2b08a9b16f648dc6664a9b8d764b2c2b08a9b16ae48dc6514a9b87fa158435d92cb15362ef44358b88977b4b2c2dc92df25fe0ff44358cda953716e46b68b8d19be) (ReplayFast.packedGroup 6 0x82c34282c9a0e20c3215dc531048a090c1b4802d05760b247e28ff290e30bbc19683028eeb033c41a85b50abe153443f8775110216fc388857110aa15f444248478b6a157c42385710eea0b7c44080cf106a153443f851d0afa221442a86db2365215636886e5243a1f2e3e590da908f1dd42da80cf106a47c424180cf106a16d42af854d10fe211c3ba88810a3a028c004810521ce0e1410588551f4e139c04b47cb8416092414347759102033c41a85b50abe153443f851d239a1f2a2afd185019e20d444085b50146002437290fb0eea0b7c432916d0ae215f442388850a42157c2ae824907fa0a2443884dd012d1dd62da86d1019e20d444080b500b6016402a80170f964a1c43f8e29108e38e43ba84dd10e2104481783fd110a4d3e2be8566a1f722042df87170dbe16d487d85710afa221429091b39c72151a87dc5b5110216fc38b863d00b2168c15c87e723660c34869820b20e31dd4443c11105f5219616f85a28eab049c7b445b59112221c83885710b7e1c5c2f285b521f620622dac887110241c42df870f0cb61c5c2f286df0ae21f9c71c85470b6a0c0c195875506be0ae42c94755a0e222042df87170dbe15c471c85470e1e196c3f385b5060e2194185875490cb1f9c0938864a0e322248388887016a02c444085bf0e2e1c3c36f865b0fce38e49a88573110a4d3c18182ef0ffa0cec88c86c90bae134c2b3534f910e15cc44280b501624d3a9a9c4cd0acd4d4671c87e7110202d405885470b6a14841818885269f0cac2b386c9099a175a838c8871032220405180b305d60b2c02c90110596016c830854320e14d361bb83f0a46716fc16592328e67114c39948938aca224a7e2c04f1f8913de02784f6a69716ec36650198b9216f41929018a4d316ec93442d785ba0b5c05e5349808e447c08f46738ce615ea9a3ca9914e5472e8e585d6a68b174c28d48998b0622629a1c4e3135d4d0619f833d01794cfe0f78362a67b3ccc757813f1ef14cee146828b05ae09aa78dc0911e354ce699482e88e631cc47625337a10e12dc83e40d581aa026299ac3970a6d4bfe3ee92fea667113c24a4219843214e2998c02502e60c7a989d0011d8a08ec81b4e8b85160a3416c826a9ceb160499485a49ae3092c13c48a191423a2c6b88e74a61709bc1a65051840a414297fd2f125fd42be821905704e23be281dc53d008e40ea042c085262540ee98590ae9db33b6481d8eef04e63fba773c1c503313b6676c826f04ee3b9a76cced904e23f9a997c0a1015a0b92996c0a301660b92995c2a304cd4c8e05d9322a6530a8c1548568a64f0a8c131532585ea422213ac0a504e9455605b9154a64702a41725321840a09a298fc357063d4c761939046a63706e407c8132a63312542d253178376198a710cec31c4240d2910cdc32442376a98ad02d1d7a08f4832531386e20092988c3711e561042986c41726170dc429e52ff8ace435497ec00f004642ba828c0bb04c53c767ad8f1d20a239da97dcac9045236727d3c2df05193d6e79c8e8102863d6a79cc13d027e3a320a4cfd3204a3acc82e8f3902923e9a97cc2df050e0d8c156826aa1c70afc2de90e2a57b0ca495e52f79d5e415c11e901c800b3f74762906f1f2a001481b52f18ace15b410290d4a17332ac85c8d98a5db3cac20a4f7d8b4e4bb42d14f359efa3cd2977d0ef021a0be27efc6e30abd3a6e1348e91a1aa159a342ce9b1d221a147ef500785de16e480350d58ada16041314fb3821a0092021c04321a93aa62dc8fb29d373a6c75452ed88aa125296fc45309294b460678796845f0a7c11752cb88d2144274dc23f04723a6a441c32d064a220a0b7c16f03314b1e10f828ca01b31b411b8bfa9efb40347be52c5a0ea415c1a48fcaa01b04fc7584ea9a01a1a1475452c3893e315295dc0a9017207e20eac1df03a94abe762871d1e1d46ce3d187e70f12220219bc33723654ab6004801700aa016c1d783f0a29f12848a752a3a44e056a01ec3f7007a456a3f6c51f0fd94a462ab90888f83033c3e051c9a392437a801cc0f1bb6049c4ae4ffb9fce3fec2ad9002a50b0dbc1e6525f88fe124491d522d8a3e1572910c3fd1ab93cee79d85bea41f128424f8dc095a7127c56951ab824e3de28c9c4a1093e32fa7e4c3851f9146068c98158a29f4be43905055a29648720b8c34302e20c7a7e4c3831a0533be1c28cee9be748746764de389c6006a6b6c4fb0bad356e24f86be99df0e0c67c4cdd894248b2655c4a1094636325c3c2bf15b92d5e8938364956705d418f4a9389da175a31cc0490756185601182228037139c00d45958416490a213d1ab0d9d034e1c2908d0c29006e00d84270c7216546cd801b1566446419d817502e20c746ef80d3040a2a4a559c01b170e37ec2e2923719b1165631c84270036165488c817502e22acc19d831d01a6081417d80fd23fa2d4e256921b094236ea559c01b084e165488c81751b22059431c91e91b09165631c842700362acc2ca801b0b7e1c4435086b716a62df45ab8b7496a705d488e890f16e9165631c801b084e2acc2dc801b0b2a33945a98fd923012d4e8fe8175223a243c6e745958b2a006c5a98ccf23ca1ae4549911d02ca4b3c2748ca496a705d488e8cc305f603f478b4ab396d2369c2dc92a3196918e6213801b1b56006c6fe86392232)))) (q (q (q (ReplayFast.packedGroup 6 0x49c18353e7840e08d4158831ca7cb098410453e3841646529f0c11102c54f7e2e482ef0e054f7637b86dd1e094f6e0a08e70a7b314742db5263873214fa4c0d26313060c944c0526386520c9c4da4f819d9a3e02287c50f24c62aea9ebc00f003e047a931d2630a1e0dfc555450f8a1e498a04dc0d70135106626d841908754f5618582f6a7a7153429c53d181be445c90a878ca79f19b41f893cd889e1042394c41d0e510f0e14e823b07854f2e12592b4977b0e145de53c99e1e431c85582991d894f1e18581ed1fd51b862af86e11e094f1610f853ca78703dc0bf53c1807e423a7dbc0f7036205fa7d8c0d71f5f00fc04b4e8984920a22743c1f51f953a167428e871d1208ec7db4e87847e08e47434e859f623a1411e8fae801b007c0068222a77f00ec03953bd84b20a2a9ddc46f0b2148a61148f052452090a7f4c1191fd146262df82cb231146be16f85a68b0316048d750e78b5a439a752c0fd1d494ee62df81450c3a1c629dbc0450076057a7f4c21d05f53ba60f5851a9db72e7c5c7846f16c109be7f48ef11db609bc7744ed5837a3b529dac2df06bd4ece9c983db1d6d4ec62088566a75f072c285516587fa4594804510581ce44129d6d3571f954eae25982faa753043490253a7873a12d29d2c5710ad14e8e13092e6a4a340dc1808f949f7709649288fbb06451e0e24f8782a7430ca49a5525184b215b2203c4070ad9453e2e385bd229d3f7e2b985211fbd0ad615a9250a73f0364020809909d245ca8cdc4c123353fa67f4903d04e63fc27f4c27704e23fa28dec0d123790cce21d84db06654e76267817ea7330a8c9cc478d85461e3224bc49709c2126a9cdc1a324b11a3618f826a825b04b4346836ca2df110c150916e878b150c1e251b187aa46c22f5c3250bd5476606591d8a73309fc17443c3819a0f0a9cbc45f07a110060df813886d710f41b58400889300441e5422f889208ba9cac05501be02f203ac3ed00e9116e22d856509a21052209c42b08254e4e9c98eb307b242929c9c3d507ae3afa9c6c5c527194e46022811ea71f08fc800538d8b8e172463444b9897238229c5c049075d49ce0609272825f04bc07d5389840e450c145538782f20c7a9c2c32303760c72772c1db0a351c9628c87249ce73bc47728e72a70706f426781809e4b228c4b981cb12cd39e67988e79047a3c929c0d3290b02168a9bfc32913093ad61ec83d51d6949c63ee83a6a4c310bc2669350a2570c94177832d24c12186237851090570c9c12582c50bd5201e2df912b046d01fe91c88070b8e02ac050807f010220ac0fc83250332139c07e88610b7a49c2427c3fd109e131280cc38520313f7e6b8824b1fbe192a9bed177046d02b605680ab003a0d1291cc08324714dee9bc825506394de6012817b063d08b612c822d26ef0a2c9bac0d9012d4dce2e29046a6e30bdc17c804526bd4dbe88b8364a6db25442378934a6d7033434353698bea0b52370c5e90dc14d9e8f8801aa6cb0c4426351c385ae470a9b1d14b0a5910d621a91d6a6c3123c2d3535f84b20984111520d85660a942d151a98362446243fc57310fe1ec2849c325065a08dc1a6824921253f9619685c9064a43c23aec51f230a1b443ae852e9ebb0cec1af4d71864e35c274bc00f235139fe2ab90a6913700fc04e468f86520d320e1c1bd03850f761ee868f02b1157e114855e8caf2cdc675824b183d0b3e167889b1d2d0b3e167823d04763fc2167cfe5047e404a147c1a5033a06a47ae4053809a013c0298e7e8427032c14781ff005609bc11f82cf0cae084a304c4ef09390e2626b84e302fd03561b584010c120e2201bc03701a94396020920c8feb43943fa5009894640229aec0c100d10abe157826aa18708a443850b188a20f3a2f5c237065a17aa817d02f2162150c861425184020942772c23d1dc94d6e17a8364a3b300ac8ec5359847a3d9a9abceaf02823de23d1c7a31d294d567b981411d554d4622c85769ea706847a951d9847e01928e6c02700cd46ce05280b9092d104e2278412875700341d541c1838204da8b6c93521f735740938bda875700841d5408d8062023245cca311172072c4ed4457935225cc1148a3080df04dc09a80a5001a01ba1b9c45706e60f42310c44d0c4122c64e981cb116141c622684430a1104ae0278051060d001e183812b009e001a7a7c14b1e5703d409a42b3856608d271cc1bf026d0b4606582d100d12226012810b05f1221608b84b482570c0c18381ab0255220622c841090ff10742c84847a3b2151241acf2b0afe159a3e5c51f0daa1ba43e5852e90333d3c2ae46f18092021234dc6f10d36448207cc057063e03e4012460584be094c00d417d836205f21e1c04d0c090db6222836d0785099e2b382668ffb15f42d147e78afa15a22a5c2290a951a3e350868e8f4705047b04775a03a0c0483a473b89da142a342d12106121442252c0ed094a12ea2dac0cf105d157e177830286130ddc23283f085930f5c85342bb8f46222444088470b7e1c5c31e82bb05721f9c869820b05920bda15dc7750b6a211c2df870f0cb620643f38e3910e21ff415d832b0bae1694399831e8577220442388190b7e1c3c32d87e71c721c5c36f80cf106a16d42af854d10fe14742a4854708961c4431e86d10e76016402a804b06060c2417982f10576) (ReplayFast.packedGroup 6 0x21a42df87170bca0c24433940100b601541fb83f10a6a221a184c05b00aa04141848634839f1dcc3bc86650b7e1c4424f875b039e16f475d805b00b2015c83090111c923dcc17f87030a821dfa3adc44d039e1d6c16587848ef3073c35dc665112e1dac05980a300b21ed417586ba8ed7227c22682cb0f69073e3b58897101e1dac02d805700aa212424183f106ee1de40e7815a8ef303f47a3476b901e016c02a876b1c52120c3c38779269a0412407c41b094e016c02b80550d0a122c0fd815b01fa203c1fa83771e8e1e1a407c54d0f0e1ca43bc468580b601541fb854d255919963af866500aa015c0f191408ccb199402b805502b603f434287e10e93015402b811702b51a163f1921b0d4e1c642df87ee8ccb1f8c0e282bb0fde016c02a85bf0e221c6435086cb19a61f9426c86850fc107e60fc86650e921d3439ec4e70e791e4e08d82f88e93203c05880a30e921e4a407c05500ae05840f18eb9022e1dbc332c1f90cca203c3ac48158d4a1474944480f85f204443c3466583f2199440787508ccb3ae407e8f170cca1dca407c5bf093e1c4435084ad01fa0be2404c5c7208d1dd63ba8f7883f3202405880a3027607c427181f89017082c42c87c5232a087c42b480980ae01549d6479380ae01540b0474983ee044475c4737822e3ae228bd35f063913d624585a4889b20a427a82bb101211344138823016a02c405180090a2e153440e8737101e139426c84e7102a140c4058817012e1824277810508463c3239bc809089a209c2df87110a2e153440e86a100b601548e7880b0906136c1f892e9102d145e40488230b7e1c44350805b00aa0fd41bb8105103a0e744079121102913d6404844d104e208c02a848b27fa153440e851d1052016c1f88377108111363c984f50166163405182eb089a016402a8e2089eb20a440a85bf0e1e1aac38886a1089a202427a84f9102e145c26f880e8a2f128c02d805700aa49d489084bb01fa0ddc1f8851702b63ce43a444f5889a0aec41488150b7e1c64365868110161c44350805700aa13944079279093e49d47528fd0889b20a441191d70ae6209422682bb0ae213d22bac5431f0d13d605a801709c2159c26b8410889b475c2b988250aea11342b885bf0e221a8498b813b102a13bc27a8817207216fc38c86cb0e6e012c405886108de455c31a5317902a13bc40b84d924f320540588505014607e43a4805700aa203c7ad921aa3af20542df87170bca49e48eb82baa4f34eec277880b09b6205a8ebc05b101220542df87170bca1c4435080550b2211941f8837709be4484407519b847e3a8a836c17523fd3b062dd8f588bf70c9c4cc42c98bf63b0416490b69d7301548364eb5864e26122fdc5fb1d6a3ae2836c05702bd15762b9855d0b21419619692790abd2a863f883b1245902060408aa0a0bb066400d86629b3b37840ac8d9c9f4314dc9af4e0ba15642ec1ea90c69bd737ac7b94cd599aa337c2778cc89bd7418482e906d20ca41a47d0841d233504b625b812c9aeb382c6f58da9259e35d28d8c2bf05962e7a7cdc5bb0b7a36aa068c0c701a23b5a7c5c2cb058a25827c0c4a31961163e845858f20ad3b3e6088cf3065a3222348c0c5005e1a42766cecd1f023b3c2118f8a851f04840cf828f035a3e6a825c9f711ce281203dc07b00fa412a859c43f088610f48594f9995fa298c1628a9e909f14842b9884e9eaf46fc1f84f538872475a7a8c0b9082106e624885a4834f095c2b441a5834e06940cf81ab1f31069e0dc819d034e3d5a0dccf531ea101a603481b900523b22344c2590511023e8d88689011d11860418460856b0d7c1b281e90569157620e855ca293013c0288f68837f06fc0d9836122a91a4607791488937066426e931687ff039c24d436d87fe1a441b652e78a9a4b9a846c385211a1fe2104c2570411192625184ef0c91504e29c941187321552a07c14d03e9433e2dd90ce81bb037430352cb93d24b2c4fd540d8a423c12a05c97d05962922a04c67102b54b9e10c92e6a7fb016c1fb8808a51f07fc0fe900a9e7703049474723883e10f4391407581c201d2519cf3b1465431645589cd039627aa85fd0bf218a3c3476193b3883e49ca9aec4a309de08928b2c4ef08d245928e6c4ef08de4592349c0e527f9111605b869287ff11141ff436b883a0daa774c48d1dd146c621f91b0a27b0a0c89e4fb7818247327d8c2df050d06e6013935c832306447d84187830e3eda0c2c1b9030910d606d843491cf16f42e047cd8b7a1f320e8c04f03a11a4e19e88e6845f0144117445f8ace15b422f8692a73f035c8eb418981ae062276ac4d31da94e76142939e837b06f407b818d27394e4e9c993b32139501e8c185329e7722ec0e589dc8e530e1479d46bd8b72128439391d10d7a1ca4262540586963c62a01c5ed09ea1802a00c4650b2d3e9628e87831f4a1fe29b0c32d226518ae11485488c1f049c9dc450985c615349b044a5893e16fc7e887110e1e1c6435086ab0d96486c89084bb094a142401a819f027a040c068860f0c550246035809101d146461fc919107ed44ce1779132a3f316f48fc53ff8a3a3c129fec45505694fee7d2852ca7f30c94823502b845240aa9d9d3b321694fde8b093f5840e0c729f9c0bd27e3161c2b353ef8b7616f468553ed8732480a9f5c22927d3)) (q (ReplayFast.packedGroup 6 0x22e39d864481130cac18d8ee7069d016e018827303fe022c2ff824c80b312dc0474057801204647d9405587ae408a00bc5af24e9005624f91f880270c2c18c40098012005c3da80130576119402b8055002a01643a18161038a3c6202cc2bb00ae01549ab8f18802b0aec00a84d90f4218243cf4015802a16fc38c86cb0e221a8415d830b0e86015c02a879d0f3e1a5c288921b02863a02009c0090f6a005c2328013091609f43d785bf0e2e17942c887a70d2e0222025c3fd10d5005e0048013002e016c02a83f100961e741bb8cd10f3d012e1bb839d0f4a16fc38886d11e261e9a00bc0090f69004e968800980123f1c0098009019e1f7c067804b105d004e00b8009002a015c02a801300b216fc4168711093e1a8425680fd0616057a02cc0090b69005e00991350029004e3a580098c22005c39e8611002e1d14009800903ce0aec2df870f0cb61c4435080b50146016c02a874d22420ddc1f883f508ca127430484ed0ea6142c26d85f6802f004c00481e70576005c02587e509ba1d7a025c057024e3de422681f8802f16fc38786ab002a0d1c27784a3224a12943af84e70fc1004e004861103ce0aec05a80b100ae1d643f78127002621ec2818f92802713743c3400990de18443a8800909ce1dca004c1e70576012c00a80b500b2015c02a8017001213a42088863108a21442df85c30e221c6407e8f5b0d421b2c99e81c502b20d6c288841d262900260f386110162028c02b8055002600240f9811f1e39012e30881e70162028c26e87e30cca07cc0254685899e0c7a332c0b10146015c02a84dd03e64eb2308c01506163ae407e805500ae05840e2873703ce0aec308885f10de486c35086c519a6144443d846509b61a144268861113d184600a830b00aa015c0b081e70576071400a805b00b2015c02a92f720fa40747bc835920ea3f4418084b70fc517de2cc84988be703f494a45f1893e4f7a2bac1271d99012e226804a86630bbc113833106050c268ba91f683cf079c271875e83cf00540f3830b06123efa285c0150bae0cac19d87570abe1d1a025c05900ae015478e82f51d0a4d5402587a2889b005402b805506b60d5476e8f1d05ea3c4421fce8106023ac2184c30903cd07e602b805503f23a02184c01509c6016402b80550ee6049c7408f6703f23c441ad82f51e39079e0f3830900b2225480e41e78612005402b80550026002499e93ad03ce137c08f432f870614749fd8f008613005402b805503da0582175c571205d09f600a80b100aa07b41858632847f43b479741f980b2015c9ac8f72802b005418681f8821302640cc40b386520cb498582368113016c02c80570aea3d9a025c05900aa08fc11c8ea2802b033c044883f019e022400a932d009616fc38886a103f60bec07e8117105a486c417404b8112005406787df0b7e1c5c31e804b0572033c3cb820b21a620e2025c0cf01121e5c02c805526250056067808900961f7c08480cf0f2e11343e080b5016602c400980150b7e1c6c33f92bd06560cb43f9831d063e09941c48645099e140a084c0cf01121e5c025810903f60bec088876683f7087c2a94109819e016402a82cf0416087c41b85bf0e221b4493f87fd1075024e2b992828097024c04480cf107a1f7c226813b0166028c02c80550f2e0bac2df82cb0e221c5c38d864d0c7a179433f8109009615541674109819e20f43cb805b00b2015400b8009075a155c82f906320263ab431a843f04524daa049c089019e20f43ef813b089a02cc051805b00b2015404988370f2e155c17582cb059e418c8098ead0c6a082c21f8229019a1a1c92040938112033c049883c818f171c3844093819e02243ef813b0f2e16fc08b87110e2e1c6c326863d0bca19fc17d804b889a0b2c06787390096082c10f82470f820ca413e92e305564af40638fb7065e17c48b7408983f219940498309041617dc28585b905ea087c04481fb089a1e7442e8e7d2311022605180b305ca04ec067844d00b6016402b8055001238a42a693a7108602643ce87c51ce639e419482bf005e022408486110be6019c73d8e171d320c04878450b8bee024c35d854d0a16217a2fbc0930bee07ec42f45f78bee07ee3a484e709be07ea2fbc009002a0c24111826d0126202a285c05b00aa1ee2184c88701261dbc44380b10146015c02a811702b6137c0fb41cf89de1a02049c093110e073a0f1c5c927f1024e0e784e3039e13a40e7830901260aec2df87190d960444253805700aa056c0e2851108ca1a12049c309089a078c0e7813b019e01542df87110a161ebc15f87d7043e22348e7884b012615062a892ae8a17113416282cb0f16087c3d291cf09d21e6a184c1e30ed6073c2a081e30572073c2538665027607e422681530f6a0afc3ec8309112e08a42fb854d111e016424183e7109a06540c583851dbe3e743488f1e8613016c02c8055002e002416783f707ea087c24183ae83c70c240e7866500ae0154088875b02b6078c3da813b019e016402a850b265a09b444b819504523b8c38e8ea28eb70c240e7886f03c7129c2a081c503c60aec2df87190d96144423285f789d21a122a0c11100ae01540ad43098612073c33280b301460bac285c111089a016c02c805700aa056c0e281e3057641848088f73096e0c0428585f706a10c2643781cf10da) (ReplayFast.packedGroup 6 0x16d435c849f13d627a42e0910d02ca47fa2fbd16b19a5178e27083490a9e27b21a4c4e909c60d222e0c5bf0e2213244f8450d8ac614344f643498b82158c1a4850b8e5233da1a4c3490bc6127c394850a8ac7124c1d385628bc705a49f7808923ca1c2419487290b7e33ec59f871123fe481c836816523d233ba2e0cc951a4e34dc2e084e919f9170669a846f15322aaa2dad37f1399153e4fa850d8e52278a285c5e71a010aee15f8d7082d305a426d82ba889b15f481c42bb82d2153c15d85b5089a4fbc4f6808913c6279c4f8849f0f06147c2e0899e857716d4286850b089a0aec2be855310c9170635382ef0e0d143622693ef0b6a27b4044850d064a2732286c7090d46479428645b589ba05a22bdc51d20a9142e28584db02d1142e0b4850b0a9f13744f2450b874e153c249850b0ac7340c6a181f71a5e11bc73f450b8a1605a439484dd13c5153e26b81688a1b340c3c18d1886930d24645450b82d213744f644c389c627b2226c16909b630b46188c290e52309a15dc2bb13e9112e10287e685773ad415d43c58a421f1a18cc55304f715f49a7842d0b4105a60b4827b054313a44f2427b82d209ec27489f484f705a413d82a1063213a44f4431982d24fbc25084e9133e16fc3888315a7be14744f742a189d226da13dc18b02d1059e01a8166831713a44f64169a7de0c540b4818b04f60c64150831927de0f142258d0f1a1a2f0c177844d0a3e0ff404486eb0e021b9c36a8563252648741248b4104163ec2225c44b1a82147c250838501121fc436785df05de2f32225c4a10d7e406c69c43c5a7de0f14225844d89463412225cbc305de343428e857d27de022438086d5243a154c5518865041e2d021e2c089070a12843948d3d179a14741779362863334c45e4855315564834189c229206d09ee0c5827b1a4a0c64648427d87fa2a8213dc18b27de09f4689827b191909f613e834903160c946a6427d83164fbc64a8d3704f70c9404485c0831730b46188c29070a30ac9698c28830b127c9054169830a4fbc0b48cf91a06309c6808cf519fa128428f831282d306140c58d071a1e344c1fe827b1a19059e0b3816922b109ee4358d10831706140c541a189421afa0c5c18b070a068469281051a3d068625081a10d7e34e20d0c385069d062e68e8d331a6e34d40258d30830b4fbc18a854f04fa06141d3827b034234446858d1305760c944f284e3031a063c0c584931a1211bc8538f911e923c2c7ed838701da0da609e80c3033e45420d0c3c503421ca469e434f8d823c4a0d0c3851e261b5438b86c103410d2664d901b192d09ee616827b185109f69f7827d062b33e46818c2719ea33f467f84a10a3a0c4e2df871127be2f0213ec54f27de022413e8c291a16344c68683130cda411c6868d1113ca138c2498d0908de3eb485b8315209a159486482070a8640ca189cd131a0e0224823851d1a2202244f284e30926342423790bd1f5a130c1898f3c84fb153c1d393ef078a0e147d4827d06d212841c2827b06920d3a1e2cd1d1a6a34dc4f684e31a4e11bc3048d1486d3350c80d8d3a869f27bc27184931a5211bc8534349811214747898ec10d9e022418985de863302249fc42bb8112411a150cd0704fb349480d8d1e84f730c480d8c2e83cf0c94760415f870a3d62067c261063902d604e878f008214f2044c5c5011234e42e280891a82079c68780b5193216bc5e585bf0e221c5c350863d095a03f40678d3305f648141058b4b15362aba067c0fd0163460c8ca408fa21e005a044c1e70b8a02242be87e70ace0f247338e5f0896081c71a829f0a8615ec69e8d171a1a1bb42df868b0e220f14350836922410226044808f019e17549a9408f811e057c2eb831d040e0c7c9269227016109362aa853883ff15543ee41f79a263f2469b41e789b202220afc0b503ce057c64d41e783ce057e0af808f0682022405a85d109b608d42aa91f50ace0b9c1e481f903ee39a471b8e4f04722ab42a18e6083f313643ee41f78aaa439c71b8aab179208a469841e782be023c1a080b50ba208d469e8bcd1a862ac48fa822905960b9c717415f8b8a34fc6a085c5016a32641958aaf0b960b2c2f1408d83ee18ca044c5c70b8a34840468d2303f2079c68d80b5192207fc33c86c702be0ae42d2846501120cac1a4850d0c8902262e389e91cba00242e3808f0b8a34840468d2309ce341c0fc81ff0cf2057c15c85a5016a32442e583410686349400b80fd0ace45a42b480db011107fe2e38713034316fc692415f8b8e1714690808d1a4607e40f380b51922023c2e5834d06560466322815f063d02362c681f90b8e079c68d80b51922171469088331062023c2e58d25023216fc38887170e3619342f2867f23ea2d1416282ab06a60d3494f846708ea068415086030ad217e412486ef011a09ea0fcc5c71a4a171c2e28d210ae215f408c8d2283cf171c27189e88233171c05a8c9125060b2c55340b5801202d408c84f90b8e171469084fb09fa023c19d832123762f1c68f825f040e02f40f78363224e2a9c2aa82291c6d04662e381190b8a348405a808f0b9e44640afced50acd046605a808f06761a12067c685011d02d6047833b0bae493488c9227063a081c058ce631cba38d472f8e27096e0c045e240a38dfa4eea047c5c90b8e30ac26e85c9136d))) (q (q (ReplayFast.packedGroup 6 0x1fae1ca85368fcb15a42b687e38b0e10423f0c2d7267d1f7e2c185a08fb317242e28c208faf01ac0ad47c7816e02941744499814e02ec24c47c5a4ba44c424c47c19ae2194435247b9807a4e5c2d047b584ea44fa3d7c2650546029c7be47ad9d5e3ccc0a18fca8f4f21948d7869327691226244847901791e9619489908f472cd41938c1c8f432cdc1938c1e8f3f008c00882228f3b11542ce848f01020d8a3bfc5c90efd05760ae816100723f0a3cdc0a922b50fce23e848f017902460ea80bd0d0a0242127c24f07e51e5e007821d05f600fc745478f86522c7a3c5d31b063d1e1608e87848f0f0dbc1e5418381ee060a3b3c5c90ecd1e1608780248eff171463d454f8a9e0bda3b9c0f7023d1dbe7629313271e08c4837458f8b1e42123b3c32726951d6e207856688c349f486141198afa04620b4c1690edd06b68fb857d0c8a18948f841698ece05a40d684e7130a27bc4b4820f23290c561fe812704523d920d6c4610ebe06b40b484df067647dc27384e5226a44542a98725235d06b60d6816909ce13644f441ad8efe1d7c0b4875b226a139c0d6876713d61dcc18a89e68eff05a4273899e8ef3092c78341ad835a26da3afc75f0edf05a427389f48ebf1d9c3b7816909ce1dcc08b82fb04161d7a3b9c16909ce22aa3b7c75b027605a427389f5218a27ac2df87190d96139426c92cb19a6279a286c5b5208d0c562dd84ef0946449418a86ac88c314340b4913508c206b44f9476b8d9e1b8c86d4461835a1d9c4fa850d0b7e1c4436886e50ed646ec12489ef256a27c412c846112d11dae0d689f5133e22ac2df870f0cb626dc17781ad13de25a41148307024e279a3b3c1ad13d914362868169022e0bec10581ad13ea27b43afd19513dd14360d6850d0eb7137c0b44759814e44023abc1b3026d1d4e05480b903e11d467c78f85083a3e323a5c74b0ea2107c20e8ef28ea341dc2118ef48e9b39bc20e84231cd91d2e77b907f084241e2056c0ad0e3d13f627e87478b16175a39ec55d0fe118de19681cb0c6e44ca2f1c24b0bd506b62738168825b06b4076812c854302e42c5418b89fa0d2499f86fc82d305a40c582a10bc605a40c5873d0543062c0b4831905423414150891b02d2062c19d8557063e2f0c093931b1f290a860b4818b05421d1c2f1c5e3067646ec18f83190aa61d3405b81c3036219148fb874a8e9b0cec18f91bb06421d3417182df0b821bf43a284ff0bad1d361b187fd03e6039405391af0e9747b41328749a7ae0bea3a3c16903161cf4150434985c60d2239ec4d70bc60cec18f85530e7a1d140ee84fd06c6146c2ce85d68e8b05fc9e1800d05f51cf68fb8519235d178e19d84e30ac60b7c00d934f0c8a3b5488c456389ba0cec19083632516075c37e86c90bae114c41a93668693170437e8d6c854305a40c5831902d2062c15084e9067646ec18f931b0aae081c2f142a1854205a40c5831986760c848dd831f06164f549138f5d25620be413f93b7040a0a8c0ec81e90216061c0128265081e1cf2150c3490ac60a840b4818b067646ec18f931b0aae081c84d87291f2a0c6481b42a182d2062c19d831f26360a821a4c4e10691178e81b909b1f2a0c044cf4349831605a419d8013063e4c6c15091bb074e155c10390ab206e426c7ca838506330c045e042a19a2a2f2449181270aae3e520c5c18b0542062c18c8d0902d20d246468d130b7e1c4435b93ef011233d4366832913ca2d041b584dd1a0a343c3e18d068633178c0c5c18b193632541a487291916136c64884a10b7e1c442648319193111864f792871309002600484608103002404042b580120ad23a1c00925cd117e004845e8e7b00249f9469380121a4a39dc0092745160600485808de3002437847398012470a39bc00926f51cae004937885af002416b471f80124d02383c00911111bf600488988ddb002499841d580120752042c00901091b9e00492ee866f002419b46c78012497a23bc00908ed1b160048b568d8300243d646bb80121faa34bc009232d1a56004922a8d23002491d468b80121caa342c00910ed19e600491dc8cdf00248ce46658012467a308c0092341170600491268a9f002438f450b801243ba05ec0090179130e00490dc804b0024012436b8afa47d20c5c36b09d2279c1b584e913ea0d241b5849f031613a418c85c08317062c1b5c61109860e9c0b486650a9e0444285816905f6082c187849f0cf2340c67d91e50b7e3c5c35c86c70e22490c350912109ba33e48f48cd309de1314304866f0d2a0daa33cc3850f061a9436a94068ccb19944f181f5070a43147e946658cca142e2858d188ccb05c409b86651a0633ec48c8bc123ca072c09386c719a63e1426e8cee8ccb127c04483850f06454c7c2869f0d4e1a8419486b50e321b1433284ed0b7e34bc9d7892a8ccb42a425b909d079e42c41e492bb214a137485092551a360ff45a38fbb1a5518462618d371a4e345467e89ed23ca1ae424f84dd1a3a4b4c27784c5083a1272301c51d211917fe36d8f048bf31b9436d44c389c2138c2a784c286930d2464685f913ca180c6858d13022217fc17d46039a22344c684891b039616fc38c86cb10c213a467a45ffa7c634322fcc3490bc7138c4f2450d8aae07d48628fdc869305a49f783490bc6143426d89ed13ea279c04491e50e12) (ReplayFast.packedGroup 6 0x339410586d1243a33aa445c4df110728cc743465782ea195c0a2893b1116138c2df871b0cfe220c33392bd03960cb46394883964a220c5c5488b95562a1c19684e311162b9a49dc1451bc502ce52f80b3150d1eb695e8fc106990516186867502891d762588c4e828b138c27386570b7e1c6430e87110d421b4418682f705f2082c07e875d0a5e05123aec7110d4205d42d984ad1276362232bc1750cae138c60d465782ea195c6148ce48caf05d42df871109ce32e48e785f389d232a20bac1750be6195c3ae8b4b26e51d760ba899d0caf17cc0ba85c51bc620cc82345f3861a19d418681750be61d744d545f3861a19d40ba830d09ce16fc38886a10eba2f8c26e82f90be62fd20bac65702ea1eb41868cff1a0a33e461784df061a0b9c67b85bf0e3619fc792835312c1341667f86571a0930be61793729a0b16fc38b86df12ce34067a089da99ff195c3d68cf921b24dca4a6c94d08de24c267ec2c320ad33ee0938a5499f333bc0ba4cf78596415a67ac21b23e5293e527931d14ed33be186867499a715548444c998b7e1c5c36f8c97947a25d47a08a38992b233439488ca992307d47928fca906f0bdc10b8836991735242378d9a932730cc2378c48905329ec3948a788f5b0c340ba865710521eb42e292370b7e19d464587170dbe264c4c24c8b8b8a48dc4b047ad861a05d432b86750b8a1eb461790468f5b195c41484df0f5930be4c088a985da0bdc17c8c2f24ad1eb618687ad115130be11087729327264c4c588b18a42152611483bd0a911eb60fa87ad11623f2a32bc1750b8a0c346148de3243e4c848218203203a195c3d08229105e411a414c30d02ea153484447a18f4220a2417c3250652293232bc657045220bc53b4c29843e47ca488c1971d15217e17793ea82eb05d461485bf0e221a84186885f09be244259bc877208d244617c80fd09ae283494a8a2490bf30a40ba830d03ea2cda410d14527e905d6614817509ce0c3427185bf0e32187438886a1028b0be408680fd026a3de46a3921b028905d661485bf0e221a8418685b910421e4c65a8175183a330c42f8ce282eb1e4c65a91f305f2447407e8175252a333a410cc29061a20848f98217106e00844888cc3026a46aa616c5c5185726048234c29861a1d72613c5c5184e1ca45e19046984f171457f9046984716fc38886d124fe308610591f2983f2a3c3948a8c97cb2fa495a8be490ff21fc82048838396220a60dc01b179b1f645e4caaf208d27ae4f58a3a978f31ec3948c3e978b37a43948d64911322248234bc3864a0ca458b4b2b96560c9c609480b86fe202a0a1c49f02852f06093806e97430ca4890898a8d1b04d409b92271c72007c05b868c897b48dc823832516350bfe19489888287148475483bd0a920bfc25e406f9f2a04dc7a7806f03663d3476281431fb91eb63d6806f2355042609b92271e5602940d9810886db0db42a247ada35604dc79581b30f592d5e192899a96970ca44bf473d8a421cf259bcb371f9522c64588a18952715c41958a92968b13844fc4a3593be072c51a4177803205da31bc3250c6d02b619d80ac967f16e47cd43c380560f0a39dc0830e752ce62dd93d88e57068c8de432186421caa07cc32101f11cde19087368dcf1b9c17b4b3793b222dc0e58a2e966b26ec193898896433cac17c4b01932a0c9c4e3461f8c3e26f257fcaff165a0c9c60a4aff86520c9458c4ac7899227420a2c9411b8a05145f7493b9b3e2f9c49d81cb0c1d2b16508921b143d132624f84c8955f2aac59c832718412aae194832516492a9e5508aa70e522742553c52b0652262c223818513112a864e78a658652261a4f9c9dd065226524f8c9ef0e5218b24f7c9cf064a26e24f5ca010e5228421d7c047075d27a69c6904693cf128c9ef469186860d0434849e39b12049c49d49b79f0232ba4c8c5c90b8a271a491d30307dd227e4628a6514fe4bac53e46c58d8a259244ccac725d62b1244bcda125d6362a3e6c4a10f9922564e18327132121de43b89c2911f127c9ef8710828b072c0a2488d9986486c65a4145828a049c26e8d85252a36ea444c01b067121ee4e48327132d21de19289d885db086c3a44285850a0bb2437c16101ea1002436c5c5002921a68e5836290cf283490d8a1a82c7483c25540f582c603d40b042d185220b42431cc6509de316242fc5210be121762908a3890b31a1413f938482ef0c7418f825302ee02f242bc743043e042c17d4851843a045417d454f8a9e0be2426d2b11eba46a48b347a18f420ca41928b22905320a4823484b86be0d840eb85c0909314841fe87788f4717242e28a8686730ce43d14845878e118a0c5c5d50315210e36092028827405c20983f490831e944ec483f93260c9c4e2483d93260ca44ed41bb8376484c17c483b864e306a41cc3850f9920de02b82f8906720cc194832515fd20ce5d08327160120c617b91ed063920be1258a4e905b0bdc17c800d27211de61778778905317242e28c80904f0b7c2b143a5874a0e5c012482585f60bdc08b830c81b7036c856412f82ee04ba411c1db02b5207640e832506522c9a40ecb3b064e308a40bcb11064e2ec2407c5c90b8a3212405d0470b5e12aa362c32712c10ce6192832916410cde1858339066e07a436247f38b92171459247538ea6146a3f7c4fb0179)) (q (ReplayFast.packedGroup 6 0x219c82086a109b60d2c2649295142d0d2e1bb8a0b140e28249ae860907660f5423283f10ebd05e62748103828a051c3be810302f20d2c2df87110d42171428690468f870c743d0d1ef0bad143619482ff14ca263c4c58ba125ba0ddc28689612406190c4cb44bd843e18b4597861e8697087c77085bf0e221a8417d80fd02164f141bb84b1069627dc505896d0c86284a1a5c7430c5505e62e2904702f2006c0a28111028e171441784bd05f6082c1a5464388de2a621a5c329064a006c2df8b1f0e2e18f43d084dd21a62c741a585f682f30514088920502071df40a385c5020605e43d28aa7208d05e62e2801b184e2222081c77d0b8a040c0bc8b370b8a27c4823417982061df40a385c502f2190c82389fd145e195c51e46438b8a411c2df87170dbe18f438886a1145e219c4ba80fd05f6082c51c852121a63c1415c912f280905e60a288510efa040c13685bf0e221b4438b813b2082490c1bb820b05f60bdc08581550c861d7c3e1855102f213aa3e1d2af27820fe2321c7f50fda27da0bcc2fb12a6405c0bc802304aa0f4414580a91f5d05e617d9239004a0f1c0bc831f0ba613520bcc1bd02f21a143e582870ae248942eb4103a6e6051c2df87110d6e0c9408184dd0c8631bc61d8c5918ca218c8044643a486221c0a2429ba3d648b48f1829b0c851aee62485418e5230e2081c145022209b43be8147027647cc17c820b24861374081888302ca0c8c141819902ae15041d384930aae4f222a0c3d30a81040e91c8fe9042e13741059243022204ec0b88103063e0c8c2ed82830332077c35d86fd0b46169423e8552820716fc38886b702ca05cc3e1802506ce040c8f48d85259e3552081c5bf0e221a842e28d9110e636ec43a8de7093e486c89085211d5200d408182f305e24692441c5bf0e221adc3e18d750b6a11bc6aa910d1ac11f0e6cd8d69259e377a3bec4df0ef91e963d290468efb05140a385bf0e221adc3be84e726e6045c90283291302262c4c78825223a059488684d913191df6272861b89ce051408b85bf0e221adc26c861b143627f451787c3144918ae2df87170dbe283c4b6877d0c55040e35085b9093e486c38182f302051df65038a0f077a279232bc46f0b6b501431a41478efa051c2df87170dbe244a0a3c9b7028a051c32b8ae70efa220c4e985bf0e1e1aac38b86df0b8a16d2441c5bf0e221a8426b8813110632bc25680fd2409220e10f87170dbe1c443508883165f3dfc8904ae78916153442b917122f245549979323158f4e548c849b789be051a458d32322524e54319462b8a4218aa409d193136d051e0a3877d0b8a16fc38887170e1e1b7c3558657102622c44e985b5a08e27442da8143107922c63be85bf0e22195c40986a1116232bc514c21f05f624ee07e84b106ee4f12458c657043e1df40a385bf0e22204c38b86df11063dfc6684883991a32dc4588a8e9027051408b86b70b8a274c82392051302275c17d911d02ca443426c89d48caf1df449d877d028a045c44189d8828f195c3be81450b7e1c5c36f8a29158e204c66481471521204e2df87170dbe1c442e290470d42204c86c89671e8220f2409d20501fa042c90d8812958f16fc38886a113a627448908377240528ce9f684ea90af3b8442b4a298cae051450fc117274d195e3be81450cae24ea4e3c37307e1254e1f883f50b3e4f04146493b8b7e1c444e98ac713b1195e2df87110d6e045c26c84e50c36195a489c9671a02277a30dc6d10c361fc247cc25511df0c8c9c293c291171fac28585388efb138c3be48878416221a3bec4e70b7e1c44350877d111632cc6608c9325ba23ba445c4e909ce1df444588f9191e327c96c84dd197d23e62df87110d42448425284ef09ba4b22445ccaf111613a464e488b991a11a430484dd19611df63be84e7111632cc66093730b7e1c44350921b01fa481400d883b90762cca445c5c5208e1df427385bf0e2e1b7c0a2811111f2481400d888b240a006c25284ef09ba30641938b3091f323e400d8afe91f34ea4409c8130e8632ec5478f41196d1df6273877d1966336439488ef89d2328a445cc17064e2cba3bec77d09ce220c65a8cc3094a13bc26e8cce910716fc38886d11063460c93f477d8222051232bcca519b2330c3e18cce8c3b1534931427d870a09f20bac39d2789051e7a08cc4828b05d40a38a73177623e42df871b0cfe0514587866703964d0c5ff414582ea051c0a289ae828f05d418685bf0e3619fc0a3891311b2187447782bf257a0cac196890905ee2084418831d063e0a8c98d877c8c3b05d40a3830d0b7e1c4436882f70416087c4a9921d12ad051e2df871b0cfe05d41868657028e27cc441888b06560cb44e3893b115205d42df871b0cfe195c0a389f31106222c195830d0c3a0be4418831f021e02dc1c4493b861a0bdc17c831d008a0ee2445c34d12f20afc4ca461d82ea195c30e488382ea195c4ee41478cae16fc387865b0e2205d4186893b028e19d451d8883111628a49b08a1e9453313c8e784e1187d222e0ba861c91070c340ba86571115051e32b8175061a0bdc17c821f01fa051c50889eb0b86136c514461d861a220a0a3c30d02ea195c49d82f901fa0bdc41084df0b7e1c6c33f87190c3a28cc0fa8c912772051c7dc823d06020d4249dc1750b7e1c4418682f7043e) (q (ReplayFast.packedGroup 6 0x15262e292050222119c30d9046897b040c04784bd0a9119f65f1927f1842268a2a4c5bf0e2215242748595935613244d2454989d2268a27ac5490c8d12f627385948207040c9b94113897a1522081c5bf0e221a840898103011e13d43238a29134513d6081808f09ea1522089d3730206023c0a281130286191a089c08f028a044c90285488c372d5c4ce41038206023c30d85b48c8f2d2c4ce45b5934226ac39489a28b2b023c41285951355040e08193728a93006c4194103828a023c0818325022204ec27384dd0a9116ce5d28bab0e522e8a2a4c5bf0e221b4435086b7095e2f3c5eb84c917a112be4188be301de2fd2081cbb517721ca42738bb6811f12bc270808e816308a4717408f8c8e12bc05881030b6a023c2df89f30b721c4c384854905ce171c2d982bf1c9115262df871b0cfe2e6c84184f914be1eb4165832b0ff64a0a047c0b1020616d44f985bf0e2616e438485ad028a040c058808f095e16d44f984df0b7e1c5c36f87110d422b9c044867d10162afc6ac85491af119f65668d890a9236b2323c10313ba16d627184af820616d405884af13e6411c32389950b7e1c5c31e868701fa0bec105867c8d0f005c5084647820616fc38b863d095e02c4412820b0c8e19f64bc8a9b1481191e26c90828b6b12bc08189dc895f02c4081801b155e411c155c01b09ba4e32059c46f0555023e0588103011e02cc4f984af208e135c7ec44af820602c404780b313e616fc388904724d2171c257820f0b67135c56f44af89ae420a059c4e3011f16cc0588103028a16d451d808f13e616fc38d867f0e22191c93490470fe6083c059408f93e616fc3889269095e19f4107808f159919f60478b6c8b6b16cc058810300362aac2da862b8efe411a2dac103016216cc00d8aab0b7e1c4493490470b921fcc1078a868b67040c67280b10b6616d44f984e51972331c24f867c8b6b02c46f181030fb202c45e445b3820632a405881450b6616d408180b109b2138c95489f3208d16ce3948cb9179a12be08b801b05f627cc105926a8163040c0a280b1095e16cc10f8143240a119c07e93c506ee18ac2df87110e36191c350867f21261d72315c143197247f449d45b3820602c42d98a3b0b7e1c443508ac501fa0bec1059195148116ce27284ae811f411c0479268895f051408180b10b7e1c4435085b3095e28a450844af820602c42df8711028a16cc3688a01147628441c28533221e12ba2d9c5bf0e221b440a1862b147514b68fe8474895f1b44350852d0b6612ba315c117280e14361bb8884816313a4271850d016216fc38886a1145102c628681030c5635642df87110d42486c07e8d79016235ca315c5bf0e221a8428681030c56371c3c18dfa8c5716fc38b863d0e221a843948dcf24364b7407e8e0709ba0bec5778bc5041608a48f485f70c1a0912286c50d0206051431581431b3e352c6c486871b6611bc54c8acc8d0f36b426e8d9526ba0ef442b8d0e8c5716fc38886b70da2040c0a284e71b3e352c6c48da7022213746ca90d70c121074a0345f388de4eec43086810b2e41c414a81a322ad16d63948cb88a1b040c66381030be6040c2df87110d42139c65c872908ea339227ac145097b0444902422790760c943c74225865a424443841a9a11242142cf905682f3195c63740ef89424a540ac92cf07fa131401a80ef0352440a048c3f30121051e64e81591941050e08b9204820705e40a181470206171482390d91f16024c41e4103844a05e40a181030efa051c0a28ae709c2171411385bf0e221a84823923714ca4dfc96e898a844f0bfc823422582f2050c3be8227028d05e60a1877d02f208942df87110d4228a4286422582f2050c3be814510ae16fc388821f0d421a1c3154179820613840a181030efa051c2df871102f2089464c84c90e5227e2112c1430efa16fc38b85e50e221b945098a0d13ee147c820855d141d05e613685c509ae05e411284d70b7e1c4437286a10b6a05941918249097a03f417d820b0bb6490c4fe8a1b144a4b7487489ed0ae213d22dac5bf0e221adc35084bd01fa0bec105924313fa4b3c51244bd90ce486c3948b4482f316fc38886e50b8a16e4823832513ee2834503876d1412147c820924309460ff4381837d070e0bcc14d414389c6040e3be8147028a040c0bc8143097a30b40a281470efa040c0bc8143097a17142da90468d0f0bec07e8f7f096116d60a385bf0e221adc350832905fe263c4c5921b01fa0bec88e8165221a136c4c644bd8b7e1c443508467097a4dca23ac21f165d119e10f8ee110a20bec08593c5072a009426d88f88287050c113c5c50f4a16fc38885c52742411c17f84c91315050e2e28143044b2cdc2df87110b8a411c31684c90c3d050e2e2813b02861d7c1059047248628342df87170dbe18f438886a110ce28bc51e89750ef6286c3bb85b505963d048c49121093e11c42338475048e089c01a868700ce500c112475f8b7e1c4435082fb01fa143490d929509b6285a286c5bf0e2e1b7c509896d06973d0450741438696082c9218a0d0416490c26d8a1b0416490c2df870f0d561c5c36f863d0e221a8489083770a1a2b943af8169028637e23afc4831bf21484914450d8b7e1c4435b8a2523d2435c304816507f61194191828308750d2e17d82f701fa05542df87110d42) (ReplayFast.packedGroup 6 0xa3e0ee806500320a3c1b18e391e3a07ec0e9860f0b4a49349c988aa8c1f07740328019051e0d8c8a28e391e3a07ec0e9858d068e183c45590b107ae009c7468eab1d663a0473b8715006a067c07691508c1f10dc847428f80ca06fc00c81dd05be0d542cd859f051e10261108552851f0a3c78e81c10bad0a3e0e988ab272611742eb41bf85f200660ee806501fa0bd4022935b16423fac1b0811f105a008445481bf003245149d684e126920f3439884088033077403280fd05ea01149ad8b211fd620b408f8021115206fc07b801906c24eb48a283cd051e15e4204c8c9124a1e2447a428f85c6199403884d509d611e405641bf8572082c2cf81d3079a4eb49c98927123a246c470860f11fd06ee20484d480cb0c2c032908882c31ffc3d340dd8b3a185c038c42d26650196185806501ba01c2098c433074d019618582f706160be4185813106be019418c81ba80cb01140ee813106160d7c1b2914503f6074c8b192f7223a1e8c3628065208e2ac2032c30b02760d1c79b92f70b1a16643b64027a3a60a4403280270f1d04c618582f903ba0b7c1858161026206fa0b0c28f22860c2c0b083590eea267a307c7c124350a3e0ee859f05be01140e9830b1e6d074e29a828e8187030c0e9405984e201622fac42d20890f5e1eb8ea285ab3a8c81483d920610196065823d05aa17d403243d5852e0a7c14e904883bb07741ea84ae8abb0c2c3fa807087ab0c2c0ee80710fea077202ac05507a907760ee855d0c2a1d242aa8ec52112291c3b788d914e62b5c037814110de183a30ac1dd0aba1554762908905ea3d3443788ba875b21bc7a643a9960227a2151c09508310a3e30a83ac84cf450c8a2835e83bb15742578555107614e4438883b0aba15547628221043e099c27081dd2692447c1d4809d24e23e547a6836f1e1e00a4860813f018221ac7a680ed068e46cc28c851307123f74147915084cf099c2ae883b10e2087c110837705da155476285b90b8a0a8c82791bb0fd642242df87110e2620c4350880b10de448448e47eb90e61fac219842f0af243041e5886690e70ea4249836f0af121c641d85550a7615742aa8ec510ae422417a8f4d115621be09f806e90d7431c2bc841f12310a8e103868d04ca446c81b8f9505461fec84d83010009219e2ad90cc90c7215c0b4483b84ce15742aa816910c6215c1bb82f70b7e1c4436886a10fe220ea431c16910ae01241d383ad06de10cc2bc48579d8a42ac39883db2162431a423c0210022047a41dc2fb01fa3d3c2588d471f2920c638886a10e2612c4405cb350e1105260a488ab115e0dfc45643d7a04a0f5c81447fb814e02dc0f947f5861603723f9d0af1ef2421c77c907d210a016483d47ed8ae6164a1aec86f06c106fe43781bf06b91f66362904681bf0c2c844407185fa00e4889807101be0d920dfc161037e18ca06ec0dd24ed0f567508e9d07aa3a7a02ac05507b60f64810405580aa409a014c029004e3b22334d0050cd2403a3d6cea71d8e156c75e47a5808e012417e478f805a3c0a3bfc3550bad1d9691c87648aeb237456d8a750aea2b0a3bec801277e0bf2330c57909ca124a24bc0bb0152445494d43dd8f0a0be2133c26707ba27d20eec1370382029405c81dd092e146a2c7c12715b50ffe6c6812717d50f7652483ff07ba334a25ecac307fa2b8a1eec5550b1e0bb4270823309ae12f41ee903700de19845f98dd904522b6a330c12713650f764a2895b126a25241de846b06fe0f722c7c555097a163c0378a23093e049c9008c068b1f25149048954897b24fc6c68bc117d5114625e907a87ff0ffc51188bf1366049c2aa806e87ff19842c783ff06c2445407181f3016e06dc3a343ff8cc20cfc09b8f79144627d43bb8471210a0ffc8828451266d1dde4a881271801163e1af8365067a44541ff858b0b1d19864af8ddd164246ac608426784ce0c2c7b5866121fe037c17e811500e1113e1258b7084cf0c2c72a85c525220c641339085089e34bc6d18e011802372c63b8e050a4215cc24f83bd05de211a227ca4908e227d2133c30b07fe19d405d844f08aa099c840908b0ab6410a3b6d08b1d5e415c80e8ef9053e032c9b48f3a87ff0ffc7bb83648ebf37fc6e483bd1a591d768af8596878b486c24f85bd05de0f12370c5210ae61b82154c2a90b151abe19587fb1e091a1e4ab8c09024e375233ecbe7159a08a46d64661861607b443780128abb0c2c6694549a0f63cdc33890b1097b3abc1eb907c895f20049df82fa883b18f4330436d84060bda155d3dd27750516435855d0ae60db2081c41d08463c22047c08f020626bc089c103011e4d0c04781030d5e023c0818113181a2ffc5dd846f268d044e081808f17e216fc38886a102262f2c0a28be725ba1aba0a2c103011e2fc40898bcb17fe1abc234860909b22fda089c08f0206044c2738be6822713a404781030b7e1c44350912106ee2f643948c030a9a14fc047810317b21ca46018145043e044c15588e68207023c25784bd0206152432385c511ce268a2a4c9a30a5a2692081c4e3020513d624f8bbc895f12bc2708102895f171482384bd011e051409d84f517722f5c19285bf13561c4408886d10d421adc26e84ae89eb12f40478c230b7e410438886d10cfa0e144d044bd89be040e0478145020612f42a484f526e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc03880ad06b6168c2d3857f21621c94219853703f502b6038805900ca000c0b081310b4e02b41af413180e2016403281dd0006058400c92490ad249342ce8579026101c602c800300e2102206fc5d106c501c602c801900060b7c16d807106aa15f406f413182d214dc97f842f25e1037e2d080df063e184432240dfa48e15a203dc07b02d101c600180190afa00642b492b12491016600c800300b2037c0384059800600642be80650032000c02c874901be0d8c2d2856905f61c147d3833b220d037e0328019000601643a482f705be166c1aa8569264e0bec18f81bd0c890166001801901be01641ad80718afa1694072851900e2159a02cc2f901be0194001801900b20d7c0da860f24d9016616f805881bf000c00c857d00ca006400180df05ea04c41b18e391e3a45141a385690b4a08142a9821f0a6a159c911842d029104c603280190006037c17a859b0b3e0d542b49249077606fc18f8f1d02ca159c1fd83c909a24e4c48f892b123612848f384ca81bf3fac1b282f900b30b8c9eb80450446047c02c80f722324922032c0df0032000c9ea830b026207a40ec82f9008a01941af92990b0215a441a869480cb0c2c2cd85690106081434b80650e0d04c6185921506ca0d84022859b0ad2020c10292490e0e0cdc032c40b0acd00ae1dc856880070d1c00180650e921554762876f200200ac0988fdd19a60d5c1ad909b20de0a4c109904f040e40dc16083010eae3e52160c22b14d229d45368a6f07063342098c0650aaa000c76287490ede04c417e80c5114504c607e8f2b1f2a050446788cd1e2e237204dd39f258d01969ea80038136155403281311042077417a81bf05820d5c1ad80030a6e4a1404d80650aaa04c40ee82f5263e06c430783ad8af222ac062c3ad1d89000e89e90371d8a3e547a68f0f20de426c43780c50005077617c8045023e03dc88c40658aaa026c00c813103ba0bd40df8f1d115610dc1e480650a6e1e1c2b340658416019221bc09b0aaa04c40ee82f5037e3c743798355063a4e6407385f483bb4ac404d41bf9c721e2a098c31901371554669830b01360d6c17a8ec520de3d3443788a3047a080c81b40e381c64ce204dc5550032334c18582f50136086c10f8131264e441c1b141318a6e15b421792708137082c0b48ec51e9a21bc032c8b7117e22444574059843e46d42b440198032019402c880105f5016603280190e92077402c813101360bdc17d82c1263e06fc300409b813604c2117ca4b19f62302098c065003201643a481dd045e04c417b82fb037e495c1da80f706c60b3c08f831b007e3b644b041bfa35e1c147d3413183ba00640328749045e016497c84490262169c0328019037e016422484368263006402c81dd05c604c2224c0190a7104c60b4931300f615e49428579079242ac287843b0b42112404a407b826242c4398405980ca00643a4805900f6176417b82fb24ae0b04300c18704ca135c3fd45d980f6026e02c806500321d24134809b06b608cc16381b71db2458c17d407b80b2019400c874903ba026c03d86f3076b0b6c1aa8265063908be118916106c501ee11781dd00f618541b142c7858e3dbc74a823d1fdd0b1e808919b1fc501ee00c82fb00ca026c0ee855305c6006402c822f0e9209a42cd83550a7a3d4c9428377046614ac07e8f4f008e4d2408f84e109b610bc07580f7034a017c4fa85bf0e221a8425889e480bf01ec02982d507aa018c9478031036e1924163805f00c2085431785d90c020ed485990b48c934e3446e88d7118a233c46c88d3118623442dc86178a420bbc32441b7836e297c2908a5c80630abc01840639d2a3ff41ec8ff88063185c0318efb1d7e39c475e80d100621c8a30bc8ed0452237a157c2af04760b1e73882731d4d0abe7f18ee304e6402a117c5530032019429e81bf88664d2417d41b794c629545268a4b14a616e444785be81af167c11788df0452230204dc01905ed016603280190e9207747d88fa700b2035c17b8357013647c415782fb063e03dc163409b8c1e14640df405983ba0064032874925f20cec8fb401980ca4efc0ee801900b2026c1ad85a70032016403281b70a6e019402c8019036e10de85881fb8e6205a20dbc60f0a3210cc13a40ad836a039405681f28137422402cc6650c2e077403281fb086e00642d2855305da016434e82c080b3077433284370b4a493430b806503f6154c29a939304420acc17a80192642016405281b3036e025439788aa80b307742d2924d2726019409b8679115649349c9809b011227d42e78059047e1f6233cd39300ca138426d91150ff6442c45586790e5f016411f896880b33afc7558eb31d0239c47538eb700b23b0a11fc715047a08fa38acf23027e3d9a332c0190c2e0d5c03281dd0b320394147461783ba019400c843706be06d430786158ba21692307c5190e5d10de00c806503ba0b8c1ac859b051f43d42eb40ad88fe02b200cc1dd051e0064204c3630ba2168a0dfc43704e901be0b483cd0e6100661478065037e0064037840903ba0a3c03285a1249a17d62bc88aa881306fc1aa81dd00320a3c032859d0812144c2eb4409a16216741aa82e308121cc4455806f80de048478e440988664b7c2eb428f88120a3a117c58d0b3218642fa83d7004e3a347558e811d4e3b1c75e819f045d) (ReplayFast.packedGroup 6 0x7643a581271ab9052644a921d107d041e0838d7e82634f3433683ee82470e146db410988de4842083cdb51c22180c70640dd86e6248a06bcb9516da180c5ae40d18bf6272a067c161208d031643d9046818723dc1148930815b4304433904e80c72d241148b0280c312f457d405b9d063ac475f8e711d4e3a54068805a80b31eb402c405f9df608ec74740599cee3a0c7518ea704a23ac2029c8d5192a2372018c0ed020d000602c800309d2000402f90888003000c029804309ce000402f80310092018c2718873043e0bd406280608063000c271800300c6014c273911f026a017c9668001068e124c94285790ede3e5485d8031096e2a92044ced327b63b5a03dc0cf0035014e02f9089000613a4001805300be14ec17a806310ae0004271822280c70c2c0f093e080c32464494892b1242232498088e080bf00042aa4053800613a400184e30002124c0a480010aad009e6a18d0308de34ba000c027250a0002021c4e709d20e9a000c0270006139c26e84e909c64b341d38001043e0b7c7d893110ac611149a7826a8003000c273802709d20e9c88f92cd2612138c0df813500021e9404280430a6a099c9a787af00a6169c2d082e30b061c7c425405380a60b8c2ce92df0bae0d649d6859d01ba49144ab40538b460d94349835e80870bdc000c0032612139c01384e9223e0e9c09a92cd09c61374000853505ea1bc49a78de300a63c740448579008609d482e405389c613a41ad80ac8003000c273802709d20e9c29c800309ce009c27483a7259a06fc1199309223e04d429584e309ba0d1c03d80c306b60d54171859b0bae4994276926105f6159c925818d1bc6069400080891df600c41578b41169e2d0c2528b4680632ac45528aa9094a2a8a000c05300c60b5402f81fd07aa0004018822b0c92085421f812300c218bc7cb91df1f19030e27384dd09c613a4966807b0466447c09a93110b4a158c16390d51d3606dc76c8197032a3c7432480c280f708cc02185990b3e43cc2b182c70ace3a6c76c81b6804f01ec29b807b000614f410f84e3004e035c92690b104260f3c22e85a5003602e42eb83590c6604dc9d685490111035e001802705f20444001807b0a7a087c11084e90212009c0c6819322320d949d6859f27260222013c00300f614f410f81bf0442086c274830b05ea04240618027249a42c422e877f0b49030e27184e7068e030c06b835b06aa166c78e85d7123624ac490891d09da129206bc4e30ac616940448f1d03ae079437e40c389c613742cc859f0ac602240618f1c8113022447088ff263a24aa013c20309c613a426e93930b32167c8728563004e030e1ab86250bad009e9c9859f0b320f5c2c683471e3a0d8c24d8027220e00847538e711d5615a413880d6815b07947be407b8aa6218a001c003226a12bc056822f05ea000c061813100f644d42728273072e08641d68003018602b4117913500f604c417a84d909be139413983970eca142c10f821b04ea4f3409b80fb03024d3c3d791ba84e73a5c31c8865235e0b7c22a843505121c94184422f80064eac061c0ad018608ba118c3c9238a0b22117c53d0262218a10cc61907961682098c0ad000604c417a81fb8aa614d425a41619602490c44a413182624eac001414191ba163c53a41318a7a154a03dc07b02c208bc2aa813102c2000c89a80ad00f605a400f8135001e08641d0809d1d8a3e540fd835b1fba0504455422f843605a20b0c00300f608bc10d816109ca3a5a002d09b24a20012117c00305f612cc0b041fb9e1e41bc8008ec51f2a09dc9c7822e83471c7c434407b80f605a400180ad026201ec0fd82f5034644d41d084df0447124c06290c712522464237892083f7000c05687650fb60e940b4407b800602b409881a300f607ec02484df09ca43e433041fb800602b409881a30eca1f6c942857903f6009426f83a3092507ee00180ad0262068c94285790726137c249407b8262000c05683970eca1e141d081a3226a137c24980c500f6431a0d1c7650aae14d41cb878505f504c609885550a7605a40b0c00309ca000c26f8493034505260b08168826302b4061c2f5096a000a056c003226a1df4056407b80f6253c235892e815b0bdc0018149015a334c00180c309be139489a813103f639d42a9821b0fce21341314213879249342b341fba26a139426f81310afa47c20f4c207056615a20dac43b03690776174833d06c107667668a048187000c26f80c2837f48e400e41bda2e645f2061c0c305ed06d63a58bda834715540b0d0ab1d8a0f6c86340c38006030c0a4c4b305f1030e05680c3000644d427281310aa614d425a810f02920f3428593930ed1052600191350aa614d406184e509b204c45908149079e44549d68549115505269c98375082a44549d688aa8263167c13a860f06c9030e0018555015a4a14948821b09ca0e5c24983dd0af21da2056c53710c501ee2348471126501c67de8f67205240b481a8f9f0a0e12dc2608db880cb3d7c7b182731d9501662ae84ae8007000c257855d0005006686592b91e1e41bc86390371fba068c22080770522014406140038032000c02c87fd0006019402c807105ee1d943a480190a720b8c118835500f6168492685810af2066c762876f200242ec863903721362a943cc8aad07820f0a038c0590032)) (q (ReplayFast.packedGroup 6 0x217c6e146e38dc61aac441929317b622269758d5c91072ecc9758c608457222417d820b110605249c680d1148e28fc28f822a854338e40e082a0913b02dc05c833f0e8d22469c680c5075316fc38b86df271a21dc82383a9107e223e0498f41058625fa444c2fb05f20c3427284df0ac6220c3cf87e4910f0bbc768488385f20c349d3800090fb2fec6f882ab1acd028e051886090ef1b142bcd0470b8e172453f4563888a491a23cc57d043615a423c840b0af1112e225856284e738f413944798ac611e43f38e75248d120624093cc90eb368c1c28d6e90e70d0c9c343ad972620ac1d64723995a1c8c49a48718b8e47e2437ca35117921ae3bb8dca90d30c7c9e180b903861d1a31ccb1316f218e447946b18e4e08643588beb127e36346d192eb1b31219e2de8e2510cb0ffc49f485b885e159a427cdf118da2e146fa82c51fbd213617790f68743314c5f58cbd16e236dc18483a0909717a459c4841973e094470a824b1ed920ee0db82188ed332f43b4893e90732cfc37c8c5317d632f4184878890571e9c6744801900219e633c89e0900306dc3fa4705836e192638586d50c91101e59f89810e161b543828b3f13021c2c36a88010b9a19ac203921d1489101e60384070f492006641921d18fd1ffe59f89810feb1c2435187eb942a486c51147059be633a2324ca45243a28fa300c6f90b7a1c8437180151bb231849e58dda889f113c59e43d58ae60f52139c9810c921c84300865b0e0907de13981f68fb728548e88a2c87b716b41ed47cd93021be43908a4722ee0d6421483ca8f83320c6308c4318fe3e9462947af9bb236c43c18d7c8f5b374c90d8daa8247048c6c0457b85de15ea3d3cc7f065a301a3d2cce91c1a31fc603912b17250e8e1d18e0c865f0cbc0b447998b8e172460c478f99d233b46568ccb1f4a32f2197ca45144628541978a3e8f1715b42b38589248d1e2633c937d0e410f6e2e385c90b5e069461b83db188d1c964f08725117d1e1e5158a13140621e451e41e7870a079a3b7d3d7087d1db60db8ce9177e33b46568cbd184a335c1c2851d05de1f321a9c3810e5a0d4c76747578b7a1d5c49f474b8e9623f23b4cbeb1b1a314c31b8da28e97242c177874a8eb72cf45df8ced195a32f4612881319ae33c42de88488eaf16f46cc8db507fe353c1fe8e228a6314c491e851d1c211d2e49a895b128a24fc28e849f107115be18d85d10add1cc64af893512b625144a4895112ba128c277884e889f2c4c2278b8e8e5f0e148e444c1a69e13043f347259366288c4e58637146d1c8e6b78c4317b618dc6ae42a1826e175c05b82a08e0b26cc51193611395180e5228a050c06285237cc5c90b8a321a34ecb9d219e2e4a34ac1351e391a4e485895f11e623f448b882b12b911262248ce88cf30c944e54397872e4d22332cb6117322dc43018b928cc317440c64649a46a266231cd2eb171d18be94683d51db51896644895f19e630446ee86371c0908de2e686530cd6216c594823716250d4e2e6872d0cfe0d4c594832d162511262248dfc8c2300442ec86110ace15a430cc2ad0bad1846008800f0b12161c13184110ad90ab688382ad068a008c7a8460192160cb447e440b88164fc2116c22d007e4ef22fdc0a903c117d613b856d0ad200443f1452d927a14b44a1413f9ce23b4c09f8ec8872f0e5c3c245eb8bb21f9488382630b12175a2ecc5cf1102159a0fec41126a207f22c7d38d019d16068d185be810715a4041875b0049158e2be85630aff169499387e6890f0d0c34a4479890e11e43f38579a48e441c05b85658a0619122b1d3cd1d2115766bd8dd70f0636ba2abc6d90e4115262e4849b893631f229dc53b1855151672b8c2a880f101c11b453b8b9214ce2e389be8a5f171c2e481a50a1f311c3948c36898315f43fe85a1264e008c9e6445d8a3a117225ec729137112be28e93de86730ce457f872905c5126e620872918a111c641e8aa11082406c138446b91d24a54472446992863c5c49e445d8b72128479e444f965223cc31b8b78889325546038c7f0c6e374a203c249080d10fe92b8437278509ae1358998886f02dc132938488130c9436685cd0cee19ac84943db870a3eac3fc43d78b7e411c3888841242e20f21eac3290df10f2e6da8b7118a62fac44e8cbc850f3cd414343c3871e1e121d6ce0f246a33a21d0c2c50bd508be316822f10ed0946128895e87030e841c043a5a49a42c42d043a398fe092c5c9435986b2310a1d0c327065230921c9cdb7002a37721c1c32921c106360c6831e87032ca41928b3c86b332b45ed8b61113a35fa19bc51d0a8a486429743099b6a113c62942ff99e60c94644407f80fe21f217ec32523c10a2e0cb828a85c72f0c59542db8aca09a2004c5d500120c72160c1c31dc90ace20783748527368c6db846f1a9d0a1e77f9097212a4ecc7584277a6ee0a1a139c2731b560dfc1c18d7684e70e041c18d4e804f4344013427185fe2742135c32913c1099e28e822a84a330440938ddc845f1ca44f7422b8b763f52111d27f243a384210cd1fb23f10856299921d070a35ea0fec5870bad06ee27f81ba83c30f441f841498b7e052438885cb0b8e17249348c64837f060406241b78b8e172463641a58b8e172463241818b8e1724635416382c62dba0a4c5bf208e1c44368814882c3) (ReplayFast.packedGroup 6 0x7c047938d109213949f68617909e335c65e8bbf19da332c6128ce1193633c42de8616909f26644be85e3857e272c4d985e3148d21263a0800b004e007c275830b274e12d40478377145a28dc5028a2313ea4594523401f861615f423c85390a7a15a42b390f31cea169492d826322aa43f400f813902b51d06270800b004e1d0418586c309be1e263c489988ff306dc5168a05139629144d98a47195621223cec48b0a9a169c8bc918b22aa2b1a3c4c9e1036e1dfc3c3c2bf0b811dfe57d8ad114ea2a2c12585bd0f111d06185808f09c21b0e2be85670ad20ab432293510a7a491c280c5131ce9009e005830b004e140436146e9841e26622bdc1b719ae33a454f8b3d177e33b46658c25094616ec2bd46c393c206dc4c08a3f0b7617342f48a4512fa272c86189b28af7083c2bd45018a02002a0d2c181208d037e2df90470e22171c2d685c9034a1b4462387f9186d009e005830b05f6037c01384e50a7619c652489e112fa19ae16585c1942a272c4d985bd1fc910765fc8b83153637ba013c30b04160b9c4c08501036e10744f08a49109e195401383a10b8216f42e6866b148e0ff41ac402783fe287c24980270bf5195657d8af914c62a2c7cc8fde8bf70b2c835441d8a020c2c20e878b07f629242e0c1b7130228b48258a37144632ac23786c28a030c2c29d441d8f1607fc29b93350aee41443f241ff8a6a221206fc2fb0416002c185898109c2037c047938d13c2292442784df074216f438585cd0dd219ac1ac8a4525ca291a06fc2fb09c2002c185878b09be0dcc0ff80df03fa107452484e10f16137c0ff80df1302278427081b70a6e1e2c26f81ff06e6082c28086710a36173c2b482490b1f28544cc940b0b7a4382280c1b709be056c1f893cf08ca144c01084010bae15c494684d58b7a285206fc39101be1f9220ec30b041626042df90470e2e171c2e487990c7a29fc6338ba915362c72209c9b11486265c54d897a83fb055c28c83f081bf0ab40fe400b80160be202cc2c32505002e06f82fb00b2136c26c800b061a104c055820b083a281451f8a471446356c50a442186b60d5c3fd85a50cde175a20ec9eb0b8a033a209c4d70fce0ea69239249067a0562055c0010a12086c11084db0a9a456c8c5871f232202ac2098369016e14042eb879d09a90da637e85c10b4502ae2be888280b3037c18682fb09b200041a38059001a1e7c2a881351f2a3d3426d80ed0f564e2c7878803215600cc88483691fb9016600580df061a136c26b80ab018a291c115830d0016037c26c84d70156016415080c510ce0ea4266841c815b02a401e4059815a002c06f830d05f6136c26b80ab018a291c15087ab045601648558f951e1e430421090fa80b302b400580df061a0bec26c84d701560a84062886700024c84110821b0406016407d9383075210762eb832b0df203442e685e91446272c89989b2875317440be92b3222a0d8a02cc00b004a0dd41e383e500b108ae49a895f11ba256c47e895103e315cc29082aa815b002c06f830d05f6135c05582a1018a0004523932104361b0429a80fb270602b20ecd39702fa02a422a803c815b0a847ca80ad10d605f488a8455257103162df87170dbe264482380c5107e2c0444786c482fb162c2e882a902b31fec1b14059861a1a541ad83570ff605f42c580591e5208fc4bc40ab85f6086c44185890ba2491c2b6840f09a2142c07d8137014a06cc050c2e906c5002e00580a10156499c05781f122b60c34450874081bf0be417d830d0416000411580df02b20ea43cf81d90ac6112c24187e7148e28b450a858f06ee025420e458fa30228fa225c79f0416112c37141d9801a04d43cf820b09c2122c3d5844b2716105c45f8a2d1956285451f858f03b21afc87d458f942a28b451f88791afd0566186800104160ea4006879f026a05642b187e70b1d107620c843b1e5a160c22c877e812b448c02085fb0129056610584e109161eac225841727164e342df87110da2107432a84a10b7e1c4435081590da216e4223878724fe270c4fe8a39109226aa3c3ca3b0e52280232ac65524fe351c7668d488cab4d0c6a589e31d9910762df87110da21074324ca250e5227ea20ecd9524fe36421d4c30d00021424110915b14660c34000854d2316122c8c84371961208a45bf40df84560be418682fb04160dc42b183a901a206dc06f8b3f0c91037e17c830d05f608ac1b885630752107406f84ea883b29244cc81b701a20a84523886712fa291436682c30ae6195206fc2f9061a00041cc82fb0ada15a41b9842d07e2442488b80de875306fc1d485bf0e2e179438886b70ada15a41fd857110ee263c4c590d713190dc627082fb041608ac1b88149036e233c20e8786919f1d2c4aa441d841610721b8c2fb04160dc446088ce89fb02dc05c833f09f923062df870f0cb60ea445d437185f20c3427082fb0436000444185710b12491c3f2856d06e20dcc2e8820b1182233e45f8a49083b26644be8a23139629144d982c305de08a40938243083a0c1a460c5bf0e2e1c3c2f2865b118222ee45d88bc9183164c2c882b908ca0d8c8c683f0917728844e4897b1362217c52148778b260b0c43b48838ad2491c9249107014e175c87a83628dc7163c4cc88bf147e28dc4be8a470dc61b3c93f46e38cb61b8c5fd8df118da))) (q (q (ReplayFast.packedGroup 6 0x4cac2cd85d700b613b49828f2700be15ec08188e280e30b1c0a8837922b60f941f5806d015210542818deb047201c481843b78afa159c2b484b3088a098c0118411279e46e441a43ad931e22944c6897f25d6262a1abc357222a442c2eb4345a71a15b2158d38d0fb10a9e0058149018a009c17a93d503f23d3c2a88f9505520a9c0a042a9a06e40049898239237241ba153c6c5076d099e959835505521f1c36441f9854a08d41588158804f0bd41868155022a045c085802703f2136c12ec8490a8907e659f80fd05ce15440fc897d10021ba43ff85c9184907e626d853a804f07e41d688df04ba26641a283ad11be07e44c08027269e23941b9840f099a0ebc32283f11006099c153865884cf28fc10789cb0b92170413384b88b833fb47f0823d1d25009e59f88390df21e942f18026868b05a42a983a710ad0976047857d269e23942b48083099a0974322834522aa0b1a1d6cb3f13020b9c2a883b70f1e1f044768a490b920b2c4cc83ad041e3fc20fcc74103f111a610784690a6115ee36886b70af61fc47898b948af72e445ac8b7d20122dd21d8c3b12525052627081488adb225482341498016031426b80fd09be05244be8665142a47ec25686a50daa28fc7c18469a50e12e20a4c00b018a03f40a483db0b7e1c443508469208e225459a820f24364a545b9446987b61f621dbce65208d07e64c080df149215ec4cc82c50b81031600582f50bd6185c00093d50dba4f4c9eb82f51e9e03f40fc8269018a034452386f910ce15b41db846909b61ac21dbd213076e22722b6c841191111a67a7889b12fa4f5c119822b0ce23b641ad92b306aa46e492e805f00b507e69eb823300020bd47a780fd0a7a14e41bb804707d60e641f38773113611a44be81f906b60d54993805b0ada017c1fd895112be24d44a2869b127d11a629c853d07ce0e641f583770b7e1c4438b86a10bca12c459a865503f20d6c1aa932700b615a402f857108d224b49dd89368dbb002c17a861700020e7429e467196262e645c781f116c1187616185730b261bd437b86e50dba4f2c7a08bb280cb049c11480648c2f17ac00582f5061a045c33887f5011e1be43bf84db0c3a185a3bfc00b05ea0c3408b86710fea4bf4119808f0efe055416382b90b8227823fad34f0a7a10bc81d4671930203f4338808f07421be42de87f48d871a9c3f546718ce214f429c855503d20ddc17381f9130219522f5c00b05ea1384361800127aa137c42385eb0ff21ee6284848b0a9a1ee23fcc8471e9e135c20b878991821d5c3fc89988bd74f5c42384e109ae17aa361c00b09c20c3408b84d711021b0c04787889103002c270830d02a6135c08b82f50cd6023c1d089990e0b16f43fc466b89ae14f429c855507220f9c2ec851a8017002c17c45e3811e178a2a2c08f1101101e0138b3c842b2cfc1058551042a15143828e59080d08562a88b3f041623a43c787c10b921c2c36a88ed0cd636dc10a8e0e91db2b445618af915e63e9456d48e99cb20f5a473c55505ce3e6483748d5a08e17244da87cd859638fa32ac5bf208e1c442e485af0d4212ac53d4427959e334456c401f8caa2bf2005c01f09b6002a013cbbf19da332c61282ef0a3a109c943400b91aa002c00f830b09b22cfc46f8027011e1e944cc820f0f99009e00f802711aa4d3c17d857d0056003c2668645220e15a2472c2070fcd237e4c088df15e62b6c5458ac315a2127c2e491e091bf16fc46f871091c32a3454b8729151d237e4ba89610ece259246ccae515721ca456448d5803e136c005801f004e236426b830b11aa136446f84958afa15a42b38549081a125246fc9e10bc7178c4cc48d986162364272844d0eff023c3d18a9f0efe298a46cc4d712fa2356185808f0afa15a42b3840d09b2152424ac0a71cea4e042a684948a93491c97e8262804f002c00f84d7004e15242a8830b05ce260446a897d09b21ba46748cbd177e33b46658c25093e0bbc2e48ed08dd32cfc46c83ad0dd2101a46ac55106160b9c46a8c2b0b9226d446cc5c91c9e0b2c46bc2bf164d23562a882e7185617247278a8914ee0b145264549861626042a4897d09b22cfc3c787c10b921b3438483ad0cba1b4c35187af21864a1c58945498aa20c2c17389810b7216fc38888d509b21b342a48e4f1f16223a46ac30b114316fc38b85e50165184653c8a8314f62a147d28a7c804f002c00f80270616023c37c898109b20e844be85bd0d9a1b6c05a8299811e2efc6768cf31e8233c2013c01f09b6002c00f830b09b2009c33840b5a8161702013c00b003e135c01380b506160b9c4c0813b0b7e1c5c31e85e501661844105888f08260a6416585351c9e411a447c9cf13be275c9808982853316fc38b85e5016618f4173898108260b2c54c90471c3a091c14c8e408c2314e40f481f8816725ac4bd897312c202cc4b341f98a7a0fac1634027803e155429c81f90f15007e005830b004e007c30887411092023c272888193c221de04789990f0e25f2427c3bd205521262be85650aa6120c2d2932322aa140c91886448acb15f43fe85a126464554073922f0ac91d0622c808f109e278222cc57d0fce159c156864508b222042818023016e098a308c4e100160c2c013801f0c22023c4cc84df167e1fe2308c4e10c221f9c1dc82fa803f009c005830b0e82) (ReplayFast.packedGroup 6 0x1c5c36f863d0e2216e43b18761137a271425184ef0bee47a49ae92eb0a3a08a438184bb038a07340e380f102d60f041df88a71e0a0bc4090862322ba045c0ad85dd013e017410882950481033e2dc85bf0e221c3c32d89c1019e034466d8cc101c714744f340d1a18628c2067cccd21863782062c9650b92259c192914c80cb002c00184df005644d403289aa815706b42be8071867a0cfc1f991f080cb16fc38786ab145e289450d92eb116d016e6328c5925d6241a015c975005626ac02d82ef1385016e2df870f0cb60c0c1148a38805726ac4e1832d13b1009e1869088800705d40a1821f0006487a00bca250942177c42e8a3a8017002c07e802700b600ac00082f70416019403884e509b6158c9f68b3f0fce4e3400b80d1147e3f5c523407180ca00ac013800b05ee0114105801d00b603f403880ab07721f9c00b80d10df22cfc393870b0d4e1b543d680b5a43a1eba055c001023a13ac08580aa80e3009c01582f7000200740058065021e047402d913509b2112a00bc017019d019605a80710016009c01582f700020f4c02d80fd09b6158c03280c501a2038c081d38d04320e4c5b88db10c3a36d2062c5b9271a16fc38887170e261a8437286df0bca411c418880b10f620fc58092952436040a05ac071004e00ac17b8001001602d4416879f0aa20ebc401815100d607741b240b580e2016c0158027001603f405a80d109d6031407186f9028a376c00a8db4828b1be41c986710c3a18046d840e395fa298c3008ad0816b01c40058027005600041e980fd016a12fc06285b90b7e1c4438b86e50dbe179407185cb10f62cd441f8b0110623c5c081c5210289038e82380178b92171400b8c4e818b0bdc10d878b00ca133416d91070bad02d6038805b09d501c6272800b004e00ac17b9135016a016c24b80010f8a01c43cf855107a2093a038c0710056016c0139135092e1f1400582f707523cac0de8001073a019426c84150e6205840da40b582a24dba038c02b00b6009c89a82f70752019426c889080cb15a42e8835f01c60d82015c027001603f403280c5016a040c03881a50056113443b402b818a02d400580fd004e016c0818071034a060c01585e2834b2cfc6748a9f184a32f42e48406805715f4392811500560bda0c1cac315162bcc80c8ad080e326040c185bf0e221a844469269041601c20c1c08f269e0dcc472857d1302411c0f18e5b1c62394c2a180171899040e05a80c51302009c10a82f6816b0314032805b004e002c07e80b5020621dc0a4c08f0df22efc6768ccb184a32f41e28cf0823b086c4214103889a125205ac0fd0206260405a8ccb184a047465e40b581fa02d4081c9810206411c2e480171829040e1738102823b172400a41038206411c2e48e3f0f9a235a081c5bf208e1c442e485af0d4212b453d40d783ea3c940a08f54818b13640324071a08e17247158a77183a083c58a406580b60194062807104ba1d02038c0c500ca260402d8027001603f406b8103011e01c2081c57d269e11e429e85650fce10ac73a85a504c6455489490fd0c664f5a06bc05b09d60316032805b0016045c2728459011e1c92032c065001603f429d84d5100101c641d8a1480cb002c013805b022e1c941738981192223540df405b80b6009c032800100e2122c26f882d03da4d14009407180ca007402d802709be20b40f68013018a3daa032c4d70016019408b805b09c201c44c080de80cb016c01384df1059016e013800b00b6007417b821b01ae135c03240d78002042c0f680131ed6210c062c35d067a0cfc959939480cb002c02d8001004e0bdc10d84df09c23cac4238065082e1ee43c4406591061f8c3c5405b89c2002c02d811700ca135c04789990e0a2852032c4d70016016c08b802705ee1e2c03287e7055a1524280864480cb002c02d811700ca01c64cc897d0f0e2782032c05b0016009c17b878b05ce082c08b889b130203f403280710b7e1c3c32d80c5208e1f343cc40c596762c9c5cb90c3162101c64c080710ad215c48238059030101c62df87110c9a092495f81a480cb019452985c314ad019617390af05ce224c15685d70a2a4b144b3405b89c2009c02d806509ae023c50289e112fa266479f8a47057e031499580710496272a038c071207d0316829807187fa28b2032c2e7011e1be44f08a4912fa0b2c139405b89ae009c00582f70f16137c42387e50bb2224c30c402780160bd40628149004e1d9400093d503f20a9c02d84db00e2035c44d82f527aa3d3c07e84d927ae09a44be810300ca2dc45b08b7909ea2e72032c20f00ca3f9c1258a4680cb320c5d9890b00ca3182081ce091ba6301c4aa83a30452049c7b140d7804e016c26d8765000201c417a8f4f01fa040c2df87110da2060c11c811d01ae111c3f84239912a18aa0c1c6c50f46411a081c4d900b501c62be84d90842211c9eb83af00e211f424783d10e3e469c1b1859f07e9016e013800105ea3d3c07e805b09ca120c9eb8b3f00e24e3408180d10d61040e2df87110e1e1b443558103068a0eb408ec20f250e3d8493f8686820716fc38886a1271a1b149a58b53159501c62be857e80b713ac013800100b60edc4cc8a3f12fa083c371405b823a009c17a81f900020edc158889b03063d3c15486e30b7e1c441a2820f00e20d6c1aa91b90b3e)) (q (ReplayFast.packedGroup 6 0x383c7048c0710561b8204dc00b000600ac04780af226a139426f81f90136136416f92ed018a060c2b880d1036609cc14789af05e31f2c78a428f8b7e1c5c36f87cb27fe290213dc51f10aa17fa139c9ab05de16fc387865b034906ce4ba85bf0e2e1f2c4bc40d1938625944cd80d10b7e1c5c38787cb0d5631a462e92eb1211060e00091f10562123c14791f681a3318c639890518e2315c18a8c38818b38e409b81b323ed026e005802b0006137c2a884e501a2026c2df87110e2e26bc4d089b1135a1b4437285e50e79026e047913509ca026c26c808f054207e41a380c482c316fc38b85e50e221b944bc897712f621fc4b540c5a29203140b040d18b7e1c5c36f8a3b192e26aa04dc08f226a139415081f909b203440b0405d98ca31f463d8c79009630ea015c00b00ba00ac04d91b70afa11340c1827b056209cc33c829513950b6e5f58c0b02be2f6a14acb3f147e172450a8a05070a47847ac849f1bb109ce005809b005609ec02e844d030609cc14a85b4856301c400042a794da1ca45354295865616e414a82a70b7e093c38842ad8b721ca42df8ab5157a1c4424f912c854f25b42df870f0cb6157c507429592ea16fc387865b0abe28e213dc57d26a61912139c00b00ba026c015844d04e612f402e89ba84e7060c4e1425d861640720c1c57d043e159c81d92048137060c005802b09ae017404d84db0473285451f8a23148a3e9450241838016017401584d70136060c26d85b48307060c005805d0056135c04d8b3f0472136c12bc5bf0e321b2c387865b0e2e1794388824f04ae28f2127d1cf13f2093c4ff425785de04ac4fe8975145e1dec51c81a5218604ec2f9424f8a3a17c211cc4d709b60bbc2df870f0cb604ac38c86cb0e2e17944b689f71416281c50787711426419411493e90be5060e005805d0056135c04d818309b616ca0c1c05d001600ac26b809b0b7e060c38889c3239e136c4dc422f920e473c48041838b7e1c5c36f8551189629ec62682290a3a151c2b881a7046640da04dcee1043e07a40c1853d0a720ddc2aa839f07ce09dc17d825701fa1b04085809b12fa28dc52289b3149244e4502421995d638046e587771e85026e2df87110e1e1a8432d84b1137625b44d18a07141e217c457402b80ba002c04d8219045e00ac078ca3f167e272c85c81b7145a25f451b8a23148a26cc277851d05de4f7c3758ed10cba1ae49b2855e8057002c02e809b043208bc078802b04720d1c071c5b90b7e1c4407182410a3a093c9ef89a9134e07b44d2424f8942127c50b4241946228740f68a2681c728244d18a0701c6283a11cc34703bb28345128a2f03da286a015c02b0b7e1c442e481dd0b9216e48a6861f0c360c9424f93df0a3a276a117c18309d5086604d805d001615f4275827b0432154c24185a50fce159c13f8373085e0bdc17d91b907e1086610f8567085e14f2078c09b00ba03c410ac347137626fc4e089bd03db13bc25241e789424b0a078c00b01e2060c02e802b0b7e1c440f389c5232a082c29986a1229a243c30f41e7988e171c0eec62d2299060e10f94130a7903c602e84eb0137017400584e1013603c459f8183015e004c4e58a3f035b06b44d941cd839a24fa0d6c2ef217206dc3a581ad039b36c456883ff167208a40e3c5e9060d060e078809b09c201740c18a15147e42e40db8b3f038e302c5df81e717b5071e0db81ad85de28141c293630a3a29120c1c0f10cf201740db809b167e13846418c7f18a6057c62140f18136002c270805d01e2000405780ab0aa2060c0d680cf13461ca44d04013800207b4009830b1ed60cf419f82d7098613ec28d41bf959e2b647d28af6819f0bbc2e485bf0e22033c39485bf0e2216e432489ff037b128489640cf85de17242dc8a09140e033c50741b58d4216e42ae8d9701c6362a0d6c9ab030616fc387865b0e221a841778a0d16a603f417c830b12ea069651c8a1b27d622da0c1c4e11386060c5d28ba7175a3e945d141838b7e138425e81758e2e1b7c38886d114f63134622851d04524874782820b0ae20bec17b93d5034e3d3c48182330ea903c604d84e100ba08bc06f409b8016138410f853d0a7217d412b80f1000219d41c883e70bb2146c1ad809a82d71b042aa40f1843e14f4270920505ee011c186810b02a619ac042934e818b03142df87170e1e1c642f2865b0d561b2c07840d1828616fc38786ab01a105864d488b508ae1d5450c405d89b201720a2c2f7042e0f7202ec00b0006137c02e81b7147e027c89a89cb146e26cc2dd8a2d05de288c52288bf094614742fe92ea813f272c4d981b700cb0bbc516897d13c2288c52284a31096430a02ec00b0006137c032805d068e00040579135015613940fc8551013e26a44d389b1134a043c4d0414397522ec45d38ba3021f11bc304409f89ca137c04f80c50b7e1c5c38787190bca196c35586cb01a20bbc09580f181e2043c9758a21143a27e49dd855f15261a02087c8bd0e7e17cc45640f185de22cc51393eb142d03464df89bd25d6229a062c5bf0e1e1aac4b888a325d625ba04fc9730b7e1c3c32d809f05de22d422b93e91431027e1898c7080bb137c02e861b1012269a02ec0c50b7e1c442dc805d0b920bbc04f81e313a6276c067c4a32259027e4ea9065144d017606789bf136a171c2df870f0d56) (q (ReplayFast.packedGroup 6 0x98c28187f2847308e4120c551004d08e618692990dce008409a8675208e20bc4198a912356231a115c4e300050896861865f018d085603583f0842313b418a41f9875e4e2c17d41dd92ea25b4394896a836715cc1fe846f103106b66da8d7f173a06962de846f2581062e7018e011ade37940a4c3fd01c504de37c8af914ea2a2c57d8ad115c6018453185210b7a12843bc4109901e411a078c1b319dd03162de8108813f304c60a87291839024e30e8c0a8017002c46e4065a17237d46cc86bf1acd004e9c685b90126143c92190410422004a015cc450e5230d2009c6e50a3e09b425184c90e061fdc61982f307fa0df414d400b95d629d45458adb0c6e2a7a001c00b00560194057801305be05240c18571000625f41158a3e802f2b0c5718af315f609f4568400380ca02bc005801305be060c2c181f90ae205241a3800300560314078809f0b7e1c5c09b84db002e062c4d740178b7e1c3c32d87170dbe17242dc82ef034a1f2c00b8a0c834b0bbc14a81dd27fe090209bc5bf0e2e04dc0b0818b8f9626aa0b0cc0317ce1ca45ec413785de16fc38b870f0cb627ac3e581a4813f02bc16f81830ae20524000813702c2027c26d89c303ce179a04fc09f0b65060e158818306164ed20b0c14905be02bc6258ba5189a490c114827b041615c47d88183040e097209bcc4f18f632045d787290b7e30fc38b84830dbe47c42b893fe81e300ac2dc800b00ca004c0a482df0002000c3d1818b026e25944b681ad09b6120c04d91f10ae2058407841f986160ad20d6c975054e0bbc156418b8f4616e45668aef150e2bd456b8a730a3a127c1778f3c82930b7c000821f0a1215349638f530a7d0316015800b0026019416f80af0002000c27084d7278e45c49c681830a9a15c40c580c5029206b40fc82f1135507e62dc82ef0b7e1c5c38781f90f96005a0fcc7170e1e1b7c3e5865b062a36920d6c5b926860bbc2df87170e1e1b7c32d8295002e4ffc3948d788293033c4b6809b026e05240b0c2ef12c505262dc80f0826f147c2908aec81e31c043e58974819f2b345778abf15ea3e9456b40c592ca027c9a18ba7174a2eac6ad8ba2813f16fc38b86df01261f2ca068c7881272f1c62740138006024c00980c50472136c0784013812600ac04f8065015e000c00584e109fa004c09b8a471396033c59f8a3f09ae06b2071c7b10bf23d02067c9cb0df2087c26b930d21721d5c52289b305de08a429091db27be15cc32e8251060d024e0a48003013e033c0628161012616fc2ca87108127000c04f802b019e03140058065012605240b085c90b720d1c17782570b7e136c38780e3002d05862df871713461b7c5078f411425052601589af0056000c04f80cf018a002c0328093142216e41a3825709b6038c0ee40c5813e0194001802b0016087c33a830b03f20bb499d9123058e0b747a9853c8127024c062816102920a3c2d94161812608940a4c4db042903161398c4e8127087c33a830b0b7e07e417687110e2e4cec35086df224603140a482c708ea0ae462d809318bd033e005802b0006027c0b084e1054a27ac16a85b50b7216fc38887170e1e1b7c32d80cf09f20c541278a38862b1484357855e819f16fc38782ef0b9216e4067801685ab00ac001809f0016019427080af00260a9416a89ea854b002c015800300ca027c057801302c2087c26b82a505aa0c542df87110d4211d494b8bec862b087c2df87110e2e1a8436f8475252e36f47a08dc0860716fc8d18f4085ab268c2df87170dbe0d2c2df870f0cb622ea152c21f268616fc17787110e1e1a8432d8295252e11d46df42958cfa278c183416189c20584112827313360a3e2df87110e2e1b7c1478c79239e30f2147cf41139109ce2c08148844b313c63d8c3f19023e9462e4161843e135c2df87110e2e1a8436f80c5029211d494b8c54829331445d28f4118990316627847518b9027e4be802b00ca0004001800b0b7e1c4404f80c512f225d44b684c912dd031610f8e6a813f027c0b08974813f16fc38886a112da11d44b7409b89422b4a032c02b011e26cc005802b0006027c04d808f0df2031426d8149147e01944e54149801600ac001809f011e026c0628a15043e33bc9f692050cea03f40aa893b02924f1434f86a9250a10cc21c91770cfe4b1c8498a45054a30c411482d4818b023c33c80c5052a088e6308c8718fe314c6ad8c42818b087c97e8e8b046611b4163879726e9026e04786790135027e015808f0df219e4001800b0136089459f80c50d9a1b6c37a8299013e302c6078c1105961fb204fc08f0df219e4111809e844b023c33c809b043e26cc04786f90cf2027c26a86cd0e4219dc36d917721260a620d9cee1240a042c9e294111115027e62985bd0365026e37c8afb15f229d45458adb15a21484177849f0b7a43aa001c02b0016000c04d8225013e02bc89a82df030628fc2b8897d045726cc523827b1489027e00584d90136000c04f8a3e844b00ac04d800b0006154426f8225226a13940fc82a112fa07c44d98a470456291428e82291ed221ac1288573055643ea0f8ce0d1c1e37f47048c0703e235da112c00312fa26cc06285bb0cf21be40d982238b761b34384865d0cee1b6c3698299044a088a0d9c6f91906321c64485571e8103160628c7e81a308a452240c59c1a) (ReplayFast.packedGroup 6 0x16fc82387110e1e1a8435b865b02660c442af409fa502156404f87810f9e2dfc5c485bf08de18d424e8717057a0b3427984f10bca182c33993ba813f04d4585809f161104d62e485bf208e1c4438b870f0e321a8435b85e50cb61b2c2af832b062204cc5bd93bb1dfa1a02099c4a109964a5c1fd878a8227000c0038001045602bc27381e9019601fc06f85c902264c745b74113a5022d9c5a88b6508de18245b140df81be00d2081cc7116464c0461e40df800201fc1a380df03ce040c6358c5f03da31d2081c5bf0e221c5c35085e509560ddc29e85630ad215c42c9859105862c7c2378b1681bf2c646198c5126023122065c0012752087c29e82090d81027e23785bf0e221c5c35085e5252e16442b193a4806b000403f80350b92027c065931d14a1032e2e480cb15d229845708ad9064e13bc35e40cb8b92411c1938a5914aa043c52b409f8b924c74529407f8a9a130201ac347150229ec53f81ed14f9002e98e8a5c800f000c274810300fe139c0038113271a2cfc0058ced19ae30945df8cad19d232f4016c51d09420bbc3ea400ba71a2cfc01a8223064a002c0168d7d08c22f6a016c325005a04d46058e110812082c214402d864a2fac6cc82251b61002e192802c800f000c273810309d2002c08882fb0416001c04f8cd7195a33a443c8cbc813f42e40db8b3f006a027c06580df1afa2f6c28e884d2185037e19290b9036e037c1c281b72221037e5f588871b61032e1928b3f005b49f4016409f9886314c636887918fd00d60db8b3f15f229d45458ad115c62bcc28e82ef064a45ea003c0030016044417d820b09d2040c273813b000e238404f8035232a329c8ca8729196d00d659f8ca519c6206c5dc8ccf103e32d411485bf05de128438887170e1e4f7c350863d0cb6148c29284ad0956090c1228307006a03b41bf80cb1fe5001e001800b0222001c17d820b0afa13a408184e709c604cc0f185b30b7e1c4438b86d10c7a037c0af9195280e31341c28c3c82bf31e463790d305723bb4a02413383c604164148a828207000c0058111240a01fe001800709ce138c274845902264e3403f875a810f148425083fd0b7a1de203fc007000613a427184591e7e002c08984e7026e044409d82fb04164c8403f85bd1b32353c6da830907fa38ea03fc381271a1b3438587210cba19448bb83cb06b201fc04382bb1732430c5894087a71a1c8435a87090d46021a077cafd15862bac5718adb239a2bea043cc6d01de321a003c00309d2001c0db8003010e040c6768cd7184a2efc6568ce90a3a0bbc2dd84e7197a12843ea4103810e001c0db80030456139c0bc81031b0236dc70783850265040e59f82cb0206057c1928c43190631dc63f83850209057e59f810321e21e9c16d832d1886057c6414179967e08e4579413385fe384c7608e0e820b11bc3dd8f1281e718bc2de85a917d62b446d18db10556353a043c0070006002c088920507020b9c0db822b010e33cc6768ce1177e2a7c6568b3d045211bc161861d242233c40f48e2c810f08ac001800b0222481400380b1036e0e040bc810501e6021c09985bd0e4218bc32d857300ff01fc64340f39906302c6d880f3173105e66448c1115fa3b3c7098b9f257a44ec2af4087870206dc09985bd06a61c8431781c50d6a45dc2b885670ad20fec1248237201a021c25092d5099504ce6298beb16e20a4c1968560820b29d45458ad114c603ce19685bd246902c62738002800f000c2748006803f32ec66f8cc919aa1292003c22b001604ec001801f09ce04cc29785b90b7e1c44387865b0162307c0bc8729196e30545db8cb1020a465428e822905de0df41c3820d27be0c1c07988110946001a0bccbb5194e328464e8c1305de06f2058c7190d961c5c2f2881b0162339a099c52f0aa2023c8238339064a126c2d9813310520b2c31a9283132615c40d382330e520c4c61e4133864a05e461d40b1994a336440f85f2803f000c0058111240a08ac09d801f0f32293c823822705c620742df93010e2e1c643df87bd0bca1b2c2f9401f8006002c088808f240a0b9c11581e9003e04cc82385c70b92060458e930f18ce02c45d44133844e0b8c321881c803f20bc2bc4011963a30dc9808c628017002c001811309d20044115830d0f26007a03fcc0f21863842016cc072186382200fc76d271a1da41118723089242e417e401180060c3400f879309d2002c08984e300fe1b9c1b68023004200441b388430efa00b4902821f122100b61868eaf203a3cfc09b826921024bdc11d823d208645548448ff50352080414b86630266074c066843d1f463de483d802d03a1040e6298fe517d5007e12080030016044c9c6830d09ce19d41d08693070216f408184e10d9a0bdc36d820b003e0a641a981cb1c0a38047018f411801040e001830d09ce002c0898675026e48fc07e81130702040a11ccaf915162b0c5688135864a057a005c30d0006139c00584e9236e15f427188e508b220dc01082f923e604d42b480fd0326087c124827f0ffa16942a983ed07b64eb497b88cf118a230c40388c680170c341158239001619d4120400b8016189418682e719fa113a11cc003049e0c3472b8238849f0904001822b061a0db494c86750dce0b9c01180210022102c97b8135224601cc8ad90890722029c05280e107ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12842db85e921f60c1a016c007001608ac001800f09ce007400080af015600ac016807f010e0e141a78c0b1c02256c8e786ad25d63762043c5511bfa301c7048e0f045211bc81b90c7093208d203fc0070016000c00784e7003a1f040db805d97d636ac1778beb21720732016cded1be236647d28dc280572cfc0db8a7515162b0c5688ae315e600b457c401d9dc207a4065400f8016000c273800f003a00ac5b08b71170a2e740d08b9280570074007800309ce002c0db813704462cfc015805d1afa2f6c6b38d4f1aee201494382ef0942452a02ec02b04962cfc02d83fd00ba301c7048dab05de14842508f0680bb0ec4234405b80ca37b2015cd7f1b6a38346c78df4803b002c0078003000e08ac00e84e700fe04dc0158b131822024c607402b826e00ac020cb9f0ce22e72015c1b700560c9c02e80411c2a36dc70980871b0101060db818b035a0b0c30e8d7d018a36c2015cc8919061874643400f8006001c115801d09ce0004015807f0afa159c2b4844504c6003c01181f908221e6c9e7402b8456002c00184e7036e016c015808b17b630045f58b13182211bc2de8040811700ac005822b0006139c02d82ef01162e145cc822911e62de431c8127038e1aca045c02b064e002c115800309ce016c0f481b700ba022c70982291c0a377412884ef1ece070481a408b801606dc115800309ce07a402d802b064e012c02e82c30b7a00ac177800b0456000c00384e700b607a40db80b10e42484404586ab11124db2058ce0110d608a47b39011203a489c795835b26520ba406c81988117031c908865f08de0862025c2931b6e36c402582c3045238b471992b324b901766fb8d671b3206946f2402b801608ac00184e70056016e0db87b70f6629d45458ac315a22bac46e8ae314c62bf457c82ef0b7a128419380c723f204a4950915321d6197c08080ff027a0724278837b0a4a0c1418385dd0e69012e14992c11b6d010619392c0805732246218c7718da2ca4630801388de0b0c277875c8017000c274800a80230104142400b8006001c0058011261200ac058822b000202bc2df87110d6e0d1c00985b30096016c3b3810f160e2f7c5e78bdd015613bc804816080b72fbc5f181ed17e9012e09a8bfc80274c2400080af0b7e1c64365870f0d56196c38886d10e2e16e41a3801300b601742e482ef0ece04cc02580ab05be0a5493f87cb041615c47d38071032a47da02ec50f00ba08bc39492eb1869017662292eb1205016e35085b900b60bbc06f8b53202a01749ef89411b9a1484114855f1b9e0c1c195813d0115037e49c8d9125d63612009c0130d76172417781128027016c17780128057002c11580b10206041417785c9021100460038003261204340058551016208ac00385bf0e321b2c387865b0e221a842978347002200ac095813501be043e3948bd103da2f4a06fc0df17be2f3c0878bdc826b2f843948bd4825716fc38886a10e1e196c38c86cb00561c5c2f286df0da20bbc1988113026604ac06f413385de1ca40998d5708ba3542099c5b9093e12949ef84ef0a3a358a095c65b025604d40998d871a8a214c11493ff232a3c4c430837d070e0c1c838820d03923f1209ac74f0be624b2099c6ab0cb6049c97583070452364a089c1130e5235ac22e8d5e822724dc6c192fb27d100ae0158c0517fa2fd45eb810f17dd00ae1778013005636a402e8dd08057004c0158b5300ba25046aa8dcd10c208a409e830680bb12942778de727d6251a015cc8b1b2218246c240139b8a37e49f5894a802316fc38786ab0e220d1c24d85b30022004c02d850f005605d40f6854080b7016c637401380ba004c015410d845602c4005852f000e000c308810305de4c24084c1030b7e1c3c35588d900a60424156889882132b749758ad482070a9c53840118b7e1c64365870f0d561c4436881030022044c084810d0285044e58f8b17039e2c6a086c1092602016c9438c3c821331bc1078f208207227c54040df9b5206d45f4409f95e206fc560404b96d22d945b58cdd095d00d652d8a510e52294a005c0070002000c057822b09ce00d400593a9043e48143a180fd0222065c14593c5258e09241bb82b90b7e1c4438786a10dca1aac258804b0a5a365c44b8be880974a0c31a804b0ae62f944a68d9d1b264bac6c3404b9b3e11bc6a5400b806a08ac0018007015e139c1a3800b00fe012c04f8b97064e042204fc9e9064e205c5cd8b6f200e2e0a025c0af00fe0d1c005804a80ff0004284854d231614e497a8369023a02640eb810d02dd012e6428c4118d631d41fe85bf0e221adc86b8c5e80174e342dc804b001601fc3c0931d172a2dac5ad87cf161a2dfc5c483fd05de16fc250846f093a1c4438792750bbe18d427886990d6e149c29482bd059a10940b392ce80ff4a0404f80df16162c3c582807f1611037e17785bf04520c0c38887170e1e1c645c08b8b0fa61f445ae86a10bca196c3659295060e218409e85f2813f2db41818b068017002c98e8a4b14a6295c8038a5e8097027c081804b0606037c1618b2480972ea45d1804b175d037e181863522fe31ca04fca87150a29e45408a7f00ff14840d940358456000c00380af09ce00040f480cb00fe00d406f85c90226027c9408b11172e04cc5c1409f806a037c2e49281013e2d6c5828b550267) (ReplayFast.packedGroup 6 0x642be856904be0bec007923909be04642b2834300fa02ac2d283bb110902ae1f985bf0e321b2c4e689d713aa274c4e784ef24a501f600c808f0006137c08c832b0afa01fc17d820b0b7e1c5c38d863d0cfe01f42d282b9013f0d341218647045220f203ec5650afa15a408c834304be01f203fc97d00060064007808f0afa01fc27580890ad2259c15c82f905f6097c9e8925b0b7e1c6c33f809b06561a3c4b0409b863e024e7c4815a811315f42d281b908fe144c2b484870c8901fe2be84df0aca04641a1834100fa169499185670aee12d203ec2fb247200d61f981fa8033003c00182e7003223bc124803512fa278403e820b05ea09ac8d88e3d1c7e1734870863f1732434c589407d8006003c00c811711de00d44be826b040e0b9c03e843f0066096c8d8805f0b7a4aac878832b10d1017e6cc805f1a9d01f608a810b2472098403e8024806b23bc103824911360454085811701fa0b9c91c808f04c2009401a807d05ea422410582e7027615541e9807f0b7e1c44389864d13be204c2dc808924ea09c203fc5b90b7e1c4438b864d0c7a01fc86c841d0b8e1b3203fc2cb0dde3bac38e824680fb0bdc0aa82cf0aa215541c8853c806b48e40478261004a09244b38087006a082c7d0837700fd00d6173853908e2027c01a807d208d021e2a88555072214f410591850c9a1a8401586ef12f500ae52a921b14a50066173800305f6082c101802b010e006404792ab12fa00cc8d8826b0126092418e832b1c9a43c2019c08f19da00cc67940878056000c17d820304160b9c043897d01160924049408b86464e143a2408784160b9c1eb85c71c9e439c5be8b87199d01f61628e4e8033006403e84ea803301f40158537001e0e7499a82130fca176412482fb0f56080c10582f905ce026c17385bf0e2e17940598087092604ec00c903720de055c11e8ec4810f16fc38b863d0e22193424982e7010e018e16591890dde17ec831824707b2018a03ec00305f2137c015853706ee0bec10d820304160b9c007808b063a01f4124809b92fa024e4f08093173e304470982bf0452404a049c26b0596393c8098e4d21c20344589408b8a6e17442e985690ace0c6c37890f301f6053428d407d85f61eac105830f063e0c740b28f89049201fc03e89df102616e42df87110e2619343508089095609c2044d2bf018e2cc203ec07f05ce16fc38b863d00fa021e86c8809083901f62df87170c7a1c4435b864d0596462402d86ef1eea3cc4778905b048e0dc403e8cdd01da0a7418080c109ee131a03fc9670b7e109c388864d0d421bbc52a912114a501d6277914e80e301c46db8b9f21c637da038c0f30b8e16b443e8de48057154417d800f03fe00ac275405d8c96194c35a86ff0996165c6f2846f1acd016e8c486ef06e23374265402b80060be417d8551001e07fc10d85350aaa1eac101820b05ce48e40158437223a023c7c4838904d625f4010805b02b60fb428d85d3063a0924524808f12fa4aac135858f00b9016e20b808f038a14540fe93970bae0cac18d805b173e38546798c111c260afc114866880b7023c955805b00bb33b4019ccf1177e00cc071405b85961cb47ff85bd1c86386c20f8d4e806732b467883fd19ad00ae015803302b6489c191831f04be0d0c2e984c30a3500ce03583ed0582146c00584fb0ad2097c05e402b83b607ac0fe866d08bd003e0138003061a0be4477800f005609640478f2b05ee087c2a982f911de096413f92ed008a082c91c803303ea13ac0a284b306ea0ecc1f083e50b4a4eb42b8895b066e2552019c4df09161dcc016c5a50ba20c7a015c003061a0bdc17c88ef040a011421f857d0ace00ac7d090f30b4100ae001830d05ee0be44778205087e01141dc857d0ace19b4795854d0a6a1df401581f5275a1144455402b89be211c2ec8411279a1d4a007c003061a0be479588ef06da0bdc007821f04b209fc2a8808f20b23dec80f814104a20344953400f80060c3417b82f911de01141dc8205087e003c91c802b1f421cec1e1839101ee0c7c2e8856709d6120433680ad0aed00ae01584eb0056000c18682f911de0bdc02283b90a6a081421f800f07a614ac04e836d2472129c3c28367081607d41738c9125ee3f2c83d901d1df2415c03a806d00660e2c02880770522421428186830e56421a015c003061a0be447782f7008a0ee4102843f001e097c91c84df108e1dcc2ec831f0686174426185670ea6104200ec96d013649d2007c205008a48e42aa83971f41002e2c485870179001e6d18dfd1c06372c43a81848007000c26e8003000e4c2400184e90006001c005822b001e0074016800109ce02bc0db802b044601fc16f805d00b635f45ed8d771afe09ec2b8807123e2175c8fb847d2215016e59f805b0942021c1c2920b095620547084087980e382470682ef0a420ff438191c10cba1b6c108407f8056088c59f81b70aa201fc6be8bdb1ace36046a78d7f100a15cc11482ef25c101fe0f8805b00be12841c282a11f2a482c3438fa51bb5017e5f58db71b6205246da402d80023b849d4821f240a19d43a18539261a3c6c7a781970326469c9e292c727120ddc1f3873101de022402f8ebf1d7a3a0420f90fa803b000c003800f09ce007459f800b036e00ac3e0802d1afa2f6c6b38d4f1aee24d428e82ef0452)) (q (ReplayFast.packedGroup 6 0x4e147c4834102fe25f401085d100de01d404b91870862024ca05903d20e602cc833406f887201bc144409b811e154413f897d0136024e6768cf3012633c204dd40b20dd025e23b833307dd024e5df8ce90ae609ea044c00300c2096403f407d95c62b6c2778aea80eb05a41e688631c160384303406180060bec030808b0aa21e7c1dc80490076200c431406180c2000c17d82f9061a0024270821b00fa023c92b826b02ca024c04b853709c209ac17d821b24ae059403a92ab012610dc0bf80211f124bcc173808912fa026c132831d0656174c8d890f10b7a392c6cc8d8d09de368a04dc0a701760a8a04bc2e70aaa239c83791b100e9024e13583770fb5022624283ed0fd2056a03acccb19ae32f403a8ce080fb002403e85370aaa000c17c830d05f648e403f825f0112024c010812f08ee025c2b3840306e6085405e4097a72e085400540939f1214dc285817f080a06c41ba83e502b5022603f825f05f248e418f8089068617440a78477138e159a044c2fb24720c7c07d85d1062e142a03fc31d0ba215a203ec00900060b9c17c830d05f648e41ca850b01d614d410d92f30276208481b906f052201f418780f921363e5418081ab066a471a03ec5d110b50186272800880331dac93f400f80fe495a004c0032472003c00c8851001223bc08b810b11f20964012808f00fa13ac0448093012e154c0b483a503ee427c03090a3238a1f7c8ea409791de094c24582c127860c7c2e98ee90a3602f40a883c707e1024e93783a706de122c16093c3063e17442e985a50a36118c3454089822e13ac4289239043e4f1429c82f702a602242cf82c10a3613ec3424089a58e025c21a81b90b9e146a03ec00f0012045c00c800311de096404788f910a248e4085802504a603f402a801700fa180c0f8407d8aa2045c91c8869068601f419784c307de0fe41e3806b017901f61a1811724720e9c1b784c30ba60fdc0a8851a80ab087c9e2839104990026001800f0032015400484eb00fa12d417d821710a248e427592050112462c1c78859004a168c2d3812f091e1bf2044c36b24720eac0448859249e176a044c5a30b4e174413a8f7080fb000c17d821710a248e4275836b240a0be42a98885071e0ddc1f583e7004a04bc03e86410126176a03ec00306d6023c2d285710ba20c741248a47095228fa016cd7f17b635f413d8d768013000c00c805506d6023c90282fb09be00240168169074e0e940fb909f00c2428c97690ff0461018691083bd1be24a74708402da47245c48c588588013000c91c800f00aa137c00c836b011e0bec90282f90aa6122c1608061001201f401083c702fe2164016407d86d6122c85c820b272e16942ed8165147e28b45028a150e5e291a004c48b058248e40fe83f10a3601ac27d800910b21692030c7a902fe0c7c2ed861480ab0154275805500060064902855105f6085c10182f9001e01f40478061065e0374044809b00420f1c057806b07c61a441608f70815f0fe42468691063e3e24411817e8137200c8df815707c6146a044c85124720fd41f7806b08f61a440bb83750049005e57d801715fa15cc57c4061a40a1ea493781f9074e0dbc0308ff705f60be4136813b2472094c13f828301120fa40ab806b05821fbc28d40898a0a39e473983f7005e146426185e1033618a2030c061002e0bac57c407da40a0bec428923904b247fc28b938502fe0d0401087a900fa05a41e680890d1217bc7a582c8811311b406d82c880fb130c1f78131272e15aa02ac0030032481417d820b001e137c02a850d011e03bc0f885310d9e291c36c8a4913663d04522405585f6214426f920504b247fc28b8f8906820154037c70d0bde056a02ac289006b11b40c4815a8033003c01a811709d6003c01a8117000623bc00c8055087e008c10282f725fa054c0aa83af00fa154c037407d89163d5c28d4055800600d4477801904be02248aa93230d2e44a49e18491268a0c7a01ac07d006a137c02a403589d600d44f0407f886e1d1202ac07d00fe000c17d82030032003c91c809b22aa4c8c057911d0e8a05fc10d879d223e4a941e790ff063a0d04363805481632e641148b12815f000c04d932305f6080c91c857d0ad21e349e884910b420eec057879d0ace0f2402ac9f513660154522409b8112026c18e938506821b1c30a409b85f6447491c82052236099421b8745014e16143ce86070b4a146404d403580fa09ac03f8003006a0ae48aa80b106460c740b2817f065600843f292ab015a43c433b85ab145a28149838a4680ab08a402a40b18032137c01a82fb040a4a942b283bb096900d6001801900fa09ac03f82fb040600d4191831d270a022c0b2817f06564e9c30a8021079a1f949e680b113ea288c4d9884f148902c61058599255602b433b864d0d6e1b342d580b1057e394472182790167156c52340b1973a2e1486f8b60815b4af44cc40358006006426f82fb040a00d488e8265086e1d1405380bb0b0a4e9c98c4035800648e426f82fb0afa04643fe825f0b4a0d0c01a407d80fe000c17d820b05f200640079239011e15f42b4825f00fa13ac04482b926461e349e8925b0922026c2d0832b0776027c05780ad0b7d02be3cf81e10aa502b638886a10f3a02ae4e689d113a64b744e7409f8b7e1c5c38d863d0cfe027a03ec003011e) (ReplayFast.packedGroup 6 0x13a42be81190aca0d042a983f30b4a4c8c9d84037801213a400e8003001200448f9801b0f3e139c0fc855100ea00dc001831d06461e7c098856e806f1e7c1dc803b00571544401807480272bec5618af315a21cbc5714011800600248f98171043e004c27484e309ce378c2be81190aca159c2b4832b06820c6c2a685350cda004407e8111235a0bd40c9877d275a00ac228892a805716fc388871b0d4219fc235802b257a1144486402b919a4a5446840119bc647cc91c82f9061a00ac0089129033100ae41a85a503aa43940cc4013801213a4009401f8682097c15b4013800648e400492f5002633d402b91f305ea046c088821f1042082c0b8801d0036102c00f86610ad1007e28191ad05ce092430280bd003e00dc97b8f7901c245b4128909910d5007e07e82e7003e4bdc844912302a201cc1f683eb07ca41ec7e58f791df2421c842907d096e108c2838d52803f00ac4099275151d004e001800923e6087c00e801b00fe00248f9821f09ce007400f803700b632b46798b3d1996335c0098ce080b7000c00491f3043e139c00e801f006e092400d82e71042082c8d890b900920f4c02d832904f201c432786510ae218ec33d804b0ace091c33385c71c3e0fec306805d1bed012e19491b1070616f40258bea80b72e3c5bc8b851db613bc3ae8b9e80a316f41498e448093155483740379586298c5688afd15c62a7c575807d065216f42e392a0803f00248f9820b043e0be4186813b19ea139c00e824900920b9c028800305f200742df87190d961c5c2f287110d4200248f9820b043e0c3409d8cf509ce09240248813003e016c01b853706ee051c2558811101a17cc659405b85ce155429b906f06ee0b0c2558b2c80a3000c2df871b0cfe1c5c31e87110d421934124821f003604ec97a820b2472018401b853706ee0e44376832b257a058c8c482cb1532014412380cd00b500de302821f00360be497a8171247214d4031831b00de00dc0ab819880df01bc0ad8199080202642e8802101524ec2037c1df03aa002c20593cf0acd018e0b89239063e1bb4913840b03aa1f5c05e405b8b7e1c6c33f87170c7a1c4435b86a1257a016c20e8b77171a2d7c0b191370c11016e2df871b0cfe4af438886b70c9a462491982cb15320a7c1b8857106a2110c66e856707f6016c2628079033a141c31340618926084c2aa806320de42ec863875f057e2d345af40498b7e1c6436587170bca1c44326804900c2411c2e38a570dde2b82024c791009101861948a5114c2195c52c4049951a2a7454a87950be5007627180098092000c004801d00c223bc037808f12fa024c47c82490136082c17a827f014e120c2d285d10115029e2a990888137081c91c82f7061a05540858115004a0b1c140809709060e3419983f0812f154c98940938012000c00e84e5009223bc030806f011e4aac59f8207049203f4007876f04d6008c12d820505ee055400a82c70572455499182e501ce03649e18419063e0ddc195869d21e243841078ce8802b2b4400a8ada80df000c91c857d04c24dc418b830d0216045401240618012000c030846719dd0186001800909ca0124477820701fa018404792ab087e1dbc13590b9040a14f417b837702aa01bc163915527860c7c19589e1015a19dc35087ea80df454c5684061800648e400e800909c20124477857d0232159412f8567062e0cac1a1854d085a10bc1b991ad0b4a14f415c912921fe082c17a850b275a03d49c9890d1192027c495401d803a000c024855100c24c944778259011e154410382f7061a0554989897c80c300742a88003009223bc103800905ce018404792ab001e081417b88250e92055459f82cf15f62be45318afd07aa2a7a030c2e70aa2081c001923904c24dc418682f50296054c0aa813b021604548a48025062e10148008fdd20de3b140029037218203248ec85d5052217b49cd90ca803b002402480fd01e2139400e90b904d6018466b88711979018600480f1003a000c02488ef00c2081421f82f5008a138491c806f05ce3cac06b91b120ad0076004800301e20124477806109ca082c12480fd003a204c2df87110c9a1a842568271165a32ec95f8a8e803b000c024800901e223bc0308205087e138427282f5008a03f491c801d00df042c383888b072a0c5c20285550ba20c7c9e1914708760f841ba402b8b7e1c4432686a100561bbc567929515c1007617381f520ae3f2c00e82cb10dd018691c82f7061a042c4458e6b0aa9012600182fb0416002491c806109ca01bc024821d06d6024c191831d270a05941a084890ba617442d085a5273a216404b843b07f6023c85c8a3f148e49fc36786b5099628b204bc3df085e118a049c00305f6012413f825304920024030836b011e01bc105923901160d0c244861481170dac18f80890ae2175c39985a48113291c00c8a3e80930024001806100de138417d92390116081489e83b9001e012401d81190aca097c1a185530912271c21d406f8006002403084e105f20c3417d923908ce086c0379257086e4fb47c48089063a0d042448615225243fc0ad4089a23647b405d85850d9101be105857d023215942b485670656153429a842d06e6169415c93d1272627344b4809f13e9018600182fb05f20c34004923900c203c42a884e10112023c04d8323063a))) (q (q (ReplayFast.packedGroup 6 0x15c401585530b45005e001800d041600140088009063a005c1248571003f023c044401d806e003417a830d002200140478013000e000c2a8878f281600741a0906f0e1a17bc95185da803b082c04780150f1e502c2a88821063e0c74913827f1eea2854809905b005a0c0424f8bf2801b002426d801d00060bdc18682fb02160454003800910e648e4006827704aa0c6c01281bb0d0a0a349e08614801b000c00e83410022001404782fb05ee25f411a800c803b000c91c82f7061a0bec0048007063a081c0088005011e25f40aa8873003a005c2c18685058d0076047897d040e00362a882a8800f002426d8011000a023c00180070416004c00a800d05f201141dc8033063900360088005011e001c10580130006002400e84d7002a21cc0068139003e00ce1958033147d007e17a801f063900ce13588f124d233c433b80ac803f47b41dc87590076056a00ec30d1059005657d8ac315e62b4456d91990f05004e26c8008800f000c9f38013000a023c135801100060bec07e882500120bdc186801502aa21cc91c8097058e4c8c003919107e6167400f4007802200140478003104a0bec17b830d02a6055407e800909ae09ac00a82c72646025c009889b0b36167c00b83410066008c92b8265099e001c00e82af1f6900ce0fc81e0805721cc91c85a507e6007e1a08017863e133c2eb4013800a023c00882fb01fa209400482f7061a135c44d815514920b9c047826b002a041c2a886710026081c137400580220024001800509b6007c10e8016803f08b417d40058012136c001800910e60044002800d027248e426b8017008a00ec17c830d003e04641a0802b2252056a015c57d0ffa16941f98552803f00440048005002e00ec26c879f03f21e7c015401780064d7c03f40058022000c17d82f7061a0454085800900fe098400b82e700060bec17b8153022a042c0aa814b040e098404185510ba20012008c00909b600dc00192390012004410f801f223a05ec91388730066047426c84cf00820c741a085d1008622a402488b10b4901263da815c8087000c1a0821f24720c3417a8043264644a49ca815a808718542d187b52811010688d87a08067004410f801f011e0024001911d247205ec285803709b225f4173821b104227848d8826b00661b0429b8041063a0cac056867709a20dd452383e10b8a014436640418416023c4be80410492012c2e28a46806f135c004401f8012136c0018009002201fc12f82210436136426b821f104221cc00f857d0232005c2b3832b06360dcc206803705ea042c0fa901d1f96422c83e8543117100de1fd923905f203ec1868121029e012401b89f5140a28dc5118a15093e4b5a01bc0370b7e1c4438d86a10cfe010a024c54d07e64642021c043257a02aa021c989130e262c96e8984806f25844b18967246e16c493d401f8006004403f801f1042087c124820b04d60b9c4be89e1236239248088e4721c202c2019c2e712fa27848d88048803f004410f82e70006088410d80092472135c26c809d00fe097c124882110e6007c07e91ad05ea00cc01b810b0e0e020c39d800b0ba201ac173877525ee021c5334037a35a136426b84bf061e047c423877303ea03ac19085d10ba6159c20680bd017e3be47bc901d20ae3e8c7e5908b210e01dc027819f052218840b6401f80060044110800909ae087c04e84d905f20c3401982f91042087c173801f0442027491c821b09ae082c4398037004205ec07d8321281e053c19585d10ace103405e80e908ca010c2df8717111e18f404f8f8b0825010e4bd896112ce0b1431a4037a472087c110821b09ae2084439850b01061b042b8800b0b7e0acc035871707661b7c45080430b7e1c442dc82e7006e1b32021c6470a9620f201bce491c3208f471a40338b72124c2aa87dd218e39942df8f0f2182107c3888aa10d990046001800910e648e417b82fb061a055408581150022119c11693c50a7209dc047820704aa009404286c1250a01544be82c70d0a166c2cf84ff08c5004600182fb05ee0c3408a810b001203f40aa8825002214e426d809d25fa40ec9fb8017011e09ac00a82c7254a166c00e82af1ff6291a00ecb9d16f221b45b840178afa020a008c00324720bec17b830d02160044047826b01fa0554412801527ce0b9c163401595f6171400a4013811e0b9c163897c802314e429e81e927ca05aa004c003247200240b891f30416004400e803700ae023c00b84e909ce004c13f804325da0c34346908105f23de402e80fd22da400c06988648027002401b801709ce000c27491f30022015c10b8fe9003a082c0b8923906460c740b28173031e0d04012828905720b8442c86fd011e42e4009803307e60f1c02d90b907f6118c276805d00ca131c35c86d30d4602d202ecd771bda0ff4706405b811e001c85c805b00be019443c84cb17b601746be405f9ba637b46038e0921ae0176869863b0d71016e6da8dab1b3249fc48a84ca8087139c302827f00660fcc04885830b4900ce021855303ee42aa00bc00909d200248f98011006e015c00e820b09ce023c85c801700be00cc0f8805b09720e140918d7f0ae611ca016c1f1041609fc02d84b9070a048c6bf85730059016e3e4853080af000c7f491f50ba2145a01bc01d0022000c00491f30f3e00dc00d81712472) (ReplayFast.packedGroup 5 0x137c26c91150b160d5a006c0070006001419d82fb001a47dc0c88fa6801b000c17d80052376001c12982592232489c10383190676000491c800909ae21cc26c8773108e00fc01c80470a7a003c27f84d305ae0d8c163866f001a15d2007c33b0bae15440ec400d858e0772004d1bb04a6096419d8868800f000c00283192232001c004804505ea1dcc00692b08013001c105800500060cec88c922723760c6400082f900120ae41ad911725b6003c08c92b324ba46442a8853507e20dcc1e88567004215c42e78695117e005e2df87170c7a179400b801904863f3c061875127760c0447d4017a506236a009c95f129225144a8936d256d003e00180052376001c00492db067648e4007864503860d22007c4d723764b6c88c9399014a184c0bf80210bb1002600182f9000e1eac00291bb040a0cec88c9227040e00041e9831906c607148d49109001244543fd81f304ca03942ac81192322154429a852b07e20ecc1b985670ae2173c0098575002e08fc00740179d663a043a6916c802716fc38b87190dbe1b2c00980170032144400e89590a9623ea00ec05908de238a00cc94f00b223aa00bc8db119621844694013827e004c98a823f1cee3acc75f8ec30e9a00bc22080d4802725cc288897b08de25aa007c95f126a028c4a84009a3520c640f790f5067648e43e1800b0bad001e001800506320cec8dd82f705f6001c0048119001e1d241da815904c9003e00180050012004c17d84d90676000418c80070232446491c93c3030e003c05280b9038601b41b1802307a2175c0d1859b07ed004e9e980008013000c002800106320bec88c80090ee6211c01c80470023200c29e85508013002400182fb000a0c6400382f70022136413340118006001488c82fb06760d8c006c4d9030d002600182fb000a446419d91bb04be13649e18187014a0282003c33b2232135c9e18187016e02940e183630bae0ba42be84df0edd001600484dd0012136c0038019002e00dc00680050006002443992390026153c00882d905c2176c42c86fd099e134401690ff011900460038017000648e4009801905f20044002800d0416002443980a7005615c437e806b0c66007c0c88e888027001c00c8003002e0be4009800d043a00140088009108e1dcc01387370bb6174401585528033005c17c80fd0022001401b800d0416004c047801503e2041c93f86c30dad005e00180170682001c00e800d05ea0c3401b821d042e0024439923900320c8c0bd9227099e1344012803505120b8432088590dfa056c87f802d87e6211200cc011000a023c51f8007003a0034001820b0012092413f8a470032)) (q (ReplayFast.packedGroup 4 0x6bc1698eee8023008c09f801f0df6463c034400f86320cec8dd800f09ca138426d8119088a1dbc8f682fa801f0c6488c800109ca003c17d8773108e0e6c01c8010801f0cec18c911923760004270800d002a003c8f692db02b1003e91c84db04be1d141cc800e802b0cec05291a927320d8a007c17f08ee008404a843a801b3b5431840078006001488c92272376081c00083d306320cec1a39239061e001c1368259001a082c10f828304fe3d741b182f523524424307800f0b1a060c2c1845b0dfa1f8405f801909d6133c1438023009a00a400a806700a642fc2f69315035e4964169829d2021005611f801d0029008e7558e8103560b4a00ec0cf003a490c55d4019800648e40028007001a087c8dd827f1eba0cec1b19109001e46a40c186fd017e160c3f083190c1e4464000845b0b1a0bd4141826d244e059410383d3068e0c3c25384d902fe442c010939700320a1c85f81af05a63aac7b98f2f20c200a425b803080330a1c00f801d00322b0a00fd315047e39dc75b8eab1d023b0c096812505a5006600c801d827e007475f841f1d7900760148f450e2a107c168906880332adc55c91e91569003e18c91a90c1e46ec129825906764464007801909d644542678746803346a419d911900020e2428a80210f52175c9cb83f0801f) (q (ReplayFast.packedGroup 3 0x3fa412982550e721bb405483c709c6002c4138319000201542a8803c8017115422985d68013001c2748003000a4464003817306762acc0b8922702ca0c648dd800124720024302801b00f60464006800b0de60ae4959925d0d92140c9ca91910ae2063478e855105f61b0410580170025002e19d81712232006c08c800d2472079400585668013138c003c003000a446491391bb040e0cec003800f09b60044004818723ed004627091bb04a6136c12c826d083600041e98319067644641a39239061e0be417d828304fe0d8c8d49109222a0d5c885808102fe11dc0be80bf1f9a00842c6828707a2008c00890bf24e6) (ReplayFast.packedGroup 0 0x648e4002800123760cec00381710012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31342 : (runProg 6 (evenMask 217) (s31342,get4 s31342 0) p31342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h46 h52 h54 h64 h84 h90 h94 h108 h118 h123 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4404 u115 115),(R (R (R Z7562 u44 44) u52 52) u108 108),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5008 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R (R Z5492 u91 91) u124 124),Z1894,Z1894⟩,⟨Z3382,(R (R Z5845 u115 115) u124 124),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4654 u115 115),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5108 u84 84),Z1105,Z1105⟩,⟨Z2067,(R Z5577 u115 115),Z2067,Z2067⟩,⟨Z3620,(R (R Z6760 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z455,Z4815,Z455,Z455⟩,⟨Z1358,(R Z5209 u91 91),Z1358,Z1358⟩,⟨(R u127 Z2443 127),Z5659,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3833,Z7009,Z3833,Z3833⟩⟩,⟨⟨Z649,(R Z4923 u14 14),Z649,Z649⟩,⟨Z1724,Z5288,Z1724,Z1724⟩,⟨Z2855,(R Z5750 u124 124),Z2855,Z2855⟩,⟨(R (R Z4103 u14 14) u115 115),Z7266,(R (R Z4103 u14 14) u115 115),(R (R Z4103 u14 14) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,Z7605,(R u65 Z32 65)⟩,⟨(R u90 Z910 90),(R (R Z5026 u14 14) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z5517,Z1931,Z1931⟩,⟨Z3443,(R Z6195 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z318 71),(R Z4724 u124 124),(R (R Z7804 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5127 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5600,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3708,Z6813,Z3708,Z3708⟩⟩,⟨⟨Z493,Z4842,Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z5229,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z5683,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3873,Z7100,Z3873,Z3873⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4955 u14 14) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1755,(R Z5418 u91 91),Z1755,Z1755⟩,⟨(R (R Z2925 u118 118) u128 128),Z5771,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R Z4158 u84 84),(R (R Z7349 u44 44) u108 108),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4508 u124 124),(R Z7647 u28 28),(R u65 Z67 65)⟩,⟨(R Z991 u28 28),(R (R Z5047 u14 14) u115 115),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1986 7),Z5539,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3519,Z6503,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z335 7),(R Z4751 u84 84),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u7 Z335 7)⟩,⟨Z1194,(R Z5145 u84 84),Z1194,Z1194⟩,⟨Z2310,(R Z5618 u107 107),Z2310,Z2310⟩,⟨Z3756,(R Z6876 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z551,(R Z4870 u107 107),Z551,Z551⟩,⟨(R u127 Z1594 127),Z5248,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2629,(R Z5703 u124 124),Z2629,Z2629⟩,⟨(R Z3976 u14 14),(R (R Z7154 u44 44) u108 108),(R Z3976 u14 14),(R Z3976 u14 14)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4972 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,(R Z5443 u91 91),Z1782,Z1782⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z5793 u107 107),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩,⟨Z4206,(R Z7434 u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z159,(R Z4584 u124 124),(R (R Z7714 u44 44) u108 108),Z159⟩,⟨Z1067,(R Z5070 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2023 71),(R (R Z5557 u107 107) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3577,(R Z6647 u52 52),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z367 71),Z4772,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5169 u84 84),Z1224,Z1224⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5636 u124 124),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3792,Z6965,Z3792,Z3792⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4904 u14 14) u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5266 u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2743 u54 54),Z5726,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨(R Z4065 u14 14),(R (R Z7211 u44 44) u108 108),(R Z4065 u14 14),(R Z4065 u14 14)⟩⟩,⟨⟨Z796,(R (R Z4989 u14 14) u124 124),Z796,Z796⟩,⟨Z1850,(R Z5466 u91 91),Z1850,Z1850⟩,⟨Z3326,(R Z5818 u115 115),Z3326,Z3326⟩,⟨(R Z4330 u91 91),Z7493,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4422,Z7572,(R u65 Z19 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5013 u14 14),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1908,(R (R Z5499 u91 91) u115 115),Z1908,Z1908⟩,⟨Z3388,(R (R Z5855 u115 115) u124 124),Z3388,Z3388⟩⟩,⟨⟨Z263,(R Z4666 u124 124),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),Z263⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5112 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2072,(R Z5584 u124 124),Z2072,Z2072⟩,⟨Z3644,Z6782,Z3644,Z3644⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4822,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z5214 u91 91),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5665,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3840,(R (R Z7023 u44 44) u108 108),Z3840,Z3840⟩⟩,⟨⟨Z680,(R Z4927 u14 14),Z680,Z680⟩,⟨Z1735,(R Z5293 u115 115),Z1735,Z1735⟩,⟨(R u127 Z2866 127),(R Z5757 u107 107),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R (R Z4116 u14 14) u124 124),(R Z7276 u52 52),(R (R Z4116 u14 14) u124 124),(R (R Z4116 u14 14) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4462 u124 124),(R (R Z7614 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z926,(R Z5032 u14 14),Z926,Z926⟩,⟨(R (R Z1949 u46 46) u54 54),Z5522,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3470,(R Z6255 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z322 71),(R Z4738 u14 14),(R (R Z7812 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5131 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5604,Z2145,Z2145⟩,⟨Z3715,(R Z6829 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z514,Z4846,Z514,Z514⟩,⟨(R u62 Z1515 62),(R Z5233 u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2525 57),(R Z5688 u115 115),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3877,(R (R Z7114 u44 44) u108 108),Z3877,Z3877⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4959 u14 14) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,(R Z5423 u91 91),Z1760,Z1760⟩,⟨(R u57 Z2935 57),Z5776,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z4172 u84 84) u115 115),(R Z7375 u52 52),(R (R Z4172 u84 84) u115 115),(R (R Z4172 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4534 u115 115),Z7659,(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5054 u14 14) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z5544,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3525,(R (R Z6519 u44 44) u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z339 7),(R Z4756 u84 84),(R Z7848 u52 52),(R u7 Z339 7)⟩,⟨Z1199,(R Z5150 u84 84),Z1199,Z1199⟩,⟨(R Z2319 u46 46),(R Z5622 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3761,(R (R Z6897 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨Z573,(R Z4881 u124 124),Z573,Z573⟩,⟨Z1614,(R Z5253 u115 115),Z1614,Z1614⟩,⟨(R (R Z2637 u52 52) u59 59),Z5711,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3998,(R Z7165 u52 52),Z3998,Z3998⟩⟩,⟨⟨Z776,(R Z4976 u14 14),Z776,Z776⟩,⟨(R Z1813 u107 107),(R Z5448 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5799 u107 107),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4224,(R Z7448 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4602 u107 107) u115 115),(R (R Z7723 u44 44) u108 108),Z164⟩,⟨Z1074,(R (R Z5090 u84 84) u91 91),Z1074,Z1074⟩,⟨Z2041,Z5562,Z2041,Z2041⟩,⟨Z3594,(R Z6711 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z386,Z4776,Z386,Z386⟩,⟨(R Z1231 u84 84),(R Z5175 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5641 u124 124),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3806,(R Z6980 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z618,(R (R Z4909 u14 14) u84 84),Z618,Z618⟩,⟨(R u1 Z1663 1),Z5271,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z5732,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨(R Z4076 u14 14),(R Z7225 u52 52),(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩,⟨⟨Z801,(R Z4994 u14 14),Z801,Z801⟩,⟨Z1857,(R Z5470 u91 91),Z1857,Z1857⟩,⟨Z3339,Z5824,Z3339,Z3339⟩,⟨(R (R Z4350 u91 91) u115 115),(R Z7510 u52 52),(R (R Z4350 u91 91) u115 115),(R (R Z4350 u91 91) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4431,(R (R Z7584 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z880,(R Z5017 u14 14),Z880,Z880⟩,⟨Z1919,(R (R Z5506 u91 91) u124 124),Z1919,Z1919⟩,⟨Z3417,(R (R Z5864 u115 115) u124 124),Z3417,Z3417⟩⟩,⟨⟨Z287,(R Z4688 u124 124),(R (R Z7772 u44 44) u108 108),Z287⟩,⟨(R u7 Z1135 7),(R (R Z5118 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z5590,Z2076,Z2076⟩,⟨Z3663,(R Z6796 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u90 Z478 90),Z4832,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1450,(R Z5219 u91 91),Z1450,Z1450⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5669,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3859,(R Z7043 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z689,(R Z4931 u14 14),Z689,Z689⟩,⟨Z1741,Z5299,Z1741,Z1741⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5762,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4137 u84 84),(R Z7285 u52 52),(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4481,(R (R Z7623 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5037 u14 14) u115 115),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u110 Z1959 110),(R Z5530 u124 124),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3489,(R Z6411 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4742 u14 14) u107 107),(R Z7821 u52 52),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R (R Z5136 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5609,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3722,(R (R Z6852 u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R Z540 u91 91),(R Z4854 u115 115),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1564,Z5239,Z1564,Z1564⟩,⟨(R Z2585 u54 54),(R Z5693 u115 115),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3895,(R Z7126 u52 52),Z3895,Z3895⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4963 u14 14) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1764,(R Z5428 u91 91),Z1764,Z1764⟩,⟨(R u57 Z2944 57),(R (R Z5781 u115 115) u124 124),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4180 u84 84),Z7400,(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4554 u107 107),(R Z7688 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5062 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z5548,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3531,Z6529,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z343 7),(R Z4760 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,(R (R Z5155 u84 84) u124 124),Z1205,Z1205⟩,⟨(R u110 Z2330 110),(R Z5627 u115 115),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3776,Z6912,Z3776,Z3776⟩⟩,⟨⟨Z583,(R Z4887 u124 124),Z583,Z583⟩,⟨(R (R Z1631 u28 28) u64 64),Z5258,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),(R Z5717 u107 107),(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨(R Z4014 u107 107),Z7173,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4981 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5455 u91 91) u107 107),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z5804 u107 107),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩,⟨Z4237,Z7461,Z4237,Z4237⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4622,(R (R Z7729 u44 44) u108 108),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5096 u84 84) u91 91),Z1079,Z1079⟩,⟨Z2047,(R Z5567 u115 115),Z2047,Z2047⟩,⟨Z3611,(R (R Z6727 u44 44) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z398 1),Z4781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R Z5180 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2403,(R Z5648 u124 124),Z2403,Z2403⟩,⟨Z3824,(R Z6990 u52 52),Z3824,Z3824⟩⟩,⟨⟨Z628,(R (R Z4913 u14 14) u84 84),Z628,Z628⟩,⟨(R u65 Z1692 65),(R Z5275 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z5738 u115 115),Z2825,Z2825⟩,⟨(R Z4083 u14 14),Z7241,(R Z4083 u14 14),(R Z4083 u14 14)⟩⟩,⟨⟨Z805,(R Z4998 u14 14),Z805,Z805⟩,⟨(R Z1866 u108 108),(R (R Z5477 u91 91) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3353,(R (R Z5830 u115 115) u124 124),Z3353,Z3353⟩,⟨(R (R Z4364 u91 91) u124 124),(R Z7520 u52 52),(R (R Z4364 u91 91) u124 124),(R (R Z4364 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4442,(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5022 u14 14) u107 107),Z897,Z897⟩,⟨Z1923,Z5513,Z1923,Z1923⟩,⟨Z3427,(R (R Z6015 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z296,(R (R Z4703 u115 115) u124 124),(R (R Z7791 u44 44) u108 108),Z296⟩,⟨(R u7 Z1143 7),(R (R Z5122 u84 84) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,Z5594,Z2080,Z2080⟩,⟨Z3672,Z6807,Z3672,Z3672⟩⟩,⟨⟨(R u90 Z483 90),Z4838,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1469,Z5225,Z1469,Z1469⟩,⟨(R u110 Z2495 110),(R (R Z5678 u107 107) u124 124),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3863,(R Z7072 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4935 u14 14) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1750,(R (R Z5305 u115 115) u124 124),Z1750,Z1750⟩,⟨Z2910,(R Z5766 u124 124),Z2910,Z2910⟩,⟨(R Z4143 u84 84),Z7298,(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4494 u115 115),(R Z7633 u28 28),(R u65 Z63 65)⟩,⟨Z971,(R (R Z5042 u14 14) u115 115),Z971,Z971⟩,⟨(R u110 Z1968 110),Z5535,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3509,(R Z6455 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4746 u14 14) u115 115),(R (R Z7827 u44 44) u108 108),(R u71 Z331 71)⟩,⟨Z1182,(R Z5141 u84 84),Z1182,Z1182⟩,⟨(R (R Z2210 u44 44) u59 59),Z5613,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3737,(R Z6867 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4862,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1582,Z5243,Z1582,Z1582⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z5698 u115 115),(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,⟨Z3927,(R (R Z7148 u44 44) u108 108),Z3927,Z3927⟩⟩,⟨⟨(R u71 Z742 71),(R Z4968 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,(R Z5437 u91 91),Z1770,Z1770⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5789 u107 107),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4184 u84 84) u124 124),(R Z7413 u28 28),(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4570 u115 115),(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R Z5066 u84 84),Z1058,Z1058⟩,⟨(R u71 Z2018 71),(R Z5553 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3547,(R (R Z6563 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z363 71),(R Z4764 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,(R (R Z5162 u84 84) u107 107),Z1212,Z1212⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5632,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3784,(R (R Z6955 u44 44) u108 108),Z3784,Z3784⟩⟩,⟨⟨Z593,(R Z4895 u115 115),Z593,Z593⟩,⟨Z1640,Z5262,Z1640,Z1640⟩,⟨Z2719,(R Z5721 u107 107),Z2719,Z2719⟩,⟨(R Z4042 u124 124),Z7195,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨Z790,(R Z4985 u14 14),Z790,Z790⟩,⟨Z1825,(R Z5460 u91 91),Z1825,Z1825⟩,⟨Z3317,(R (R (R Z5809 u107 107) u115 115) u124 124),Z3317,Z3317⟩,⟨(R Z4246 u124 124),(R Z7472 u52 52),(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4634,(R Z7743 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u54 54),(R Z5104 u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2059,(R Z5572 u115 115),Z2059,Z2059⟩,⟨Z3616,(R Z6746 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z424 65),(R Z4809 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5185 u84 84) u115 115) u124 124),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u127 Z2430 127),Z5655,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3829,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3829,Z3829⟩⟩,⟨⟨Z641,(R (R Z4917 u14 14) u84 84),Z641,Z641⟩,⟨Z1714,(R (R Z5283 u107 107) u124 124),Z1714,Z1714⟩,⟨(R Z2850 u63 63),(R Z5743 u115 115),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4098 u14 14),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩,⟨⟨Z809,(R (R Z5003 u14 14) u107 107),Z809,Z809⟩,⟨(R Z1870 u108 108),(R Z5485 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3373,(R Z5838 u115 115),Z3373,Z3373⟩,⟨Z4384,(R (R Z7548 u44 44) u108 108),Z4384,Z4384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4408,(R (R Z7563 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z5009 u14 14),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,(R Z5495 u91 91),Z1900,Z1900⟩,⟨Z3384,(R Z5848 u124 124),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4655 u115 115),(R (R Z7757 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R Z5109 u84 84),Z1108,Z1108⟩,⟨Z2068,(R (R Z5579 u115 115) u124 124),Z2068,Z2068⟩,⟨Z3632,(R (R Z6775 u44 44) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4816,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z5210 u91 91),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z2449 u107 107),(R Z5661 u124 124),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3835,(R (R Z7012 u44 44) u108 108),Z3835,Z3835⟩⟩,⟨⟨Z650,(R Z4924 u14 14),Z650,Z650⟩,⟨Z1726,Z5289,Z1726,Z1726⟩,⟨(R u127 Z2859 127),(R Z5754 u107 107),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨(R Z4108 u14 14),Z7267,(R Z4108 u14 14),(R Z4108 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4450 u115 115),Z7607,(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5027 u14 14) u107 107) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z5518,Z1937,Z1937⟩,⟨Z3445,Z6209,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4733 u14 14) u84 84),(R Z7806 u52 52),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5128 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5601,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3710,(R (R Z6814 u44 44) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z496,Z4843,Z496,Z496⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5230 u115 115),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2521 57),Z5684,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3874,(R (R Z7103 u44 44) u108 108),Z3874,Z3874⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4956 u14 14) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,(R Z5420 u91 91),Z1756,Z1756⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z5772 u124 124),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R Z4162 u84 84),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4514,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5048 u14 14) u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R Z5540 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3521,Z6509,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4753 u84 84) u91 91),(R Z7842 u52 52),(R u7 Z336 7)⟩,⟨Z1195,(R (R Z5146 u84 84) u124 124),Z1195,Z1195⟩,⟨Z2313,(R Z5619 u107 107),Z2313,Z2313⟩,⟨Z3758,(R (R Z6878 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z557,(R Z4873 u107 107),Z557,Z557⟩,⟨(R u127 Z1595 127),(R Z5249 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2632,(R Z5705 u124 124),Z2632,Z2632⟩,⟨(R Z3978 u84 84),(R Z7156 u52 52),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4973 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,(R Z5444 u91 91),Z1787,Z1787⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z5794 u107 107) u124 124),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z4212,Z7437,Z4212,Z4212⟩⟩⟩,⟨⟨⟨Z161,(R Z4590 u107 107),(R Z7716 u52 52),Z161⟩,⟨Z1070,(R (R Z5071 u84 84) u124 124),Z1070,Z1070⟩,⟨Z2024,Z5559,Z2024,Z2024⟩,⟨Z3579,(R (R Z6691 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z368 71),Z4773,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R (R Z5170 u84 84) u124 124),Z1228,Z1228⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5638 u115 115),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3801,(R (R Z6967 u44 44) u108 108),Z3801,Z3801⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z4906 u14 14) u84 84) u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5268 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2744 u54 54),(R Z5727 u115 115),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨(R Z4067 u14 14),Z7215,(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩,⟨⟨Z797,(R Z4991 u14 14),Z797,Z797⟩,⟨Z1851,(R Z5467 u91 91),Z1851,Z1851⟩,⟨Z3333,Z5819,Z3333,Z3333⟩,⟨(R (R Z4334 u91 91) u107 107),(R (R Z7497 u44 44) u108 108),(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4426,(R (R Z7574 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z864,(R Z5014 u14 14),Z864,Z864⟩,⟨Z1909,(R (R (R Z5501 u91 91) u115 115) u124 124),Z1909,Z1909⟩,⟨Z3390,Z5857,Z3390,Z3390⟩⟩,⟨⟨(R Z268 u14 14),(R Z4668 u124 124),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z268 u14 14)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5113 u84 84) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2073,Z5587,Z2073,Z2073⟩,⟨Z3645,(R Z6783 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u90 Z469 90),(R Z4824 u124 124),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1432 90),(R Z5215 u91 91),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5666,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3841,(R Z7029 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z4928 u14 14) u107 107),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1736,Z5294,Z1736,Z1736⟩,⟨(R Z2874 u115 115),(R Z5758 u107 107),(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R Z4122 u84 84),Z7278,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4464 u124 124),(R Z7616 u52 52),(R u1 Z38 1)⟩,⟨Z928,(R Z5033 u14 14),Z928,Z928⟩,⟨Z1951,Z5524,Z1951,Z1951⟩,⟨Z3471,(R Z6363 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z324 71),(R Z4739 u14 14),(R (R (R Z7813 u44 44) u52 52) u108 108),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5132 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5605,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3716,(R (R Z6835 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨Z515,(R Z4847 u124 124),Z515,Z515⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2560,Z5689,Z2560,Z2560⟩,⟨Z3878,Z7120,Z3878,Z3878⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4960 u14 14) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,(R Z5425 u91 91),Z1761,Z1761⟩,⟨(R u57 Z2936 57),(R Z5777 u124 124),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4174 u84 84),(R (R Z7379 u44 44) u108 108),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4542,(R (R Z7674 u44 44) u108 108),Z88⟩,⟨Z1032,(R (R Z5058 u84 84) u91 91),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5545,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3527,Z6521,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z340 7),(R Z4757 u84 84),(R (R (R Z7849 u44 44) u52 52) u108 108),(R u7 Z340 7)⟩,⟨Z1200,(R Z5151 u84 84),Z1200,Z1200⟩,⟨(R Z2320 u46 46),(R (R Z5623 u107 107) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3762,Z6904,Z3762,Z3762⟩⟩,⟨⟨Z575,Z4883,Z575,Z575⟩,⟨Z1620,Z5254,Z1620,Z1620⟩,⟨(R (R Z2638 u52 52) u59 59),Z5713,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z4002,(R (R Z7167 u44 44) u108 108),Z4002,Z4002⟩⟩,⟨⟨Z777,(R (R Z4977 u14 14) u124 124),Z777,Z777⟩,⟨(R Z1814 u115 115),(R Z5450 u91 91),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u62 Z3183 62),(R (R Z5800 u107 107) u124 124),(R u62 Z3183 62),(R u62 Z3183 62)⟩,⟨Z4226,(R (R (R Z7449 u28 28) u44 44) u108 108),Z4226,Z4226⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4603 u107 107) u115 115),(R Z7725 u52 52),Z185⟩,⟨Z1075,(R (R Z5091 u84 84) u91 91),Z1075,Z1075⟩,⟨Z2042,Z5563,Z2042,Z2042⟩,⟨Z3596,Z6716,Z3596,Z3596⟩⟩,⟨⟨Z387,Z4777,Z387,Z387⟩,⟨(R Z1233 u84 84),(R (R Z5176 u84 84) u124 124),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u110 Z2396 110),(R Z5643 u115 115),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3818,(R Z6982 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4910 u14 14) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5272 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5733 u115 115),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4078 u14 14),Z7232,(R Z4078 u14 14),(R Z4078 u14 14)⟩⟩,⟨⟨Z802,(R Z4995 u14 14),Z802,Z802⟩,⟨Z1860,(R (R Z5471 u91 91) u124 124),Z1860,Z1860⟩,⟨Z3341,Z5825,Z3341,Z3341⟩,⟨(R Z4356 u91 91),(R Z7512 u28 28),(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4432,(R Z7586 u52 52),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R Z5018 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1920,Z5510,Z1920,Z1920⟩,⟨Z3422,(R (R Z5866 u115 115) u124 124),Z3422,Z3422⟩⟩,⟨⟨Z293,(R Z4696 u115 115),(R (R Z7778 u44 44) u108 108),Z293⟩,⟨(R u7 Z1137 7),(R Z5119 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2077,Z5591,Z2077,Z2077⟩,⟨Z3665,Z6798,Z3665,Z3665⟩⟩,⟨⟨Z479,Z4834,Z479,Z479⟩,⟨Z1453,(R (R Z5220 u91 91) u124 124),Z1453,Z1453⟩,⟨(R u110 Z2482 110),(R Z5670 u124 124),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3860,Z7045,Z3860,Z3860⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z4932 u14 14) u115 115),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1743,(R Z5301 u124 124),Z1743,Z1743⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5763 u115 115),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4138 u84 84),(R (R Z7287 u44 44) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4483,(R Z7625 u52 52),(R u1 Z42 1)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R Z5038 u14 14),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u110 Z1961 110),Z5532,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3500,Z6429,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z328 71),(R Z4743 u14 14),Z7822,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5138 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u110 Z2180 110),Z5610,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3724,(R (R Z6859 u44 44) u108 108),Z3724,Z3724⟩⟩,⟨⟨(R Z541 u107 107),Z4856,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1577 u63 63),Z5240,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2586 u52 52) u54 54),Z5694,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨(R Z3899 u14 14),(R (R (R Z7133 u28 28) u44 44) u108 108),(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4964 u14 14) u91 91) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,(R (R Z5429 u91 91) u124 124),Z1765,Z1765⟩,⟨(R u57 Z2945 57),Z5783,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4181 u84 84) u124 124),Z7404,(R (R Z4181 u84 84) u124 124),(R (R Z4181 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4555 u107 107),(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R Z5063 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z5549 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3534,(R Z6543 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z344 7),(R Z4761 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1206,(R (R Z5157 u84 84) u107 107),Z1206,Z1206⟩,⟨Z2336,Z5628,Z2336,Z2336⟩,⟨Z3778,(R (R Z6913 u44 44) u108 108),Z3778,Z3778⟩⟩,⟨⟨Z584,Z4890,Z584,Z584⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5259 u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z5718 u107 107),(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨Z4018,Z7179,Z4018,Z4018⟩⟩,⟨⟨Z783,(R (R Z4982 u14 14) u107 107),Z783,Z783⟩,⟨Z1818,(R Z5456 u91 91),Z1818,Z1818⟩,⟨(R u127 (R u123 Z3256 123) 127),(R (R Z5805 u107 107) u124 124),(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩,⟨Z4239,(R (R Z7464 u44 44) u108 108),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4625,(R Z7732 u52 52),(R Z191 u84 84)⟩,⟨Z1082,(R (R Z5098 u84 84) u91 91),Z1082,Z1082⟩,⟨Z2048,Z5568,Z2048,Z2048⟩,⟨Z3613,(R Z6729 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z402 1),(R Z4782 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1251 57),(R (R Z5181 u84 84) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2405,(R Z5650 u124 124),Z2405,Z2405⟩,⟨Z3825,(R Z6993 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z631,(R (R Z4914 u14 14) u84 84),Z631,Z631⟩,⟨(R u65 Z1698 65),(R Z5277 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,Z5739,Z2826,Z2826⟩,⟨(R (R Z4086 u14 14) u107 107),(R (R Z7244 u44 44) u108 108),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨Z806,(R Z4999 u14 14),Z806,Z806⟩,⟨Z1867,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1867,Z1867⟩,⟨Z3355,Z5832,Z3355,Z3355⟩,⟨Z4374,(R Z7523 u28 28),Z4374,Z4374⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4445,(R Z7592 u28 28),(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R (R Z5023 u14 14) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,Z5514,Z1924,Z1924⟩,⟨Z3428,Z6057,Z3428,Z3428⟩⟩,⟨⟨Z297,(R (R Z4704 u115 115) u124 124),(R (R (R Z7792 u44 44) u52 52) u108 108),Z297⟩,⟨(R u7 Z1145 7),(R Z5123 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2081,(R Z5596 u124 124),Z2081,Z2081⟩,⟨Z3675,(R Z6808 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u90 Z485 90),Z4839,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1487,(R Z5226 u107 107),Z1487,Z1487⟩,⟨(R (R Z2505 u108 108) u128 128),Z5680,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3864,Z7075,Z3864,Z3864⟩⟩,⟨⟨Z705,(R (R Z4952 u14 14) u91 91),Z705,Z705⟩,⟨Z1751,Z5307,Z1751,Z1751⟩,⟨Z2911,Z5768,Z2911,Z2911⟩,⟨(R Z4146 u84 84),Z7304,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4498,(R (R Z7639 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z973,(R Z5043 u14 14),Z973,Z973⟩,⟨(R Z1973 u118 118),Z5536,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3510,Z6469,Z3510,Z3510⟩⟩,⟨⟨(R u71 Z332 71),(R Z4747 u14 14),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u71 Z332 71)⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨(R (R Z2212 u44 44) u59 59),Z5614,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3738,Z6869,Z3738,Z3738⟩⟩,⟨⟨Z546,Z4864,Z546,Z546⟩,⟨(R u127 Z1583 127),Z5244,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z5699 u115 115),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨Z3947,(R Z7150 u52 52),Z3947,Z3947⟩⟩,⟨⟨(R u71 Z745 71),(R Z4969 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R Z5439 u91 91),Z1771,Z1771⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5790 u107 107),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4200,Z7416,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4571 u115 115),(R Z7703 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R Z5067 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R (R Z5554 u107 107) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3572,(R Z6567 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z364 71),(R Z4765 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1217,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1217,Z1217⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5633 u115 115),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3786,(R Z6957 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4896 u115 115) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1649,(R Z5263 u115 115),Z1649,Z1649⟩,⟨Z2735,(R Z5722 u107 107),Z2735,Z2735⟩,⟨(R (R Z4050 u14 14) u84 84),(R (R Z7198 u44 44) u108 108),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨Z791,(R (R Z4986 u14 14) u115 115),Z791,Z791⟩,⟨Z1831,(R (R Z5462 u91 91) u124 124),Z1831,Z1831⟩,⟨Z3319,(R (R Z5812 u107 107) u124 124),Z3319,Z3319⟩,⟨(R Z4248 u124 124),(R Z7481 u52 52),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4642 u124 124),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u54 54),(R Z5105 u84 84),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2061,Z5573,Z2061,Z2061⟩,⟨Z3617,Z6753,Z3617,Z3617⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4810 u91 91),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5188 u84 84) u124 124),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u127 Z2435 127),Z5656,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3830,(R (R Z6999 u28 28) u52 52),Z3830,Z3830⟩⟩,⟨⟨Z644,(R (R Z4918 u14 14) u84 84),Z644,Z644⟩,⟨Z1717,Z5285,Z1717,Z1717⟩,⟨(R Z2851 u63 63),(R Z5744 u115 115),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4099 u14 14),(R (R Z7255 u28 28) u52 52),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨Z810,(R Z5004 u14 14),Z810,Z810⟩,⟨Z1871,(R (R Z5486 u91 91) u124 124),Z1871,Z1871⟩,⟨Z3375,Z5839,Z3375,Z3375⟩,⟨Z4392,(R (R Z7553 u44 44) u108 108),Z4392,Z4392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4412,Z7567,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5010 u14 14) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1903,(R Z5496 u91 91),Z1903,Z1903⟩,⟨Z3385,(R Z5850 u124 124),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4658,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5110 u84 84) u115 115),Z1114,Z1114⟩,⟨Z2069,Z5581,Z2069,Z2069⟩,⟨Z3635,Z6779,Z3635,Z3635⟩⟩,⟨⟨(R Z462 u14 14),Z4819,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z5211 u91 91),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2454,(R Z5663 u107 107),Z2454,Z2454⟩,⟨Z3837,(R (R Z7018 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨Z651,(R Z4925 u14 14),Z651,Z651⟩,⟨Z1729,(R Z5290 u124 124),Z1729,Z1729⟩,⟨(R u127 Z2860 127),(R Z5755 u107 107),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R Z4110 u14 14),(R (R Z7268 u44 44) u108 108),(R Z4110 u14 14),(R Z4110 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R (R Z7608 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z919,(R Z5030 u14 14),Z919,Z919⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5519 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3446,(R (R Z6217 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z320 71),(R Z4734 u14 14),(R (R Z7808 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z5602,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3712,(R Z6816 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z499,(R Z4844 u115 115),Z499,Z499⟩,⟨(R u62 Z1504 62),Z5231,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2522 57),(R Z5685 u124 124),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3875,(R Z7105 u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4957 u14 14) u91 91) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z5421 u91 91),Z1758,Z1758⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5774 u115 115),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4166 u84 84),Z7370,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4518 u107 107),(R (R Z7650 u28 28) u52 52),(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5049 u14 14) u115 115) u124 124),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5542 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3522,Z6513,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z337 7),(R Z4754 u84 84),(R (R Z7843 u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1197,(R (R Z5148 u84 84) u107 107),Z1197,Z1197⟩,⟨(R Z2316 u46 46),(R (R Z5620 u107 107) u115 115),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3759,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4874 u107 107) u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1600 u91 91),Z5250,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2634 u52 52) u59 59),(R Z5708 u107 107),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨(R Z3990 u91 91),(R (R Z7159 u44 44) u108 108),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨Z758,(R (R Z4974 u14 14) u115 115),Z758,Z758⟩,⟨Z1788,(R (R Z5445 u91 91) u107 107),Z1788,Z1788⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5796 u107 107),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4214,(R Z7442 u52 52),Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z162,(R Z4594 u107 107),(R (R Z7719 u44 44) u108 108),Z162⟩,⟨Z1072,(R (R Z5088 u84 84) u91 91),Z1072,Z1072⟩,⟨Z2030,Z5560,Z2030,Z2030⟩,⟨Z3589,(R (R (R Z6695 u44 44) u52 52) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z369 71),Z4774,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R Z5172 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z5639,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3803,(R Z6969 u52 52),Z3803,Z3803⟩⟩,⟨⟨Z599,(R (R Z4907 u14 14) u84 84),Z599,Z599⟩,⟨(R (R Z1658 u94 94) u128 128),Z5269,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2761,Z5728,Z2761,Z2761⟩,⟨(R Z4068 u14 14),Z7221,(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩,⟨⟨Z798,(R Z4992 u14 14),Z798,Z798⟩,⟨Z1854,(R (R Z5468 u91 91) u115 115),Z1854,Z1854⟩,⟨Z3335,(R Z5821 u124 124),Z3335,Z3335⟩,⟨(R Z4338 u91 91),(R Z7499 u52 52),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4429,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨Z868,(R Z5015 u14 14),Z868,Z868⟩,⟨Z1911,(R Z5503 u91 91),Z1911,Z1911⟩,⟨Z3413,(R Z5858 u124 124),Z3413,Z3413⟩⟩,⟨⟨(R Z269 u14 14),Z4682,(R (R Z7768 u28 28) u52 52),(R Z269 u14 14)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5116 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2074,Z5588,Z2074,Z2074⟩,⟨Z3647,(R (R Z6789 u44 44) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u90 Z472 90),Z4826,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R Z5217 u91 91) u115 115),(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5667 u115 115),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3854,(R (R Z7031 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u110 Z685 110),(R Z4929 u14 14),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1739,Z5295,Z1739,Z1739⟩,⟨Z2878,(R (R Z5759 u107 107) u124 124),Z2878,Z2878⟩,⟨(R (R Z4130 u84 84) u91 91),(R (R Z7279 u44 44) u108 108),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4474,(R (R Z7619 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z938,(R (R Z5034 u14 14) u124 124),Z938,Z938⟩,⟨(R u110 Z1952 110),Z5526,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3472,Z6405,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z325 71),(R Z4740 u14 14),(R (R Z7814 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5133 u84 84) u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5606 u124 124),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3718,(R Z6837 u52 52),Z3718,Z3718⟩⟩,⟨⟨Z519,Z4849,Z519,Z519⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨(R (R Z2581 u52 52) u54 54),Z5690,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3879,Z7121,Z3879,Z3879⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4961 u14 14) u91 91) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R (R Z5426 u91 91) u115 115),Z1762,Z1762⟩,⟨(R u57 Z2942 57),(R Z5779 u115 115),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4176 u84 84),(R Z7390 u52 52),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4546 u124 124),(R Z7680 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z5059 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5546 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3528,(R Z6525 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z341 7),(R Z4758 u84 84),(R (R (R Z7851 u44 44) u52 52) u108 108),(R u7 Z341 7)⟩,⟨Z1201,(R Z5153 u84 84),Z1201,Z1201⟩,⟨(R u110 Z2323 110),Z5625,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3763,Z6909,Z3763,Z3763⟩⟩,⟨⟨Z578,(R Z4884 u115 115),Z578,Z578⟩,⟨(R (R Z1628 u28 28) u64 64),Z5255,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2704,Z5714,Z2704,Z2704⟩,⟨Z4010,(R (R (R Z7168 u44 44) u52 52) u108 108),Z4010,Z4010⟩⟩,⟨⟨Z778,(R Z4979 u14 14),Z778,Z778⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5452 u91 91) u124 124),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5802 u107 107) u115 115),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨Z4228,Z7454,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4610 u107 107),(R (R Z7727 u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1076,(R (R Z5092 u84 84) u91 91),Z1076,Z1076⟩,⟨Z2043,(R Z5564 u124 124),Z2043,Z2043⟩,⟨Z3606,Z6725,Z3606,Z3606⟩⟩,⟨⟨(R u1 Z389 1),(R Z4779 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u84 84),(R (R Z5178 u84 84) u115 115),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2401,(R (R Z5645 u115 115) u124 124),Z2401,Z2401⟩,⟨Z3821,Z6985,Z3821,Z3821⟩⟩,⟨⟨Z625,(R (R Z4911 u14 14) u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),Z5273,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z5735,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨(R Z4081 u14 14),(R (R Z7234 u44 44) u108 108),(R Z4081 u14 14),(R Z4081 u14 14)⟩⟩,⟨⟨Z803,(R Z4996 u14 14),Z803,Z803⟩,⟨Z1863,(R (R Z5473 u91 91) u107 107),Z1863,Z1863⟩,⟨Z3351,(R Z5826 u124 124),Z3351,Z3351⟩,⟨(R Z4360 u91 91),Z7514,(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4434 u107 107),Z7587,(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R (R Z5019 u14 14) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1921,Z5511,Z1921,Z1921⟩,⟨Z3424,(R Z5869 u124 124),Z3424,Z3424⟩⟩,⟨⟨Z294,(R Z4700 u115 115),(R (R Z7783 u44 44) u108 108),Z294⟩,⟨(R u7 Z1139 7),(R Z5120 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z5592,Z2078,Z2078⟩,⟨Z3666,(R (R Z6802 u44 44) u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u90 Z480 90),Z4835,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1455,Z5222,Z1455,Z1455⟩,⟨(R u110 Z2484 110),(R Z5674 u107 107),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3861,(R (R Z7049 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u110 Z693 110),(R Z4933 u14 14),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1744,(R Z5303 u115 115),Z1744,Z1744⟩,⟨(R (R Z2902 u54 54) u64 64),Z5764,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4139 u84 84),(R (R (R Z7288 u44 44) u52 52) u108 108),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4486,(R (R Z7627 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5039 u14 14),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z1963,(R Z5533 u107 107),Z1963,Z1963⟩,⟨Z3505,(R (R Z6435 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R Z4744 u14 14),(R (R Z7823 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5139 u84 84) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5611,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3733,(R Z6861 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4857 u124 124),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1579 u63 63),Z5241,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2602,Z5695,Z2602,Z2602⟩,⟨(R Z3915 u91 91),(R (R Z7141 u44 44) u108 108),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4966 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1766,(R Z5432 u91 91),Z1766,Z1766⟩,⟨(R u57 Z2946 57),(R Z5784 u124 124),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4182 u84 84) u124 124),(R (R Z7407 u44 44) u108 108),(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4562,(R Z7692 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z5064 u84 84) u107 107),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z5551 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3545,(R (R (R Z6553 u28 28) u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z361 71),(R Z4762 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1207,(R (R Z5159 u84 84) u107 107),Z1207,Z1207⟩,⟨(R (R Z2347 u105 105) u125 125),Z5629,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3780,Z6939,Z3780,Z3780⟩⟩,⟨⟨Z586,(R Z4892 u124 124),Z586,Z586⟩,⟨Z1637,Z5260,Z1637,Z1637⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),(R Z5719 u107 107),(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨Z4022,(R Z7192 u28 28),Z4022,Z4022⟩⟩,⟨⟨Z785,(R Z4983 u14 14),Z785,Z785⟩,⟨Z1819,(R Z5457 u91 91),Z1819,Z1819⟩,⟨(R u127 Z3257 127),(R (R Z5807 u107 107) u115 115),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨Z4240,Z7469,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4627,(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z192 u84 84)⟩,⟨Z1084,(R (R (R Z5100 u84 84) u91 91) u124 124),Z1084,Z1084⟩,⟨Z2050,Z5569,Z2050,Z2050⟩,⟨Z3614,(R Z6738 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z415 65),(R Z4801 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R (R Z5183 u84 84) u115 115),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2408,Z5653,Z2408,Z2408⟩,⟨Z3827,(R Z6995 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z635,(R (R Z4915 u14 14) u84 84),Z635,Z635⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5279 u107 107),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2832,Z5740,Z2832,Z2832⟩,⟨(R Z4094 u14 14),(R Z7246 u52 52),(R Z4094 u14 14),(R Z4094 u14 14)⟩⟩,⟨⟨Z807,(R (R Z5000 u14 14) u124 124),Z807,Z807⟩,⟨(R Z1868 u108 108),(R Z5482 u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3357,(R Z5833 u124 124),Z3357,Z3357⟩,⟨Z4380,(R (R (R Z7527 u28 28) u44 44) u108 108),Z4380,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4446,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u90 Z907 90),(R (R (R Z5024 u14 14) u107 107) u115 115),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1925,Z5515,Z1925,Z1925⟩,⟨Z3437,Z6059,Z3437,Z3437⟩⟩,⟨⟨Z298,(R Z4716 u124 124),(R (R Z7799 u44 44) u108 108),Z298⟩,⟨(R u7 Z1146 7),(R Z5124 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2082,Z5598,Z2082,Z2082⟩,⟨Z3677,Z6810,Z3677,Z3677⟩⟩,⟨⟨(R u90 Z486 90),(R Z4840 u107 107),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5227,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z5681,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3866,(R (R Z7078 u44 44) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4953 u14 14) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R Z5308 u124 124),Z1752,Z1752⟩,⟨Z2914,(R Z5769 u115 115),Z2914,Z2914⟩,⟨(R Z4150 u84 84),Z7324,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4502,(R Z7641 u52 52),(R u65 Z65 65)⟩,⟨Z976,(R Z5044 u14 14),Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5537 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3512,(R Z6493 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z333 71),(R Z4748 u14 14),(R Z7835 u52 52),(R u71 Z333 71)⟩,⟨Z1189,(R (R Z5143 u84 84) u115 115),Z1189,Z1189⟩,⟨(R (R Z2213 u44 44) u59 59),(R Z5615 u124 124),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3739,(R (R Z6870 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z547,Z4865,Z547,Z547⟩,⟨(R u127 Z1588 127),(R Z5245 u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z5700 u115 115) u124 124),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,⟨(R Z3974 u14 14),Z7151,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4970 u14 14) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R Z5440 u91 91),Z1773,Z1773⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z5791 u107 107) u115 115),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4201,(R (R Z7419 u44 44) u108 108),Z4201,Z4201⟩⟩⟩,⟨⟨⟨Z141,Z4578,(R (R Z7708 u44 44) u108 108),Z141⟩,⟨Z1062,(R (R Z5068 u84 84) u115 115),Z1062,Z1062⟩,⟨(R u71 Z2021 71),(R Z5555 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3574,(R (R Z6587 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4766 u84 84) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R Z5166 u84 84),Z1222,Z1222⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5634,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3787,(R Z6961 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R Z595 u108 108),(R Z4899 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1653 u94 94),Z5264,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2740 u54 54),(R (R Z5723 u107 107) u124 124),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨(R Z4056 u14 14),Z7199,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩,⟨⟨Z794,(R Z4987 u14 14),Z794,Z794⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5464 u91 91) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3321,(R (R Z5814 u107 107) u124 124),Z3321,Z3321⟩,⟨(R Z4316 u91 91),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4644 u124 124),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),(R (R Z5106 u84 84) u107 107),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2062,Z5574,Z2062,Z2062⟩,⟨Z3618,(R Z6754 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z440,(R (R Z4811 u91 91) u124 124),Z440,Z440⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5190 u84 84) u124 124),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u127 Z2437 127),Z5657,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3831,Z7003,Z3831,Z3831⟩⟩,⟨⟨Z646,(R (R (R Z4919 u14 14) u84 84) u124 124),Z646,Z646⟩,⟨Z1718,Z5286,Z1718,Z1718⟩,⟨(R u127 Z2853 127),(R (R Z5745 u115 115) u124 124),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4100 u14 14),(R (R Z7261 u44 44) u108 108),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5006 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5488 u91 91),Z1879,Z1879⟩,⟨Z3376,(R Z5841 u124 124),Z3376,Z3376⟩,⟨Z4394,(R (R Z7557 u44 44) u108 108),Z4394,Z4394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4416 u124 124),(R Z7568 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5012 u14 14) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1905,(R (R Z5497 u91 91) u124 124),Z1905,Z1905⟩,⟨Z3386,(R Z5853 u115 115),Z3386,Z3386⟩⟩,⟨⟨Z247,Z4662,(R (R (R Z7763 u28 28) u44 44) u108 108),Z247⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5111 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2070,(R Z5582 u124 124),Z2070,Z2070⟩,⟨Z3642,Z6780,Z3642,Z3642⟩⟩,⟨⟨(R Z464 u26 26),Z4820,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z5212 u91 91),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨Z2463,Z5664,Z2463,Z2463⟩,⟨Z3839,(R Z7020 u52 52),Z3839,Z3839⟩⟩,⟨⟨Z679,(R Z4926 u14 14),Z679,Z679⟩,⟨Z1731,Z5292,Z1731,Z1731⟩,⟨(R u127 Z2865 127),(R (R Z5756 u107 107) u115 115),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R (R Z4114 u14 14) u124 124),(R (R Z7274 u44 44) u108 108),(R (R Z4114 u14 14) u124 124),(R (R Z4114 u14 14) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4458,Z7613,(R u1 Z36 1)⟩,⟨Z922,(R (R Z5031 u14 14) u115 115),Z922,Z922⟩,⟨(R (R Z1948 u46 46) u54 54),Z5521,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3469,(R (R Z6219 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z321 71),(R Z4737 u14 14),(R Z7810 u52 52),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5130 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z5603 u115 115),Z2136,Z2136⟩,⟨Z3713,(R (R Z6825 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z503,Z4845,Z503,Z503⟩,⟨(R u62 Z1509 62),Z5232,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2524 57),Z5687,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3876,Z7110,Z3876,Z3876⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4958 u14 14) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,(R (R Z5422 u91 91) u107 107),Z1759,Z1759⟩,⟨(R (R Z2930 u118 118) u128 128),Z5775,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨(R (R Z4170 u84 84) u115 115),(R (R Z7373 u44 44) u108 108),(R (R Z4170 u84 84) u115 115),(R (R Z4170 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4526,Z7654,(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5052 u14 14) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5543,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3524,(R (R Z6517 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z338 7),(R Z4755 u84 84),(R (R (R Z7844 u44 44) u52 52) u108 108),(R u7 Z338 7)⟩,⟨Z1198,(R Z5149 u84 84),Z1198,Z1198⟩,⟨(R Z2318 u46 46),(R Z5621 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3760,(R (R Z6880 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4877,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R (R Z2635 u52 52) u59 59),Z5710,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3994,(R (R Z7163 u44 44) u108 108),Z3994,Z3994⟩⟩,⟨⟨Z768,(R Z4975 u14 14),Z768,Z768⟩,⟨Z1792,(R Z5446 u91 91),Z1792,Z1792⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5798 u107 107),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4216,(R Z7446 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨Z163,(R Z4598 u107 107),(R Z7721 u52 52),Z163⟩,⟨Z1073,(R (R Z5089 u84 84) u91 91),Z1073,Z1073⟩,⟨Z2038,(R Z5561 u115 115),Z2038,Z2038⟩,⟨Z3591,(R (R Z6699 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z370 71),(R Z4775 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1230 u84 84),(R Z5174 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z5640,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3805,(R (R Z6978 u44 44) u108 108),Z3805,Z3805⟩⟩,⟨⟨Z615,(R (R Z4908 u14 14) u84 84),Z615,Z615⟩,⟨Z1659,Z5270,Z1659,Z1659⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z5730 u124 124),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨(R Z4074 u14 14),(R (R Z7223 u44 44) u108 108),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨Z800,(R (R Z4993 u14 14) u107 107),Z800,Z800⟩,⟨Z1856,(R Z5469 u91 91),Z1856,Z1856⟩,⟨Z3337,(R Z5823 u115 115),Z3337,Z3337⟩,⟨(R Z4342 u91 91),(R (R Z7508 u44 44) u108 108),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4430,Z7582,(R u65 Z22 65)⟩,⟨Z877,(R (R Z5016 u14 14) u115 115),Z877,Z877⟩,⟨Z1914,(R (R Z5504 u91 91) u124 124),Z1914,Z1914⟩,⟨Z3415,(R Z5860 u124 124),Z3415,Z3415⟩⟩,⟨⟨Z270,(R Z4686 u124 124),Z7769,Z270⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2075,(R Z5589 u107 107),Z2075,Z2075⟩,⟨Z3653,(R Z6791 u52 52),Z3653,Z3653⟩⟩,⟨⟨(R u90 Z476 90),Z4828,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1447,(R Z5218 u91 91),Z1447,Z1447⟩,⟨(R (R Z2479 u44 44) u64 64),Z5668,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3858,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3858,Z3858⟩⟩,⟨⟨(R u110 Z687 110),(R Z4930 u14 14),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1740,(R Z5296 u124 124),Z1740,Z1740⟩,⟨Z2888,Z5761,Z2888,Z2888⟩,⟨(R Z4136 u84 84),(R (R Z7283 u44 44) u108 108),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4478 u107 107),(R Z7621 u52 52),(R u1 Z40 1)⟩,⟨Z940,(R Z5036 u14 14),Z940,Z940⟩,⟨(R u110 Z1955 110),(R Z5527 u115 115),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3488,Z6407,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z326 71),(R Z4741 u14 14),(R (R Z7819 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5134 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),(R Z5608 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3719,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z520,Z4852,Z520,Z520⟩,⟨Z1559,(R Z5238 u107 107),Z1559,Z1559⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5691 u124 124),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3881,(R (R Z7124 u44 44) u108 108),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4962 u14 14) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,(R Z5427 u91 91),Z1763,Z1763⟩,⟨(R u57 Z2943 57),(R Z5780 u115 115),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4178 u84 84),Z7398,(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4548 u124 124),(R (R (R Z7683 u44 44) u52 52) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5060 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5547,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3530,(R Z6527 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4759 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R Z5154 u84 84),Z1203,Z1203⟩,⟨(R u110 Z2325 110),Z5626,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3775,Z6911,Z3775,Z3775⟩⟩,⟨⟨Z580,Z4886,Z580,Z580⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5256 u124 124),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2713 u115 115) u124 124),(R Z5715 u124 124),(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,⟨Z4011,(R (R Z7169 u44 44) u108 108),Z4011,Z4011⟩⟩,⟨⟨(R Z779 u14 14),(R Z4980 u14 14),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5454 u91 91),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u127 (R u123 Z3254 123) 127),(R Z5803 u107 107),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,⟨(R Z4233 u115 115),(R (R Z7457 u44 44) u108 108),(R Z4233 u115 115),(R Z4233 u115 115)⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4614 u107 107) u124 124),(R (R (R Z7728 u44 44) u52 52) u108 108),Z189⟩,⟨Z1077,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1077,Z1077⟩,⟨Z2044,Z5566,Z2044,Z2044⟩,⟨Z3610,Z6726,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z392 1),Z4780,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5179 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2402,Z5647,Z2402,Z2402⟩,⟨Z3823,(R (R Z6988 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z626,(R (R (R Z4912 u14 14) u84 84) u107 107),Z626,Z626⟩,⟨(R u65 Z1689 65),Z5274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z5736 u124 124),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R Z4082 u14 14),(R Z7238 u28 28),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩,⟨⟨Z804,(R (R Z4997 u14 14) u115 115),Z804,Z804⟩,⟨(R Z1865 u108 108),(R (R Z5475 u91 91) u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3352,(R Z5829 u115 115),Z3352,Z3352⟩,⟨(R (R Z4362 u91 91) u124 124),(R (R Z7518 u44 44) u108 108),(R (R Z4362 u91 91) u124 124),(R (R Z4362 u91 91) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4438,(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨(R u90 Z895 90),(R (R Z5021 u14 14) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1922,(R Z5512 u107 107),Z1922,Z1922⟩,⟨Z3425,Z5987,Z3425,Z3425⟩⟩,⟨⟨Z295,(R (R Z4702 u115 115) u124 124),(R (R Z7787 u44 44) u108 108),Z295⟩,⟨(R u7 Z1141 7),(R Z5121 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2079,(R Z5593 u115 115),Z2079,Z2079⟩,⟨Z3668,(R Z6804 u52 52),Z3668,Z3668⟩⟩,⟨⟨(R u90 Z482 90),(R Z4836 u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1461,Z5224,Z1461,Z1461⟩,⟨Z2489,(R (R Z5675 u107 107) u115 115),Z2489,Z2489⟩,⟨Z3862,Z7060,Z3862,Z3862⟩⟩,⟨⟨(R u110 Z696 110),(R Z4934 u14 14),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1746,(R Z5304 u115 115),Z1746,Z1746⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5765,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4142 u84 84),(R (R Z7289 u44 44) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R (R (R Z7628 u44 44) u52 52) u108 108),(R u65 Z62 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R (R Z5040 u14 14) u124 124),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u110 Z1965 110),Z5534,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3506,(R Z6443 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z330 71),(R Z4745 u14 14),(R Z7825 u52 52),(R u71 Z330 71)⟩,⟨Z1177,(R Z5140 u84 84),Z1177,Z1177⟩,⟨Z2207,(R Z5612 u115 115),Z2207,Z2207⟩,⟨Z3735,(R (R Z6865 u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4861,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1581,(R Z5242 u115 115),Z1581,Z1581⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z5696 u124 124),(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,⟨Z3923,Z7146,Z3923,Z3923⟩⟩,⟨⟨(R u71 Z740 71),(R Z4967 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1767,(R Z5433 u91 91),Z1767,Z1767⟩,⟨(R (R u57 Z2948 57) u59 59),(R Z5786 u124 124),(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,⟨(R (R Z4183 u84 84) u124 124),Z7412,(R (R Z4183 u84 84) u124 124),(R (R Z4183 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4566,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,(R Z5065 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z5552 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3546,(R (R (R Z6555 u28 28) u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4763 u84 84) u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R (R Z5161 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5630 u124 124),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3782,(R (R Z6942 u44 44) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z589,(R Z4894 u115 115),Z589,Z589⟩,⟨Z1638,Z5261,Z1638,Z1638⟩,⟨(R (R Z2718 u84 84) u124 124),(R (R Z5720 u107 107) u115 115),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨(R Z4030 u115 115),Z7193,(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩,⟨⟨Z787,(R Z4984 u14 14),Z787,Z787⟩,⟨Z1822,(R Z5458 u91 91),Z1822,Z1822⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z5808 u107 107) u115 115),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨Z4242,(R (R Z7470 u44 44) u108 108),Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4631 u115 115),(R Z7742 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5102 u84 84),Z1088,Z1088⟩,⟨Z2057,(R Z5570 u124 124),Z2057,Z2057⟩,⟨Z3615,(R (R Z6744 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z418 65),(R Z4802 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5184 u84 84) u115 115),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2412,(R Z5654 u107 107),Z2412,Z2412⟩,⟨Z3828,(R Z6996 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z637,(R (R (R Z4916 u14 14) u84 84) u115 115),Z637,Z637⟩,⟨Z1712,(R Z5282 u107 107),Z1712,Z1712⟩,⟨Z2848,(R Z5741 u124 124),Z2848,Z2848⟩,⟨(R Z4097 u14 14),(R Z7252 u28 28),(R Z4097 u14 14),(R Z4097 u14 14)⟩⟩,⟨⟨Z808,(R Z5002 u14 14),Z808,Z808⟩,⟨(R Z1869 u108 108),(R Z5484 u91 91),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3372,(R Z5835 u124 124),Z3372,Z3372⟩,⟨Z4381,(R (R Z7542 u44 44) u108 108),Z4381,Z4381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4447,(R (R Z7595 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R u90 Z908 90),(R (R Z5025 u14 14) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1928,(R Z5516 u115 115),Z1928,Z1928⟩,⟨Z3441,Z6127,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z317 7),(R Z4722 u124 124),(R Z7801 u52 52),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R (R Z5125 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5599 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3707,Z6811,Z3707,Z3707⟩⟩,⟨⟨Z488,Z4841,Z488,Z488⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5228,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),(R Z5682 u115 115),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3868,Z7099,Z3868,Z3868⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4954 u14 14) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R Z5310 u124 124),Z1754,Z1754⟩,⟨Z2923,Z5770,Z2923,Z2923⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7328 u44 44) u108 108),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4506 u124 124),(R Z7646 u28 28),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5045 u14 14) u124 124),Z982,Z982⟩,⟨(R u7 Z1984 7),Z5538,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3515,(R Z6495 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z334,(R (R Z4749 u14 14) u124 124),(R (R Z7837 u44 44) u108 108),Z334⟩,⟨Z1193,(R Z5144 u84 84),Z1193,Z1193⟩,⟨Z2295,(R Z5617 u107 107),Z2295,Z2295⟩,⟨Z3741,(R (R Z6874 u44 44) u108 108),Z3741,Z3741⟩⟩,⟨⟨Z548,(R Z4866 u124 124),Z548,Z548⟩,⟨(R u127 Z1589 127),Z5247,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5702,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨(R Z3975 u14 14),Z7153,(R Z3975 u14 14),(R Z3975 u14 14)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4971 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1779,(R (R Z5441 u91 91) u124 124),Z1779,Z1779⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R Z5792 u107 107),(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64)⟩,⟨Z4203,(R Z7421 u52 52),Z4203,Z4203⟩⟩⟩,⟨⟨⟨Z156,(R Z4582 u124 124),(R Z7710 u52 52),Z156⟩,⟨Z1064,(R Z5069 u84 84),Z1064,Z1064⟩,⟨(R u71 Z2022 71),(R Z5556 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3575,(R (R Z6639 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z366 71),(R Z4769 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R Z5168 u84 84),Z1223,Z1223⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5635,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3789,Z6963,Z3789,Z3789⟩⟩,⟨⟨(R Z596 u108 108),(R Z4901 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5265,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2741 u54 54),Z5725,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨(R (R Z4062 u14 14) u91 91),Z7202,(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨Z795,(R Z4988 u14 14),Z795,Z795⟩,⟨Z1847,(R Z5465 u91 91),Z1847,Z1847⟩,⟨Z3323,Z5817,Z3323,Z3323⟩,⟨(R Z4322 u91 91),(R Z7491 u28 28),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4650,(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5107 u84 84),Z1103,Z1103⟩,⟨Z2064,(R Z5575 u124 124),Z2064,Z2064⟩,⟨Z3619,Z6757,Z3619,Z3619⟩⟩,⟨⟨Z444,Z4814,Z444,Z444⟩,⟨Z1355,(R Z5208 u91 91),Z1355,Z1355⟩,⟨(R u127 Z2441 127),(R Z5658 u115 115),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3832,(R (R Z7005 u44 44) u108 108),Z3832,Z3832⟩⟩,⟨⟨Z647,(R (R Z4922 u14 14) u91 91),Z647,Z647⟩,⟨Z1723,(R Z5287 u115 115),Z1723,Z1723⟩,⟨Z2854,(R Z5748 u124 124),Z2854,Z2854⟩,⟨(R (R Z4102 u14 14) u115 115),Z7265,(R (R Z4102 u14 14) u115 115),(R (R Z4102 u14 14) u115 115)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5007 u14 14) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z5490 u91 91),Z1893,Z1893⟩,⟨Z3378,(R Z5844 u115 115),Z3378,Z3378⟩,⟨Z4396,(R (R Z7561 u44 44) u108 108),Z4396,Z4396⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31342 ok31342)
