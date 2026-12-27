import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 1080983766665396314) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 9150539929242110165056) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 936823496263729160) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187977) (lf 94567328481287) (lf 1187977) (lf 1187977)) (node (lf 58827026571307) (lf 1008922871206674460) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933703852101) (lf 116554004594764) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008066820260004) (lf 7674737324360576057356) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14026940557) (lf 981883680853491723) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 8486511174787770613804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448523) (lf 1080992560946430038) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833871) (lf 7674611231267590848538) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 50029725442067) (lf 1008916276754251848) (lf 50029725442067) (lf 50029725442067)) (node (lf 34088820293674) (lf 8855464075059188760628) (lf 34088820293674) (lf 34088820293674)) (node (lf 9003002017000365523092) (lf 16443490398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121139304) (lf 118758665027626) (lf 8121139304) (lf 8121139304)))) (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1117015862219309152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8634112159970596012096) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 80999653353768227677749252) (lf 123154631229468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1080990361923141660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1117015860944044108) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407143297191) (lf 7010483405318030360596) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403111059) (lf 864793392365174842) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 7822284277342989189172) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395921) (lf 8855464099248444571744) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407411994799) (lf 93469226123296) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539877081226) (lf 125353654517836) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559227) (lf 8412616119798322495546) (lf 12953559227) (lf 12953559227)) (node (lf 66526963769431) (lf 5460866824533992112136) (lf 66526963769431) (lf 66526963769431)) (node (lf 15973728446) (lf 8781541988576371720240) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 1080992562758418538) (lf 12148121765) (lf 12148121765)) (node (lf 954873085387358340) (lf 8412670170690432434248) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1013431976714764496) (lf 7305631306099873546252) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 385055) (lf 864785695783780396) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 9150566961834990714964) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 891794097059708948) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14295408787) (lf 1116994970222805003) (lf 14295408787) (lf 14295408787)) (node (lf 1482931) (lf 954862082686812212) (lf 1482931) (lf 1482931)) (node (lf 1080987069898670280) (lf 16442785800) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107185) (lf 765702103586127908) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 4228112411) (lf 1026937272601968724) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1116994970223034426) (lf 12953575583) (lf 12953575583)) (node (lf 15101272265) (lf 7453178234893030866952) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 114362765934666) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 1892519) (lf 1116994970222805020) (lf 1892519) (lf 1892519)) (node (lf 927851487757353094) (lf 8855419050058031251528) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504007331) (lf 7453277316283856453644) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695919) (lf 1053936877918584843) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1080958476085723180) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 1035947767908483158) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458690250) (lf 972859989864153110) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805764233) (lf 1053947873035026443) (lf 10805764233) (lf 10805764233)) (node (lf 1098981675319574692) (lf 1035926877187522612) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569875) (lf 1103503965234642976) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 111061815083046) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749213) (lf 126450683002891) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738289045536) (lf 7822320312737077985344) (lf 35738289045536) (lf 35738289045536)) (node (lf 120410684874907) (lf 107761266884616) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 999906876395864132) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 1026943869403299936) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1035933474257289280) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195727) (lf 81373255860236) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1138699) (lf 94567328481308) (lf 1138699) (lf 1138699)) (node (lf 32438747488291) (lf 123151745466396) (lf 32438747488291) (lf 32438747488291)) (node (lf 48933166948361) (lf 1080980466318344268) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 8781559983183671934988) (lf 1892455) (lf 1892455))) (node (node (lf 11879587985) (lf 1026919677798285323) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 9150620983040286703660) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 8486511200076538052698) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 108861986488346) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85231410240267290920763402) (lf 1035937874786959432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559979) (lf 9150620987438333214772) (lf 105016045559979) (lf 105016045559979)) (node (lf 65427317923927) (lf 1103496271069052996) (lf 65427317923927) (lf 65427317923927)) (node (lf 16712106200) (lf 7453376411968333201450) (lf 16712106200) (lf 16712106200)))) (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 1053967666459263076) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021381) (lf 954873077803089992) (lf 55531042021381) (lf 55531042021381)) (node (lf 436900846807679008) (lf 7010456379322219577356) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 774698310208405636) (lf 128649974218763) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 1053968763756265548) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857387475110) (lf 7674566191972782178324) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14161240211) (lf 954865384912748602) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 8855301945472603127860) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 9150621011627589025888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 107762877497376) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 128652189450316) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 9150485882748046737466) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865737) (lf 6493884492663606050824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 118760007204926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 981879282806915100) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276696404100) (lf 9150539933640156676168) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1013430876934635680) (lf 7453223273088327909388) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187975) (lf 94563100622859) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 8043681230626878980140) (lf 130304007577741) (lf 130304007577741)) (node (lf 99739700883462732043010058) (lf 8855446078252865290324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 7969930269934786052116) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 105562176585792) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1532083) (lf 1053941275965358132) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 134699302060040) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507124990128) (lf 11006705700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6375858207) (lf 1053958870366240852) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 9150566947541339553850) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 7231844327605877866504) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 13959495760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 954873077803057180) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 8855446071655795523656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 43985633050636) (lf 1026943867054456918) (lf 43985633050636) (lf 43985633050636)) (node (lf 1071985919098699946) (lf 7231844337501482516506) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14563942549) (lf 1116998268757737479) (lf 14563942549) (lf 14563942549)) (node (lf 12819259559) (lf 8412697181293080428596) (lf 12819259559) (lf 12819259559)) (node (lf 48933972254741) (lf 16443031590) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 11140923430) (lf 1728691) (lf 1728691))) (node (node (lf 53330676293649) (lf 136347495612423) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691323553) (lf 8412616123096857378880) (lf 106115691323553) (lf 106115691323553)) (node (lf 990912328639266970) (lf 118756383326216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 909835983359918150) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 1035951066443415563) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 7453151215494289850380) (lf 15101321375) (lf 15101321375))) (node (node (lf 614411) (lf 105562444922908) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 136347495612444) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874249) (lf 125351037157452) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731273252903) (lf 7231817312605183361044) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 1053941275965161483) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 837768492509249588) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 8855464095949909688410) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090799) (lf 882790196339834906) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008776339) (lf 1117002667811340360) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 7379562422871689527354) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232641372183) (lf 134703462809670) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 7674755355251759988778) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1117018061242564708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 1026930672914759752) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212065) (lf 7969687071156861091852) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 94567463469188) (lf 136348502523932) (lf 94567463469188) (lf 94567463469188)) (node (lf 26391299309604) (lf 8633886968994110799916) (lf 26391299309604) (lf 26391299309604)) (node (lf 972888033719779464) (lf 1117024657037197388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273498697) (lf 93468420816916) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 46732801122323) (lf 1008908580441292858) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 900818887292551220) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 8855473108646722584676) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913457) (lf 7305766425083811184672) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944663597068) (lf 136348770959436) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244527) (lf 8486457139288823463994) (lf 35738356244527) (lf 35738356244527)) (node (lf 12691900407449987498056) (lf 81372987424776) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3318163) (lf 118760409858116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436549) (lf 98961818288156) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 1035937872303800392) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778806307) (lf 7305658327697637818380) (lf 6778806307) (lf 6778806307))) (node (node (lf 1302667) (lf 94567328825388) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 8855337969871575646252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 9150611997831264501844) (lf 129207314768067) (lf 129207314768067)) (node (lf 60480320782378) (lf 91269531746326) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1252047977422446598) (lf 981890281211904064) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12550824083) (lf 8265096207105371308084) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 134699570495500) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 93469628776486) (lf 974947) (lf 974947))) (node (node (lf 14966595743) (lf 1117009263874179083) (lf 14966595743) (lf 14966595743)) (node (lf 12819325087) (lf 9150593969139103825978) (lf 12819325087) (lf 12819325087)) (node (lf 51683154018330) (lf 91268592222216) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244303) (lf 882809987549134910) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 11812520100) (lf 1026930672914726940) (lf 11812520100) (lf 11812520100)) (node (lf 57729259987013) (lf 8855464086054305038408) (lf 57729259987013) (lf 57729259987013)) (node (lf 57181383442500) (lf 118756651761676) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 3288473609) (lf 900818890849321012) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1035922479141011500) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1117015860944044118) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 6272631660065350516762) (lf 16175177957) (lf 16175177957))) (node (node (lf 972865490509791368) (lf 109960491532360) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12752142502) (lf 9150566944242804670516) (lf 12752142502) (lf 12752142502)) (node (lf 48384216432660) (lf 1103489672254357546) (lf 48384216432660) (lf 48384216432660)) (node (lf 2007253) (lf 7305703380186586021930) (lf 2007253) (lf 2007253))) (node (node (lf 87046201075363972919820304) (lf 1008926169741606923) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194305052832) (lf 9150485886046581620800) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15101305045) (lf 7305793433487435923464) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1071965570348154950) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1080987065200279648) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 9150593972437638709312) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 82472767504396) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 116557561364508) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 1117015860944044060) (lf 129205167038635) (lf 129205167038635)) (node (lf 119310502125765) (lf 1026940568519524428) (lf 119310502125765) (lf 119310502125765)) (node (lf 4353927054535982596134) (lf 7969687075554907602964) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 10134659219) (lf 1116991671687872519) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8633913994989921583156) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 9150639022727563657306) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194319) (lf 972862188887408666) (lf 16175194319) (lf 16175194319))) (node (node (lf 837756402512576650) (lf 9328836684) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844221082) (lf 7822320309438543102010) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287348821) (lf 134704133898320) (lf 53332287348821) (lf 53332287348821)) (node (lf 16040845503) (lf 111062486171696) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 1080990363735162982) (lf 15369281699) (lf 15369281699)) (node (lf 117111478853765) (lf 1117002666804346952) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890961617) (lf 6493974566855176880140) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 253963) (lf 810742500255236140) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 8043618180232095678508) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 1035944469373567060) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642341) (lf 9932963860) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182836931262867980292) (lf 1053944576715079738) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 8486403092794760036404) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9150666049822886068324) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129789796400) (lf 91270471270436) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 2214846487) (lf 981901276328181844) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 1008908577555529786) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272277) (lf 5903651732698609958920) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 1116991671687872540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848774) (lf 8265123239698251857992) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635))) (node (node (lf 1433735) (lf 1008900883859898412) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1008900880974053420) (lf 1433647) (lf 1433647)) (node (lf 1053962173196812426) (lf 9150639019429028773972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 130307900137643) (lf 10067181590) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10671546515) (lf 1026926277485690944) (lf 10671546515) (lf 10671546515)) (node (lf 29140413874196) (lf 9150539922645040398388) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698586323) (lf 134700510019610) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 8781442903887011250214) (lf 811059) (lf 811059))) (node (node (lf 12819095703) (lf 123154362794070) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8855473085556978401338) (lf 35738356162593) (lf 35738356162593)) (node (lf 121510733373595) (lf 7453250292487068925960) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178773) (lf 909834883848290372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11812503688) (lf 1117002666804314140) (lf 11812503688) (lf 11812503688)) (node (lf 44535120453641) (lf 9150620998433449492552) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497681093) (lf 7305793435686459179020) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 5436219409) (lf 954862086377865268) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8486484153190006341676) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 91269800181786) (lf 1957999) (lf 1957999))) (node (node (lf 118757994430600) (lf 954873081494143048) (lf 118757994430600) (lf 118757994430600)) (node (lf 104465551376534) (lf 8855446060660679245876) (lf 104465551376534) (lf 104465551376534)) (node (lf 121510330671253) (lf 16443293766) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 8781442906086034505770) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813471) (lf 1035947767908483083) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 954868679890862144) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 7674737322161552801800) (lf 53332690034767) (lf 53332690034767)) (lf 3326235))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 1117012562409111559) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 981890277923536960) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 972852293282758664) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 13490069641) (lf 98965375057927) (lf 13490069641) (lf 13490069641)) (node (lf 32438613270563) (lf 1035944469373550620) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729796874309) (lf 981901273039798348) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099004218327990436) (lf 891789699013197836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715081) (lf 981883684142137396) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 1117021358502264918) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 96767358402586) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 50031738724379) (lf 1008916277022687304) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293658) (lf 9150611980239078457396) (lf 34088820293658) (lf 34088820293658)) (node (lf 9003002018649834291348) (lf 2007144) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121139288) (lf 11409358890) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1597573) (lf 3195187) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1035953265466703879) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 9150620994035402981440) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332622901328) (lf 6272586616372495335436) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 81000833945388945089052676) (lf 125353654517788) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 1117019159478976540) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311039013061) (lf 1035953265466703948) (lf 119311039013061) (lf 119311039013061)) (node (lf 130857387704518) (lf 7231844334202947633172) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 12013723795) (lf 900822189384204346) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 864790090273521716) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418129) (lf 9150612004428334268512) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943823) (lf 7010528447911373914144) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143888236565) (lf 126450682920971) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 8486403096093294919738) (lf 12685107381) (lf 12685107381)) (node (lf 66526426882121) (lf 5682227753418909384712) (lf 66526426882121) (lf 66526426882121)) (node (lf 15973728446) (lf 8781560002974881234992) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 1117021359777448042) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 8486457146985404858440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013431976714764448) (lf 7453205258689818394636) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 647199) (lf 900814488306286599) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 900814488574951468) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174300739) (lf 8412724220483030745172) (lf 58829174300739) (lf 58829174300739)) (node (lf 13282196222757368004680) (lf 7674755343157132083220) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12147925125) (lf 1116994971498381370) (lf 12147925125) (lf 12147925125)) (node (lf 12550840499) (lf 98961818484788) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 1103489669972656136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507191877809) (lf 7969786163542802956324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375596059) (lf 1035944469373550603) (lf 6375596059) (lf 6375596059)) (node (lf 1581247) (lf 8412697184591615311930) (lf 1581247) (lf 1581247)) (node (lf 16711950553) (lf 7969687068957837836296) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 118760812511306) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3244383) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 900825483422728220) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 9150566955237920948296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 7969786150348663422988) (lf 15772442819) (lf 15772442819))) (node (node (lf 7600842271574581133446) (lf 1053936880133685292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1116987273641558060) (lf 3154468903) (lf 3154468903)) (node (lf 43985633099844) (lf 1053962166686400598) (lf 43985633099844) (lf 43985633099844)) (node (lf 1071986469458690218) (lf 6272613645666841002010) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14563942551) (lf 1053947875249963072) (lf 14563942551) (lf 14563942551)) (node (lf 1098981675319574676) (lf 1053941275965440052) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 981901281160872082) (lf 134700912672800) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007219) (lf 114360350015526) (lf 2007219) (lf 2007219))) (node (node (lf 53330676293663) (lf 126453166162006) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362469408) (lf 900825484362317888) (lf 4362469408) (lf 4362469408)) (node (lf 999920078253867210) (lf 108860778528776) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162391) (lf 7674755370644922777670) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 1026943867054456843) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1080969471202082880) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 7010429357724455305228) (lf 15101321435) (lf 15101321435))) (node (node (lf 106507) (lf 98965375057948) (lf 106507) (lf 106507)) (node (lf 58827831861283) (lf 125351037157404) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 1117009263874179148) (lf 57729259970569) (lf 57729259970569)) (node (lf 65428391796839) (lf 6272586620770541846548) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 14027071633) (lf 1026919680415924276) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 9150638997438796218412) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 8855446081551400173658) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 111061009776666) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590831888008332066826) (lf 1053952271081603083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399648923) (lf 8855491096656953032756) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232775720983) (lf 1103500669115629636) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007277) (lf 7674737340853250474026) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 1080989262411497483) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 109956934762568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332220182560) (lf 7231817308207136849932) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 79174300680324) (lf 128652189450268) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055131661) (lf 810742496698466348) (lf 26941055131661) (lf 26941055131661)) (node (lf 972891882211819716) (lf 1080990361923141708) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1071983720075411622) (lf 7969714097152671875092) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7748434236364146507923) (lf 102263910219834) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 9150449850652492824628) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 9150639026026098540640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8855513644349823500462) (lf 108862389141536) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 144131132739452940) (lf 131948912148491) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12685058221) (lf 1080966172667117626) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769417) (lf 7453115184498247565320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227907) (lf 12751536190) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 1116987273641295900) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 981894675970048072) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 7969732107153134878732) (lf 1859683) (lf 1859683))) (node (node (lf 1302673) (lf 94567328743468) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 8265042159511796252716) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 9150593983432754987092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 936830093333495828) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 105558217064459) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 1080962874132234292) (lf 1466531) (lf 1466531)) (node (lf 1080987069898621072) (lf 16442818572) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 7674737337554715590692) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805829787) (lf 1080980468130512980) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 8412724206189379584058) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 7305631303900850290696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 14496366680) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1237127) (lf 3178857) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 109956934729756) (lf 11879637129) (lf 11879637129)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 57731139264549) (lf 108861046964236) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3288473613) (lf 837768496066019380) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 981879282807259180) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1035951066443415638) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 7305631313796454940698) (lf 16175177963) (lf 16175177963))) (node (node (lf 14563844233) (lf 1116998269764829248) (lf 14563844233) (lf 14563844233)) (node (lf 12819259543) (lf 8486484157588052852788) (lf 12819259543) (lf 12819259543)) (node (lf 48384216547396) (lf 1103490771497566246) (lf 48384216547396) (lf 48384216547396)) (node (lf 134155586912434) (lf 130853024677926) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10625612834976808796176) (lf 136348502523990) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 8486403099391829803072) (lf 106115557105825) (lf 106115557105825)) (node (lf 999919527894007962) (lf 122054918258696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 7969930297422576746566) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1035951068926492768) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9150566950839874437184) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 7674512144379207122956) (lf 14967070927) (lf 14967070927))) (node (node (lf 1155211) (lf 109960223064092) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 1117012562409111580) (lf 129204361732267) (lf 129204361732267)) (node (lf 57730333745161) (lf 126450683002956) (lf 57730333745161) (lf 57730333745161)) (node (lf 65428391780423) (lf 7305604288900155785236) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1543675923) (lf 1053941278180196404) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8043618184630142189620) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 16175194343) (lf 7674737332057157451802) (lf 16175194343) (lf 16175194343))) (node (node (lf 120407194820755) (lf 1117002666804314123) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 8486367067296275890234) (lf 105015911211163) (lf 105015911211163)) (node (lf 4353854988144777773126) (lf 1103512763877933126) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 1941693) (lf 8191264189316566958122) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1053968763756265483) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 1035937872303718472) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179345) (lf 693631315408535564) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 139275) (lf 136347495137291) (lf 139275) (lf 139275)) (node (lf 26391299309580) (lf 8855247897879028072492) (lf 26391299309580) (lf 26391299309580)) (node (lf 972891882211819656) (lf 981901273039814740) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642343) (lf 96766955749396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 29139004465157) (lf 1026922978950807610) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607889) (lf 8043681235024925491252) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573321) (lf 9150621013826612281444) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 7305793446681575456800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 17594132365324) (lf 116557292945492) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738356244511) (lf 8855392020763685584954) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449987481672) (lf 7969660047360073564168) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326211) (lf 13154189380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 1026919677798285340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 1053952271081717832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 7453232280287582666764) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 981879282806915083) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 9150485875051465343020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982089117834) (lf 8634112170965712289876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830449360938) (lf 8781442895090918227990) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 10256777031044682629126) (lf 1008911876090232843) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 16442884116) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 7453250308979743342630) (lf 974931) (lf 974931))) (node (node (lf 10671579287) (lf 1117009265149542484) (lf 10671579287) (lf 10671579287)) (node (lf 1564847) (lf 8486529196882861523002) (lf 1564847) (lf 1564847)) (node (lf 50033282596890) (lf 93467615510536) (lf 50033282596890) (lf 50033282596890)) (node (lf 3260687) (lf 7674737355146901635140) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188959098322862084) (lf 3162479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 1035937872303685660) (lf 96768164659336) (lf 96768164659336)) (node (lf 40136939708425) (lf 9150611991234194735176) (lf 40136939708425) (lf 40136939708425)) (node (lf 57181383442468) (lf 122055186694156) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 5435957257) (lf 98961147199499) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1080958476085805100) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1035953265466703958) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 6493992588950267789338) (lf 16175177901) (lf 16175177901))) (node (node (lf 118757994446996) (lf 954873077803057159) (lf 118757994446996) (lf 118757994446996)) (node (lf 12752142486) (lf 8412724202890844700724) (lf 12752142486) (lf 12752142486)) (node (lf 119311307530437) (lf 16443113520) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007221) (lf 7453277332776530870314) (lf 2007221) (lf 2007221))) (node (node (lf 10625756967207516225552) (lf 1008926172627337306) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115624206496) (lf 1026926274868248640) (lf 106115624206496) (lf 106115624206496)) (node (lf 123160135155924) (lf 7674728314962298044424) (lf 123160135155924) (lf 123160135155924)) (node (lf 3244315) (lf 8191291228506517274698) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 1117015860944044039) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021443) (lf 8486529200181396406336) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 7305586270103599759372) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 9060401180) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 1035953265466703900) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514274869385) (lf 1117012562409111628) (lf 110514274869385) (lf 110514274869385)) (node (lf 4353927053985891008550) (lf 8781343814799604269076) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8855274923874838855732) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 9150666044325327929434) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194287) (lf 90170691190816) (lf 16175194287) (lf 16175194287))) (node (node (lf 981871590588432522) (lf 119856096297036) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 855787295844155546) (lf 900822185827434554) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 48934106603593) (lf 1103503968992739416) (lf 48934106603593) (lf 48934106603593)) (node (lf 1949918) (lf 118759067680816) (lf 1949918) (lf 1949918)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 1117019159478976519) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571875973) (lf 954873077937373256) (lf 125907571875973) (lf 125907571875973)) (node (lf 123709890961569) (lf 87970325725196) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 385035) (lf 837764098019508268) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 8264979109117012951084) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829174317131) (lf 1053958868151484500) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454227529) (lf 7453367392674450538516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10182981046450943836164) (lf 1080966174479351866) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 8633977045384704884788) (lf 3557187619) (lf 3557187619)) (node (lf 123709085524113) (lf 9150639029324633423974) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129789599792) (lf 93469494558756) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 4228128799) (lf 1008922873824018516) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 1026922976333447226) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564368585) (lf 6272586614173472079880) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 122059079008326) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 900822184887795740) (lf 1368227) (lf 1368227)) (node (lf 113812943986883) (lf 8412697192288196706376) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 7969759128750899150860) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1026915279751970860) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 9150666041026793046100) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 7674737329858134196246) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805764245) (lf 1035933476472012864) (lf 10805764245) (lf 10805764245)) (node (lf 3557064724) (lf 981883680853770292) (lf 3557064724) (lf 3557064724)) (node (lf 14295916739) (lf 16442982432) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 104464745218086) (lf 679987) (lf 679987))) (node (node (lf 14966579351) (lf 123151745466379) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 9150620990736868098106) (lf 4362584112) (lf 4362584112)) (node (lf 122610245066955) (lf 7674611221371986198536) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 7969930296323065118788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989885118226438) (lf 3187075) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1400875) (lf 116553870311452) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 8855491107652069310536) (lf 57730333745223) (lf 57730333745223)) (node (lf 125909316706469) (lf 7453367388276404027404) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9731940489) (lf 98965106901044) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8855419034664868462636) (lf 12819226791) (lf 12819226791)) (node (lf 6375989319) (lf 1053968763756265558) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 93468823470106) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1269787) (lf 109960223178824) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 16443326538) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 108863060230186) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454623) (lf 1035947770391609434) (lf 123708011454623) (lf 123708011454623)) (node (lf 5033730115) (lf 8265096213702441074752) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034719) (lf 7969885227341442498568) (lf 53332690034719) (lf 53332690034719)) (lf 3178785))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 1117012562409111563) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161584323) (lf 1008911876090413120) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 6272559594774731063308) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 13490069641) (lf 98965106622475) (lf 13490069641) (lf 13490069641)) (node (lf 58826892337187) (lf 1117009263874179100) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120437257) (lf 1008922871206674508) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074083391570215076) (lf 7674755338759085572108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456905) (lf 1008905279020367883) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 8486529189186280128556) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 1117024657037197398) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 8781442897289941483546) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 50031738740763) (lf 1026930672914726923) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820228122) (lf 8634112153373526245428) (lf 34088820228122) (lf 34088820228122)) (node (lf 52232775721043) (lf 16443621486) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121024600) (lf 7305793452179133595690) (lf 8121024600) (lf 8121024600)))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 1035953267949748324) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128261) (lf 9150639008433912496192) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332622901280) (lf 6493947545257412608012) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 81000834017446539126980612) (lf 126450682527755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 1117021358502264860) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455598217) (lf 1080989262411497548) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857387704486) (lf 7305631310497920057364) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 14161207443) (lf 102259682131979) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 8412580087702768582708) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 8634112177562782056544) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 7305676353091263610912) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143888236557) (lf 126453166161996) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8633977048683239768122) (lf 12685107373) (lf 12685107373)) (node (lf 53332287332425) (lf 5903588682303826657288) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 108864402407486) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1117024658312331376) (lf 15369347237) (lf 15369347237)) (node (lf 8412670170696942895236) (lf 8634031099575349706824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 7969714092754625363980) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81605370723245044590002182) (lf 900814492802809900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 7822320301741961707564) (lf 130304007577765) (lf 130304007577765)) (node (lf 58829979639883) (lf 8486511196778003169364) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044872) (lf 7969903248337021779988) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 14295408773) (lf 900825483422728203) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 1008905279020564532) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360086160) (lf 1103490769484300296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057660081) (lf 792723701350400036) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4228112407) (lf 1035944471856726100) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 8486484160886587736122) (lf 12953575599) (lf 12953575599)) (node (lf 16711885001) (lf 693629116385280008) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 13556842570) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 1116998268757737500) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 8412724213885960978504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772442787) (lf 792710507210866700) (lf 15772442787) (lf 15772442787))) (node (node (lf 1187857) (lf 1080958476085461003) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 954857684774584364) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099788) (lf 1080983764853276758) (lf 43985633099788) (lf 43985633099788)) (node (lf 1071986469458493610) (lf 87971265249306) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14563860617) (lf 1080969472745799744) (lf 14563860617) (lf 14563860617)) (node (lf 1098977826827436180) (lf 1080962874132316212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 16443015204) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 118758396592166) (lf 1859795) (lf 1859795))) (node (node (lf 35736342732817) (lf 128652189450326) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421873) (lf 8043681241621995257920) (lf 106115691421873) (lf 106115691421873)) (node (lf 999920078253867162) (lf 111059801817096) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211543) (lf 7969903275824812474438) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 1026943869671735392) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1116998268757917760) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 7231790286609372577804) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 221195) (lf 102263909990428) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 126450683002908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333810761) (lf 119852807929932) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 84672327663636) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14027202705) (lf 1035926879670681652) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 9150666019036560490540) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 118757591285786) (lf 16175194347) (lf 16175194347))) (node (node (lf 85232590957989897477251082) (lf 1053952273296474184) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399583387) (lf 9150639001836842729524) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106488855) (lf 134703328591940) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007261) (lf 891806191687614506) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 55528894341157) (lf 1080989264223535204) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 981894675969966152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 7305604284502109274124) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 774698310208405636) (lf 131950724382748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 24741897609229) (lf 8043591158634331406380) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 1117019159478976588) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454243941) (lf 8781370836397368541204) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1220629) (lf 981886979388424203) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 900818886621462580) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298487312) (lf 9150666047623862812768) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 118757993938976) (lf 1974385) (lf 1974385))) (node (node (lf 17594132414484) (lf 131950724382796) (lf 17594132414484) (lf 17594132414484)) (node (lf 864795044787683500) (lf 1116994970222952506) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 12691792317210438565960) (lf 5682263782215928414216) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 900818886352863260) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 1008916274136924232) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 738667311682322444) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433745) (lf 954857684640038923) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 8486403088396713525292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385788735498) (lf 8486529211176512684116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 60480320979018) (lf 8191327227616722354196) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1252017190627065862) (lf 105562445021248) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466515) (lf 1116991671688069172) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 7674755351953225105444) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805829783) (lf 1117009263874179079) (lf 10805829783) (lf 10805829783)) (node (lf 1564859) (lf 8486511182484352008250) (lf 1564859) (lf 1564859)) (node (lf 51683154083914) (lf 720650714149552136) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162383) (lf 14899019870) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 981894675969933340) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 8486529204579442917448) (lf 44535120453701) (lf 44535120453701)) (node (lf 55531981545509) (lf 111060070252556) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5435957261) (lf 864790093830291508) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 1008900880974135340) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1053965465221333078) (lf 5436465227) (lf 5436465227)) (node (lf 15906726117) (lf 7453205266386399789082) (lf 15906726117) (lf 15906726117))) (node (node (lf 14563942537) (lf 1116998268757737483) (lf 14563942537) (lf 14563942537)) (node (lf 12013854871) (lf 8634058110177997701172) (lf 12013854871) (lf 12013854871)) (node (lf 48384216547348) (lf 1103512761730449446) (lf 48384216547348) (lf 48384216547348)) (node (lf 2040053) (lf 7674737338654227218470) (lf 2040053) (lf 2040053))) (node (node (lf 10625756950164884652048) (lf 136347495612427) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115624304816) (lf 8633977051981774651456) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101305051) (lf 9127657480) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 936857581124190278) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1053965465221333003) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 7969660049559096819724) (lf 14967070879) (lf 14967070879))) (node (node (lf 1269899) (lf 109960491499548) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 1026943867054456860) (lf 102815948431523) (lf 102815948431523)) (node (lf 3246987285079943315464) (lf 131948912230476) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812111379) (lf 1080962874132037643) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8412553066105004310580) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 8855473103149164445786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 909811794104107034) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120409073901723) (lf 1117002668079775816) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 9150449853951027707962) (lf 102816351084699) (lf 102816351084699)) (node (lf 4353854987594686316566) (lf 134703731245130) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 1810621) (lf 972870984980430890) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1053968765970890854) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 1053952271081635912) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179297) (lf 8781343810401557757964) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253969) (lf 136348770959388) (lf 253969) (lf 253969)) (node (lf 24741830492172) (lf 9150395803058917769260) (lf 24741830492172) (lf 24741830492172)) (node (lf 972891882211803272) (lf 1008922871206690900) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454243913) (lf 108861583835156) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 46732801187861) (lf 1035930175722176523) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 8265042163909842763828) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595529) (lf 8855491123045232099428) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 882793494874718240) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 116554004594699) (lf 1302559) (lf 1302559)) (node (lf 1432179320012783646) (lf 9150539925943575281722) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709622493385) (lf 666607518621007880) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 111063962566726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1053941275965161500) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1080973869248593992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 93467883945996) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695883) (lf 981879286095626284) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 954857684640301100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053955576127045770) (lf 8855473099850629562452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407546245323) (lf 108861718052886) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1237139) (lf 1026926277217255488) (lf 1237139) (lf 1237139)) (node (lf 3557179428) (lf 8634031088580233429044) (lf 3557179428) (lf 3557179428)) (node (lf 6107586627) (lf 16442900502) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 8781415882289246978086) (lf 974899) (lf 974899))) (node (node (lf 12819095707) (lf 119855827861590) (lf 12819095707) (lf 12819095707)) (node (lf 1564831) (lf 8855464078357723643962) (lf 1564831) (lf 1564831)) (node (lf 122610379350219) (lf 7010528434717234380808) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 7969885260326791331908) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11141415048) (lf 1053952271081603100) (lf 11141415048) (lf 11141415048)) (node (lf 48933703852103) (lf 8634112164368642523208) (lf 48933703852103) (lf 48933703852103)) (node (lf 55531914428452) (lf 9396092940) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 3288604689) (lf 98965375254580) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1116987273641639980) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 1053967664244621398) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 90170288537626) (lf 15906676909) (lf 15906676909))) (node (node (lf 118757323341960) (lf 954873081225707592) (lf 118757323341960) (lf 118757323341960)) (node (lf 11946737814) (lf 8486511179185817124916) (lf 11946737814) (lf 11946737814)) (node (lf 117112149942421) (lf 16443228222) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7969786166841337839658) (lf 8121147495) (lf 8121147495))) (node (node (lf 10625756967207516209168) (lf 1026940568519524363) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115489988768) (lf 1035933474257207360) (lf 106115489988768) (lf 106115489988768)) (node (lf 1826911) (lf 7969876220142187741192) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 972891875701358672) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1117015861950873696) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 8634103152771341254720) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018337) (lf 5903651734897633214476) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217707533) (lf 9328836636) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167022243) (lf 1080989262411497500) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311039013063) (lf 1026943867054456908) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143526599) (lf 6272613642368306118676) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 1116991671687872523) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 9150422829054728552500) (lf 16174686383) (lf 16174686383)) (node (lf 62127843418185) (lf 8486529217773582450784) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943847) (lf 91270202834976) (lf 16040943847) (lf 16040943847))) (node (node (lf 981886983952621706) (lf 123154631229516) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 846779546229620890) (lf 8043681238323460374586) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426882133) (lf 134704670769240) (lf 66526426882133) (lf 66526426882133)) (node (lf 1949886) (lf 11812012080) (lf 1949886) (lf 1949886)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 1117019160754192486) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709890896033) (lf 7010483400919983849484) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647179) (lf 864785695515344940) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 50032947060803) (lf 1080980466318360660) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 7674728321559367811092) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10182981059645083369476) (lf 1116994970222804999) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187603) (lf 8855337974269622157364) (lf 3557187603) (lf 3557187603)) (node (lf 132505178546321) (lf 9150666050922397696102) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129386946608) (lf 7305676355290286866468) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 6375612447) (lf 1008922874092453972) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 1035930175722405946) (lf 12953575611) (lf 12953575611)) (node (lf 16711885013) (lf 84671522357256) (lf 16711885013) (lf 16711885013)) (node (lf 3293449) (lf 13288407110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 13221666949) (lf 13221666949)) (node (lf 1433767) (lf 1026922976333217820) (lf 1433767) (lf 1433767)) (node (lf 127007083520195) (lf 8486484168583169130568) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772475619) (lf 765688909446594572) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 1035922479140929580) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 1008926169741606998) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 8191246163922941165590) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659209) (lf 1035933474257109003) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 1008905279020646452) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1103496268653133856) (lf 14295916691) (lf 14295916691)) (node (lf 64877763379250) (lf 107763280150566) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14966841503) (lf 123154631229526) (lf 14966841503) (lf 14966841503)) (node (lf 4362584096) (lf 9150639005135377612858) (lf 4362584096) (lf 4362584096)) (node (lf 122610245066907) (lf 8191120055436793167880) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 936856481612562500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 25841543503907) (lf 136347495530524) (lf 25841543503907) (lf 25841543503907)) (node (lf 48933166964745) (lf 9150639012831959007304) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307497435301) (lf 882782499758440460) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10805715085) (lf 98961818288139) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 9150566939844758159404) (lf 16040452263) (lf 16040452263)) (node (lf 7449731143) (lf 1080990361923141718) (lf 7449731143) (lf 7449731143)) (node (lf 62129856897103) (lf 7231889373497756303386) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 50029859676187) (lf 109956934729739) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 8486529193584326639668) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003002018649834406036) (lf 16443375696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295513) (lf 111062083518506) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12953329809) (lf 1053962166686400523) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 891787499989942280) (lf 53332690001999) (lf 53332690001999)) (lf 3211553))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1026926274868330560) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 6493920523659648335884) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1646729) (lf 136348770959367) (lf 1646729) (lf 1646729)) (node (lf 58827831877675) (lf 119852807929884) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 1053958868151468108) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008066820014244) (lf 909804097522712588) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 14026940553) (lf 1008905281906409524) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 9150611975841031946284) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666798638) (lf 104463939911706) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50031738707987) (lf 1026930675532202056) (lf 50031738707987) (lf 50031738707987)) (node (lf 32438948806682) (lf 8855473082258443518004) (lf 32438948806682) (lf 32438948806682)) (node (lf 52232775721031) (lf 1103490773510832196) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040052) (lf 882798992432857130) (lf 2040052) (lf 2040052)))) (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 1053967664244621323) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150469) (lf 9150666030031676768320) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332622835744) (lf 84671790792716) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 81000834017453136398098442) (lf 126453166161948) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1117024657037197340) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 1117018059967332428) (lf 119310502109321) (lf 119310502109321)) (node (lf 127008761233574) (lf 7453205263087864905748) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 12013756563) (lf 102263910137914) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8633941016587685855284) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 8855473106447699329120) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 7453250305681208459296) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944730714125) (lf 128649974611979) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 8855337977568157040698) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769429) (lf 6272523563778688778248) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 111063425695806) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 900814488306286620) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276495052932) (lf 8855392028460266979400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1013431976446263456) (lf 7231862344203410636812) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1187979) (lf 94567060308012) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 900814489246040108) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829979607107) (lf 8634085149367948017748) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282196226605860028488) (lf 909808495569223700) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14295670933) (lf 900825487919087680) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 1035926877187440692) (lf 12148170899) (lf 12148170899)) (node (lf 1080987069898670224) (lf 1103496267042521096) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124990160) (lf 111061680865316) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 6375596055) (lf 1053958868151468043) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 8855419042361449857082) (lf 12953575583) (lf 12953575583)) (node (lf 1117015867454554312) (lf 6272613635771236352008) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3260685) (lf 118761215164496) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 109956263641116) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177416278150) (lf 8486511190180933402696) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8634112179769926238370) (lf 8781442889593360089100) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1140957193) (lf 1080958477897957420) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 42336164282380) (lf 1117012562409111638) (lf 42336164282380) (lf 42336164282380)) (node (lf 1062978719843958954) (lf 7010483408616565243930) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805747849) (lf 1080969473014235200) (lf 10805747849) (lf 10805747849)) (node (lf 1098981675319459988) (lf 1116991671688151092) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 46734814781461) (lf 1103489671851704356) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 122056931524646) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293661) (lf 131950724382806) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 8265042170506912530496) (lf 106115691421857) (lf 106115691421857)) (node (lf 999920078253801626) (lf 114358336749576) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227927) (lf 8191264204709729747014) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 7305577262904345001996) (lf 15101321423) (lf 15101321423))) (node (node (lf 352267) (lf 105562176487452) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 131948912230428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 123151745466444) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616103) (lf 7010456383720266088468) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7674638256168252833928) (lf 1053941277911760948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 7379535397975390371892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 8486529214475047567450) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 10335617050) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590957989897410068490) (lf 1080973871060746312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 9150666023434607001652) (lf 105015911276715) (lf 105015911276715)) (node (lf 47834326425623) (lf 1103496271203270726) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007229) (lf 8781541985277836836906) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 55528894275589) (lf 1117018059967332359) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 1008916274136842312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025212113) (lf 7453178237092054122508) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 94567664820362) (lf 136347495137287) (lf 94567664820362) (lf 94567664820362)) (node (lf 26941055082509) (lf 8486313016404165951532) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 1117021358502264908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755045) (lf 91269397528596) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 29139004465171) (lf 981886982677020730) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 7822320306140008218676) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298454544) (lf 8634112179761805312100) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 10738270240) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17594132414476) (lf 136347495530503) (lf 17594132414476) (lf 17594132414476)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 12691900403601495457864) (lf 5903624711100845686792) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293443) (lf 111063828348996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 98961147199516) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 1026930672914841672) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181475939) (lf 91268860657676) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695889) (lf 954857688331354156) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 8633977040986658373676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129207314800843) (lf 8855464092651374805076) (lf 129207314800843) (lf 129207314800843)) (node (lf 60480320978986) (lf 972858890352525332) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10256777031044682629126) (lf 954868683447631936) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 954862082821095476) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1103490769752735756) (lf 5839167571) (lf 5839167571)) (node (lf 132506990543024) (lf 6494019617145101828134) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12819112095) (lf 1117009264881107028) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 8855446063959214129210) (lf 12819325103) (lf 12819325103)) (node (lf 51683154083866) (lf 6272640657369000624136) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211535) (lf 15972810856) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 1008916274136809500) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166964805) (lf 8634103157169387765832) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139018789) (lf 114358605185036) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731785) (lf 900818886352863243) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1026915279752052780) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1080987063388209238) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 7969714100451206758426) (lf 15906726061) (lf 15906726061))) (node (node (lf 87970997764232) (lf 1116998270033264704) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819161239) (lf 8855419039062914973748) (lf 12819161239) (lf 12819161239)) (node (lf 46734747664404) (lf 16443064362) (lf 46734747664404) (lf 46734747664404)) (node (lf 2007269) (lf 96768432144426) (lf 2007269) (lf 2007269))) (node (node (lf 10625756967207516225564) (lf 136348770959446) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115624304800) (lf 8855337980866691924032) (lf 106115624304800) (lf 106115624304800)) (node (lf 14832853205) (lf 130851011411976) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 972886378143219782) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1053965467436007520) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 8855446067257749012544) (lf 46734412128323) (lf 46734412128323)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1400971) (lf 9328754716) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1035951066443415580) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614661) (lf 136347495612492) (lf 114912455614661) (lf 114912455614661)) (node (lf 4353927054535982596166) (lf 7674539170375017906196) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 8486340042399976734772) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9150621008329054142554) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 936833391868379162) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120409073868947) (lf 116557561364556) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 900822185156345914) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1777753) (lf 1103503968455868496) (lf 1777753) (lf 1777753)) (node (lf 134156258083004) (lf 108863462883376) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1080990361923141643) (lf 12148056227) (lf 12148056227)) (node (lf 125908377215173) (lf 1080973869248512072) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 6272613637970259607564) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 810742494416699403) (lf 385041) (lf 385041)) (node (lf 26391299260428) (lf 7379535393577343860780) (lf 26391299260428) (lf 26391299260428)) (node (lf 1663051) (lf 1026937269984608340) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 118757188632596) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 46732801122309) (lf 1035930178205564986) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 8412616116499787612212) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9150639028225121796196) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129789796432) (lf 891800694129475616) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 2214846491) (lf 116557561380948) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 981886979388653626) (lf 12953575611) (lf 12953575611)) (node (lf 136904298930389) (lf 6272568599774962565128) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 114362497499206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11074117765) (lf 11074117765)) (node (lf 1324083581831888902) (lf 1080962874132037660) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 98531217821732469624815622) (lf 1117002666804428872) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772459235) (lf 7305676342096147333132) (lf 15772459235) (lf 15772459235))) (node (node (lf 1302663) (lf 1008900880973791243) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 94563771973676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053962173398212746) (lf 9150621005030519259220) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 131407546245291) (lf 114359276273686) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302679) (lf 1026926274868150283) (lf 1302679) (lf 1302679)) (node (lf 3557179412) (lf 8855392017465150701620) (lf 3557179412) (lf 3557179412)) (node (lf 6107586579) (lf 16442933274) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 96768163708966) (lf 811091) (lf 811091))) (node (node (lf 14966579355) (lf 119856096297046) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9150611983537613340730) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 7305676339897124077576) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 891820485338775620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11812520072) (lf 1080973869248479260) (lf 11812520072) (lf 11812520072)) (node (lf 57729796874311) (lf 8855473093253559795784) (lf 57729796874311) (lf 57729796874311)) (node (lf 57181383196708) (lf 7453340366678639755276) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 5436088337) (lf 954862082686615563) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8412697176895033917484) (lf 12819226795) (lf 12819226795)) (node (lf 6375989323) (lf 1080989262411497558) (lf 6375989323) (lf 6375989323)) (node (lf 1080994218402152620) (lf 7453223280784909303834) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118757994446984) (lf 954873077803057163) (lf 118757994446984) (lf 118757994446984)) (node (lf 12752044182) (lf 8634085131775761973300) (lf 12752044182) (lf 12752044182)) (node (lf 119311307415701) (lf 16443277380) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 792726999885283370) (lf 8121147479) (lf 8121147479))) (node (node (lf 12953329823) (lf 1026940571136852058) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 53332690034775) (lf 882780300735184904) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 999917871512141912) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 1117015860944044043) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 9150611986836148224064) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 42334217805837) (lf 119856096296988) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1117018059967332380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614601) (lf 1035951066443415628) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526567) (lf 87970862596116) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 7379562419573154644020) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192781) (lf 8634103170363527299168) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994831) (lf 7674593220167616217120) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 981886983751221386) (lf 125351037075467) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 855786745484361882) (lf 8265042167208377647162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287348809) (lf 134705073422430) (lf 53332287348809) (lf 53332287348809)) (node (lf 1818814) (lf 7305766433879904206896) (lf 1818814) (lf 1818814)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 1080992560946429963) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276696404162) (lf 8265096218100487585864) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123709622460577) (lf 7231844329804901122060) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385031) (lf 864785690750451723) (lf 385031) (lf 385031)) (node (lf 103915460059301) (lf 7379562415175108132908) (lf 103915460059301) (lf 103915460059301)) (node (lf 58829040083011) (lf 1117009263874195540) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642313) (lf 882786897804951572) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147925139) (lf 1116994971229945914) (lf 12147925139) (lf 12147925139)) (node (lf 11289668610479358230546) (lf 9150485879449511854132) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132506252353681) (lf 9150666053121420951658) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 7969759141945038684196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080595991) (lf 1026937269984591883) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1080966172667199546) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930377) (lf 7231817306008113594376) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 15503581351) (lf 1080966172666970140) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 8634058121173113978952) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007363) (lf 96766418878476) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 1053936877918847020) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 1026940568519524438) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 891795196571336726) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14563860629) (lf 1035933476740448320) (lf 14563860629) (lf 14563860629)) (node (lf 103915996881045) (lf 1026919677798563892) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569923) (lf 1103500666699710496) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 108862791794726) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 125353654517846) (lf 1318945) (lf 1318945)) (node (lf 35738289045536) (lf 9150666026733141884986) (lf 35738289045536) (lf 35738289045536)) (node (lf 122610245001371) (lf 8781415865796572561416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 972885278631592004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490004101) (lf 9328361479) (lf 13490004101) (lf 13490004101)) (node (lf 32438747504683) (lf 116554004594716) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259986953) (lf 9150666034429723279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1099008066820260036) (lf 7453376395475658784780) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 11879456909) (lf 98965375336500) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8412724198492798189612) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 1117019159478976598) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 7305676349792728727578) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 32437539397651) (lf 981894679258415176) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 8634103146174271488052) (lf 32439015923739) (lf 32439015923739)) (node (lf 9002984002601856041108) (lf 16443441240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528373178456) (lf 114360618450986) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 15100813457) (lf 1053962168901124186) (lf 15100813457) (lf 15100813457)) (node (lf 3615931174303144902723) (lf 8486457142587358347328) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 53332690001951) (lf 7969930263337716285448) (lf 53332690001951) (lf 53332690001951)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p41974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8a80cc097203115f63b8857ca03b025c80e446380de118a055c093015502a604980a8815f024c057467f8ede19fa343c76f0d0d1a0e3b786828d0b1dbc34245838ee2160a2bfc7710afd15ee3b8857a8b031dc42c043638ee60d8a1b3c77306cd0d863b98360a01f0254807419b812a066a0ccc0950331067e04a819e88cb01bc232446780de119a821c773208540f6204903ca2670bfc86c481190220a3a898c08d022a068c0c450978cc600da753cea7034a068c7084ea79c86069c753430f85be03d41ec830ea06b18dc81a40ad81260a9c056446980de11a2412c70d0f41202e17481c106fa425c1da880b10f22092424c82b10911fbe43d87ee8f930b74075909705561f22897c113029944b60198446a2570ce43ae5129839a038a893c035088d44960aa812aa037025c80d47d38a1e1aaa12cc06504b103163e980c4a24717043245121821a140c071511f8aa6407a88ec10d2237141407151198636038a88bc31d01c51f7e43a87dea22b1ccc295511387b207aa888c8370f6901ce0308072a21f1ed403d510d85c6425a87ec839108b21f4422483b812e0bbc07144d78132135a195c32b01c51f4603090fc8f9b03143e687d110f621e43da883b21fb43f4229510b890a14a2884c3d914c5441e08b8152a20b00e405251038f722052880c06108f2115287fc84b0a55428685080c4a1fb002403a47d78fae031287dc061029d40b630f902ca1f31ee442750f786fe1d7284dc7cd0189203e84d82588f9302843e4880ea177018485d481d8f722072863c0ef00f7018403d50bb807a01ca855c061217501de030807686270f6418947eb8c3e14ba12bc0610fd6219c40782570026001c85547eb80c21ef43f590c6904f21d441350f58fce1fca857c019018a42bc3d4481790ce205a418c879106121064158840905320a443387f68f9f1f3c06250b186fa03148588188a05b0314297902d0f9943ce1798746a1e300ec03080ef034601d43ed8138a1df018407380a100ea43b63dc87c4851b0df414650eb8aa617dc2e750e99a1e130465150e7811e0a32872c85510561f2a864c8170f93219c3e442c3812603fc16190c8a1c708043245093818a424c03a50e182b60fba3eac7d50189415e19c83569023204482b830ea1bf099c1b84077891600fc03b50dd81fa42423edc7db10fa1eda86dc3390705436628380e2a1af0c0c13b47b181f61ec286ac33906a9434e43d8810a1831ffc3dcc8790f71054e03180c52182054a3e1c87d0f85425684a8310a193015c0544813901221f440950bd80ca4322403c1b7034a031405187cd10f61f023d8c093009a02a23d3c807101e1e9c3d887b5107e42f2868c7d1018942f685e8076a19f031422a87d1219b21e441d50cb901e219c41f50c9841a0962863c073000a053240dc7c310fa206a862c0992187140407150bfa17e03123f3c8790fcd43063f388790fa142fe3e99045029920863d88820a17b002422a5091812642423f1c87b0fc542ee03990b9818a424e84987b48feb21d43fa50b7892e110a853d0a7100d42d60df814ca16721ec40347f190fa1fc241bc87b106d42c63f890af90fa1f3a856c7fb03d9428685087d4833b02540ce47e98fd221d440650ab829a01cc854c7e3214f21ec3da50a58ffa428e43e87daa133025c84c50a184ae427e3d8880ea13b193c366509b901e03143d887d4a1330bdc15141a1812a068284bc20d04ad068609081a0a12b031440c909390f61f32848c0550151423e04a81a0a11b143c320508b8e261e72844c6bf0efd086610c821b0ed5421e2928622a10b060c0d650798ee641e2841c30307b542062d08782a0ff042c102507d8a9e15b283dc779089a164a83cc34106c51e1e3b68786a0ef40fc01b50758aa6173a837c3a320dd41ce0f383dca0e3021c259506f8ee20d0c0a38362a0db41ac3b5431f86660c7c071506b806200cc3335069843e0be4150506785ee0a7a2abc2f50541152e2a8855708560064416887b0f4915062a080cf0a9541963b7867f0f2215ea831c59b20c3153c2b5505f803e00cc22042bf84220afc14f505d8a1e40ca82dc3bd073140ae204902a994b3294655ccab0d5a1ae46564cab99621abc6554ca5994e32943598ca2a0b341646ff84771bf541668258e0108f637e282bc87b103141561d2839ca0a7032c0678616a0a3143c827c1db0c2d41361d48796a097123423a8dfc88c301bc23050498012001400084ef08ea1634229814f208f20f4822c8750fd1410e1d1834306c1410606a80db006d40fe10982150ed540f6037850908c140ee3a3874f05e640e628980e2a06f047c2b150358a0a40ce0e8861690bf21ec42f47898eda1e22818c109066940be2948837205b21ec425423b827e08ec01b502b8132142426950298c7a1e5a813c62f0f2d40963b982490d0d408604c84032041408e281806f092e100423150218a02134a128c503093e118211fc251047e00da80fc4c10b99407636b901b85f20a8a80cc217053d405e26086d0a02b1da41308374a02713042e950118a6614ec071500f8252066a806d00d19921674677500d8b42169c65e500b8ab6157401b50098f06401e3aa8354a00b0c2c39e50038bee40062a985cc9fff3ffc2d085a317cd3ffe5f185ab18093ff66068c190b3e2fc27fdc30b05613fe628e85251941) (ReplayFast.packedGroup 6 0x1102934c5ef0ab215f2933c343073949962ac8580a4c7022c0478934a4c309241b2525f865e1d2292ec4370b05496e084864103a240ea92cc08702f1495e29c8648a4ab1d94340867f00be1014220525386820d92928c29920a9493e2ce856ca49b195c370524b882a15ea924c7930e8d491e04384b4a48b0cbc1fa52438ada1d4c3c152418ea219c291fc65b0cb200da91ec5590bc50cae18c832aa4770e943cb4a118a7e19124fcc71b01c527863bb8782938716e432049a38b2e1e0a49ac30b0565229649a8a11138627844fc860b134624d44528a10a44f04d40d848a5811a024404584e50a2e229432281df035d28de2ce878293c3023404885d30aa627824e1c08d012217b42f889c294670ebc1ee495d85321b8a49aca371466024404786d10df21e7449a922712b924d6046808f075e0e141de8934a4730a641cb4a37914a28dc914895ca4671c343a34a37a46624d41de8a369387270c90e89f8a46702340478385075e28de3ce870d246628da91bc339070d48d610882a0a467268c918c091011648aa917c091011e4882916c32107d948ae28f84e4a45302340459224a44f023404588a5244b079c0d752238a0a14fc07152218c9e1b4a90fc50d0e5548762a885d2a13f019441f90cd213e43440078258a437024427c886ea433024c07e80e2a42f100424c8460a42b0164055521386fa0ed28d9c10b236548463e18838a41f0ff423f9200a41b0744085911a90fb010403180e9241621f43f187c0a41706a40505209807e03c42458074a40f1974370520581d6137c02280a4a40700fc239920188aa47fe8888074a3fb3a2434a8e7ea3f7007c05551f985e61d0c283872aa3ef0254307860b01c600940cd51f583a604840cc51f38bba403a8f8c5c10c8d47be050919903d947b60938343033147ae0e2814ca3d3046c8f3c1cb03314796076804509c202928c6c6ed2319478e0cc819d0252178a850c08d00ca0ba40e090a0a12f199484b4fe79fce13c427d8fe29fcf3fcc2778fe6a3c300cc08e811f08d21a7634e876aa3bf11a425751dd85e20cd2206c40d08161daa858c08f05ca42c2853d0a704b11fa6089910d0fd205328aac05522a9476e897844087d70fac3cb51d98a06118a8ebc505095215228eac49d08cd0b2616480a8a3a71c643cd51d18aa217328e7c34106c14736278886ea39701ac0ec80e2a39300e424284e1238f01d48e2d0ed0145470e391879aa383006c05550ad8fc642b28dfc6570cfd46f637591bb8e1a1b92894c06b225146e63a28796a2fb039c8be51b785ce43428dac0e10a8546ce31b8204a36313cc43751af80aa02aa8d6c37d038206221ddc3bb01c546ae17881dd223946a60ee9038a34f197437351a58c4214a28d1c3f908a5468638780e2a26707640359132a33f1a24231519d806611828cdc1ed014646663e187fca32f44bc2225195802e114a8c9c36b0ed546462878468a0730bfc81c518f8a1e119a8c6c6570dcd462e3ee87c4a31343040f65187880246162878460a307140c8b7518189c2028a8bfc6911d0d45f601c8072a2f7140c23051798c4207b28bbc14f208a1eb28bac5030a8545ce19c8380a2e30404055516f880211828b6c401088145ae01a8442a2d316440a7516790de42b287fc86f21fd45962b4813aa2c7077430b5161880211a28afc37b0311457681f8252a2b7429c88651598f7201d28abc5110802118a8aac0fd01554416078848f2209454e1fc8454a2a3140c234514f809a02aa8a6c6ef059d452e29c874e85a3144407142cd85a21e4c1665149909614a28a3c03102460d8c12951458142450e89f87c4a2831ee403d513f8f7201ca89ec101015144ee2008444a2731bbc1695137811e0aa41058810a25f101c202876a8597015c16580a8a243070c437510ba15242d2882c73309e614aa880c10b0a8543ee2a890f1883a15aa865d0cb08a9204616d88108f93022c3e4480f80ca203a403c0e9100d152e2aa854a8f4f019c3d3423b828608ea405c06510150a36047828ca1df03cc88547eb89e21faa189c2df0625426e08a90f0a097022c8774ffd9ffe3ff243ec1b9225d21ee037912090f306e487d487789de440243ac08b220921ce247904a80f3018403c407580c201d20c4c08d0311029604580a4851f023c147418b811a062a0c7c08d031d115e033845688ab019c22a40a181160282265c0910995114e033845288b3019c22c418d811a06320a7c063029d05460318150829b018c0a644c981221322051c08b0145029e04580a690e3147c27144cd812213323d5c8790f5521b643c886c90b321e442c480390f2200a3eec8790fb921be43d909a8f4b21ec3d2486990f621ca421c87b108520ae415887090cf20ac434485d9056217242ac82b10a920d6415883490cb219c43b485b90ce21ba402c867100920be43a8864904721d442d480190ea200219fc87d067d1ea643e87a88f6721f4417433f90460cfa00cc7b300311ebe3d780188f5b1eb400c47ab8f5600623d4c7a900311e963d28018a21b019488650b5822e018c85a5131836e44c2834c09720d1155e04b8556a0cf025c83351358c6a417215fc097057d0946037825089a7026426940b1812602c2340c76f0d010d963b9836489ab026426a44d981321362152c09705490a7e04b829e8543025c15042a3812e)) (q (ReplayFast.packedGroup 6 0x1bc293c527092611f47de45279f7211fc7e543118622122c2398fbc86233eb423f8fb2815b11ac3c3806f00d24ebc6f1848f27423ee40568eb50aee171a056c06f275e01a47dd806b1daa146c293852501ae04b4089918b0f6a1edc3de87e30f8620848f58fa5252639ac056936f02dd02b6037806d1ebe032400d8f9705ba02b4188529380d201bc6f1803b025a035c0358027014621d40d481a7054e3cac784929326de3dec1558f96a31701a40378de3007601ca775c1a9231539069da8eeb034e39029dac1a9034638b29d9c64b0ce14ec63c385c6a75f11e423b80691bd9441e014801b0de2110a6dcc3fd099136be0df91069b5b15442b54da19b4a36bc6d081a51b5936969d78da5034e36e29d7c1a90346368a8c5c0a3231604ea950c6eb09a948069508074802f01bc0348de308ee37b2003c017000e48029d6c6f10cfd4eae01f8075275310b49d3c7b30f6d4e961d4832907e94e8e0ef8624a74311e42428faca4234844051504d8dea41329cfc6f50f2d480e1fc9202903b2074188539d8f6610aa9cdc0db0192150a9ccc74304ed4e5e037806d0e261aa29cac3bd07420fc29c9c06d00d60f341a48378a72301b4035834106e94e3e037806d271b1954353538b8ef24a1a9c4c06d00d60f0c1bb47d18f7620f423c87d08f4f1e9c12c538786924e161d28398a7070fe42378452a7032a2c2d08a94a6ff0824175c2eb04b14df62949159a2b2213a9bdc023005200bc01a900b0afd4de627684db099210ac9bbc831108d118e8208462a6eb144423153738cba1ba29b8c40309a54dbe08483e9040a18d40ba536d822a069c0c550c98bba423a146c37d05560a340c4800500264322146c7f70fea205c3e3828d000e02820c7c5cb031d0ed617683b4a1930b6c864536b837e045c0a7536988221daa9b3c5df20554d9621e805b0d094d8628686db0822135264ac7750eee33f464a8ce50c161e7c3cd83af079a1be438e8bbf1a0217b43aa875107061b340bd84b70bcd32563ba877719fa1d543a99365075e0f345df8c950bea1e649b0865d0702173413d84b70dd132563cd86f90e3a340464a875125dd4d963bb87530eea33f43cf879d0bea1c749b0536383460f8a9b0cd01203e3252947c3a1251d4d7e0c185cea6bb027c0d9535b87421e5a9acc7130f354d5e3ba877ea2a312c48a884b4a6ab1d5c33a535388424d463278670a69f0f0c3cf534d8d724d2e33993498ea21e029a3c1cf254d159e3ab85670ce94d1632a867ea6871ac49a0c64d0ce149ae340867f00be49aa99fc6fb0ca61b3299ec433087600da99dc08702e944b600f912ca67316e4934533780b202c28d3c099012e469a99ac54d0eb94cce6e88f5d08e63d7a998cf511ec21b2c7b5532f8126025c37a824d05a94cb6049809706420904166532b8bea189a994c08704f14c9e7c18e7505563e72992c22d05614c8e1d7908aa6430ebc3ce531f9d42290a98ec2af1ca94c6e28e8736a633149439b53178a3e188a98ac20107e94c4e0438176a623108c338530f884615aa986c6f10f2d4c2e2609002a61316844eb5307813e0c0c15953058cba1c743744ea18dd63a82981c5f50bd53a3674f8e8d034a3822745c5ed1d154c0637586e4a5ff16e478652fd810e231297dc5b50af54be612282cca5ef0ea404980970652483a97ac22d21a94bce25c84bd215d3a7632786729d17026404a860b0bcd381604b8e8b1c0a06940d38e9c9c0b3a2c04980971c0a068c71b4e1f8126025c04a8183013e387c71282a91c454bc62d39242a5df130436652eb813202542f792eaa5db04b41ab4ef38c9e0a1c778c4c10da5387e0498097012a387c77882ab1de54bae2ac85e8a5d317d42e74e29875638a2973c5170e6d483e37982d29dc70a1c1c34e8b8126025c04a8e231dc606a474551bb89ea483a750c099012e46ea714c24105a9382e7148e0b1d42069c71e4e299c523b9a876c03900ea43b443a5283933a169c4cb4e8f87524a0a714ce8f035238a2705c1a3034a382a722c1a71c894b9675b8f0d034e39c2971c07721520532970c05901514b7e1438380a5bb087410f876aa5b704342a352d9812213dc43752d781fe0af405452d583aa0e4c0cc52d382124b460e780e2a59f0424966c1d101c54b2e2888466a5930bbc15c92c784220a7a962ce7500823ae2961c6bd0d7231da960c6b30d6e1abc63852bf8c9e19d295ed2a701c602541ce4e0d89ba136c70652bb86160f6a95cd1ff08a54ade288879aa56b00e4959c4dd01454ac62e584c8a1930aac05090c921cd4abe36584caa55b06fc08b8188a52b010c94a52aba1f214aa954c6370a8545960249164a54f025c17b80e2a54b15a42d647db891215a403a87db02754a8e093908ea5431ea43db50f5837e062487a814ea207440c873529f80be00da94ec20b055a439a94dc65f0ed54a6616d820b05520a3a94bc4fd0d1a115294ac4dd055e029440dc81b062149c62849270a5270e4c8335291813e13a2947c3b706920e5a946c6430c8a17042a2528b8b861e22944c54f0b3215b2943c64d0eb94a163268672a5070c841fa528184820d8293fc5f10f2d49f62f8857aa4f7046c0cc52798eca19fa93bc5590af549d63758796a4e704042a352718812118a937c08b011e49b611682b488931bc43a7443f887e008c224526b8806) (q (ReplayFast.packedGroup 6 0x233646485f5110a0234048808b119a1bbc47e923109ce174446b8415084627f447b93cb138d23364a588c90bea221404680910116498c46d923109ce174446b84150846234c46685b72795252e464894a916f097c45b88c912ae252e4b086ef0dda252a4abc8c9110a1e44048808b2462139446b85170c8223dc37786ed119222143c88091011648c427384e511ae145c32085b71212498c466494b8116023c45f926d12ad245628b84e491ef232447b88849213108c4844911845a255a45bc25f1192221445b923111ad22de12f8791116e24161008642916f232444285b7116e241448486ed11ef23dc2e0898a9213024404585c11211236e47e88db0dda2382482c8850122022c21184e6916f022c04789c70dde1bb4466926d137d16de2cb88c9110a024404585b50b6e24143768911116e24544c9897d124b1ddc3bf49158d761ae44c949118122022c484c8b713092416048808b116e262a47ec6f50dde289a46bc08b011e285437786ed11ae49b450548ef8b6a1902464c88511920244047922f0da21b4c37c87570f3623bc2fa901f13ea48c43058a0a91df1e6c2fa86f5203e234c918860b11ad2326048808f0da20244045808f279a0aca442c0910116023c47786ed0dea1bc44d389ab11921b4436986f90eb21e7415983af0616252c96f888491df267c93788c90dde23ba479c34906e123be91789a6910b0ef4492425f91e60244045825f11de221445b891491ef024404588b78a3a139212fc8f30122022c272825f121223f444289150122022c479851f120a139c20a8423116e23da12fc6ed122223cc442891504be0244045808f0da24f3639984e491fb240404680910ba6154c47e48b78b6a4f2a12fc25f122a221637586f1122248bc484425f910a0224048808b011e4f3448888b7279e2294368922f0da61be4484864b0f361bd435286a30f3a097c2ab850f03ba038c7bb80ff1cb94f3e9e6891101224cfa45bc08b011e4f3c48486f5116d4f3e35c878712394f36045808f0dde22de15988b6a797156493e53c9877a1e729e3c3c30f394e6e1d183968f9b1f34001801125714b561cc839f074a41a2960c37523d71d9c35351c18cae1bb434051898ed20dd222bc3f908ad45a608080ae8f4f143417c86df0e55001e00387a6a28b016c0a44bd38d721acc5e9513f9f8a3f3c3658f829ddf1ae43598d2e9c8b108c95f40db81b6391477751078be215f2881c10d0212191a654d2850ce6193c65450c98d761ad435f8d32a0b319543514fad9f5a4162439cfad1c0221cc70150bb966e310409a8a70a073335c2118cac9f771ab435d86b918f13e7e63992c118d93b7601c8edc825304a48644f8b80d203ec81c4f7181f6453a7b6c5590bc93d2e0eb927a9e27198401b4edf87f6136c2644557842e155a76ec0e722893b6e02584830cde10b2729c299059d38c60468117037e42ba6f0c7750f0126ee6f089bb0b4226ca6f0c5a70b3a2762175c69505d520260208de084b3202412c4e1b8bbe066a1c4c6390f2d0afe1c482be8a4f022c0488e528623158c3b540db8352068c71840ad875e1e7a00bc069015a036c00b8de681b70c44096846b01b6032403580690a86386c31f8174815b02b423f847908d6036c064806f0a4e3f2476d8e1a9dab071c8b440ad9daa3eec03780ad08d6036c0648fbd09223edc76dc63f0a853b5676a8fba9d07408473cd2690881395e18583e29ca347ac242848b1fd91fa62458d86815b01bc0568f2a85bb159422042578aca04ea056c2dd015a3eec2488257062203bc01d8e510fd102b630c80ac8fd301bc0358ede85bb1fa40378fb684af1fa47dd831101de035c064806f00da01ac012801b0352068c72b8f6d1db63a0478981b901520664153837b04ae0b0c15e8f4b1f1642ec10482e32205095e035806f1db601b47b682dd04ad395e1888fbb092206a403791c11d050b76037802505ba0ba41718f9f25aa3dc2728c1b92311386e188812d1a9f01ac034816e8fd31fa40dc806b00de06f476e831100d204b49cd863302e11fa623580db0192150c7dd831101de00ec3f4913f0ffd1fa630c8fbb062203bc06b806f00da01ac01281ed035247047288e411c3606646a7838d0fd2395a6a7c0d7004a01bc1888fbb238239040cd85ed035211ac6a791071cf2122c7414d4f80de353c3cb51c181924702056c61f01594f160d493c48f53023c10687a8a78b03a4051519b8082069c09d4eeb8fba1fca6f0c1a9233536c602080e91dd50c461888db100de01a46f08de29f4b11dc7d25189a31201ca9e1c2af014947ae8f58fd2a7831bc49a243119b620c4275ac8670fd937a641e882f0c0936c62358029003611040348de900de15dc75a8db0a77f1fb44338604a77b079c315539b88d64e6a9dbc47b090e37c26f4c06f0a4e01bc0348de31bd211ec6f64fada76e3eb28c5d18b1faa124c7eb518b8912462a9ddc47308fe11f47ef53b9845a0d6a9dbc47d08fe11e47fa50bd85c642f2883c0db0192441c2a253b5855e42529d7cdfd08de37da9b7cdfb1bea11c4701529387520b5a8f5c4911fad37866f684711bc1462e2458fee862301bc1884fbb80de01a46f14fb98eaa0d5a7d6cfad091e12447f74fad9fd6124c7f64fa588e237ca7cbc6550d0125ae45881e712d5201e04688069d6b3ad423f8eb89dab) (ReplayFast.packedGroup 6 0x168c6764991802e26429e9c12d20ad4f468018cfea79f16742d38ce8a79b145c39e53cb84c20dc29e2c1df07b94f0e2d08cb6a777166467c539b84c21aa29bfc3cd0f454df60c19236a6f304d482b491192221b4a931c41124c536ae1778daaa163087c85853438df24c82997c5a319794bee2ce85a918a54bc62ce8ceca5ab1acc9ab52d38b4e16a463452c386e64aa60e98121033549be2fb8624a4c7100c33f524f877a1e7a926c6b90e7148c635c8784a45f3ee43c05213826a482e0f381b2a3fb19343568670a3ef04d48f7c5510add47861e58372a39316842d58c3a9f5b40dc3b548739f5a21ca8d9c1e70c49466e09a81b2a13f153c84f518b8a9e493a840c777210141ee2cf907aa303194c8bfc7790eb9451e2109062a1eb04d494450dd826a4bc2858c2110d01429e2ce89e0a13f04d49275069826a15b2825c24f0d0940763ac8356a0332a9c09a8cda9f4b072c0714f9384460d6a7c5c13506ad3c0609a835a9dff09143434efd94f21ae453b4edf8b4a169c6394e89848a1a0273fc173094e05ba73dc59702e5224e00b88929cef005c4ba4e5383ce14943154e4383ce06b271ac5250e7938b62d5862a9b570be43a442f5842e0bd41524d9b86420ea41f64d63823605226b0c1e7184d357e2d285a70b32315a51fc1350ae128ae0e58204944f0c943a74a159ac6367c30f8d98938f271c30d86211ac1282e0f38a5693fb1d6c1ab49f58b4e16645b349c79abe187c6cd49bf81e64df2146c2df051926ae07491ee934f070485847c98232451a032c0650f9120460478810933f1abc6f0480981d220223e8c0f30fa1264e1fd93789317107c9a1498581de07b24bec2e5242525de0eb91f692c314448f049578ece4b524a5c0931f1524563778e52921304548cd48fd80864f0a3d4c0650f51239623f8fa491b74eec8c5418f8386063a464c6af258522fe0769180910b0bc49694877822e43d243ac0412415209e07691c88fd703dc3f5431381ea0c4a406c03920951d062f892fa8e2b13b476f46f783ae386a36cc041278916de35692848a4f07448d942c982020b221dac0e710e90afe1a1939a84bf1bb4926412983ae04a205ec2f7057d02ee1d5932e8173075c8f940b380aa45c2013c6dd20d1003e17a9018800f001c37585b70dda28ac12f86ef11ca08b4007401180ae094a007c08b011e0ad447240078b6e097c44286d91192009c046808b01221bdc717808f1cb2003c37985570a4e001c07082a307261e84048808b0e2a144474388a50d2239fa003c0270dee022c048825f110a004448a80068023022c013808f01221bdc72c86f30aae1bc40468e2f04be1e4c06682a1054608441c98e490662236a003c08b01223a140038e7f0de6023c72c825f0022392410882a105f20bbc3a6401180de022c04780911cb21bcc2ab8527011a38bc05c87411d123a1c3a6868f05de20ec9bf82a303aa20341bd8e77104e0ed2003c08b011e024472c86f30aae149c378825f0166004405e80b90176112c0038e4904220a8412982f900a247f46d5909f10ed001e22585270122022c0038dab00d21d048fe86a911491d0637886f3011a022c0488e2f011e39643c980890e82407417c839301c6072c45f4007816602f405d8091011611e48bf800691ef135c26a85590806160237bc6f7004e022c0478e549153021c25746f784be16dc47b85570db222a407082f909aa102437b48a98aae0a8401a84d50a1a142437bc091011e1aa446b88a4804f097c2db800f0db2221448488a90dee23f4080879101fa191407f86d91152024404786f1004e3e4c7c88f270c3e48bc5054027819a155c15082a30422009a488c7570ba5242612f85b70db223f406784d5004622a405848fd815e23de45486d98116023c36c48d3811a023c91b48cd8f2223ba007c5b704be022c047800f0db328fc36c86f124da289a007c8d3001e023c0488f7c801f234c12f85b7119a22a42ab800f019a0a8415182110662009e3788793011a024404580271c5e39241c988db917e040c139402781f609ca007c25f0b6e22a42ab88d3119a1bc400780bb0122022c46d8527004e398447b821104a60a84743805100be0be46d58e7b1d12482434790a6804f023404580911c5e075c2ab85270e820bbc7438e8905421a3c013821f114a1f4c41d48f781160244724808d1c5e075c29386f10f260224743827300d22384744874d0d1e141445286a9254e127c95488be91c3144c17c80e2917f02440458e771cc2390c1f883d9122222fa46dc55701520084026805705420bbc13948d38b6e22a40598011000602f404680910116023c28584d509ae00d40118403082210242ef88d31c463bf477f80a9227a03ec7808dbb08da01d43da883708aa235e32986d291a7023404585570542033417c80a91c6a38b471086950d562292466c885119322a437bc8e50dee0244045808f056a139c3698223082a192c34148b78a1e485a454c6f50de648bc51546d9947e1bcc47045b784be16dc464808d012222143c8808b2462139446b851711ee19240ef81af115116de3c8825f110a22dc46686ed0116024427388c92462235c27285170a3a16dc1008649121217044bb45b78122022c44284e50a2e139c20a88c92462235c3778791011a023c2db86490b0649f40e890dd0ab2403c71786d91c45)))) (q (q (ReplayFast.packedGroup 6 0x56e628784b2a5f74bec62285a3197556de5f085a317f132ce65985a90b3a312a659ccb30b4630f2adac6af0d722e1aad9cb09045a2e22ad8c40108c94af629b853f257956be5c786bb167d56b63588d3cab57130464b5445a6b2422ca2283cf244551169ac87132116183c3a683cf288955deabb877eab5356141b055a781de01d2acdc4232b3556962e09256ab47340c9f88caeab43021cacfc5c109695676422884cab37108461c559588465652accc3cf2b2f1c6c3ce5595884230b2a3fc55128fd53d61e794f5072d4f0e9e793c2ab271054271559189824f9a789c65f1e25563e1168672ab1b52a401b558b8f0e16844fa8b4eab1316842d38ae4ab0f021c13a5557845a0d6c1aa812d0eb2555c2c05585846e091c01b558384c2197c22e86a6ab030bfc17d86a8aaff1abc942557da1ca14a2abdc71326b21d248d58746aaf3210c3e055778ea219ca28ac7270a2955d637c87a2aae709ecab8c6f90d9d55be1e6908aaadb108c5a6556b866214f43a65569a7e2326aab3c423084230da617c423084230baab2c4150c9619d2ab1c27b05615586062882f0c0151061a49440aabf08b42db555d8b324fc2a16c4c12859556e28f862aaab30ebc95d5557882a19d2aaac64f0d9d554e3ce95518a261e7aaa7c50b0c2d0b4603782d0aa9b1d3c13684aeaa971034234554988464d42aa3c0df0a8555162268feeaa87144c30b55418a16135aa9fc2490d0554f68518838aa771d3c8798719288954e699e867eaa6f0c2c39c553588761a0aa8ac0352a2954ce18483050189502e19b940aaa63512c7fd552f8a161352831c41d20c554b638c85350e8d54ae10894f8aa5317d49ff55278bea1e7aa92c6f11f2d548e2ce8c8eaa431bc4343551f8b423202a80d5010b9954762fa85ccaa3715448095519804200d4220491189822442a8bc7830ea615aaa24c76f2891543e26084e2a89319543b551c984961a1a6afd4491abe4724a8755158062158ca755511a9fa0e5aa24d51528925442a8accb51996168c61f551388c21aa2a88cc6b0b3633c2a87ccbf0b3e3122a86c5a1166151862859460aa17194c37d86ceaa131afc59c550797161afc59d5505966a1afc5bc550387320e6c04b94fcaa0317d492754ff812a025c1cd54fd869e0d4401b54f3869253caa7dc3bd07dd53e617782a0a9ef092c34154f585f21e72a79c3cd288351041cb54f1872e009c3b550a5827642940f654ef8ed20f341b9530d8ede4c32a76c40309a953ae3b7834f0cb61daaa74c6bf0f09539e2dd8582a9cb098432a86a4a9c7165c2c1545b8eee516aa70c33706a9537e0bd9012a9bb04b47c954db84c6536635386a529af1444230545586165152a6ac349079a0e62a69c349079a0e5aa68c5690f09533e85882a0a99b0c2ca2754cb8a3e532604f84e4a98f0c2c39d54c58446530e32a8682a983147c9de54bf855e0d6aa5ec40309b152eea5d86b90d7e31baa5dcd350d7a31eaa5cc23920154d36116934ca96f165c3c254b58eee1e02a59c5bd0f1152c6379923a9d5b140475654af863a09baa56c7910e8d52ae1169492a95319843b554a78d5e1dfaa52c39d07320bdc15054a3825a3ee2a50c48d090e11ec7e9549386b2524c33a549f882a1602a4ec5ef0ab215ec934840300ba110a466c5391199526e32d82390d013ee67dc8782a933196c11e8680a92f027c91254958a1a1e82a49c415025a1602a48c34907920e5aa47c5970af952362f785592917017c02d8580a913168465d54878de2498aa42c6b11d39520e3788746a9030d241cf547f8aa632faa3ec55128f7153c673483f90ca20faa3cc5970ad551de2118421186951d628084d6a8e7017c2225471883a16946d6546f84c223caa36c22d201151ae0d384e6a8d3108c2b75467845a3a72a32c75f0d45518e3b386a2a85f0adc272942f0d995186286879aa8bf14e48f8545d884627f2a2dc5a30f0517162e28788a8b3165c3c4545587c6515415b5457875e420aa2ac1a906b5514e9e18cc2a8a30cbc1f6544f83ce0f8a879d0f30e9d513612e8376a897088c34054498b3a16a462654478caa50622f0c5e10ed5511619880e2a88708b478054418aae23caa1fc17b073d50f61ad83570eb61d542b7866f0f01445e1989116a8771af49a954398b3a2d72a1bc6bd26a150d611683548b7f16fc3c454338df21b32a18c057016150be37c851706061d32a16c4232442139c1568e44a6d3103c9b4542b84463e5aa14c5390e8d500e1819402a0b70e841a4905aa84f04b49214dab9b560a82a12c09f0569508e02b80aa94ff168453f54218b4e507e3ba8782a83b1abc9ab541b8a021902a0cc2610d4d505e01180aaa82b0c949f554138846504609a89fca81f0b3c169874f048645c2a06c5170c81502e1118354a81309e47b882d69d5b498c26a4e179d363ab40d28e16a80f1404286874aa80b140426a54038a2e1d3aa00c2230ced4ffe1e6879e93fb27f42b753fd8a9e15ba9fdc4230ae14eee9dd8d22a7f343d467c53f7826a490a9fac1e727e7146c31553f18a9e4c3a9f7c34925354fb6204850909a94fae12282cea7d3167454453e78df242729f2c32505a54f8e04d9224a7c3168c3bf526f83ce49ba9efc6b90d7a2cf29eec6b90d7a29da9edc6b90d7631f29ecc59724954f5e2dc8642a7ab47a43214ced8b56) (q (ReplayFast.packedGroup 6 0x16e40bc54ed8a0253b2b5cc1df2d6b17c4b5a56b783325abe00f96aead57077c2f896ab020e5ad62dc8648ad671fc43fe56b18cf65a82b57c03308855aae2f881df0b72190cb5796ab07e55abe2f881df0b7219243218505094a0cbc2a256ad82ba3abab55c799278d5aa641a87caad4f1bd433f517981ee45e2b2ecd1d199a169c69954b98a12102423451a588ea4692a0dd69b0bd21794341925f880654ba41fc83f0e09449e378925e8f531bb4b2e42598f52096275bc5ed0c161792570c6092836178a15fc3a107720afc41d83ec95bb06a40d28eb71e963c3240ec0f1103a01d2463c78715c6231c4f08ad695871c4c35148cb80be449c12948c795ae1e1c571859d15aa168456c85f10b462b0c2cb88c711965a9c57086b90d662b6c56e8655086e49743419065028a52e2b53c0870a72495cacf8641096607e40ff850f01c61c5c8b056a589da14aab50c05f04a55a7eae98037027e0d8ab4ec49f04ed23be2f8853911dd1f263e4878715c51f263e48add0d665a7457047c98682231c465826106e20dd4b518adb0d721af45708ac32b065a8412395852d3e1f22b51c2490caa0d843c98680ad430d84b4fc7932af543861a083a720f20f0c8708372aaef1ae4abb559f8a72567ab4ec78715c60d0446388cb080e2b6c35786bd15ba2b0c1309583010e0dd413a81552b09101e3788249293640943408365080e017409f8036ad371d942f285e9082254bab4cc50b09a557e63b995f8ad2f18040c587f110c15a5626d8736ad27165c918569184c25a3e32e86a4ad1b09ec8b9568b83ee5a261e083f2ad0f0e9c8e75685874e4fa612491ce95034fa4540568384564352b23c64f2c8e19cab40c3a906520fc2b3fc05f1cb559f605683dcacf701aca818121006d59e62e58ef88d2b1a543478fbca187072c04a810b2185445607c9114acef0fec02587aca12701848495603807604540d180ef0316580c03a4edb89b63b6ab3ac1c70b16579ab39c4fb270559c6277858d270504f63f290a30279446e083806903ba446ab37c4f507fa114ab36c497230d471e08a81b703150a8e24484df238d087e151829f043e1b82b35c61d037a2612b34c1210ded1f6e01d87daaccf0f9c3cb566587f211bc2b4842aacc712a408396618c66572ab2fc1010a0202ac01184d2acbb195c371565b8e1a1d22b2cc51f0c4d595e38686e29edb17bc7b656558daa1352b29c06d00d209d2b28c3af2a4d593e1298272ac9b0ec41ed564b8cba2572175c22304e5082627e820905d5592636f84d4ac7f060c87552c18b7649a250ec0ef03d6430403a4a0f88e63f724ecc437275900a64ec802900de283a504cf5f130316447b340298f0e28743bb87810f0e287435b89810d5e2824344802913c126ee2dd963e805301a40148597137610dc8a8406f80de01b403592c087c303c407783e0ac8f5554111827b059d5916386825eac871bcc1948748ac8302ac16b5239874a48e24aec6ef12b958fe21b9276ac7b10dc9a255f1875641e27f3c5f51fcd3dd63758f74a48b0e9c92254bf8de24722a4cc6f51dfd252e0ee894a922b0e9448a48fd81d623f243ac0e910e94bce37a9498a5730e8caf852778bde49da865c09125e542fe03190be85d71a5486582ea90f306e4af347d1890a00fc03a40058fa211e48228879002a001495c4daf811a36ba193d4bf07c50c5e193831701c553ee2f694faac7701748ed56398cbe1182b1bc2ff0f3d58d61228f96a5030eac94056338e521e72b18c55326bd58be378962daaf6422ab15c67f29364cf2b14c3ab0f2d589e02e8440ac4b042c86c5623886e12d2a7ac79d05f253d41cd8127033558862dc910693f31c644fc561f87da587617992ce878f0f1c1e280e2920b16e448254fb8c161912a7bc3a129f54e3e1a6834b271e1954ac1933d29ee5732b0dc6e3001e1aaab0cc095013217a29b7c8db26dd585e0aa83748e2f0c7438b874cac2b0984a6c56138cb210d433f56119cb617a2146c0eb0519583e34386810cb21102b06c91f21aa250ab05c6f1087a4722b04c37704ce1a04b03c76706e5581612d8220ac071fc43db560182d609daaffc08104ed57f680595deabf715642ae908eabf30d0494d55b7ab6e16742d48be2abd33d2473a82ad1f054c7621a855b0b013dd638586e29e87025404b839c9e7f1bc43404e639ede4c7479d4e5b813257a21ccc1dd0731392e7258f751cc60ab47a14e4b9c960aa41578e5a9c97392c1558f3eabef0bbc15155f585de0bcc37155478196551aaf9c05f0cfd22fe02288beabe30d0c1b155ef850e0ac2af6c1d5211d57ae1439236ab57339cad58d02abd3100c01b5407a80e134aaf3c113029d576619482d69fcf13dc7f351adabb22ad24bec6cb051d103e20784d2905304548d6882912f9579614382b4abc754bc2f4547ba8fe51ec66055e1a80e135aae7c74f2b9e1d22aefd5cd0ed5577619c92deabb70dd4092876aabb32c741438b8cabaf11dc2488de2abab1a043b38360aba70d141a38036ab9b0d2cae655d180b244f2ae7c5070a8557361a68036ab9714142a155c98a3613a2858d0b10549571e3b483708f9b019c3e655c58f32076c1bb55c3823a047c3b555c1869a0dc2744c6570dde3a22adfc51d0e790eee28d83baab7b18348f843bb883a16947ed43b987720eeaaddc55f09a9) (ReplayFast.packedGroup 6 0x2546d18dbf879a52026d1cde51bc6025cbbf86910d1a1e1c51889430d621ab44ca8a45162e3a845218da32f0236fc6db8dce9b7f03440638093012e02541bf828711d24bdc3798325059a5d7c111891f040a22d46d283589b6f026404b8dd91baa377c27a836f0f3236dc6ee8117037e16442e586071d6a3b526d1c099012602546d18dc12ee25dcc6df578186fa5552bbfc78714795df60d281ec9ba7025c6e94de59bca5dee13086a72eef1d9c1b84deb8682034c063826125020cd413b4de5adea1e1c5218099012e374c6f28deb0d9637ba6f5c0991bca02546de878714621e643898a450d762654bbb8deb140d499e04b80950746499abbcc8e714820a1c49d577781320254bbb85e6adeb1974b7a577781aa031c017801d0bda4bac2a38447095d5dd626089b0aee7137c4d85771805e00744d8844709825dbe9758a06962f00bc00e853909662c5c257576d8f26289abb5c261064a09c2bb4c65700660a641a8895d231a4154286819709a55d9e04b80992319412e37a843d20955d9614c83a5122a5d8e16a80ff01555d861ca876aaebf0eac12082cea6371aec98d412f867a04bc1ab54ada95a1902baec26b02dd5d5e6a497571b315d6e15e87b0aadb55b45ac572b88f21214b9557598f161d3ab95d72b1b215d5e23c8d90aeab1dbc3b99753ab6a2df43598b80aea3177c819574f8eb20d52ba6c83710ad5d2e41f8458ae9301e4888d1112cdd5d1e08097458a021512b95cd8d00be5caaba1c4891b195d063b8876f087d365e23e8d87887e361a6aed11100f1271e2cb89c71b2e3572b9fc8371059365e30e86211b2d4846076966f09ba4842b9ec76f0eda1dcc5c18135153d5cee0e295e68fa303cc3e85739805e11a2b9bc4dd137d5cd66248b3f2e6704d453c489b9136360ab98ca99026a332ab97c53f2e255cb6029913aae571dbc3b8913aae53037c3c5850520755c9e3b7876d0ee25c966688cdb2e471ab466b572184464352b8ec76f0ee25c74b8fc6b30d723332b8ec76f0ee258b666786af19a9226e3b687710ee6226c5b38cbf026a2a42544c31d0e361d2244dc7732c5a16a444d8b31026a29aa44dc89b0ede58b43b98a890d722d7c09a8a8a95132d9409a8a8e913758b42d385972e3a1e343b787710f16021c544853903fe07e4acf86410966226c81d8401003a111ab8ec597025a4962b16c76f0ee232dc35c86af197a32e43b889b713661e2cb16571b8f1a1e2c92d5719ac3a1d1a92dc5392296496c92b57178a7a1d3ab8ac78d0a765c4e0ff8648accb0124b325711ac32185a544c7710ee62a245ae81351969226e3b887731366226c09a88faae1f1bbc32e86e2ae1b4d3cb0e93c6ae171bc4a4196df0e915c260e8924eac3f0ef4aa9879f0f3a0e84b0f94f6ad2b1becb4a933eae0f197438e86e2ae0b046c37b57038df25552b80c2871ff55bfe130968f8e3a5a3a916c3a9078648b2b7ec3bd07d95bee1e6946eadf308b49a556f786064932b7ac71d0d4545ae010916aade7015405856f18e3a4f1a949c2450dea4a4ab77c2452ddb1bd4340561d8a265872b75c5130a16481a1ccc1d707312c5e22385b508852abe5578b17050e2e12b74c2e705c60b6c7ac56e78c3e07c2b72c06101e20b6c06256e3ad160f0c3ce83f303fa27e2b70c7710bde1e5ab6fc79b23561e72b6ec5b90b05429608981b921495b6e2f6819aa6ef0fec2659377085944f602b913cadab01742bd45e18bc20e72b1ac6f52c695b2e377829907360e5c3b381270dee1b9a7bac65d1ee93b96b6a8ee52d955b6608d811f0bc95b5e3859206ac4b025c17c9624adab06a4b654e218352068c71056d38ee61daa9d4c03f07f6137c9d496d181ce01d2aa8d5510e555b3e17c82a4ad9b140c2334ee984c209c2755c3c70f3d3a4e320810b0c8538fe35c93509c5738ac0d381a31c7d38ae71581a91dd1383e7498e0e9d3324a409a88ea9c2b385474c81a51d553a4e75281a51d255b2e71d81a31c4d3b960d38ee4ad7b28c4474822d123d466607481a90db246640fa481f83e2200440f56b9805e110ab55c0390141447632b86ed22390f960ef96bd0aee0f94b558176a307045c0c543e583be5af41f29182a23b57d488e51838be215dc324864303b601ac28b83c307e60c0c8c1879d0df20bcc88e873b1159460e3a1879c9e334b7414f4f098a16177c9b84deb8b9637aa783c50b26e1370e0dc8a1c87cb0f94b5e4add8b92066a1f2cdc31e0e11acb5c81df0be21dc42bb86430a0a0f949ca85f12d723c1cb5581a503be15dc3218f4b2cda2b746de4dc5a5ba419a56ec1a515ba11f478443e587ca5b2a6e1cf072d725aac0ef85f107de0e84b5e85770c863d2c2bb846b034a460c7848dc308fa11ec6e24dc39b8611fc78c56cba3724d6e08685449e0f077c9ad879307ea186407496ab2d7a15dcb5c935b0f2617c40ef86430a0a069408696cb2d861eec0ef8f07012a0fbc0bb82f123955b2e2f881df0c86141408696cb05e236f404a91cb02ed5b2e0ef83eead9316342d656c7892e460a783c3d71e0d4d6e2f880e9034a077cb5e85770c861dc49ad8f4b07ae1864b6396c30f763c1e40081f303760f0c78356c78be25aac0d281df2d7a15dc321877126b63d2c6de56c587fa13d422a56c3807201d2b60c64b0dcd5afe06580df0a895af60ef96ab2d77))) (q (ReplayFast.packedGroup 6 0x1ae44b34f2b82fe24cc35c893a9e4f26e44ff8e4513353c9635786b914713c8e0bf86bd0d5e2622733c17f114e1abc451482b82fe239c35c88dc889f17d49a7417f889e20ac510817f25d6281c4d88e671486130480189ee9dcf079c7764e9b864a094a0bfc82b089e05fc4e98e671d363b9a782c5f70c453b9e52180d5005e11a44d88a2101aa031c04c809526b229142a3851f1dce281c2f585e713de15343c885990ad61054211934514613b9e04c84c11fe617dc4f74e9b82fe035401784690bea20ac4e9844f144205fc74d8f050e263b9a782c5f514423b4c773ca4513de26c42cc93169da74f04378966d0e8d3a6e41589d3089e288451889ef0b32153c2b584231361399e41597671d4228c452286ad08a228f2728c7650dcd39061439554905705fc06a802f0b8a11822dfc2410669113e0bf80d5005e113c2df8460889f113c41589b1012e3dd45218e8b140e4d642fa8e3da23e27ba71bc1351c21378e3798dd3864a1d2258bc0d5005e1c4c3a3853908c1221e37791a6905720ac45a8097251e250c745934f140e17d4b1889ee905720ac1d7844f08a2290c4b78a4501a6031c04c80971b7e250c58b88871d16281c4d889ef0aa6374c6edc79b1baf17d480f4dd38df2374c84e8a309ba702ec6eb4b179d16281c22784512eea290a415c44f08a2290c3cf85f51055221e474833506160a1c7b9482b93de3a2c5038553203e26c2228c71d1bc9113e0bf80d52e7105fe3c3817f1ba6376c51e896f2d0a0e9c51886ad148a0f0ca28417f9ba60d049408ddb24ce221c0388099012e1e1c4a18a3d11d205fc1d7844f1442114451886ad148a46f452182871056088c4d88de311ad20ae13c8303116a079c1ef4451910e374c6ed83d70f0e113c510926712860d0494088e900e2034406380970cd25d9c1248a4304f20a1c1818e9b116a0814159872d03ce20ac23f8f24889f374c93388870f0e250c1a0928111d201c422797670492290c13c8287060622d4159809f1361113e6ed8a3d110e01c451886ad0d62291458b899482ff05fc6e9878724ce250c745879f140e27bc2fa855326be22d20bfcdd306824a044438ddb07ae1e1c4748a3d24ce250c03080d1018e022451088b5040a27bc0f3817f07660ec470e80e7007201cc3da886f08a23caa0bfc0610126022404b80951e463cc47738e3d050611fc227817f01ce00e49004e318132025c04a8f2706fa3bb270ec093012e025470e837d1c6d376e3c38dd3110e01c46ed4de58132025c9b94ddba4ce250c1a0826125021a9c13b827511d2197418182232bde290a6e9c7871ba625bc6ed8ddd87865dea6edc8870f0e376c47480971ba625bc947894300e200740168a3d1bca0cbc13c82532ece449c52186f90ca637726f2c787147a376c47480971ba625bc9478943148a1ab451897671486377e32986fb1bbb0a1c3674ddb910e1e1c6e9896f00e2024c19092f7252609dc5228a3104c21ab451e4dd38f0e247c04980971bb637747c483251ba6250a6eec88700e200740168ddd04c24e3412982749bbb1e1c51e8ddd0f0e376c00e802d14625af4129931f0f0e23a404b8dbf12860a1c79e868d2aa937763c388e907ae19a4bb38a431bba0c0c6ef828712864be46d14ddf9bb61cb44438097056620ac23f8f7a905700e436396d110561efa6eec787147a5d9c52186531bb61bc46df8943050e55c43a44ddb87ae221c3c3806100e2035406980c70132024c04b8095148a376c47483350616377451e86ad14625d9c521872b0df63e8c7d08f791e0a399c6f284f507fa0a1c140828501ce00e471889431da60dbca404ddd803a00b4130938d2c9d376e3c38a4507ae376c51886ad147a09848f58ddd075e0dc26eec7871f12375c4a14ddb8dea091475a8f971d35375e48f8093012e0f6c86a830304460b326e9d7210599373e0498097241d370623f8e50910f1e1c4434dbb925e0a1c4ff4da386923d0a443cda3110e3ad47209767012e290c51e88e91b7636fc4a182871eb136ee6d188871d6a23a4bb38a431b7e250c1438dd30126025c6ee4db787e605841bb48879c82368cbb380d501a6025c04a88870f0e416c1978321148628f44a1872b148a23a414386fb1bbe3e3c13586911ea9221e7208da32ece025c04a8787110e290c51e896f1d361cb4378832511d25d7c34096190ece0e744a182871b8236dc1358f589b6f024c0448097012a373c6dd8da71bae1a3427a8ddf23f2376c6db847701da13741d983b121fd5d7e6d187871c823a6c19288e9147a5d9c521809704ce09b46e782871b7e250ab0cc7951b461e1c7208e9b064a23a4bb38a430de228f434087652c32281c4d884c11b820a1c4a1926725f1370604c80971bb209ac6e052f99b7e0eb274dc787147a5d9c52180d501a6031c049802b003a025c04a872b066a291405d86f52dde3e2412286b50df6247c4a182d50d0e26543ca84372d3622d40a489d3140e04d40c18e9a9f13025c04a834920a93d667a886911ef53906a238da29b9f375c3488dce9c1f39047074f538de21d2275ac093012e4be26f2cf590d223e826eac5ed0bd1368e6ea8da29bc73914260976f13a537761348e629bab1e1c5188ddd147a09843548713148a1aec6ea4ddd94621ac46eac0871329370604c80971f121a447a94dbf812e02546df4da3812e) (q (ReplayFast.packedGroup 6 0x3c8c74b8f270a2e11243a7879113423dbe04c80950bce17d470286249e4f38143154f23a526227a75ac99d1d2a24c44508e99813e579274bc1e7129a449ca1249a19e4e27da227c0db02fe113c7ac8a010d6627ec228c3412d45113e22784511057031c06980bb066a5d9c9338093012e20ac4d688ad2ef2239c04f8e5490570d040bf80970d6620ac4d08e9706163a641438f6e9d33499cb5189369d2f02ecb5188de9c73027c143893493435d9cb518a3490575a8c4af4451ad0a113e933817f1e4a4c7c6e38f2b1342369c22783a7265a483c8e7882b025a088c228808704c209dc181918b2bde2792227c17f013202544b38e8b089e169c71c85f50bd615342b5878308461ddc4ef4e39a366188c28f88ac9587438406d444f958605fa06dc02b003a036c227814891a323440bf4e1782fe3c8c4c386b71449113e06d812d02fe4bac481844f13ee1af4357897f13f6021c703c35b13bb088c453c26104e9113e97580db025a240c2278f93112f1bc4975817f2a4a1a1c4fd8437114d113e975817f012e02547ac8a010d7e1acc4bf89fb0b7610dc32a90650cfe530c3b4879304460e741ac8339125d036e06d889702fe077c9758e8b13ba381c7028e1701a2031c22782049c2f241c4de899d11420f8446c4e0781a2031c97b820493bb05fc4ee8e8b143242044f349dd82fe4bac7458e0503be27844ee444f83be113a4eec9dd2ab62662702ce050b3a169c4ee4e05936e16844de4dc782fe1af435f8a2c9b4f05fc4c786b9130d2b0e50c86b9141926e63b28ac2912f26e406d81df01a2031c44b89f3040a369c4f9844f889e18926d3d30902fd225e06d8903112e077c0bf820112a2275c3bb87831b8e27dc35789fb1466422a4dcc99b01b6240c0ef89b9113e369c1f088d49b4f227c09a90571f1224ba6d2c2232011225e0ef817f01aa031c7ac8a010d7e1acc4bf89fb010e19544cd96ef11aa04cc4dc889f07c3027c8cd41338b7610dc7aa85470969036e0bf8897113e381406d8f5914025d9c35989fb0caa5bbc46a8dbf1b75036e44b89030126025444f8e2f1c0a05fc044809701b627dc35e86af12fe27ec0438f75124227fc4a886cb0e26422c70b83af026636944cd83db07ba0f8425d82db03c2424a06dc897120605fc6d380db13ae371e2d185a112fe3d544f940db8126025444f80db0b7227cc84089d69b4f227c6e389b8914f1adc4bf489782fe4bac44b88a72ece369c44588f9122638147178e070b3a23fa703d2eb11f23a2c48388ff0a9e381c47693bd0ad6136c47a4e07a5ee22e41438e0711d538961928eb49bb34bac44c859d1139371e09a8fa29b5316744f24da782fe024c04a92eb1b8e3b947d148a7a5d605fc6d38093012a3b944534921803a00b497b832f04a63ba2453c17f114e4bac47c918b11fd229e44b92eb02fe229c4e086bd0d5e25e44e28261010e09dc7a18274914f462ca1e89de912f4bac0bf8897263e229c35c890b114604d47458a0d2512277a453c917114e22b244bd2eb112e245c45689cb114f04d47458a192512279a44bd76725d6024c04a817f01aa034c35988970e56229c51a89c5121a381471786cb026a385a44bc17f0d7e5d9c9758655112e371c4908939131a3764b778e25075e238c95d8962924305fc35f88971b8e36a471c8dbf124138e69758e251c0e248a712c0d5018e025404381790b82416c2a38e991262249c28f8e969c0f0ef46ec4da982fe024c04a86bf0caa225c6e38e051c5e1b2c06980c707ae5bbc19a8f7911e222e447a80870616027c71c8da91c4a426c7034f7982fe4bac7bc88d1919e429c4684f7982fe1acc35f92eb298e395c95d851703ce0ebc6ec89231d323de449887912245376604c8097012a0e6c1cf87950ed217a26e3d2eb1b4f49e444c48978caa05fc35f976725d6024c04c8089012e55c4455888b10fe226444a83392dde021c4448897050e4b7c91b81c106ae04dc098818b0fe61fd43f787b90ff601e46e38dd91b4e12ec07484dd018a07ac17694c6aae31954702957106723814bb392eb2dde58641438f8b139158669758f8b119d55c6bb389132dde0a1c45c542b886e530a711c8e72ef2388c4d65373915a5de4702531f82fe272c35c89c088a31144792c17f1e4a28b43598a249e4b3c940bf4eed812e3bb47ba8962a5f305fc04b97671eea242c357890ca5274bac44c817f24f3429c44e5257a41e22448938e04a41f0e9c83c5127a4ce248489397670176258c14388c0a24f499c49080971c523bb48938f75050e258a8f5c89112c625444a68ff31241449e92288c09c53024c04b86f31c513fce1438e229ddb05fc4ac86af12bd3a9e0bf86af13f628d44d289371de6237a711c0990126025c04a809f1cb2388c260818312713856481888b11ea244c2608e2e81b7036c70a4e9582fe025c50b97671eea28343578a129c5f026404980951d4e3a5477681a91c5d3aa62da92569d2f024c04a8ea91d2e06947094fa38de20d5c3ad833906b6088c34384150ade3e866df89289d2b026404980951d4e3a527c7c43724f21d027bdc791086e0354063802f0a8e4d1423484aa9ef30d5c19c835b126e50ac7954f5982fe280435c89f6934305fc4d686b913413d562f885b524b93d0e00e802d1d353cf61ab833906b608b44994f318aa251a24b3c17f12b2) (ReplayFast.packedGroup 6 0x225c043889102661724753826106e22346a2b8276912f499c0bf889102661af405d80d5005e025c70b88c512463dd44c682872aaa1be41309512912305fc09986bd0176224444b8e2911e1225e44b889101761bcc049809727ca02ec97b86f301b603440638099012a0eac1d292f9111623ac48983250306452c47a8907040a1304773489781764bdc379813301b63bb4192894d2b221d22448c17f017604cc35786f30126025c1928dcf059a0e9411187490e2619ae86a8936826702ec04980970266242c33583251b9e0b341d2822321aa24ca335c8dd003a00b40998253121619ac4ac817f1122021c13a827904c20c0c5128097012a0f8c1ed941f03be0ebc2cb948102f204b479e489182fe261ca2d89de8cd704cc05d801d005a4bdc197825304f2021c4908e16826702ec06d813324ce24cc71488dd0682228c0c18ea114520dc414383af070904ce05d8e2911ba499c49980db04c2399c0c18093012e02547138efb055a0aac77a82671e0502ee05d8f251b8e369c04381330cd637aa2dfc0d3018e09d42df82768cd702ec099817f0cd61ae49078147263e429c4ef41338176371c6d380871e4a22444b38261003a00b40994891817605fc33586b91216371c6d380871e4a034c063801d005a0f5c4488253066a098413948918176371c6d380871e4a277405d8097012a43547958355066e4152335c8ad0cd6245c933893b0176371c6d380871e4a1a2406d8093012e02540c18e271df636f401c80790f6a42cc85e82611df119ae05d8dc71b4e28b40438f25115a22344e5866b025a381a446c17f105704d4a1e466b8176371c6d385bb115a021c0bf8093012a19ac4b392e502f2080450c85a113cd19ae05d8dc71b4e16ec0bf8a2d010e025c04a882b220e15343b489e70eee05e40ef83dd075e0e7c49d833921aa19ac3ae482b87ae034406387c9840a05e2099c27704ea0c8412940bb81b65d9c09980bb0f9220ac52084c1111a388c456488d91ce272c04c8093005600749338917029222b404f8e36905736fc06d817f01761f2441584c10266223444b88910606234414395ef202e1b4c111872f0c96564c34148d1919e1544a8e934e912305fc35986bf11220a1c46288df1157021c44fc26104ed225e0bf813301761f24415888d01a6031c19a8891050e2342448c0db0982026404b90170e623dca446c929214e24aa415d7671056036c09989c902fe223420a8da91b592236bb386552a7e4d14a6189130f26088c86a8da312711f260bf8133132e429c4cc40bb82665d9c0bf8093012e02ec37a82452dde0b547cb86870c960e9420a882b0f9226b435989a4905705fc52086b314691f2606d84c10d9a138c3978917139624ec9bc88ac8267225c41581332ece036c3e4894d1182258c4a384c10b7610dc92388910a2e53223e4c82b01aa031c4469767131a036c4b884c1118a1f2444a488d8b7610dc923854704023e3c3c983c307dd20aebb380db02fe1afc41588ad148226b426088e70f930264049809f1cd904ce3e4976701b605fc06a80c70132024c099812d112e223423586bf0a8a245c4d68a4111ce22b4260809f1f721234742489781aa031c37a88971f1e16ec21b8547248d2236099812d07ae1f24bb380db01a6031c04c8093012e0cd44468917135a290447388ad0982027c7308e5905520d6a446c17f01b61acc44688b9118a237c1ad843729892236bb3830b111a025c04a835706b6415c95d833704460ebc1cf8923285624da446c0990126244c47a888b0982027c7304133911a225c0bf8133115a1afc44a489782fe20ac4c786b32c6a2622415c17f0d6e1afcb1a8a388267036c446817f2ece04cc41586bf28b6279a415c98f061620aa446c5bb1eaa3dec92e482b92e226341f184c103be38ba099c17f01aa031c47386bf118a021c09947c9828e483c415444fa3d6230206dc0db089e4bac0a3920f0f9220ac7ac47c981b6499c22792eb02fe025c4cd87c911aa22344fb86bd0d5e25fc4fd80871eea36ec130889f260e09da446c44f01b6092444b47c99c52036a227c0db089e38a406d926702fe03440638ac3129e0c0c44688cf0f92230445d888913fe081446c85a703ce4ef41ef8e1d09ba38c2446c0c71586036c227894f060603444d0888d129a22444a8809f040a449c159488d82fe3a84493888d013e3762446d2671132223445595ef0446494c096918b1139249e93389971352249caf7822324a604b48c589989bb305fc74582b70446026404a91cf24a61e5409685e9036638142a681e70ada26f24d0c0db24ce113c4a783031336227c04f8ea11b760aca4a7c94f13fe2684745889e93ff3a2c46a49519d1625424d0c94f1d16266c04f80db24ce113c04980971d4236ec15a82231cc5253e06d817f0126025c4d08223129e227c6ec88891c963ad4929494f9342088c22780db24ce2b0c04980971d2e253c74a8931050e398a4a7c0db089e2b0c933817f1342088c74b80d1018e08147508093012e27fc0f3894f24ae169c7258eb582d609e24ffcf270a2e11243a7874d0f221be47b789ff1b7655544fb4e9782fe233c3e488c111b2169c0f3827927e64bf24d0c0db089e2b0c750817f1342238c46787c91182222446c85a71c8a079c31588dd0a2e11224d0c0db089e2b0c06880c7040a3a84933817f1d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9637985449e47249cb9780e29e072e143598b8a9cc301b47304efb867208b4af5828724da069c1ac4ef78ee658a277ac6fb0d6a1cda776c4370afe1d949d64ee78dea1a1276dc7dd02753b4e376829d267a46fa761c59d27e13af620a94009d6b1bbc14c86e69d4f13c40e4886e9d3f0bfc9684e3181ea38c274bce971eee0ab47a24e97855e0aac7a04e9585e61d0c19a4e8d81ee4732742c3fb255d23267cf88c91f7631fa733c0591cb5398e31a8e169cc3083c4fd46058c3e18125fcc5a10b4e2fe2724c46b207938de2eb819a929f00fc242894e9183123c30d88c085a30bcc1684e3185c24342717c50d05e62892714c4ef08da454a713c6570d09389623f92969c4706f496c4e1d87b207ca705c10d1c15385e28597509c2b142c2ef84d29c271b7cb674dcf9b9e053a34fc69f0ed538469c28557073d383636e876a945306f45144e0b85e643624bec2e712f9381e6de86489bd7128481e4de990aa14a26ecc46d234515263a185489b9f42a403d4dc7a5ba0a926dec7910e9d36ee24880f309e2424a6d4c5871bd259ca6d3c5f10b01369624e903c9b471a3423f8d5d08b1364e07990929adb14442344d6b821244a258bc06d06da1dac89781252016158a561c4ed07f6132a520c2fd0a221caa51cc73511d928d61fd8eda945313c48164a2580d204140714a1983760b7c4374a17811e0b948684a13881a09424ffc40904a127ee897929e939703cc03a49c981f21cd429749ad82ae0dca40fc3d90376207a4d4d27b0af92696198874f020e09e24d0c3cd07461e743869440932f265c6fa84791fb5265e23684731bfd25c67728e8c912f0e9444b49679802299409a8b2a92c70eb43cb495f9c16257c7728e9e92bf0f647728eb292b3383475e495192a23b0c26f8e1292a3138426d8e10929f03cc8ac88ec929b136c9bb493987f24a5a49bd0391a6505460dc858d02a124a6277862108ea14ba493c60f23a5248602f8446922f039c876490b80aa052247ac0590ede1dc447a490789b623b4365884d108a132a47cc05d029123d6201844691db136cb5248eb9e860b5246fc0f3091e23068ac852e917322e434786911b2522e66b6868d1ad522ae872852a913300542294897a0aa07541cb489183f2191a446c1f90c85222e0eb85d70339222608095ca9107049c0cc48818cde31023e4c6eb2bea1c443a44701ab0a0d92231c7c50fce42d219fc47908da37da0bfc4831fd504ce935843e81771754783409d8176118c04e85390266131c06a802f0b82021c23484b281b7194c977409d817604cc06d976707fe027451a8a13134a130480189e2813b02ec09983ff02fe3894231809d11b21f24a1088ce813b05fc05d813301b65d9c440809d142e26f44ce86530982154436986cd203e0a1c37c85f526fe24c204ec6f12ece02749339025082a0cfc6d689c9132e24a47f98898813b027420a941f067f5d9c94185a71392194c26086cd09c61be428b9482813b1bc4bb393ad0d0e192c111809d283e43542d38fa0813b1dd40448913110623d447c84c111ae15442d3951b0d9a50bc14382850502407c2b6875d022a070c380809d067e1f3a440c0bb0266118c1ff87c9810e00bc21b85bb22a1118e05d81331c4a5d9c06d80d5018e118c462898d0f920ffc4c4865312e2150c260943329051f2606d80bb02665d9c4c689710982131c4c488d7050e36fc49144c78de21f22231c0bb02661bc426384630f9319543898b170d45118e263817f0d6e04ccbb380db013200bc015801d005a118c51a89a509822204271848d08ee36b43e4488181b605fc35b81332ece28d42608099090e11c420e87c99fca16e44e244c782fe1adc05d81332ece036c06a80c7013200bc015801d005a150c1ff8463146a284c4d284c10a36138c2388fe287ff195438993591da61a8a12ccda51c2904ce05d817f02661af4357889104b20ffc46088c511be0cbc45543ff803a00b444883ff06a6094c099825902fe1af435784c712be251c2aac087114d131e00e802d11220ffc1a9825301760cbc13c80871dd2385a1ffc25902fe04cc35e80bb07fe385c4a388f1241e4914197826102ce09da1ffc259112202ec00e802d010e0ffc12988ed065e09e21ffc25901b602ec0bf813311221abc2e4809724ce0ffc4af8f75089d0ffe043817f02661abc05d920f248a0cbc09681df04ee0984733935d134909660998891112e09641ff84c7119e22e44468888898f09641ff8087112e05fc06d80bb0266131c97c891311f250b447a44c7a8da08b41aa87590cea1054acf8e0484b300740168891112e094c0bf80db017604cc35e86af0132025c70b88c511e23dd4116898d06aa0d6c95f826106760cf40248f391e763d1c17184c704b10ffe00e802d1122225c129817f01b602ec09986af0132025c04a80870b761f2446f88b91112231c7ba812f11c61304910909d05ce15541ff81831e15155604c8093012a0d6c72481a71ded0ffe06d8891012e02ec0bf81330d5e237c7ba88e30982193c44080890cde08a411784e321ce145c40a84b30f56112c2aa83fe8f93036c05d81331122225c04c801d005a094c06880c701261f2497c88f51226222c04f84c109ce19bc72447c98b76021c1eb822d06aa0d6c3ac812d0cea1054acf87c891cf154c97448978682499c05d80db1d42) (q (ReplayFast.packedGroup 6 0x1ee078807aa87b0804b5d4ae18bda2b8288ac4f3222950b63b2943ca72f4e5c845428d83820a326dcc4f51b7142de24e942c9587136c5614ab18b762ac26ecc75f216d1526086854899c714ec6714a4189de3762468c61911a122263508a408c5f18bc4444e2f813238ba74ac10d1d29085610a96b0aa775c74b93553580725b42a83c5c12e2949ce2809272a9eb161cb3951c78346471aa64c6eb2cad50ce3799432a47b17bc91e51bf8dda46faa62c6eb2dad06860e981a0a96f040490a546d869a576a94ac0eb252920a60e08828a87b157ca6c5397a72e55ea8ddc0f1237550ce1d495d8a82b1bd4a0a542f869652a2a16c50325cd4fce07e9214a76b125c8ba4f3b8bbe3cea83bc05b20ed4e7e074977ca58707dc1f9525d85565aaa87dc0eb27693f4e0ea92a69c6f075c08d8e369bf70be436f9234903703ac40d80a0927311c449c49979bf6265c23e847508de37ca6fdcdfb1fa612242408df89fa73f4c2478df09bf737ec7ea50b78ece3eea7c7c59d20c13c0e20090b6971b1abc63a4b8b8eb60e0a466c787119a2e325bfc5bb24b92dde0aa816e96c70c1c37f8738924b168449248cd919a2ddc8408b6286670ccc5aac6f12e2d2d2638993c69677184c8e94b27896a45842594b198a1e41c2558c145087215fa52ac263044123364668787171928de218857a92270974130872a921f53541a483cd258523364898ab1121e2c9c4668b8b16c61ddc3c190a70b462d543c08b3b0d72080452a8f8f16fd244e5b18777119a2d243c0490f919a2e2c95d83af121e23345b187771e061e02487cb630eee23345c596330f02541c35c8b7f16321844307890f1226038c5b187772022021451b878316aa165cb114b4997163c0c35c8b48a11309841bb4feba4ee53b491e4b6d8ede4e7a58ccb1916da2d8c58c8777119a2e2c2cb85c121122cea5c2c5071d3d2c6658c86470f122e343cf88cd1716145c487891307a60f543cd90110df2541c39b4b49ac6a2dfa58cc1df040259f459348cd969223343c48b8c919b2d247f59359170a233459d8b190d6e19045b196cd0b4655125a4cb49119a2cec2dc8b6320c62d52878c54f21e12db62e18b8c9633233459d85f10bda2d545a48b6d0b5243ea466cfeb0a722c643c886f1119a19045bf8b4916aa2d8c2cb93f09633170429c8feb121e244c323914b0e8e04240fc89f894ab1e442e086490c8617d43c9890f1226182c3088b6d16c640442a985cf14aa060c58c93eb879e53d2482c5f112094f963b8927e9fd718447f5853f121e244c91189f927c30f4c3ce4feb9fd61d1c7f5890f12261844a9d481f81ea207a7f5cfeb16c61bc45bf879125162e343bb95a516761af49f04feb8c221e4448789130c6a3fac38d8f229fd708040ef879d075e0f745934dfb9bf63faa9d3c6f507520c849f54f2787523c9a9bfce930a8a1902996c76906920d2c0cc9610835b04d40d645498a0e1522995d69f263f050c83c5309813e0ada983c71d240e1ba4377800ea5fb0b5c16683a52d9d4be6b8c874ea5cf18fc880435986720d62972cf5106fa3d6a968c64d26214b368d0879ea5630ef48d0924ea55f147c39e529f8e7a18841f143f583fa0fd2713c6ed1c4d0e061d78380a5270e84b7e52838df21ccc99587a2a4f313bc295526b8f0e2bd292bc04508565aa405151ffae9e19ca8f5d7770d49207e40f83129913559c623841f19110fd619683f4800b13bc00251e1837207b28e6c767069a0d2c99e93ac9e0b167c78251c98c1e1c9c3cd51a187de0fb4b0e879ca33706640cf81d70bc53a1627c8e84a2a710342305127966e2cb42118b2ea24703f405750ed8e1a4f1a86cc4fb0c3a161c229974d0b5943263378079274e10ba85ec50109a51f6e08a87daa16713dc95850a9a3fe59ba84dc0c701a20812380c5f1028e15f43b4855b0aba1c0282dc3412bf25632816c3a90de65b827f2c11b03353f8e08d81cb03353eee20684649f4714349b848c9919243247d186bd0d6e34c27d1d0c91a7219a486495ac9f430e4c0944f9f83ba422a7bdc6ef05320e9416a4f798a3e1cda26cc41109b13dde386879c9ee7156cb0a4f6fac56526c91f933d23913d660ab834923c13d5637983290e9d3d1e38891a099bb1e4c3424c038caa54d2543c34102860d924eac8d10eee33721c0c27b070123463bb8a870f3a1dd4670879b0c220f0c601826113ae275430783d301c602044684f4581fe09da74bc32304e532363408793239d320e7d58f8306fa3c3a543c777150e32343898e9719063372120c3ab0482473a7a0c3a706825a1c86f83ec99071be4394872719061ddc4ea89d718963d043cc83d501c640446714f418f3e18443bb89d513ae038c04187390606227a71cc5f10c91338e0ff91f09907338c2f886f90e6e147464185a90f09338e37c92e70e4e1ca43bb8ce30c2227544eb80e30f0a165cb894ce3a96e1902646c7770eea3382543c7770eea2a1c74b871319c12a1e7a087770eea2a1c6704bb78c220f543cf4a878d7e1ae404e8777150e1e6466f8c4b271e4f2a543d3ff269e338c5db8cdf18062a1cb1a8c8d1c722baa7a0c7770eea1c746704e97992a342a732cb0d1606147c5714e5d8132142c9664e4d9d2e399472682a91cb93cf63c983ec9e77075caa74f2b8ed20dca793c32907d937ee4cb84851bf5) (ReplayFast.packedGroup 6 0x1162384c4f305c21ccc3845751874a0e5a872c4ed09ba14a487280a49cb3023c04580911cb15d3e379914aae7316d42f88582ae5f402c2c05727884613a2867c06709fa433ab8ec56921b110be2b48049085d5c663b597178ac2157c01b52b38082069c959571589e61ccc297570f82120fa419a56fd8f3e190c5c28640add7451447c8684a5ab167496a55738f260f34a6995730f395b9637786f329a60f34b6bc2912da355443ce56cb9d6a14344ae56bb810207fc087474b8a7e1d2ab5cc60b0f355ac68068d2d1a0a166466d56af841a0b8c147568580ea54d401d8e08ac93066c1cf5603801e42641b855fd8a1a5922aecc561025528e607c84831471238604b88e0a243023489054078b164daa1c8c1d50722220a9bfc6630cca55c2976c4db0d992b962d185a915c91a5602984468c133f3c34a8f68899f05ec0b3806902c2133c06982f705fe501c97687650c114bb60bd84cf05ee0bfc97686e30dd617b4070816d010e182c9bf54078cc6134437452ed82f6133c08181cf078a0812304c7670cca4bb2267c103039e133c1e18204899f040c0e78069099e3a2c07144cf899e182289bc0eb226d4bb6095807d006d496e5848b0d0d5a2c1a304c5ed0c12179a8d0c79d2c3a1e7a8c0c58d2cdd43f601d80ef00e5418e27d8ee788e63b9a7bac08f05b64342773d1a3007e35724eecdb921fa59ba4e1d34f07864682458c6f52bb24bcc99e488b82523d2c445857c8b0b1e4c6e9421b843629f224ad6eb0c2d086e548821b150a153c1d58a59074a298419c849515461de42c28a9f0eba194c7448aa48b131e543c985c124b51616548849515461de410d8a850a9e0eac52c83a514c20ce4943449584362a14548906314f2125454f84230b0a021c4ee8674892b0e9453083ab14b21e4c15dd7211f2d086e1d58a59074a298419c88b1116a1e5424a8a7d04361624553918114f25abc2c087650ab2156c4e182bb1546262c54f8ee7209608f480549c394fa2a4c54889c315490aee3c98f75298a0aeca0351818a725db22c4c21b092a0eac52c83a514c20ce43ca858914f216d497685828b13162454f821b14fa2a44235841f0d7614748c08aa3089a3f74b668fd6a303162454f86bb14fa107c2c286708b13086c2c449c38aa6447c2fa935923022a8a10dca912d62154c10d83ab14b20e9453083391386192c32e875d0ef22a8a4e1c795092a5ac42e489c31522154c10d83ab14b20e945308339116222d43c986e7052e580c55195fd0ef25a12afec78f086a10f4afe49c39e0e40844e156b1892a2a4c99c96af874a29841d593d314b15aae14b86652c095aa6305879eacfb15642dc93d3220d4cd60bd85e91eda142c47b421b954a0e943ca821b0066156c201957b2669086e552821b266b2a4c53e933509822a442a9958d8d9a376e37c8dda8437086c2b984950f2a182c3cd85e30a1a135210dc21b15494cd63278653153e58d4551421b892a0eac52c83a514c20ce445888b515221e543c7958d2cfa2a8c3bc8653266a086aa06c5f5281a138a10dd58d220e1dacab8821b2eee196c8b5837507aa0f4c80896a582b61922b3ed1c92cf956363b4834b2b1959f6130837106ea0f541e9815501c6090c191808104dd3bfe1e996328b131e4c77f4585875629641d28a610672193cb018aa4892b125454c83ab14b20e945308339152229f4b3e8a9f2d4a2a9c28f955b0c4e17d42c28589250e1d74551864f0f361c7455256a5916a1e4cb52939715455a961d58a59074a298419c8a910ef24a1cbb685170c561614313567d875629641d28a6106722a443ca963515461de4b77864b0cae1d742a98a932d3605ec8fa90db075e581a83dc34d2249125624a88b50f2641ec9cb8aa6a0f72a64b1a8a9f14fa147c1d58a59074a29841d48a6503d2078c2b28339115e2a44153835721aa088c023907b0e7a3de4181830707b2436c8b9811504f604ec16687d90136486c915507b808e04b428f85650cde1aec2748a79014216ec3e292690fba2a4c48490ea892b2a8c24a83ab2cfa296224aca99074a29841d58a5915221e54096907b152204b493485bb14f211343ca85590b0210542cb82a714fa146c2748edd092941ee3bc8a99067241eab42d287153d41ee54985530bee4a1c54f8b7f20f629e2b27c7932c9d59f61d29673a0ae2982b2bc3af20e5593e19282452382593c3a44ef58a4a3bd2b27c793048a3bfc22492f325f958ae3ba8b6aac4712dcb0cc71d240d584600e96b8ac071c743ce83812e1d4f8e9f182ccabf3091419295210e924bcc8e0844925fb52dc97e508d8f2a140c84655db9ee20b32aecd5db0cfd009601980230291006e00d802500d25762af2c9d50f01576e91f824f0d0d56bead787feabb305240ba4243846a090c01b55af8fce4daa5e7d05f11f12ece5e786b317992ec65d986b317614f7e9ef95aeaa731d9c1a69538ab5b1e543c986851c4e5a6aad2d6af2af50ba617482e51ea135866968d61154d4fde9b085e2975f0914a904b15953a2e0466793f71a71297658a8baf1796297486e8bd6ab271d8c3b48dc6a7bb4f7454e55918ece1a941b4879cab1b55c4883557ba33617a2ab8c141028a00da9cfc1b7273d4c1e32e93069fd717bc7f54b8582162e12ab3c1b72c0524a607b8928867f11dc19f554f874a5b2aaa2c08f2dc9))) (q (ReplayFast.packedGroup 6 0x23243328f18965f103cbb691c28ccb1994464854d1c1a108cad491fd0ad631e4596c59d18a119963c386650f1a1e44596865d0e3a58643b5902b28c52cb646486dd11923c64464843f2baa108c7888b2d165e3182596cd5908462cb40c194a89ab32e9c0c18a76965f47f462e46658f0e19948158b2f187230dc6148c310d7235443ba96f518653546719877e965f199481596f50cca56544648f1911922cbc63b8c7119124d02597c551096e3834211887123fa319c6d685cd0b2e5032332c7870cca4c1446486dd260a10fcaca88c91c1a3c642118f871fc23c44596837d1fa21e649d986e8965b108c5d48f8f17351b7661c8de118651b5e4648c731bc231b2332c27b0cca592c6ac876d0f3a1e7c96e87250dae1b742fa829f0ed63bdc19b8b2f185a2e5c596937d14cd2cbeaca8d511e2e2cbc2a88423224e4d7c5d35127a3fa4d7c5d14f1794d629a4539854f271535466a88a709ab31994b258d59187230a478acc3118661dd4a538e338b3a30aa6acc6651ab2592caca964b119210fcb148e0d224e2e645628183013e3c4478a8e3309b645a478b512788463c440c19126ac971c743ce56299192383478c8423295256a69a08c76a95347f45395127a6822e8a706d5d51881356613d86ef2c322324a548e0d185a2e5c0c192371ab258a45964e0da9521bbcb0c95950dde5864464827b087e56a470683ab224d56a64648ba1030648dc6ac9629166d52a6a548a66ab2b316c61e8c6118ba56548fe54a98dde5864a5488c9087e383453854a9843629ac5348a7725aa29ca706c6ef2c32383478ccc491bc2310a706c6ef084636343cb466584f60ebcad486650eda37143778ef72c3238346168b9726fa2cb2706cf1918b630f463084231c193c666a88f19165f2e649be8b2e9e33108c7068ba726fa2cf2706d1fd174645cc59c4d5197424df459b4665ab520bdc1d7827b2c96354414f821d1c1a1994b2d4e0da9521e2cb0c466585ee0a7c332821d11923834370878b1e3138363cc8e0d1ab236542e58d9e9aa30ebcb2586ef1aa20eacb0c91272cb7316c61e8c6118ba594e21191fca24f449cb29937d1731594e2a8813528d257564648c7318da1dd4aea564b985a2e5c0c183849aa31bbc21f89490ebe1b8438e8723119236546c684df09b635446cc81010a8956a617b95a90f161bbc78c4fe19fc23f642e58f10abab313c639859d0efd449e59f8b2f224e3e3c59855a985ee10fcaea829f043e08743cc871d1c1a1db4ad455d5875e09ec77b8a5b22e62932ad4c8c91b2a35646cf8d8d0b96316caca8c3cab37429c5355427874a5e5a9b2c43d26ca160299bc0b1266e01542c053c581624cdc02b8e26a72749542f153919892566c63946db8bda182c3b285e30db65ae29c4ca4d045a29c2932c76b212f005c84b5243802e182c74596fd2d713ca6b998c489cef04fc4f54d4f83fe53ea519c71d2c9527ae00b95a8939f005c11b95850cc65c624d9c60f238526461e7897b8e4a1e724bac6632d3125ae375965a92cb0c0c1f9495b8c16190a4aacb9b0b3a2e624a4c6ef0f2d24fe38e879a92370e4c0ce48fb84c61a9245ec3f90855093612686f52ba9005e9c4801683eb1dbc1c441ef83ea02d40f742b78ede1bb43cb40d98ed2441a06bc5ef24c90326395879a80df1724269406d8b92062a035c249238101a637d88cc80534a0c7bc401b816a01d200bc01b056e01b40148017210226ca00bc01701ae032403580690b7608140bb406d80de005c036806b00d217040bb81df01b10ade00d80170f0e273c2dd9789028e246c096939320ae24fa00dc01700de01ac03482b7003617049e2817680371e1c014806f00360adc4b583dc856f01b403583af06ed006e00b82b7005217042b2939100350ade2d382b72722278447d42b780de0adc0358069025a05bc0ef806d01b1224e0de81ec856f1e1c00b82b706a6159400dc06b00350ade2cb924313d61704944802881b328cc1bb401781b21e1c4c8801700d601a40bb859713c225ea06cc2b70f0e264400b897b01b2278215bc2b7082a01b40359189112616e493e489381ae032410242b780de1e1c15b806b00da0ddc1d781df07ba01ba15bc99100d601a46a78177056e39dc2dc857700523ca40f38892856f165ca1340d981b216a42d189b281b325ec2ce897480df0adc4b2806f12b60364064806d00d2594c13b8223066a09142db8954911f1bcc77b42b780da01a413a827704460c0c19288bd12920adc04f888eaf3b17c4320579b8df61cdabccc437237d3aa62f88ea8af2f1bbc92887630f2d5e562ac900eaf271dac1ca8f18a5630e841de94ff25615e4663586bb1a595e3eb1f8d129e0b146c782578d8c263db2507c3c725990cfe19f8e01141e3fb2bc5c3a7028e41e2bc4c06900d605d2ac9caed0b462b2a9d0c6e10dce0be478c4dfd85ee564a19fd3a1067e37f25d5cbab172e147c5d34bab8a3614945d55787882a19da976d2ed0e6d3bb62dd8eecaf0b1dc4ae1857520ed5e0e1e68f76ab135624576859d15cd0ed626e83b4af03347c1438bcaa9770bd416753dba97634dc9ed8d3e9f4b02547d2577f834a0a32bbec78d0c815de673a81a91e5d5dd604f8e08aee7100424d80cf08c105fe238817eaee33f7c7f7846d1fe92c5e1b69719162d5dbe3b5976d8bb6142c207575f89fa) (q (ReplayFast.packedGroup 6 0x29322b7c7870add005e00b8b16ab53005cbc2559b802e5cba470c01711c13e9600b8fa4941f005c5075595802e5c62ac2c0172e2d4ac600b92b0aae3005cb7e537f802e4dfa83bc01720ed468600b91a08487005c1215549802e55c2458c0171161162600b8588aa73005ca9c5517802e587a996c01726592e1600b8b849fa7005c7e9532b802e4caa966c01725994be600b92f8a22f005c88b4701802e1c02769c0171da5473600b91cc9cbb005c72e4f13802e3c4a82dc01720b53c8e00b8f229e8f005c7a350c5802e4312733c0171ccd27ee00b89faaa23005cb3f4e0b802e382a74fc0171d3d540e00b95dea47f005c91f54fd802e5ca288cc017223152a600b970ca94f005cb714eab802e3aaaa3cc0172c5d518e00b970aa23b005c88e5445802e5892a06c0172a214ff600b971a862f005c18b43c7802e0f1a861c0172185101e00b8406857f005c15f538b802e5a7a4fcc01713f14d1e00b961c9edf005c7b74e5b802e396a1dcc01707714cf600b9444a59f005cae952bd802e4af2953c0172b9949d600b9584a483005ca7e5223802e540a90cc0172679483600b93469077005c41d51ab802e4b3a8d4c017254d221600b88848657005c1955055802e486281dc0172445404600b920ca017005c8d44f29802e46aa18fc017063d3bde00b903a8477005c11d423f802e08fa071c01701c53b7e00b9010806f005c01b4e33802e402a61bc70d053230da629d56f18cd30c6357939714e52cbe386895d05321d9c8de90551e761e6a2b7cb2f0ade357c36b837f18a630c462b4c538a9e4c3c6188c3898571bcc9cb4b2fa71615be945856f165e2cfc7948c5727224ff2597cb2f0ade566c41590a7166115be59786d706fe30ac9c88c570a9e15ba61bc6650f3530ae61890a71856108c61b85ed189615442b7c56f025a4ae261bc3a30ee630ac93a92fb1c8a088c8214c31a14e5074ab78c508daf1b5c3c38ef68daf1e1c36b4b2d965a1b9a5cbc34325011b5e618837f165e30dc62b8c5518561b5c5cb86b908463b7a61bc37f165e153c8538e3318fe4e448fe8c790ade30dcb9a4c318b8e357c6298c31214e4902618cc7117d2319453894c1186149069188c5498a7150421f8c7f18724e449208c6a8daf315c62a8c2b0dae314a719c54f214e4e447199479191138ce6318c7f18724e4463e84c11c664d425cbcc5718aa2cc435c8b969dbf30dc9a08c50987717d488f4c3786861dcc8e491532de90dfe3c3837e985f182c75b95bb0bcd0dfe61b837f185e31046248edf187e31248408c3a9dbf182c9ac91269a9f40f43554c2f9a9e3b7c6af8c2f0ad61d4c3c1940ca7b71c343cd4edf98e63b7c5624d4f986e0dfc00b860b1d162cecb5c879f0e360f54071853f1a9d4d269a48c64a6232b2c8408ac6985f4e442118c2f210230aa969c70d2d713b0e8f185e6986f1e1c61b4c898bda490a61bd31106fe30dc6238c490d7232246af87849913311c9ed8c48986f4c4461b8ec318fe322496995169d873b0ca06cc3918d6557462b4ec39abe48c261bd311281a30dc63f8ec318a950361bf931127b60dfc2f68c392486165c9f88c56a7b717b4b499242a767005c8e48eaaa71731946399349a102313a988cb2f18814a8e3b9834122a5490628f8fdaa38708b41ac5127933e310a5c5c18326b2422c2fa83af1716173a76fcedf18c943de15296cf05ee1e727f0d03d2c353f4611691fe9f1f2e8435c8ba69f0f16dc63e871d18f13c5e53c8f15ac7e315a77bcc471882312435c87810eee30ea6e2c77717c530f611191ce972f2e5c619d2410f012e5e917856924612e362fa935e965f31cc77b8ac593c2313a4bac777189d25565f786b917e1235e91787810ad24902345c5cd0bea1e6a10fc2f7043e2cbc6e2437f8f0e0dfa332d1bd12ea53221bfc66506fe1a2c614477d874e270a345cc2d0aa22e5c34593590bea4d7c533468b9e2a30e21bfc37f18b630cc61e437f92aa199446b8f1706fe31144bc8c490982193c3698287158a267c379939718850dfe1bf93590bea1544211901f18fa4bec6d6437f8aa23e1c3be8c7d18f2193c26086d3213a404c1bf868b0eb91df63be8b8c9f0f108caa4934118e93c66260909c9e2f199471fc0170dd61c343a3896b1d421e6c8d58f7691af25543328c4118e6154471f8c6f0982404c80f85f526b231b43ba865321ee235a77bcb9918e538fe375870d130e38364b587471aa3005cb6f4b998b3a313a4aacba117522e745cc842312aa36b2596cb2f0ed519963c38665187230dc6148c310d7235443bb8c2a9387005c4e146658cca2cb461e8c451882130484e86f90f3617d48008c3a9ab306140c390ae965b19945968d591c1a318463d8c7f0efb193c2608551084615ac9a8901324421df487b4e0d8cca2cb46ac84231c1a318c71f8c5e9c1b19945968d59084638349ed84c11c6738cc84e4e0d88464d447068c7c9c671cbc2714d5998de316c2a89013030629c2596cba517422e9c5d486d78d725522332c7870cca2cb436b4c3398c63b0c6254b2d8e3a19743cd879d03ba04a4af692a300661dacb4c878b0dc11b5e46486d7187230a461987751aa11b5e4648f1911921b5c5968d589c1b4d249884d59884656a2596c42323fa317463c8551165a15aa332c7870cca1b76b7a968f20564c1a332c8c90dba) (ReplayFast.packedGroup 6 0xdfc10089050c22183c18f875d87860fca380c9550601161626085530306174a180c3010b0a31cc5f886d706fe1c043ae8c6b14f2079c4468be1079a4ffc3ce8f770bea1be463e8627213a4afc26d8c38911b1d7437983a52dc2318c61c8c6b18ae2cbcae6475d932a2232180c58518e61b5c1808701167e2ea488c8b3f17e22ea46358a7903ce1cb4a2790d520e6088c1d783b12ed63ddc3ce879f18f231f437c85f50c9a4274367862706fa4a5491247018b0a31cc1bf8147132a41e43ca8ba686030dfc36b85850be216e45638a7918c61c045d48b3f0672060c3328995070648dc4938f23075e09ec88b871b04ba0c02380c58506fe16e44ca87008b0b1d742c28a6b128e1b5c1bf888d8be222323aec5850eba260c36b8a4d133e2622526c99f2df629ca4c4cc7718a5260e9a4875d8b0a1b5c1bf8983133e55bc2f885b90cca26243ae49838dae0dfc2c285f1130e22362dc86650ebb566479146658c2222322c2c6d7130616145f48b1f17220ce44a3899f17d6422c1d793970dd61bcc5f692df157d12569ac8f9f092916163ae89830dae16143328a4d133e2cdc61890d5045a2b2c5318acc949b296c61890d5045a4c42332c5850eba260c1bf86d70be216e45638665133e293456890d5045a2b245c58acc949b267c5878ab71746310caab4665949a291c52d938921a916163ae89830dae1614332899f166e2f9c618cb3521022cc25f3d0d504465dac633908118a12cde5cf8ba314c74c8c83946658de62254618934b0446267cbb58a728b0b1d744c1837f0b722b1c3b886d70de617c43cb899f14c61614332812d20ae2b465998b8b167119961bf85b9158e17c436b87712c42160c2a687690aba249c33283af07ba0f6c0ef83030c861924308853f296e45acb0891a92c3916162c28ba294c729cc2c2c7130b091d764c18b3714e24d245d083390dae0dfc2dc8c4f158e1ddc62d81831716154c91b8c6d0eba09ec3258653299231ba4c1ca63130629ae5f3908117c5260e5358a6315a20dfc36b8147133e260c63bd08120e64c8c6284983a0f21e541bf8983174f0d049298223048e08dc719959b2aca5b4a535ca6314d52b46531934894ef16e43804a6386fe263e0a385b90be2160cb0887008ccb422c3cf8ba3171a317210fc21f0cc91b5e1bf94b30dad25d61e193c71c160fca36bc37f0dae5e2c5318b3d14ee31fc4c7897507864f1c95892cd174e0ea45688efb18f61c744cf8c7694c70dfc36b978b12ea298c53c8b3f132a0f0c9e392b1259a2ea41d48ad317c23bec7c34a6386fe1b5c531897498971c9439181fd01c52b1620a812d29c5298e35c92310f02165c3a88671082a0f0c9e386f914c649343ca83030af6160c1f9815b1e55298e1e193c707da1be4b7b497598e61b5c4ba8a6325623e3a531cc7314c62cdc1bf9057025a25d4464934918865882531c6d712ab5e2c1bf46d78dae1e245318be912aa2fc46e2878094c71b5c3c48ac518fe298ca0087810eea5bec63b4ac5a4de51446258a630dae0dfca008ac5079a4cf49218c6b167e079c94f91ff06064a0c1118be1122a5bec1d28c7d2dca591a921c99f0f021ddcb7d8c50958b17c46df83cd2c4a4ffc3ce92430c1e1be439b8ac50c22145c1d293eb2c5f5c4c0714ac5958a2b4aa28cc7314c625d4a00d6fb119125d64ba8780a4df298c837837e989729e4b2d8a7094c71b5c3c48c4b17de2fa45f88a631ffa48c2531cc4b1722298c4a386d706fe17c45638be32ae22f92625c6d70f12312a893d7870b0531862f88147220e160c3b4841528020d92625c6d706fe31846258ba918fe31ac53c944f06162b4c1208b3f06720d5c0969269189b3c546314c4ba24e1b5c630837f14d6514435c92310f021d443a987770ce22e6c6268415289e079c8399277075e312c941935f0c361cda535ca6f210229aa893c6d718c231c46398c6524de449a630c37f0be22b1cb17898f174e29dc62a957118c158be1bf8ac70be258bcb3f86192d3e2ea44ca8c572ae2318ab4fc6b90f021d4c3aa877713aa2e6c0c19693a6be59441c1567f94f2596e77e94b514d558be1bf8ac70be22e844c38a71189e316cab8c55326be51062fa93d5aae21e6a893ca71224e58a46324ac78be215649348eb70c164f52562c6b90f021ddcb128ac68daf0dfc36b8be90b7a2b145f74c69939e5102562d69317e11b5e1bf85bd06fe16e4634837f0b721b5c5628597267b48c463581e72ab630e236bc5970dad2b1699e8ac4ac53079c9de873507c52b16639859715891b5e36b8a70ac4b0c2ca9b934307b5587e2ac8eb6ac3b27ec166561b862a0c8c0714faf8b720812734cfaf09ba136c7344faf9f5e138473655ed85b63d42aefc32d01c504a62ac855d2bda04a43cf533d8b7a0dfa634cc69267a31faaeac5f70c4d574e61c8c6b18c6315cae6d30b18f956ee2fb9316a8a331a499ed08118a949be2d08c4ea24f1e146395119a1aa2f865f08b3e9ee7319c2d08c5098871d947b94c3f84e2289413a4be1845a2b4a2b7c3a1077a51421bfc37f256215ba534c32d22311b5e53c923114ed15be93785970f1215bc5f08c410dae0dfc6249127187e267c621908b075e41cc5345127989225e489393590c224cf2937c78724dd507607f80aea4df0dfc36b856f18823124a0e956f18852c5e5988b3324de)))) (q (q (ReplayFast.packedGroup 6 0x1e443a44a5d94ba0992543c3252e9d2976130809d0e264d6484583d507a61a94354865f0a1e1184ab580e292ab15644aa477d8a06454a1dfc1dd01c5099613286b9077e1abc3bd88c90efa027452e8cd50be229dcada8aa1150e2f641a483cd27fe0dc4307825d15612a1e2f885c10d5e1ae467e809d2cfa55c468a4a5d84ca1abc35c83bf19fa153c2ce877b261e32921dfca9d0efa099435e877b077e09844c4809d150e4f7c3b98341149a3c4c52e4ab78236067a54eca9d0efa099435e83bf877e012a54ec77d04ca1ae435e8a9d150e315254eca9d04ca1ae43be86bd04c202744c48a87213e311c2dc8c432c4249f40a28f132c2a10043534a9d953a1df413286bd0ef63bf41dfc3bf013a47245644a9d8efa099435c8a8727b91df613286af0d721df467e90811a4d29b69a78513278d298e04e825b06da00dc2188acc94bf144c17980e28efb099435e804b0efa02741309583010e262444f827514da49d41218a6320620cd40868a5f0ee216ec0bc92470aea41da52fc2650d72297c6778b79213e3322531c9832dfe298a52fc2650d72297c65e90dd16c9297e13286b90ef65ac44f04a5784c2027403fc07f04e91df613286b904c2262404e9583010e09d493a8a5704465bec86a8a5e8daf07fc74f42658ef6099446486d719ee2a743be85c1010e2adc667859d213e2c54baa834113222b468978acc9323021c5298a4d013a296c4c88036959f021c04e898904ea27ec01b8acd881a12c255bc6d719ee1df43bd8265119217046448d110aa602742f893d5194a17d4307901f156234d41e9897a932304fc99d42658efa02744c8820104ca47241e1934f07e61844aef49918dae33dc54e877d0ef6472455b8c7104c25bec2d1898917aa2644688819f03062b3497f8b14959b09844c4809d149a4a8c78986a6932317b4305942d0f3e17941ea81988daf1df435986d719e62a6c3bd88c90b8232246878553159a1dec46485c1013a17c49ea8ca50bea183c80f935f15623bbc4c88bd2877f0efc18d871e959b429c66646d78efa02748e48eff0dae0f0c9a7861101c6080c565c32d07e52b264e1879515612afe97493d48daf1afc36b8ab78efa2a1e77f8a86956317043328edf2c5d2a1e2e0809d04c2560c0438989113e09d41218335206249d429d8179248e19242bc914484cb0efc1328a6d07e529ce13089890ee6293482d4a7188625522536c2f105e647aa4c4c34d2c2d164e2fa8592930f1ca439380e292ab1dc4a46915c918b021474b477d8efa231469089890d6634744aa8983876e51ba4aac6b31a3a30541309583069251bc1ba83af013a021c0aa827504864aec57f48c58efa2314b7d8d310eea1e0c2d08cf6928f0f34634890e92473c4caca48c58d66248cb7d877d8efa261c54a477d8efa231469086b31a3923164a3877d8efa2314690477d8d7e012c13095830efa2f2c4aa8b730682296c1ba477d8efa260c130834106e20ebc8399081180d260e3be8983013a29b403fca6b2b06098403f8085254e0dc41ba83d3239529b6130889f04ea0c0c111944f21aa2c923bec77d14c529ae22f87272735296e04e8087149a296a531c261013a0f0c9a789c32ef64224ae395c10f2a41449f6957a94bb1a9c206961494b7294c0aa803694a7096c11b8274949b091c543477d8ef61df4b7f88c89313319435f8d20930f42045454983a1022eea4aad0d50446561a461c8c31999251e46286b312451df64a3877d0d665bfc491d08119e51df63be8771128e02742dd89550ab249a493b8ab126fe10c4a8148c5a10233da3bec947013a248c9e3877d0e3a260c3598bd3199a23145be4983953a333c86e8b809247251c49189832d1e5bd438e865d260e003c815893f0dc6176c3c595910ed5260e4c1877b0d66306c54d965d2c51260e66794211a61255654e8bd519ee58fc68849239246330c8408cb6928f348435996ff1a3908ee1d583412be208ec1b0492384821dec52e8923152a4de45b949238ef6169c58a88c5164a58a452948c58672429c7c58a8a91872df486e8a9a911b1e442bd47218a3e4a421dcc3b928191c7e10083f28e032e64620454b89a21b821d3c71f0e42038a1c3cd4f240d0dfe1a481db03ae38441bc431fa5520de210fc70d0dd6087c7bb404b8f0e1b5c180856f009631cc18086d706fe0c7c63583870a961e541d38b3f17c22ea419c8a7915a630e474c8c7d0e02318c2ac895518f21934a4947019e2a2ea22a5c04b14f20e1c569831f18d62ea463986d706fe30e43808be11d3231f45d486eb2dc231321c3c04b063e31ac5d483010dae0dfc8168f1718c50c7e02589951119012e36b83010ade251c18086d706fe012c87683c3245a3d041c3854b11862314975831e918b2ccc77d8c5e9187231418f8ac88a97248c18f8b9c870f1b5c1808895063e29b2025c94706021b5c4c190ed07864d3c9e3908b0bea1be4916898721c2060c9af875b0ba20e1c048804b1dc6233463a822d2afd012e3ab88c3159e2b3414592ef0d5e4d042a5804b0ce5261e36b8301245a4f1c37c90ed148e390453a4983928e0c0436b892321da0f0c5d2908b17461abc3be8b0f28ce48b455b49558dd61c3432e8fe12989251e5d0898706021b5c4a38c6514e2255462d831fa69e2cec30a831f294d2556b1f8c4e928f261c446c3010dae) (q (ReplayFast.packedGroup 6 0xdbcb684cef86463356040827896e71dbc04e96ef0d021a0c3c989c316e609d41388081199b0cd417993e096e70974b68836f06d244bc633436d813a1bc45a58c8d04960db491f81551312581c133826908922e140bb436d991a1bc45a5871929361dbc04e93ad16e627ec1b68ccd07aa57143cf4b73869a2dca666c719013a27e488b95fe86db099c134836d089244040bb4c8d8de22d2c38c8c11013a3cfc4d2876718ef038c605c3d51359295e132865514ae09246464a5784ca53943948727013a295c5db80e304c24e3437c96350caa1dbcb7d81ff010230fca36889f0446307443d84010cfe1e44324859718ed2f8e5f186bf1815295e52b826529ca1c9c3948261271a19543b7877b013a51b460e95830816171c6668cd507aa464c0718081113e04240bb4cd58f3e41441bb4ccd813a099452b86550ede0984a368c1d271a100433f87910812102cb7d957a94af099413094c314ae31ba664c7a9231a331639184d299871dd46494c9da37e02749e389c32da20bf43c997770cfd0c5e18b820307520fc263dc12506e531de80488cd0f061d443bb86cf16220a1c5554c75956231c630793d498df19549c6840129b131b61b783692c7605ba5a5c09d0e8e35443a44b1b850e2c6a5a3c8cd16961acc5a384c116d52e4e1ed87830eaa1dd41c18b9296ab0cc45aa4bb386f20974b684bab875e0f3486d8bab176531a688b853f0891319e220962700a605bc13a827904ba40c2632d4a302dd317e35986bf17d530461e99596970f10d460846b78d6e1acca8446b7967a1adc5c34c55813a223462a857a98b716d43a0888d18ab156c2ae8c1c98a710dc04385bb22a219642ad9064989f027434186870eca196432d87912a921602626ca4d013a09249298c8d027e48fa623c2f9258d310e3c98f6e987b02743b3834d24321a0a5a5cb4b119a13045b74c21983a54444fd840506924e8260ec24b047200da60dcf972936092c01b4c099c663022446c6830d0e1d944464b2f965e1a0a59bc655013a530c21e843529b62cda608c655087a2cda604d5492c413016306864497ff262491f4bfba5e61a1c8e092fc97f3169ca914bf5813a486491f867e97e7055c1e5837687830f045f3c15706ed2f6624d826927192f365fc8c050b3a2fea5b9c15506ea09a454dd5c302e92a5e0b98175010228aa54ad52f27fd2a0eaa3907e94bb508c1694a23a96e1d324d0c09d0d0e1a0421e923e93231dbc04e923f13f64eb2461d6431eaa2e14793486b8cb65522366c32f0891164e06780df04090996366859314ba1abc13246cd80961af452e86b719e6168c132886b0b2602743668ccd0be216e464493d52a82288c7e146cd94ba012c35e86b719e6168c2a7856b083a328a360d6cd22d239aa357c5390b8241c492391610a1e1444a56459384ca21ac52e86af0b261b0468e8d1f0d6e1dd4329804b19d232744c88bff16e6341c88f85530bea44ac9ff8bca8d831abc52e86c115361dd49c087828d831b042c986af04ca21ac52e89a10096230c2d08cf319ea194c5ff8cdf1922130483983af0d9a298e37c879c91871abca0f8a5d1185288e8748d2e9343297435b85ab11872784679486b813a20ae3758a628d83164c5ec86af180e09945ec8a5d18361adc0258a83183a2ffc607900309822fca2c9c6af04ca29743608d1d152a330c35b877500962a0c68f865319d24f3c84f854f16e6090457f89a12f021b3c37c868d0b261e6a360c6c10eea1abc9e187828d831abc5ec826514ba1cb43bd8c1b14462a6c666965d1186079c1208b0510561b04435886d109e18943158be701f20c14278852b2242525a415ccf30a9e20aa531c70d1c1920ae31584830ad51abe52e82650d5e1af40258a8314c6349454b864f1056331452e8265150634944c88bff19d62dd46848777193e154c895901f2a522f32415c6af14ba099435e804b1506349404e882b16ea090458089a1179a0a1caaa86f90f3a327c5c88e45249230f2541c6eb18a5298e1328a5d17b21abc35e804b15062ffc5fa8a6321022a32531c6bd00962ffc132808703ce41cc1f183af06061e743cf82770e3240cc5314bf598122fd460885f70aa6407c71f8c2097ff021c3b8809d0ab229c412d903f04e92a0e5ff8a5d04ca311c3578c430d7a012c6268a83214e2a32626c087013a31343b9834114a631543c990792656313c5684c5583ce2f9ca0193bc98a702743868f7717221d1a627ca4d06821dcc043815f027e0dcc01b8b91225e10342574c4d96a62d842a7930f168d311e3579081197243745464c438b4231062d38cb897ff2f6452e86af17fe169c4f08c0894c7021c2dd877102ee05e40aa814514c529c62dd926914e249da618d269174249dc2019548932316ec0a3899108624dea5f6d2691eda17bcb6c91f523ce05da5f4c5ed0f2d2f9e312965107bd2f860b784a902e52f66132809d17ab0cbca534bd39eda142c5d04ba7806a0a7a5d2c5b9040238e25d1c0d72d6e3db25d0c5590bde55ec08d85e897331e54abd4b9187aa0f4c29a4b8b8ee215643b54b818306404a5bec7930e9d2cde3b88e332a052cbe13484ae8a6b14d429e80e2964b0f4c0714b158f261d221e4c3c90796038a587c37106ea0f248e54a1181c65b6c5084acd8d521a94287963895935b542be4aa1a20614fc6de8e92953b) (ReplayFast.packedGroup 6 0x295e22f8616941716ec93b49e18a6a1d324d0d12f088d101e1248f3f0ece101a472c6f32bf1231e2f688c690fb2e8493446b78c160e443cf46799b8223946f884831bf1104eaeb8de708fe3eda1efc101284501f604e807c85530e94379826594ba0b3a110c5a30b5232da095cf130d49005e04e82650ede005c09586570dda46fcb09843d254e1daca4d8e328257005c132876f013a04ac21b8c530b76313c130938f049608e4567412b84ca313400b876f013a295c0958223049608e471982212c26196421a87910f261dac832931d1386165c2dc812d02d6057c5f58fb904c2539444f950506ee1e6418183af072217941548b1707be1afc50542a9963e1afc5944221849608e4719876f183a4a9c4f0412b802e09943b7809d189e10f421a92a702561bd433c876b1c66096c1108371079a580a095c09d002e09946278435087a4a9ca4d8681134255247198d1502aa0974b03812b07860f541e690b1055206746778155013a30c42098faf2eb90aa61328681002e26840aa9607079a313c21e809d293638cc21a92a72a9204ac1ea819d04ca005c59b8c4d14ae1a044d081552c0e345412e83cd2162313c21a809d2936552421e8e332c420f0c953812b02f60ebc2a086b7186202c42cb8beb15520f747dc8b9317563b5c7bf8e6f055221f2554cc5f17c6420460b4a578ede0274378960b191a584ca4d92a7132238cc4f0d54902aa1dac1b9812b0cf60f541e680d70339268e60885f1176e16e4791401784ca027400b86570dda47048df96ef2936092c32b876f13460d34aca876b006605541b994ef20ce33224d1c6ed0cae1dbc610401784ca313400b48c78eca182c9fb96b88da71ddc3ba8b608d6740441f94413abb609e21b6d64f2829005e52b8265013a0db45db86b3002e021c2e08c3d07a63b7c92390710866349200bc26506da005c359824b0446295c3b786b7082653848ed441394ae0db413286b3118e005c125809d13c2104c91f8155131209a4554441393c2099400b824506da1acc52b824b0da60f4c4638bb7013a19fc3c8841306de268c040816518e2038a4d1c2772e1e268c0bc441384ca1acc463823904962edc04e8aa9010209a407191890c1e1e6c965850d082626248204aa9934605d24f0c265002e0db43598a5729ba1ada463cc950eee1dd435f8c508da702743cf96d10c16463caa0825d06e25ddcae38413254d1ace5db809d0d073044493807d98d2038a00bc36d176e295c132876f013a323403e80870b82005c13a8c3d0eca196412e83cd06de454476f8dc717de05d433c9071164e33bc8d7908d05a901f61328c8d06da295c3b78b730d6e1d9432c8d1504ba5b441e183cd06de371c03e86790d0633bcb079627242a014c0ba82cd18da165c18181df07c627845f14683991a319a03ec26514ae32345b98d1504ba5b441b783cd0cb21d9c3b28bb7013a1a1c3c886f500fa48fc34186b3010205b40b580e30256183c322940523c51ace5db8265191a295c5b98d1504ba5b441b786870f221bd4341859704f25c3c6324683813a2fbc9ea80810c1e038a03ec265191a295c5b98d1504ba5b4434386f506de01f413c8bef2e1e165c632436d94ae09943b7836d010e1a0c1118245049608e44638b5317c20d340aa8373079a1acc20a867b2b861dac0ba854d0b2e4024466856b17622aa45ab970116411ace5f0834d02aa0dcc1ea89890066099452b836d0d06092c11c88c716a6021c59787650d6604ac0b78a2b0b26042c8ef46b384ca295c1b68683049608e44638245010e2f841a6898902aa0dcc1ea8b53165e192c01991510b2e0f34096811b1f72233464e8d09168e1b4c55786b316362aca684c76522a2165c68484af1a4b35b48c8879a9a13145ca0293030c4532765ae918b16a12cbe019876f2b8605bc1028593021611a45974be184ca295c1b68683049608e44638b53048a021c04e8c1d1ede48643c88c3d075e0f4c1ea83cd17c209dc1818335019e04343959247095e1e6c2cb94b90816185c2f4817b17252f8604e923f24321dbc1b78369081a2cbc8a2907f17c130f6b68879d04ba2fd6179827696a7027453683c3278e327448989892431231e04e86f1239a2fd40aa898906e6099c5c884488d070db40438a5704ca0274646932904ea097412d80170cb2231c0aa960707860f543418b5319de038c2c981770b2e09941b68c8d002e1d9452b8087265209d412e825b0cb2231c0aa960707860f543b783cd1b8e1a0c33c8b5319de342420a8c3c9a13081473f4c3d825a046c8d782d50f2a506c2b88fb9168e2d445ab887116812d4e20a808717de5c3c2cb8e7f025a3ee42b88b530d662d5a341d4990d05231e04e8f6f24321e4c37a89c30d070cd4067810d23bd005e043827504b630f412e93290ede0274b7786830ed610ec00b912f1e56561481b970f1cfd0db652b82650ef6171c6af836d118e088c5f5d0090d6d231e52b82650ef6171c6af836d16e619646ec85411a2a097468484d917d61bd433c96d10aae0dbc5f787b104d6392c4638e691f8d2fbe13c970f02ed2fae132809d0d0e583cb13805302f209e443981df060652a41f18beb0d662fba68ac09d131209d403e923e9a132dcc04e825d1a121e443c996d12d36270c1ea83cd06de066408d8a969a1309745b986590d0e583cb13805302ea))) (q (ReplayFast.packedGroup 6 0x4104aa54f2788423ec278bc64d0d2d159e2b885670ad537de2598df704f13c56179833482ff05fca508f151fba11d47eb417faee205fc7ed84771fa93c56240846f1fd93b8ebb182ce88433b8c2108cd09643021c2e0853916413bbe95f8eee990f3a7433b9477190d3bfeb168cda81b316e40a380d89dfb3a745214eefab463362210c41d0842329a771c41f0842322a76bc8e9050e250a746cff91d193b4e13684b481b303641b14ebb806617bc75bc4d12af53a9606e80cb06693a8ea3e856c9d3353e42ab827699a75ac466d8d3927f632c2654ce9d0cee32a4942842319a53a5e70289d3144216644f74e9181c63b7c22f84b29c57129c13b4dff996237fc69c8e038846336a6ffccdb1b5a346a6fbc50725b5373e08b8dce9beb21cc8b68df39bee37d42498487091a37ca46dd36f11b64edc71a4da19c1e36842398e2b1c1237fc0d28e909c031bac3a7413d822604f4af3495992a2256475d4dff9d4611cc7524df79bea37dc24484811c0137de6fb848f1fb937d66fa8dff090612147014dff9bfe122c7fa4e8d98fe30e428f8c6a9cff135caa091d29187230c9d24e779cee3742348cd932126039c737468f9cfe1a3c3488fbe9cff3d7c3468f6a87773fe46588cdb077634b273bcf5f08f23d8a735c6e30dca026484b4df59fbe3f6c2488df491874bdc4614e699e72393c1568f509c83057c1ba4e398ee6499c1a1959485730ae4a954679807600e470441f381de07ca19fc679067d38d646d93ae9bfb14143214df19fe23fa43658f8c8827104c6f84df98a82265a6f8cded1f9211e47de4c2f8bda30ba6f3c51b1961371e08585469b8b0bcc3954c5b886e316a5fecbfd0b3a301a6e0cbb70bda36a430596b91d86143426a8c2f006606626d4c3cd2d5133b62ac8ced080617a26d1d29b1e26540a03fc26100fd2b3613093590e262b32460c4f11181353e29c92469a6b088c9a54d2f882a13a24adc5ed12b5349e21b8d158d0a1d942bf4d09812e024c16a48eb8de6025c04988eb05a53406b678c670f393216a8f8c848e0316ac2d18cea844308843804cef889612b2126c249010e0d1c13c824d018e034c19a45bf8b7e1daa676c5592bc63db2667c77717dd32761119562990f334c643898b1889323629a874e97c311347c642a381ce0a8a557c34317c106460158190879717b4557437f87960dfa638c0ed256503e607c971498db039c92e460589e21812618c46b18612f4e07b8bd2977f03dc5df400581de0012538d2eb14e123ee33088fa9237075448d4c6985e25c3a263c4c728f12a060678a8098cf0e3c6fe490789da241a632c061240131861a6932c807b00f48644c5f89fa368a460c0f311810afe93382be989f03749f542a3808a0a8a626c1c32d2d310e04b8ed2943303d450c4c3f837a3a32302c1bd0c0930f627d8da8935357ec4d44c3189225caa60bc6ef2ec92f4e27791a4977f06f4b734bbb812259da5d1d4ff2cf52a0606a94fc94ff5d9c88e45a79502169c53f436784820d9a5d0c2d705aa0c5415246b79742135406f927b17a516fe3b486b71d6d1626897805d088d114606f8ba286cf11442df834104c20dd41b3920f02b649121b3c2610b7e005c52689890e264d643528acd0eca192c789808704ea088c2c483671c0a1dfc577c7770ce6277a2c4c1472c42305a1b3c0870b8214e4acf907108ba111c00e8247028616241b34ae58ed215742ad927506c9263e04590fa8b7f43844c7834104c20dc41e9801715de325457291c90b7e2eec3bf45bf868209841ba837103b22624ac180870b7e30f25ddcb57002e012c97d9353265d2bbeb7d834104c20dc41d7801715de40343bf87550eee2bcc5df92df1a012bbeb7d81471776426c9b94ae5802e29dc2dc8c61145926de0ae826e931f30c41308c3f131e0d041b883c3079a0ebc1ba801715ca2bbc111877f239e494c3a987770f2a04b40af815b02ba15b4324864304de26dc7944ae58096005c2d185a92b6e2b9497d8cb7061650dc240873c987f0d041308371079a0f0c1d783751862012c61f8c43002e2bbc3bf82230ea61ddc929812d02ba15b41378cb5060638d2621cc3100960d041308371079a0f0c61f83af028e494c1118aee9777051c9298237149a38cc5394aef802e55dc3bf87550eee2eec57792df19e930fe3bd8fff1abe168c2d58ced2b26051c5dc828724a6088c7fd4c3da4ea30fa618c34104c20dc4ac183c3010e29344c48a53184316fc01b439987a20e643cf4361a59e0d8260bc1470b76021c92c8aa90212227a602c0170f092fbe00b878097d701c413a49eb8bea4c5a1b0d38b006227aa1a3c249068e0d941b0813f18850d1e3b38345068e4864a9f4be3880a111a5f0c3a31cee4ae25d8c5c121c52c8ea35901295572d0c5918aab06164c225a8d58b16a2169ca1c4bab840205e229dc5330a760f1c9d986112c663b7a5c9c3a906424c525b9c5050a0e1e6a5abcccf0b3a33da5a9c43729312d1e0bc811902ed2cde21b9520965f38cc51bc5bb0afa16ec51b95489653169ca444b21896612d422e8446963f52ec1394b1b804208d4b20424d875609320c8c3a50066007ca069223052206440714b1786a20f440c8839e959f158430a81930bd52ace9e79452955f07ec6024aa9810e051c2dd817902ea07341024a5d828e4b021dcc3a10771) (q (ReplayFast.packedGroup 6 0x1e544fd80b101a643841b385670a96496454b909b1389152e0438a4d0db641e43ca879324a608dc1a095f101a643843b9854b04ce2cb40b791f502aa0dbc4e2895f11692cb684d81630b263f1caa595d9095e042c515454b846e29341a0898906e227142a583d50f32026476146dba5a61b6a33bd5f100d6036483c879324a608dc1118b2d0f0e1dcc10f8a4d00d60d0406983bb0b2e3a5c54b8fc687770eec33b8d231a2617dc67c4b2d8ee657c410f907906be01ac06c879324a608dc52680b10682034c94583630b822a5c7e38aa993a628f44d88a312ca629121b1c43f0096232421083651d7e3c440d38e7c81b341e43ca8a4d0682036452e8b571715036606c90790f2a494c11b8a4d068243843b98fbf06c6031c5544677994e34e498b8d228acf307c5fb8c0d1832557460043bb9bfe0eec2db8936877719dc2b397231dfd0d9e21f804b1abe171c2a083ba86cb2a445429147153d0d8eaf8877306ca0d8c11b82470f261e541b38b2d16af1d9433184430b012bbe37386e10e4a4b1a572ca43116a250c47489b11fe6281a568c44d1be12a0e6648403231927ee123912d088e00bc4e249c19dbe021425649b78cea4afc3268d3a92f75b3446d48a3a03642643ce46e98c4a3282371c7372a6e39921b3c29f20ce25ea1afc19d03aa075c3cf40d38482034a1a3cc1700aa3dea110c6ef1dc61b9c37180231989034e069822100d60d9a110c0d327d21e4c81280d30492494c09693e90f26005c8708415028e088402e960e844309341a386af1c0a1dfc2b893570eee32e2069c0d304420d9c38586eb1bca4e5a110c2210dd20d0406990e1149a051c83c92530f2a08dc7aa802f018e0d7c2cb858308861abc554435f84421ba41a0814724a608dc83c8795149a3d5411180170efe1d4457742219146088c374801706be088400b8223136d0d7e00b88a304460d040698773138226dc2cb8e0506be021c56849c1848e2c824dbc77f0ea21ddc3ba867319e5265e2868ec2928f12c446d804a91470d0492988a312670dd40ae82749147494c09f8a4d06821ba43b990e101a6473c3c989a50b1230443bd825b1e56251c02588a3176e3704493893301c5228e4d295cf04d6228a4a3c7730682494c09f8a4d1e56162404384b1002e165c3bf87530eee1dd47db4933805e199c7d648a38b8e265c4518a830f3a0dbc0bb48a39d2a09e22a5ce6b012e425c2a580368dd338fc06944058e1a3a847064311ad321e6a069c77306820c447e18311180a165c00b8341149a41bc0a3907906ca1e4c3ca8223046e160c2be84050aba2b948208e5b01a6165c2be8765012e1b9c39592690a9a1e6c2fa86e91266228c9af89f68dd3165c893431186225bfc1b3435f846e29341b0803706be055499d4311980a165c5268a97128e30142cb8a9706821ba43b989fb136e00b40178667062126de4fd8a4d06820f4c3748c050b2e43844e08035046e096c1b0925306ea0dc43ca89b702b6076419a810d019e192430b80c893831ba48708c050b2e2a5c526834107a6005c3b98037225e10345ab82231c6a0dd41b889c103b22e8c110cc8704412e8e76f84aa96af1dcc1a08c050b2e2a5c5268037081a44bc37490e107a6005c8e787952da20f544e093d50c1e2ac4071804b0102236a54bc341027e3f6c1b243d387a609741b849fba1c21ba46028597002e1dec7288ab3179a357c80695890616021c52683410ee654dc39e86f90a2e32a41119253239e1e543cd86131e96552cb4d84ad17c61daa374c6e924ce410c12392b9046e30143b98341002e0e8c1e694d511e60dcc08d8e611746103471a49c5846e561475b927493831dec2cb8bcd1abe4034ac4808706164f3425646e9a1c23014526877b152e3f5411b8bfd027e088c00b83410ee61ba401789c50ac61dac325867316ae270496a89de8dd33cac2cb80171f8e00dc4fd90970f224da471a837120ce1ba437c879927aa2f3480695372b1138d62cb82691c6a12c40254bfd8446165c00b83410ee641e43c98fdb1f8e025c04c8e6b0dce1be4325867317fa2d5ca9b88dc9fb705544c4826902e93f56526834121c21dcc92991cf027e1e4c7ea8fd7a12e3f1c3b58035206d3f5600b80970132031c0698e6b0dce0cd437c864b136e09544e287750d3127164e2859d13c526de4db83749f8f425c01b93690dc21b9c392829e952f29342cb834121c21dcc36d8d5f1d2e3d0411b89cf2b0a04fc0aa8a9722493d060438a4d068243843b99253239e04fc3c990972b2a00d412d826f1e82033c0868469088e12b27e1c3670cba1dac0a3907915ca1e4c8d34f5595ca566cb69906b1ea93efe719959b13f60554892837307aa06727dcc7770eea33ca7d7d2eb1f5d251e82183a324ce0d043b989468db71b6c7284fb7a4a604b42b68cb89ca35aa45db860b2d7217b41e9921f1d851b6e1a08773176e182cb5c8e8b0db617b476195950f4e08dcb0240d981b229dc0a38793012e02647289620843f1c3410f879a8a43198c38e840d0d451466290851921293ec6a4e887c9f1b52947c68fe49f5f425c5c54f8d81ba0a847c64f8f813e0aca7c6c39703aa0e727c3c50326b50eee1dd84211fb5114622895a496432c843574f7fa5965b343a34f558ee627ec1b24f41abea0cd247bcbd7050e2c1a228d4bd24be114447b4f2b881a) (ReplayFast.packedGroup 6 0x5240bc43ef878630142cb83f1019201ac1f88c050b2e08041f7879521c62a5c2528a5717550fc69e383c323822aa43bd8c0507862b946af859714e61bd41d482d7149a0fc2539c77b238230141e18a6d15ca357c9a7859714e60fcc35b903295cb47049e383c315521c7a55bc43d006d1ade43e926924ee100c35b4aa985e60cbcaa8826115512abeae196ea955331bca614a9787de1e4c3434a7787864f1c179832f2aa129561a58a5494e70edc947855714bb36dc137431787864f1c5368bb7062e19da52dc135245d295e5a388f894a7472438e96192d724dc2526d3f322aa34524fdcb5b030629424e7c275111237da4e2cb390b562dd2446c4370b6a22324c4c9890b5654324dbc1f703fa1d2a4d6c79505ad268660b80591ef526265ae85a3166925ee0eb80e292bf07e40ff8f4687731bb4bb3876f24fe32241d68cc9053a3022152cee3235e0334152431f863e4e1214dc29b077124de645809f15d124ce3d4825f053e03849b8433f867e12bc025492399f2344c69b88f7a23e329a454d23f2b29225e3ca85b91d251626389858890271c743d4474baece19da392c71328511b8e1ea8b2482b30f540ac83788db7037c26a43118cc61c3418891bc8d57443440996ae870f19741c34685912e066a33bc7250e46038a32fc28725be4d0c36743758e3a24fc3ce837522c516263cd879d0d46077452b4563a5ba43da1e2c3c52c65152e13d8521896e4632256c6f3019a0c6417b826486eb1c7432e845f0a164c1c3554241848232821b3d3bb19a10d8657a809f192d096e9788cc6849b348c54f81e7183d092608685428483166464b423795322a142cc8a90825738ccb1040d39996108c650406b80d6034c1a183a324ce1dcc5cb8aaf263e4ae401a865f0a4238e47c640d38f0e01ac069834104c20dd4b518a4d131208dc56687132b06021c52d96ff04ea04ac1118efd146108de1a084ad01a60904124806b04c226245268773049a04b412d823706c2248a12dc34100d60984499424d80d609844c48a4d06825a8c8709253046e0934ac18087184109360698366849301ac2ac92eb14e5090606984ad00d60d041308c0b131216242a58241025a096c1b08249049a29cc6af95830ac5152e566935914d6185a120d253046e1dcc035826106820dd41b889890b12152cb518a4d048212b40698ae506ce560c01b4589949a0d04120806b01a61dcc0a3907924a61e4c3ca82371f7e469c57244ad80d612b42b3d6b90e3a3702256c24100d60d043b9826106ea0dc425689890a962934069826115ca368c789856308161a9a2a5c65d0e3a464c355840b0ac512b62f8806b06825a8c0698a770b72051c04e8a310b063af492944518dde197449f976f2c31101e3569536849b3a8c12643bb86621d2a1b2c5f71a450d864f789d31d2e41f212dca8515224a2454c424d997e3304b1f8cca84932ed45e0928917a1091e8ee87a0827f56e4593406b80d60d0c94083a329e601ac1249043048e499c1a192b90ee604fc4e7424980d60e8c487421f889a3c5a0a1ccbf19ae113462440c9886e2232058c421272101ae3c382410162051c069806b027e050c87087730192093410f80870682294c79582490b1212c4257859702be145c1b98b91116a25bc9de8a208493034c12493e9080e3cfc3ca80952d362b9210fc0d31abe171c10f804b087e3c9a126c0c901625bcc03580d306820f4c6e08ae5124d087e12486f12c1d0326069806b21c202c40a3813f028604b4064821f049a159c669836507761ab437186fb19b232bc681955d1a55087e1a080d30ee60d9c8ed824927d21e4c10f868515ca48fa10fc7932b5a1a1404a923e819302c4b79806b028e050c06990e10ee60d041e98dc1176e2adc57280c9049a021c2e083631dbe16242568795081a0d82064c341027e051c0a180d30ee6476c064824927d248fc66e406b84821e1c0588143043e1b6c71f806b068204fc0a3814301a61dcc1b38aa9212e273caca8f4104b639021ddccff19ae32b4aae8d2886cb33e466892891a45087e058814701a65bcc09f81430ee62adc035834107a6087c2c480c9010e2aa484b8fd70ed61e443c9903708160d8c8e782230776165c25840c98096108406440d99c0632c2064c8c91cfa0d9478881a51e6a05a40b3897b1be502c606987732be203641a083d32c0629349299261016211443c38dc1044603242a58b3b2a9619dc47b8eef082a24dc454864d12be027433948f7810e165c74b895f164d19de6538a9f160e19dca12454b8a9626dc49b85b71a7e32c47228cda8a9734dc69c8d330cee542a064c04b1f76357c8cb84211dde152a058d0790f2a1e4c92982370682498452683d301b257c4069877311ee02c43c38ae5019254b4aa5895f134222a24afcb91135a14d2488c183122103261a083d320f21e5405880d301b257c43c38ae506c62934929823711ee088c93090e10776165c92c8593206603221b1c5c118e902c606c8341149a494c11b90790f2a23dc1af82232be202c4930960307a6034c3b98fbb232e1e1c0258ae506c610842a589271abe3bba493cbb7124e445c071853f2d7523de93095f101a652cc5728f548cef23dc69b454b9a6e2f5c5838cf91a660a1c2268f8488a329742ac85ef08a2035a06cce3f0f0e293433b86db24a657c403580d920f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c12a8221079e19cc00b8ce91516079c83983e3075e1e047dc908b005233da339c017180e249460a466d8f6e01e21e7c66d002e52d400b8221042e33d43c08751079d19b610b8221002e19b4a5a801713be2d7c9178301025a04d465b85b9267207fc2f891070b064f5466f86490a9a10542fa85cf0a2e069c274466d802e52d454542a5854a2e822dfc3d5222d0ee61b180cd06032edc33b879b0f3a183c592422180d6095411085bf133e005c10b877b0f021e143bb83b9191e26642d5807f060116fe11085bf0be2005c336878518662b14917466d802e52d45a145bf80d6088400b8c330b7e19b491781350f021ddc640466d9682429c5a145bf949e29eca68922e88a348e41dbd4571229088603583b704420f341a4801704aa085c3bd8c33082a107c1808451245e04b406b97390d2e19b4339938502f64aa4840801718661054917812d01ae1e043c2899f0ea6165c2df90130afe40546704673802e5be4339466d802e5be41e683490cda1e044cf93850ea61ddc4ea94df0b7d1a5e1db80171866105412a82170ef6107c1808451245e04b4b9c96f904420d1c3368673a102267cb7d8af08cdb52d45764451802e08841e683490f024f2c36943b78442005cb7d8a56844311441db8221002e095410b877b245e30cc0968415083e035c1808781133e1d4c3bb85bf0cda19cc5c089d700fe3382339ca8d113a01fa336c92b00fe2ef22dfccfb13ca01fa228c0172696088461984230cda179c3c087850eee32ec1e78a731c0a01fa1e7c7530c3237044ea84c12b190ede1108017119a0edc00b93510f021e1420a87530eee165c93b8b1116b627ec80943b7876e4d421bac7710ab2231c2df4221879e19cc00b8255042e1dec619922f082a107c09683010d2e035cb9c8451133e1e043c287770b2e160c2bf87950eca0dd41108a8d19c209ec9be4451802e1dc4917812d186610543c08785133e1ddc2cb857f0ed211445de469784aa085c3bd830114e6221c03f43cf802e0f3c61987810f0a10542cb92770dba1b4a339c255002e085c33986970ef630cc9178415083e04b418080d72e720dd46104697802e5be461984230bce233c03f8a568ce7005c3c096ff0da50f3e61983b78f02108c3bb8b4e8643172481543118622532212ec3cf0f41095612a83c5042e0c845a4801704c20f0c9e38a6d0782297437c8303065a1ce451680e284ab229c10b8321245a0edc33986970b42085c91693c70df24ac4536934f0786005c596877504aa0c0c39c8cf684ab1be452e83f31e7a095412e800f122607f434c8e5d2d811a5e9e386f925620f0c00b8d21141a2bfc68e8bcb0e720c0c6ef968b07e6312c68f4673865e4ca4a53804b0b5628321dbd3c70df2005c1db877f0eea2cb21dbd34f0bea0f0c19794a707e64e8c5064377813e13047434321914e085c3bd8c050b2e0c844c1826107864d3c536837703b6561c6af8fb10c2d0c861908017180a229c1db86970b4223643398ad7045a3222339d3c70df219cc1168f7915e519ce7bc86730c9a33f246ccc050d2e16841db806b278e1be45a18f7916c91a5e10b83b7180a229c34b88d915b2228464f48d9914e30141db82170d2e4ac42cb96f91602236455d877513860ce494392d126821e542a6924b15cd1a5e2cb806b16f22dd45a287750c9a4f1c37c931b00964d0439b8087082a145c67786969263060c0d848a18c9a563a1dbcc05114e085c19793292526012c2d585a9294e2364450899d1262387c4f992eb13790c8619083a9190e502413c82711e7a3dc416683b705e93226339864d0771321e1d483210dde502263ac3212651305e1169308915b08b404f8e46914f005cb438c1717260804a7b83c3269e2edc305835f278e29b438f8acb0df20c0c18d941d01c622b45d28bfd114e278e00b89e29277320c49d48ad805600740a489710e7222b2610d6f9133e1e043bb8af0982f0cbc1e1871e97fb021c5fdc1070a89179e33485e697c7156475d4bcd8b82353a5d9c21d1a0129562f78cec82b30d340ac46618cc229525d1c08d1ab1284604a8a108553032c1544b978dea2fea5c5c06b22b928a607b8a28920f0fec48344958dd612525abc34b2a7100f6245803c96730ea47c489c2965b34746988f7919451a16aa7879e868f0a6460b89a1068e007c01180d7165a1d9c3429250965b3ad4b6584d295cb0e3c95e45e7883e012a1f7c0950132179a10bc2172c6a0fbc10b95251dd20984a728275020a3c52541c0ed21c929de6fe8648842f301410b859714ee005c06487810eee1dd467585ab18a1085e10b8dc1176e2a0c4c6801715ca1e043bb8cc295cb1e043a987770eea23445468bbd170233ea541cbb714ee17c46028597002e304479189e38f0227163bb877513c526361a483cd0f3a2eccb68815505f259221dccc930b42327a14ec9e50b46263210bca7707de01ac00b876f0ef65d9c7138657087a10dc21a92a70ed62e2c2ae85731c662a0c14e8297042e067c9e283b90f0a3ff41b883af07ba27143c081df0eee1dd47728a8c938b48bc3c0877513890a9602a82a4955317bc0cb8cec952f153c8954a7780d629ce00b8a578f021ddc3ba8b61151a296c65c49cf804a23e48a843f18b2e03221f7c3ef07e24704602859714ae54944e74a5787e2470453b9328939f021c4e794e4949b) (q (ReplayFast.packedGroup 6 0x1c2c4608aa10e5a18644789145112200ac4fc48f19c1225647638ecb1b6a33a46168c35098a237a460c8730e16191c320828d0052324c3c8831d07c217b4bce872d0c322f3c02f8fa3088238242008679002e3b047658db519d213bc46f46799c123b347648db31d8a3f9c33c973690e719043c8831d051a00a41f0979d10e6017c6fa48738c821e44146802907c237ca385c31d2f3a1c2c4788979026a2252385d79d063a0a3401482230c8e1c2c34180171d3a42ea146c78905191c2e385895f11991c2e385895f18891c2e09a895f14e90f86136874e851b0c7432085ed2f3a0a3433480b110e60f8453e8c9b23ee322a1f0c8732f3a0c74146866901620f84111864711821c2c09a8e45116a257c52b48c18e164d54a34470b98924afc4c58cd90e16335a439c28d0c8217b4bce8b71169a2d644398f30851b0f8432381df051a2e0c52c8b4d10e64d741228ab490e72d34bce8b59063a2cfc20e86410bda2dc42a88a59123e191c4af88cd09822c8a146d79d063a191c14688c1112221cc09a8a7d083a29e2460cf9307c10a361f086410bda5e741468cc1152622b609a8f92851b5e741f0864703be1be47c982011122259c43981350aa229f445a895f14ae130480983e307ba1b4414684e690e707fc4e989f887c30c7432085ed0f225e7437c83e10f124704a90960f0d023e5c8ab887287c31e243208647115a0c94891831d2f3a10fc2f683e10a2240ac5908891222d22b66de864090e7014c32588731872318c9778c7c87c305fca908b3f18e630e453c8ad3016222b218ec6410c8e07fc44888c100521e44bce81df150e452c3c4831d20e2144407188b51362247c4e983e111d12c8600e802b116a26c448f89d3029204d44ac48c19122338402f8cdd22060b0c179979d0e5a09b459090710a22038c03e802b228a37b47e58fcd1f924b144604ce9807201046da4ce19da633763208791229501be0d38115011a019c27e82e1018a1fd4037818a84fb1f1c27b809101d221d406281eb044a09f4a9982b099a70fec26f90b32af2028a1dfc505077d229e4538b82951b023c8db420988962a34135826d0d1e3d247b482091f9d2a366f7868d1bd9277e397852a936f1bb4bb38cc5278e2a344db89de9993172c6264cc587863312663c1a51ce933169588d9b11e601ac04a802d012e0074049809d2ece094c64195e91175330e6418942996f4ea473a4ca99f8a137473a4ca3945a2ad263fd1bf18a9314610b804a967b2cf4628878718fe327e0148c6f8446315e803878098a31e1c00b8c7e934326847134b3d80d62cf2206c40d18a21e1c62b8b9b8eea2fba206c04b00d61032598c3a529a5103659886550ede0984b0a86a718de1034a618349044643545cd4ae18cd2012a563c3cd0f39169e2c385911dc111e623c968484bb17c4305855924ee256c5638e930c8248f4570840303f2038ca02867704b9093e7cd8fa91f0239c4796977f1e1908f6127823d006d08de2d38236848309046454a7fa5921d22412c6f1193e2094386850b237e1d1c3a493710c2a29fa64fd48709aa54bca4a4c9381fa508a648cc91275a196432b9405095d32469f686572759323e033809109ea43425eccbd92689322691788cc990f088c6404c8580be10dc62a4c81802e4d2a63dd37523b21d1a5e5cbcb08e2122c6e54c55842201ac12948d991b25752625d44b056130ce603959d0e293086270902f1c5130560758f74980f13b426d90ee980b11b493c4bf990861c5244cc7e3106e164427d88991da92f9e01f80750fa203bc78f4be1881a34923becdf30efa236a1c3c71d070d2f2e799847f1b912ef63a18d5097634da42694b75819a46d22bfce330afd2d268c792cb0f352d161a6906c8fa7144c3e94b419ebe13ec7b34b2d81aa00bc234809d012e28f44f7899516522f82568c0d5005e11a404e8099012e290c51e89ef15a22652594ced714852c963b2904b1c652c0613d950a931b2edc6d4898c95ff31ec3b549279822249a579c5f10b72302471984350af52bc6bca8fe52c411a0e5db868295db00948a84ae798f22c2469e8cad06161474adf9291082a315256cc7b1283a50c413c49d9882a088c713486b8de22764776961310d5197e19c865e95972b2c9e04ad7a94a1e542f44acb84c231ba359cc11065e0f0c9a786b308912b163bb8b5e951b29b49a783c3151a279255dc7770eea33aa546d03303b65824b444a8b86920f341e996d094f72edc4e182010f2a25d45d84a7382f629761d294d494af2a9409a8cd8949f335c09a8aa2945b2ba409a8a4a941b0ea44e149f38306436a4efd3c70786277c565867693cb29b430b934e93bf18549a74235869608d210fc6b1043d275e29c8ea925f223ba4eacf770dd62e4491948a7971e1ab45c443c184c20f049e383c3114e261a4ded05505a526765bd89f516b126667468d2d1bce31fa4c1c349079a48e211ac2352d55249663c8d291a2e32b47828cfe922b2fe464248f3878629b45db8a690e3d23660d190ea918f016c12948a783fa2b2a44ed73f11790b161628028910f025c04982d28e031c047b947a1807220723bfc3d517cd1b761e688f284b72ca412d46978a1e14443d0467384f65c1a228c337044611421e7c843229109568b596a0844334d4014c217044200a400b94b5192100a60358017296a) (ReplayFast.packedGroup 6 0x3f47ab8a731ba23c744478f6314760394030884f10961ee461f800300e91f5e51d888f14e63d8a006c88f1ec63d9c2788a3b01ca033c045800d1da2018c0e3886f0fae212c433852909c213747ae8f6120561724300858b14eb485c7b2400d911e3d8c7b384f11476039406780cd018e003478e81031ad637447ab803900ea1efc42a8a7393923da2042cdd10072223c7b184f114765cda006c08b111e3d8c7b384f1147603345398843187e0184000800d1ba204147ab80851ec2137454184cb054e0abc15586c91e7248d47a8408580c23744042903c94e728ec4478f6301ca1ed4425852909c213747ae8f61207a126cb618dd09477223c7b180cf08d628ec7b2848108ea3d748b78f5e94ab3abc527c8f11ec128ee4478f63019e28ec7b48483242e3d7251ec1a9215a21e251dc88f1ec63d7c506c4771ed127663e781b91353059476849799ba23d7c4afc47f1ed125662458f68924b124c7b448f1834a3be408d8e1a91cf1bdc77c48d9922e23f415382ab1e7237ec7a8488f820e043413b4873837a06ec7b387991eb51d2ea9a8dd08cf3091410b4375a0322e3a112c74b0e5506ce0dd886e825304a4611822517b62a8c0d9825d19ae19e469481e700d60dd45c446798cf206cc44786f50ede2a8c12e8cd7044a2f6c1d28a4f17d232b468b88731a7629cca8d488f84ba335c699806b1712293c81c89fc86eb41cc0d683af02f64e1a12ec771044a2f6c0d983a504ba17c49f2894916da34ec1ba8d3284bb09744478d3c84bb34a412e8d17036608945ed8cad186e34ec26093d0911f32b40948c23154634a40f3825d1a2e147caea8cfe84bb06cc0948c23154608945ed8a3d0bde223c2cb926924ee09740968d291c8605eca138a54911f32b40d9822517b61dc42f794b11a7a2a8c0948c23111e53042dc8d28911f06cc1128bdb0ee217bca588d3d195a04a46118aa3147a0974a608d2883672c2455181b319ae01ac5c48a4f288634cc1128bdb111e27f4780841504465484545488f95462c240d98cd700d62e2452794431a6621ce4fe89d91e0106ce5848129184621cc1858d3d111e34ccb0586f129361bc4b09812918462a8c51e8cad10d6302404f8c791a52146c0f381b2911f04a46118b0910e60c2c184830500d62e245518a3b114a56cc8ff835506b61d640968675082a035c67f8d17111a34a480188d921d613b424184db02fa43fa446c5f12db921ce0358b090252308c5518a3d195a4c2411195b31a660f8c0ef81e71a5217c42dc8665111a5ad43218ae70de22a2481d41b3a52210540d945a7896e21c21bac64f2ae5089655185a71a7601ac5c48339195a0d5c0968a4f044a34a41ba96211a2e14662a68b80844b01ac5c483390b4e32b40948c23044a34f41ab8a4f15460dec0f3888f2ab6345c2cb86b6844b32b45518225054e04a46118a3b114a1cb44398d2903ce41cca2783af07620ecc3cf85f50a32189a460c51f0c970ebc3cf879d0bea1be431383d90e75169e55185a7075e01ac5c483390252308c51e90731a520c047c58cd703fe16e44ad89f31a2d169e2d3806b17120ce4551923702f6060c68b8f8b06ae335c09681a70bde156406b85e9082a12dc2738cac8b4f04a4611864b1546169c8398d288b4f5aa43cf8cff0b4e345a325c27b06fa04a4611822500d62e24551864b1a524354a27822306064f8a447c1291846079c8428cad0a3e236467f464b911e1e7c68b88e719fd08960358b89044a34ccad990d4844b08943258a3d0d0508963258b0900d62e240948c2306f634f418592bb21aa0ebc4478223044a345c72b8cff0f3a154c3cf86f90a2617d439d90010b9e03dc276837d238242844518dc512263d3a325cb0900d62e240948c231a5232b486a82230c9634f495d851f075e224653194c68c9701ac5c491c11e7e34ec325865e911f0ebcb54487390e60ebc3cf8cff0de622441d293e519ae32b42a7888f0e1a34ec2fa860b203e345a448c88f10e60ebc5ed96a90e1a345c69d8cff0aa632b45c08aa2911f4c84439c6f31ba6223c439879927fd223e4478cd7154619e49bc8bda911f1bcc3b885f124762f6c0358891171121ce379887319ae1dc42f8923b1182223c5c448c197b6224655190db02f6060cb0f8d1690e72a1c63c8aa300d62e249bc8bdb1aea0e9409a86f317d2345c656841d23dd1c2eaa7924e8c534c5c2cb89a8836706cc09680d71a2e33fc2fb859f0c51169e2fa9630825304a49588bdb00d6415c5c44129a5622f6c0358b890b4e2c24385887304022a8c0968a4f287a58843d8812890e734f46568339154634a428f835721aa4a440968a4f045a105469980d718a62492094c1291dc91c2e2d38b0925622f6c0358b89067228f41aa822d0d6634ca290c27b0a42174a1bcc2f518222ecc536934f21ee228c1bc81db04225a0482a94328d9f4074367467980d62e222d3ca3d14190f860779166863b01ac146c8c110e61c2c3238641051a00a46498791063a0f842f6979d0c3243cc550874f11e22564448895f01c6144400b86791fee3fbc0ad85a70819257e015809d228a3b3a4acc50d26c2134c9d6803500463a6a478c6410bda191c47880990a1a257c26b48f1851a005c32087910e9e230414680290c8e23c48df8f4312bd23c6323979d0c8217b418e828d0f2200a41f08c9310e6))) (q (ReplayFast.packedGroup 6 0x1c547b043cfaf263d420f8cdd1034328ec863406f80d60522004cdd10072022c51d80e52125000e34e83cf018e033c00180cd03e23c748d58f57001237440378f651476223c7b19535122e1efc15382af0556215479c8f51220a48d47b586df034213b47b043cf818e033c00180cd03e23c748d58f570012374451d888f1ec613742708f611eba497c36483cf1ed613cc17087332a6a1ed44348706879f000c4478f6309ba3d84bb68d6926c21daa0f8c0091ba200e40378f65000628ec4478f630c42569c3db87bb0f7e1f0c4008855273e3be40f88f5d079e13744a743cf9476223c7b180e501961b6405185291d5e13b452741f1801237440378f65007228ecad387bf10aa1edc3e1888f1ec6188400180cb09c222fc60386d914a906364788eae801301bc7b280031476223c7b180e5019603ec0818e4f1e3a18840048f5d09c206340d481a51d5e3be44788fe51ec2172427683cf0e29063607d8e4f111e3d8c0048f5d09c201bc7b281031e3a18840828f571476039445f87cb10aa2a1c298400980125dcc7af400981f6393c04581031e3a04147ab806f1eca000c4478f6301ca06347ae800909ba3d842018f071c2a172477c81a5036e07c48e3818b1d5e045c4a241f189de019c31087f90fea1fbc42a80c50ff624a418381f08013223c7b184ef02063c7407d8e4f00de3d940018a3b17a6213c42690cd108a1f0c36c8eaf117a002422989df8b1a25160ae8ed0917b03ec72781031e3a1b6475780e50196028c4a28709834a17242edcfe51df106360818f1d01f6393c4478f6309c22f4c42790cd106259c4b3296ad1da101be001888f1ec603942ed8f5f00ce13bc3848e4f031a04147ab806f1eba138445e8f5b1ed21cd4602884f219a38a43cc868e917b040c78e81051eae022c51d888f1ec6039416f81bb150e43fa037c18d02063c740828f570e12393c045888f1ec6176c7af84ef00ce000c07280cf00a6129c45e84dd1ec2100c7838e150882172477c8577036e3abc8e3806f0fea3dac0628bb32bd922f60c681051eae1c24727888f1ec6176c7af84ef1476039445e8f3911fa1f2c42a8a870a5522f60c684a7020a3d5c51d888f1ec6012c33e8f690e6a1d3c59e418d8e12393c4478f630bb63d7c2778003019e03340638dd1021e3c748d58f5703421c246e88e4f14762a8c00187091c9e223c7b184dd1ec213847ae925f018e033c06685db1ebe043c78e91ab1eae28ec427818d0a3e38047158b3c831b223c7b185db1ebe13bc51d8a72821f393c6e88039111e3d8c2778597147603940ef8b23021e1f143f987ff108e213c18195350f6a22f47ae818d0a524e7c26e89bf9df2253e7848f60831b022c4478f6309de019c072861920a617244a284dd1ec2177c77c81a5036e07ac0c6964d10dd251607280cb0db2028c6dc8a54917b54d43db87b30f6a20dc01c84e114821b6483e88bc8e1328ec07d80fd1ba23c74863888f1ec6000c2ed80fd1e3a03fc7ab87b50f7a21a441089451ed20c4c7ad87991ed61a3c384494581fe3d5c4478a871ec5246e1d783d914320fcc4a245db8bb61a7648d8e4e8bb7000c7b488b71eba28ec4478f6301ca13842ed8f57020a374457387d70d3a3daa3ebc4f313bd1a76001879906e1176e00188b71eba223c7b184e1013635a40678f6906061cd48a984a11ba2043c0d086352066253c2798f611ed652e42ed869c834328ec4478f6301ca3da4a9a87352555000e001888f1ec63d9c30f8f1d0206042413b40039ece000c7af891b1c9e068478e81030e9602147b0474b8206374401c874b111e3d8c2788a3b137e04247ab81031ba2223c7b184f11476033c2708bb31eba3d4420184d50d921f5c55188148faf0aac16d8067051e4a641038f392a222a8c60a81c3038e3be40908ed08343022c033888f1ec613c451d80e5037a068451490d1164637440828a871ead06863a5888f1ec613c451d8b091ba204147ab82df05b63d6c7a887d7109e213486688450f862a2c7b083fd09ba59bc85984c90b223be42e48ed107260682545c88f1ec6039406686df176623f479c8211246a384c15383931516029a5d9c4e12bfa100c7ae4b09837a223c7b184f1147603940678b23109e218c29484dd09c23d845d98f5c8e97223c7b184f1147603947b58b091eae04146e8874b1ec213742948ae79646213a3a5cf6b16123d5c0828dd102123c740338a3b111e3d8c3a58bdb15ce1faa5edcb091eae042478e81bd020a37444478f6309e228ec07280cf0dfe30847ae8b2310c62ece3018b898b924dc2591ca3b15451d2e78e808b111e3d8c51d8c3f0f6a1d2a584c08b00ce223c7b18a3b05c21ccc07c8a29109e3c743dc81030e952a1e39a8f68923703fc07d827680073d9c001891b1ec210245438e4f01fe2c22543cf670006246c7b08409150e37440828b099eae0b8416d8f6b2bfa3d42573c84f15471ee4a9a4a8792363d84060888f1ec613c454387b510be40ac2e486029517069477c4a87947654d248dc88f1ec613c451d8867109e21343dc884512363d5c07f81050e96393a48dca3b111e3d8c16f82db1eb63d445438e4f12363d74a9a97731ba1246e38a85c90b96246c77c4a87947603ec03d8dd090cf28ec4478f6301ca14a426e8e4f01fe29cc7ab4003911e3d8c7b384f11476003472780fb01fe) (q (ReplayFast.packedGroup 6 0x3be210ec47d0b1a084e888953483e336bc768418d82b63c7486c904f1ecd048e23d8f68823b1634206410f85f23d42084c2c304e903f61748dba81f7221413b40c1813a3da2053c2f30a1a44a2047c0ed1156028a042c4831ed102060b18ed0808713cc2788f6b268e3d9a006c4e124ad00267b58e2f1ec1000e26e852880031a740408f6700063c744478f630c3e13c451d80e501160034294884d109621443e1880100122efc0518001008600e461f8f391ba209b47ab8305014d00260428eaf00063c7400480cb034a176a006c88f1ec613840068f5c810b223c7b180811ece000c78e861f09e228ec0728041035207c47ae800d2afa028a006c009111e3d8c06784dd011d000e0408f670006033c06580cd20aa04247278f57001a3abc04287f301820a9c15583cf1ea23be40e1821d053e069c08a915e818302143e280cb019a033c82a8e4f02063744004888f1ec647941da8f5d011f4dc47b040858196033406790551c9e040c5918dd0801b00240408f671fc63be40e18003001a084c06580cd019e4154727808b0206374401c81091eae223c7b180811ece13c451d95350d221edc16f82e105b61f0c7ad8f6b1ea2319c1c7829f0dbe0a9c1da8f60801b032c06680cf20aa393c04581031ba200e40848f57111e3d8c0408f6709e228ec0728f392a6a1a4415787b705c20b6c3e18f6b1ea20ed40528bb31ec100262e48009001a3be40428e4f034a069c78e8eaf02060424047805b04dd023e00185c90012003477c80851c9e069c757811d01023db403740858102000c3b485c9001a17943ca87911eda17ac77c8009018e03f478e81a31d5e047402a96f312160d741a192cf068a1344152400d911e3d8c0408f6709e2000c0658127072206647ad839503923d440068e4f01f603fc07e8dd11eae3c74aa2861f07b220040f9400d80060e447ad8127019606641ca8f5101023d9c0e4888f1ec613c4072800d1eae04146e880611646285a006c003024e032c0cc83951ea2023c1c88f5b05d202047b381c9111e3d8c072800d1ba2040c78e861f02463872006c88f1ec602047b384f1147600e46c94009911e3d8c0408f671476043c727818d1e3a040c6e880090c363d9400681631da203048c180851df1030655187f2810b04247ab81031ba228ec1e7880c801b02047b38003038e07241a04009831a3c74081810f1c9e02047b38009018200340428f5f0e963d82004c0e5111e3d8c51d80811ece13c40878e4f031a3c740818dd102123d5c29881f11eba000c300834b1da20dac7ad82df001114c65518862869702047b380cf0b22162c53a8f5e83e31384abe88be831b02047b381bd111e3d8c30f80e503da048e0408f67037a223c7b1861f09e21fec08bc85f0c05043e4478f6301023d9c27880031476039407d80ff01fa37447ab8f1d00c2187c087836b1eb60fcc1ec82df177e1fec48d8ea723e2254a087c88f1ec602047b380fd1e3a187c07d80e51da247843ff87b903e102060018a3b111e3d8c07288bd1e3a0d2c0408f5d021e37445f3803f0f6a1edc3dd87ef0f8620042988ef9031a22fc50e81ed1c9e186407f90531eae17241ec818b1eb6045c091418d831a1a72298c0811eba28ec44788bd021e37445f387b51086000c7b180cb024e066c37b8530831b02047ae8a3b111e22f40878dd117ce1ed44218f1d00063d8c06581a5031a3be47b0812703361f1e2e48714821f020445e8f1d0006032c07d8e4f021e06940d48ef91d5e049c8f6819b009e05240b59276821f02047ae8003117a3c741a58a3b111e3d8c072810501f63d5c72784e1117e1f1c3e5880110aa44547b5879922263d6a040c10f0102374221acf571e3a3d6c1f99108869706ec0dc83419eb6048e1b58ed0821f22f478e888f1ec6032c03881231da206e40878f650c4207c43dd87bf100221544c283411ec206347a28e4e831b06a40c64341911e3d8c27688668343559c77c410f917a3c740918ed1037201c40308003111e3d8c07288b71ebe13bc08780ff1eae06843dc8f751ea208741a08091011a3d8477c81271ccd0d0603888bd1e3a22dc7af810f01fe3d5c03081231da206e44478f6309de06843dc83411eb638c43cc8f6a868301c445e8f1d116e3d7c08780ff1eae223c7b184ef00c228643da81f0824701c403088bd1e3a000c51d888f1ec603941b581231eb60d2c1a08eaf02f200ec45b80751ebe1ed4277810f01fe399c7ab8f61012228621a0c00302460d0451d80c700ba4a9c47c8431086a012a45ec8bd1eba031c06780cd23563d5c06590551c9e040c6e880030ed228ec4478f631ad254d43da90d311fa13747b084031c2a54bc77c86c9128a20340d38eaf023a017401b9077043a3ce494c8f50928b000c06680c7054e0abc1558f391ea2084c02f9241053d23f651d95350f6e1f0c01c80030ed2039406680c71ad2245c47e80a3054e0aac1e78f391ea23be4109805f17160a7c0d39241086a0d0c0128eae917b031c06780cd23563d5c06590551c9e040c6e880030ed228ec4478f6301ca35a427088bd1df2209c48b81a7054e0abc7578f39023a016c83b8b8b07ee19a49d548bd8196033406790551c9e223c7b184e1018e46ac7ab81031ba228ec1e789168a63172429843cf80061d9c3b480cd1ad20a9c15583ce8ff33f8c2e485df0a63) (ReplayFast.packedGroup 6 0x4044293806b078a2bb20a8ced11ec2073c1ae846b0006127c7af966f107a41140b381511e39073e2cb8ed1000a3d74001835d08d6051c0008dd1096200fc28181950f6a1f8c9b58ef91ac605dc0e591e9057e28aa0cac0791ba10016001835d08d6051c02e84a3094a125c7b28dd11ebe0654768858d000a3d8410980c1a96e393a002cf5f1eca3b442c68f69000253b42018501088e151c412834b039e05da001c0c1000a3d9414d835d1ec6000c3108f1d02ce12ca14dcf630c063d7400180051eca188478e86051ece0744000850f01c60b2c8b040038c063d747b1835d0006056c768829b09de13b47af8f61093602640218276853718147b3800303a2180c7ae80051eca000414d858d1ebe100428791911ed2027407182cb878a081214dc0030c0a3d9c3018f5d00ba3d8c1ae846b028e00046b4829b1ebe114c0e281bf1eb63be408d8fe323d228ac71b86f71ac6172482196671ec20b2c4ee84dd1c9d0a6e3028f6703a2180c7ae805d1ec60d7400084010936143c7b48dd1013a03cc07182d91b5e3be408d91e914560a6c01b4453800a3d947b1835d08d6412422987b50f8e272c6e847c782ce000e1ae80870005114e41b87e308a600540a740039ec63c7407b86051ece180c7ae800506ba11ac6e8874b1c9e54d435481770f7e076c42a88f11ec213b4001474b800246ba354c0f72a6a1edc3dd87c310024ad49cf89be8c0b3d8c27880051eca186c1ae86051e3a056c768874b0d3a11ac354474b8b16071c3f1885f280e180477c85c91fc51aa6079910e8c0b00141ae860503be4c4a302c6031eba06560a381190329180e0028f651ec60d7423586031ece186c27886a91e3a1814768815d1ba2176e3e887bf10aa176a302c4f10c36162c30280f7105e21441c885288d533d8c3018f6709e200147b2861b02b63b442c586a9038e3be47f185c90c02059c4318dd10f721f42354c6031ece00147b28f6302b63b44a0390450f761f4434ec1671ba1180e3018f1d02ce180c78e815b1da23d8c6e887d10f6a1f8c42187f9216a3be2301c415000a0d743018ed102ba12d2301c35d0c061a460438dd08c07052c00281df0a6301c40bb40059ec60d740b4816b02be3c746e88ed1000a3d7c24c8f5d0fa21ed442186031ece15d42988ef88c071f443df88550c3e13c42edc39121dd15d62878f3b03ae3d843e386168a63442c3e8400582d637440b48f1d02be3b440dc8f6301ee0d7400285911ece14c402e85751df211ac88590c68af345046e845759ed23744030835d08d63cec0eb8f61228202742778001109e323c16c80e30a263dac3eb8a8d05c213747a88f5725ae393a298c16b089612bc1ae43b581ee187c44c87fb23c10e4600084e106d746bc727435d86ba051c3c48d5f1ec90d760a393b083573da42c8847f0819065603588f8831b01748b64147825a15940c68f63032a3d941ae81471ebe0dac768838f072237441da84010a6205dc53781df079e16b442b88230fc61eec9b5953503550f3e2c583ce8a63051c7af83b5080206347b181951eca0d7430d83cfa30a3d9a1dac3911ba206347b181951eca0d740a38f5f1eba49dc1a083958fa21efc42a8c0704b90e460c68f63032a3d941ae838f02ce3c743108f690f12005c635436b832a3d940c68f6306d60e3e2468f6886d706547b2818d1ec60d740a38f5f071e3d9c30d903d06d50e3e8c3927720a10dae7b08f67247a31649549678828f06547b2818d1ec611d41ae812d081a1634768814702b63c743108b350dba415c5cf426faa6a1eec3df880110aa09bc2c3858d1ece3b440ad8f1d0c424e7c5e98ef909ba38547b0426faa6a1eec41187b50fc60a942d68f610c42186c78e8f6702b638541378ed0808b290402284e111390d760ca818d20e206540c692471ed211ac0c68f63000215d42bc8431242a126c7278dd101da54d43df885506ba52e46b68f611ed613743eb435d813a28dc6b4942e868b188478e43418c42186c78e905d1ecd06562dd819484bb40f47b041958aee3d740c68f630aca09747af816b207a37447b08485007e1f4426d83fb032909762bb8f5d031a3d8c2b2800108da0fe40b591af1ba2393c01f87d109c206569ce87b6831b00040ca8f5d031a45d4ae58f5f1ece09740b59333081a16440af8ed084bb3d9c7af8f6508de161c206418d832a3d740c68f6107f61594000846b0b763d948d78e4f008a137c215882d106a20dc3df95351ba2127c0ae8f5f23023b420c6c0010a02150c0c685bb1ec9063600085010a8611ac2a381950aca165c93b84d328ea40ac01a803307ee10447af825d0b1a0634768425d9eba02cc72780451ebe165c23585011ed212c43e4834b02ce3c7407490d91ece1bdc0ed8ef91da2069443b846301420dec153829f299106560008577276a3d947af834108d612942188f6904ba4084a7685010a8e4a841a2834b06ba3db40ca8bec86bb06d46e88e151df207440ed8f1d1da203bc6e7434b8e5a1b2404e8f5f0002038c7a382d91ed61a3c27e974a868b0274000858d0b0e3b447b381db1e8e2d2a12ec001276a3d7c7b083fd06823da42528dd108d615dc7b28565002e09742a385050a0e3d9c7b585871c4a0d0eba685ae84bb4e6412e434180024ed42bb85430a0e09767b487890d521a3c00b825c854b11f4109426fa6d6)))) (q (q (ReplayFast.packedGroup 6 0x191c0bb849f081901be0a5805d02d6000c0eb86f701723f947b0927d0b9205440bb804f00dd054602e8f5d0006186431b81671ec630cc6e8414f807e569a08fc05d1eba05ac7b280030c3211bc0a785650be215ec08f81511da21634b648857106e1f8c44c966f26d63d9c4738f6082a3000c0a7805d02d649dc7ae8f6508de1864000815b25523c7477c815d1ba200fc07780750f7620049cf836a829f05ac7b2805d1eba11bc00091af1c9e053c7b084df02a23b440ae8dd1054654d415287b50b0e210c0ad8f671b723c740ed870882a3053c7b084f5000246bc727805d1eba137c0b58f6508de16348d189dd107a1724822936b1df2046c7f28bf3033d053e00091af1c9e053c7b1844b02d63d94001861902a23b442c68169168218dc78e81ab2e0a3be20d5d5af273d05460b58f6500ba3d74237815d1ba254d43da883729ea3d9cb34815082d305ac7b2805d1eba11bc00186190b1a468c41e904510464dac2d88ef90052046c0b4414f82d63d9402e8f5d08de000c30c84ef072203b429385291ba2213c0ae90cd2ce23b4208ec1d51eb501760b58f6500061864000814f1ebe019c0d58f63296e393c045805d1ec213d412e811d1ba254d407382a50f6a1eec2c3858d10023d9c76885050c6e076c78e939f1df2025493d80e307920b640d98f5a823b09740a78f5f03563d8c0b58f65094a057408e8ed084bb053c7af816b047f048c7b2405d83563d8c0a78f5f02d63d9412e8dd108fa05ac0d58f6304ba374420194ed013252dc727814f1ebe01747b295350f6a1eec3f18801104609bc2b28447238208fc08c811b1da23be42c6936a847f08fc0a4426f82d63d9400186192d9216b476885870232056c7b386f704dd097620194ed204202642529627293a050460e91c08357053c0d5802502d6145c12e84b32c4d09be77c939f1e3909760a781ab004a021cb13402580d60092121d5350e96393a0d5c001048600cc2018f61242a393c26e818d03563742121c5651ebe06ac6e8816b1eca11d43a5826f1c9d06ae2b28f5f02d63d9423a84ef0a2e000c30c89df081a16b442b88591ed220dc42789c92cde11647ab8f610d1e38bc7d181672b79053e0b58f650802053c6e8849b02ba3b441e781ab1ec607ce1c7840c8357053c6e8840104a1053e0a796c71ec5053e3a58e4f007201c40a7840102d63d940018619091e54d43df8855031a13747b080990a1240ac9f681ab11be1cb40f98f6b0e5e3da20f9c517080218640008f6913923d5c17980e307963c5412182748357000427884f31ece3dac30683a708d106360b58f65091e54d43df88550f7620043db87c301ce000c30c852909e213cc2768f671ed63d8437b809911b23be47ab939f00863c720a7c00106d60464768811b1df206fc0468063005610040b58f65000618640008d69029e11ac24d84971ba23da47b180e72a6a0afc3da81a50fc63c74a038f6703a2143c4b080e31ed60b648d8414f82323b4408d8ef9037e04440b58f65000618641e7814f0fce41143ff87bb273e3c740b38dd1124a54d20b5c1ab0bb605ac7ae8577031905ae302800302d637443a58e4f0072039c30c825d1ec618fc31c86331e3a3d9c0de86911ec213dc1fd84df0d523be43fc81f3071a1f1c423438d87ae046c7b08d690992132c2e4819f1fca07547ad83d91eae3a547529331071a46e23fcc7ff0f8f1ee48be46a9834a334a348c1ab0bb640f212ec5db035605ac6e8852709da0972302c74b1c9e06ac0b58dd1054e18147b1869108d6126448b84e11eb91a463488f61207a06aa348c6051ec60a9c001816b1ba21d2c72780390c32114c5414605854e0004001816b1ba21d2c7278039035618646b4863f0c7218cc281849d1e3a3d9c79281bd135648ec0d28ef9207a45ec08d840b2335180e2e0903c835705ac6e88f5f0bb606ac7b18e7709de149c7ae85770a4e3d7407980030c32000490a96271c9e100ca9a8f610f7e13746f441ab8bb63d7c001816b1ba218cc7b3815f03563b422edc5c10005149e00186190bb5114e2488f6886bb039ca9a86a90f763d9c400889285973d446368f56857f06fc01c80e70922051ca9a84dd0f6a1efc7b087ef10aa460c2e493711f4613ac7b5872f0a5d0a6e7b582e11ead054677c80030c321224a9a87bb10024e7c0ad8f1c828f54d407391c4800b2d444ce400386ba1a441ae80710006054428080050002051c018801f17d601ac13b854719223a6a0a3c14717d605a6035914482a305440b4815f1ec905a60b48e4f028e054408c806b121505a67b4809d02a20574002859706ba12c46e88f5d1ec20fec001846b054654d407384df0f6a245c9d58843054e19a43378f3900b6056c62a8f1d1ea206941558e851df23d5c7b581d305e621ea0a8ced11ec200147ae835d08d63da40b48f6502a20154027805b1c9e374479c866f275105a60028f5d00060d740b5849d1ba23d7c27a8ee700060d7424e8f5f00c616440b48f66839f141401f8f5f013a018c00080ef0372370c03b92030f6a1a3c3f7886f0f320b647ad80e30762075c9568ef882d3000c282835d093a3d7c27a80051eba05ac6e8803f1ed202442358001032a1ed441b96c50d1e1e647ad81691e3a28647ab87430a8d05467b4809d1da20014001835d028e165c0a8858b0b1a3d9c7af849f02ee) (q (ReplayFast.packedGroup 6 0x44c0d481df04de3d7426f916510123d9430c84a9036509be76880032d8e05cc7af9663130106ce00091750365090e0ad80031d5e06a407480010f8a1ffc36c91e109be18647ae84a5276a06ceae58a0882b706e40018eaf0226018c0d480e9008202440008879147a1f943f390450c321f0c85187ff0db204ec09c84df0aca3d7402984a50882572c1fb8f6704fa1eb208ec8791da102d67af85010002056c08e8dd10952598c2a18f67016a043a08ec15b1ebe14040018eaf000201c4077823b0f6a1eec41b8801023a06a472780ab2cbe52dc8b480230bbe4ccc26a8f6711323b440e991f5218a0a641d29490823b140400082431eba09742a38f6912723dac3a1887303663d5c86281670239097630c863303da06f47b342438a02000420184a31c2a150c7b38619112508ee00190fd1d5d056e7af80031d5e3be408a81a3036e056c6e8803b01de08ec3ff87fd0f721fc403a818b031a4cca11dcf5f02b6374407780031d5e00ec77c81b70346140425b800103da18642a1846b094601d4ab38f5d0f6a1ee480188370fc6072c9b591a31da2076c5a0415b9df2140400084a92cc6150c7b3815b229e393a0cfc0031d5e068c08a8f65033e45946e881ab1eb9072e00090c50a02000c75787f32262072c7ab883b05e24b920e5c0031d5e04540db87f30316172400090c503663dac0e5902b1ebd072e0db808d00ce13f471841b385e60bfc7ab81671eb506ae2018053094a3a0a0cfc0031d5e06dc8bc8f6301de59ac3ed8f671eba59b48108f5f0b9211f4ab3418d8b9240820b5c1df000639ea0b4c9ff1ebd059e07a911282bb044c2c893bf1da902d627d85010c32026400180010136057478e863f03963e947b282d90b0e059c05a81c9038e3d6c76882f7110a04847a88f57055606641bd81611ba211f4b4287b521a620dc8ca90e682cf3d9404585010132000c000816701ce03ac6e88f571c1620ec61e8f5d08064084a7692690f521a520b3c58709f6019c8689561219a1724a7a90211eb9057604584fb00ce000c7578001037a03a40d4916703da0b643ff90c50fce074c76885912bcd056e0018eaf0082022c27d80670c3204540e181a702b63d9431f8f1d01d24e7c4d591670ffa0a9c16c87f1031644c42e4837b04fe42f45d38f5082b7000c757811509f6161c62685c920423d740a8d4f52a7a45920a5c001012e402c7b380031d5e2e142838f1d1fa603d40de8ef90346172c0f696b3238d047e2c3859113523d92037c44904da3cfa027c04f080201bc24d95b123921182037c04f080218647b180031d5e374401d80f300de118406f84eb1ed212448ac811880df3d8c6e880f300063abc01d8619000211ac24c80751ed21ed43dd87bf013a1f8c400885500de046427584f301c62fd47b54119813a000429789c90e5e3d5c1688f6a80df3d9430c80031d5e016c7b386472cea0734768405b80063abc0ed81d103ae3b4478e8ef903464782027c6191ec6000c7578f5d00b6013c0da806f1ba21f4407987bb100204642788f670c6a075c78e8ef9034607b208ccf691ec637443e887bf10aa186424290ef139213847ab81091c9d01be0da8f5d0c323d8c0018eaf094240f47b084db02da046478e404f80b63d7430c8f6300de18d47b384f1009e05b46e8404f800212143e880f300ba1efc7b08855013252e42978f69009e4fb2037c05b1eba18647b18f1d00de128481e89a91eba3d8c7b084db0c32000c75781b902332024087cf711c9d01be6e8805d0c063d8202ec7d121f2301a02dd5a11eba3d8c7b2848100063abc2b4903d1ec2136c614404f8e5e0e9c7b54025896a0e52001c001000605ac02e8f5d023e3d7c0278ed1023200947b1839100b605746e8818d0a4e393c27680932122242c7b084090475016e2f896a4804b00940278ed100ba3d740b58f6502ba37442448242804b047c7af850300b6118408f8f5f00ba05ac001840b24fa009202dc7b70f66047c7af805d1eba05ac001800108d6127c29c8dd1235e3da43c4803f1c9e016c1fb840908ba3d8426f8cab0859016e08f8f5f1ed2027424f804f1da204646b4805b0ed241dc13a405b823e3d7c0008003235e393c7b4809d0f762004281804f1da218640ad8f1d273e3be458791f4809f01747ae816b1eca000c30c8001009e046c77c805b00de374401f810f1ec606543da87bb0fc62004a038f670c6e46bc78e939f1c9d043e0378dd1009e047c7af805d1eba35a429384f312c23daa037c04f00de021c08f8f5f000605ac0b386470a1e4672037c04f0066047c1288f5e80b701747ae816b00aa3d92027c05d1eba05ac7b2804f00ab121c7b4404f8296047c7af805d02d6000c6b4805500b63744027806b029217c42bd87691426191c287808722a5016e0b5853080ab01747ae8003000201547b386371ec60e440b38dd1031a0daa02ac0551df205ac7b29407208a1eec121869c80ab018c02e8f5d02d63d940378f670b16071c0a881671ba201547b184f10a4d01568f4805d02d63f8c93b81671ba2000c1bd85c9023e3d7c30c80011ad2140c7d282d900aa05241d191712052393c045953501ce1ed496c95611ec213fc20496551ed5015616c80030c32015402d8e4f1e72022ca9a80e70f6a558486984ff253a043c7b5415180de3d9c0b58f650b16052c08f8f5f0006) (ReplayFast.packedGroup 6 0xdec37090c5036a0622006cf57054e017c0018eaf193a00347b580131e063d7c71283f7002a095c49040139ed61ea4a768f6100263d7c24b84010a06544c811401387fa3892006c0010a0e1d0c1798f1525b63e941eb861903de3c72004c01304ee004c6e88f6308a6004c0dc82a71ba20034004805f00063abc05181151df202540898ed10016044405d8f6301da010400081472a6a13743dc8f610806396c70a82111ece3d4427882831e3a029c6348f6b1eb6072454640138012000c75780a302263b4405d8f631ed209b47ab8735010e2cf40b2848d1ec900260018eaf0146044c76881151df2074c05d8f630136000479c827500260a9c73482af1eae0bbc19a83d7010e3da40018eaf02ca05847b28f1d091a188459e91990e5e137400440139ed209d479c80031d5e028c0898ed1002602ec7b180ed008202843e2880310b208c41198131010e05947b2848d167a1ae40b083450b6506e676e8dd0814700347b180031d5e01040dc8f650146100c15281c11ba254d43db90a3027615940f8827500be12cc22041f180063abc0208f63001a06e47b280a3054a07046e895350f6e428c09c8353027615943da87ef101a0a9c20180990a124fb48158275119619ec13b86ed0b92000c75780012bea038c0da8c1d26da064c77c41c1801a028c1ca8f63001a06e47b280a3054a000c75780411ebe07c409d87d90fc21fbc42e81c11ece161c30d85ac8383100c0018eaf1c2a3c1ca978ef90b92471c9b68f1d0382133c7ad41f19ec63d7c277800d03723d9405182a50806026407680010aca1a543348f6903e20b2c2c3858d0b3a3d9c768850b2a5e076c376865701c657d47ab89c90e6a213c43686c685973d8c07681b9014600342018f5f09de15940f88f690d2a0b2c39787351ed63d5c28684d504da4702165cf631ebe13bc0dc8f6501460a94076852f109e216400b85b083e33d9400086210c36166478e8f671cba385416c8ef902c207c2152c4751c923d7a051c1b91eca3d8c07680031d5e01047b084dd01461f143ee813b071e00340018eaf00823d8c7b28f6109ba0a946e880530aca03b405187cb10aa13b4294859924223d7c200849b08810a96247814683733d8c07680031d5e01040dc8dd1054a3d848a192b4854b06e46e88597001a3d8c07680031d5e010404d82bf1ebe39dc23c87b50f6e1f8c3f790a302760a9478e82cb1ece3b5404042cb800603b404d82bf1ebe11e420180990c6a5a6479d82d0854b3d8c0018eaf001a1054141835d1ece186479d8dad238e3be20dcc597001a10547b180ed00063abc02984a702da3c740b28ed1010a3d7c0dc8f6108060a9402082dd21490a9605d8f6301da186430f8f671e763be4152851b0a3e2cf2152c0031d5e010423180a2837303b402084dd014636c43e287e710f2163c2b54085801a05b478e81651da206e47b180031d5e22dc7b382bf0c3e3d8426e8808801b3d8c7ae80851ec63d7445f87c50fba209c6e884e100063abc020800d1eca0a9409c82cb1ebe128453342cb917e1f1441890cd0f821384045806705960fe4714842d0f4a08a42db42a580063abc08989a8801b22fc3e287dd01da15a48b28015001902ee7b180ed00063abc02082a51eca02ec7ae84810ad222fc00687c5002a3b6a05dc2a51eca1cb47b180031d5e010405d8f6109ba13b41c7808e817702ec20082a51eca1cb47b180031d5e01041c88f670c3613c446f8dd12056014c24d8e78872302ec72482a51eca3d8c1c88f1d0c420d746e88395893640f21c8c0bb1c9210040008e5d071a374424d871724e10e3604c953520563854168c5c903863be205dc2a51eca1cb47b180ed00063abc020809b1ebe11d4277808f09ba3d8404c840305a23c741c680bb1c2a5db4783952f1df215f42e483911ba2070c23c43918806133c4128694871b3d8c7af84ef1eca11d43968f670c36237c2978dd11096226417bc1611da10b4627780031d5e010423a808f09ba3d8407686211252214440081ed273e06f477c8e151ecd0b2e27782d0854b0a943968f6301da000c757804105963d7c250903d1ec2137427680a30f821f2c42188550a5a0bdc0b688b71e3a187c7b342f78c32128481e8f611ec63d7438a85c905ee3d9c30f836b82da3c7217bd18f0a1e3e7c30b42cb8e5a3d8c0018eaf008213bc1658f5d05a31384236808e85973d8c277872d00063abc02082cb1ec21374506808e85970a940b28ed102da3c7425380531ec628342018f63076a3d9c221952f0dda48ca152c72d1ec603b40018eaf008237444138f5d054a54d40a387b50f7e13743f788551ec2026415f8f5f09de14bc30c82cb1ece3cec7838ef90b92471c0e18f1c85971fac44c80811e390afe24c903c854b3d8c2298dd0854702d49738f1c853f3e8c499428380063abc0d4861f06b909fe04580031d5e000408981c702a6579c16c87e51f4a1f0c36c8f1c8387000c75781a7022a1ed43db87ef0f86070c0c5427d80063abc77c81a71ba2039c01d8061022a02340008f5d104e1f6c7b18f650a02369431f85471ebe4ccc1fc880d2a6a3da43da87b7106e1fbc3d287c31c4a081c0e18f6b031606249b0873f0e8617241bd82832bc21f2414f8f508387000c75781a70002070c0e08f671eb6142c90688850595090e76882430fba056c0dc80031d5e))) (q (ReplayFast.packedGroup 6 0x3cec72e8ef905b202340df90d081db000c75781130101030e0b6801281770094009816d017611ac81e93328177000c00980251d5e02ec77c81a702da374404c880d054e09f205dc0251eba004c0018eaf02c63b440898e631ece02ec0618f5f16823b542c887ed1082468c2388f688187369400940bb8026058c7688e631ece071c0018eaf0226018c04580251eba01240008f6301da02ec2788f5f0a1240f47d2846b09420b6485c8194817711b427780579daa1644022c7ed1082468a012c01300063abc0848e4f057e3d7c0128f63001203b40d481a71e3a3be40b68dd11cee5a143da81631da222647318f66804b004c15f850109460a8a009c0451c9e004c02681208027015c7b380451c9e3d9425b8dd10026030c0788f631eae00941618f5f08fa161c0018eaf296e00a47ae8569068653d202bc0451c9e000405780031d5e04647ae80490a1602ec77c8115011a01147278f6500020a9c0958023009a015c269952f1ba23ce42e486c900c21224ab38f1d1cba0b641498f5104160a3c40a87b90f561f4403a83f91ec600947af412b808a393c090c001015504660228e4f0213000490a40e782c2374205dc0451c9e000405d8f6723f61bda05dc0451c9e12dc05d8f631ee2030e6e880f3002502ee0228e4f096e00046b4850101763d9c06185d91ee202ac8b48dd10026008c07880ef09aa3d5c78e86ef07d60b1c8148a2a81870114b2f8e4e817702642ef81d71c2a51d401980230cc601b684780a90cee2572022cf6500063abc02080451e3a03a40d4810900123d9c0368ef90bbe40847ae85692cd23b4485286191e7501b60228f1d02123d9c0018eaf035200247b28115036e05ac0ed80bb0fba45940cf8f5d0ffa40843f8806c81771ffc0e540459eca02640018eaf008a374407380c31ebe11f4a9a80bb1df2069c3ed81c3001206347ae40bb808a12dc05d8f670bbe40d425b804501763d9c2ef80c31ebe142c7b196692066048476840c3896e011405d8f671ba21024724838c808b01142048251008a0e547ae85091eca000c7578f63001213840d38ef902c23b4406193671ecd030e07684f10b1609fa022c003008a3d740d58118808b3d7c7b281611da216340018eaf0ad211bc0228f691ebe0fe40018eaf0ad2019c0ef804101160004089858d02563d9c0e881472706115c061868f027a45dc470833b1ea2082c1aa41478ad220f441186270b5904aeb3a904729e904667af8f6500063abc7b18009034e3be40b08ed10242385c7b3861b023104860018eaf0c3204647b385df0dee00ccb4c411989de071c0ae4109896e02ec0018eaf1eca03a40de81a90c3a00240f681ab0ffe3d7486694f502d102ee6e880e70025009681e849f1ba203c40848f5680273d947b080031d5e374401d80131ec6123c30d84f100ea237c3da87bb106e208c08c80bb1eba53d40128f5e823320dc30d8f610a1214347af8f6b0b0e1cbcbaf86930f0216c205dcf6500263d8c30d8dd1091e13c40018eaf007601d43da87e32cea3b443dd88230132018400093710b9249a403980e305b2448477c8121017610fca8c903d2a223d7c10b85870b6102ee6e88f651ec6123c0018eaf007601d43da87e32cea3b4403987bf10aa186c27884b302323da2039c0031d5e07340e981a11e39004e2fa8f6500063abc6e8803b0002140400985430a8e11ac03a87b5106e1f8c43496751da201cca7693b51ebe2d047b48587069611640da81d90d1e1f347ad86df05d101ce28080010a8e3d940018f5d29ea3d7c9f681790d921cb404c800122520b643888f6b09fe1c1a009c6191eca000c7578dd1007601cc3da87bb0fc6217c41196751da2004c7ae84890ad216cc00b8f68802718642808f651ba2000c201902129da49a40098539254204cc32b843e802740842e485f50132000c757803b00025d147b484971ebe2d042c38c5f0c023dac0e491331eb500367b480131ba2003413a40139ed2027415380090136000c00084a500a602ec734827105de004c19a82011e3a0f94a8c94f9238204aa009c2ef0e8a004c095c43f22d604aa05dc009094a02ec94580531ed20a9c1368f5705563d4462a867d0e923dac3988017154d02ee7b4809d0c320a9c00480010a0e02ec1368f5705563d446fd82f91ec2038c0a581f91eb63c7440f872d17f902ee283809b000239a4138883b014f1d0cb5f400d80120034051c47f002b5b1c7af4013a382533a006c00900063abc020805f001a3744252826d1eae004c7b582e10e62206c59e82a705562c5454e8f51261a3152009c00d1ba200241368f5701d6129404e80031d5e0104000850700261f0405082a705563d442a18dfb05f218647b080e3029607e421a4013801200346e8826d094a02740098015048a00242838f570002028c0718fa503aa10d2051c2f91ea20aac5234015894a012a009c009001a37442528013048a012a009c837001200346e8806b042a141c13684a500be02740008bfd04aa150c378823915e64954220813308023d846ea8f5f2cde047c7b39035201610d2006c09d0012000c7578041000201c40739535101a1ed43db87bb054e20dc3f790a31002435c7ab800d1df2045448481390aca0d4c10a88cb0026141c70587431e2a4b6c0da83d703f607ac78e40138cfa000c75781150002004c96482b905de) (q (ReplayFast.packedGroup 6 0x2ee00f8f6500aa004c7b08091003e3d940218f5b03760bb403b8dd100063abc2b484151ece02ec07b80e901ea3d8c7278f57009a0b247b480c3105a20dc49c8f5f093e09b43178f390d0e160c44040c380263d841fd80031d5e10bc33782c31e7102ee0098f61012206ec17680771ba20fec0018eaf0ad2012486888310856137c087407780c2122407790b9029d010e00f81df000605e40018eaf003e3d9403b8f5d0ad23d9c0098f610002010c7b5894b2016393c04a84df1b62045477c404380063abc03b8f5d00923d9c0ee8001008614148d48f51003e077c0098f6105ce02ec794809501263be44b88e4f10fe137c40340bb9eae3d4417380131ec21b2c37c80031d5e3d947ae85691ed2121c39880bb1ebe127c59e8a9d0b064c0462240bb92721a3441f40779ece077400080430a0a46a47a8801f1eca004c7b0966d1ebe0ff47b4809d08f6402c7948f6b26625ba43478f57252e1cc441f4043803e3d947b380131ec2000c75780011ec600243108e4f0126402c7b580431ba200ec02e848f2b4e237c7ae87b50e6601648698f5701524b5c16182a71ea23ce4105897c8087007c7b28f6300023d9c0048e4f0126402c7b5804301ee188403b8f5f00263d841fe8f690e5e4a5c866884f125101de000809320163dac0ee80131ec2143c05d80e323520b641788f511eae03e43998853120e21947ae87050802126c8cf40439eca11ac24084751eba461c7af401f9ece007c7af8077008628347b140bb802600044a581dd23524cc205ac31314322062021c0431ecd0216000854280ef01dc7b34081a5ae3d4203bc0430012393c08480768013000c75781a90011010e00080432cc101de00080770a0a010c042854280ef004c7b0801f1ebe13d41fe80431eba021403b884d0f6e020422a806703be02447b18be701ee136c4768dd113b21cb434480031d5e01240098f6105b21bfc7b585130e561b24025866926ed02167ae80131ec2007c7af84f500063abc30c86331ec603dc26d805d0a52374442687c30db2043a040c04300263d8400f8f5f07fa13d441c90cd109e01dc30c86331ec603dc26d852880ef000c757804900263d8400080772b963d8a03bc7b309b6013e570842c8087013c2e08042809f11ac0098f61003e3d7c1fe84f500ce000c75780010946129c7b18dd11ed203dc01d8075013a15e43da88370fc61154347900b1eb606ec50b8f5111c2075c0ed8ef91da204540a6404388d6004c7b0801f1ebe13d4033809100063abc0008f5d008614142548dd11ed203bc9018077013a1a3c3da887310de0b6407181d703b63be476881a3039d010e00f8f5d00263d847b184db01ee11ac7af8f69095e010c77c81d7008a3014427884d219a211471487150d1e1724aa14045813a000439a872f1eae297c7b54043813a004c7b08f6309b603dc0018eaf00920ff427a80670122000408a81a30012393c0228a390fae010c7ab8f6b1e720bcc8058a350cde3d6c4169377134e1e943648f51040e0af41504045834606dc08a84db00920ff40338091109e213486687dd10621eac3f8966f1c5204e4216833b0ca2062c2a9917e8087004c7b08a3904da3d5a00fc1df00263d8404880031d5e000445b8f5d00920fec00f8f6301ee13b426d804308d612846e88f6900ba1f449d586190f6a1efc33787ef1086215479c84cb0aea28e43648ef91eae0ae408a81b7226242ac63282891ea1010e0008003003e22dc28784610816010c6d3804e80871e1c287846100460004001801f116e171c06b90510c2e02ac0b781d71c9e25c4042401f8a1e18cc24e85428027000c757801300863c7400f8e4f035200246d2801f1c9e010c78e80031d5e06a400480b5002500ce0308ed1004b05946e8401f80863c740128f5d00063abc00080451ec603dc01980df09d6142c7b380bb037a187c0f681a31ee202ac77c8dd1003e1f44061819a806703b40228f6300863c7400980031d5e02040198f5f205640f49b385c909423be4ab38dd0806700cc036cf711ba100ce0228f63004a3d7407685f500863c740018eaf096e1f443da88370fde290401986191e763be408a81b7034640040c54033808a3d8c0128f5d0fa21eec40084ef00ce03b40218f1d01ee02640018eaf0002016c07182d901f63be42ef8e1509ae00cc011841100d903ee04681b703460f82076c0431e3a01147b180251eba00047b384f1037a187c7b880ab1ba2008c3e884d301871ed42e48116817700947ae80130ffe1ee43e88dd1017637ac7af40bb804a3d743ff87b90fa237448668f67023e2902040c0251eba11ac236903d1ebd01160218f1d0026369405a404380063abc0128f5d0092004c00080bb1c9e010c280863f216e4b9c2a38f5f08d612a47b4804501ba030c7b580811271030e28080991e8e505c26a40819aba3742022c01300861404973846b216e3d7c0128f5d0132000c75780011cba430c8948f6716823be47688591022a011476a4043804a3d74009809900023d8c0618dd101e603b40408f5f0a123da40b18ed10086038c0da92e2808702640098f63018602047af850902c63b440128f5d1ba21f443dc80dd1ec637440798061000203ec7ad81c504ee010c41d8a171ea10206009808109de004c07680251eba030c6e887d10f6a1f8c3dc80f300c2000476a8f670c6a) (ReplayFast.packedGroup 6 0x3d8400584f7037a02446e880ef2155010e01280131ec2021428380431c9e059412140439bc61ec2012c0131ec200347ae800b00063abc7b280251df2018c021805b00aa1032031c0131ec202440068f5d001613dc0de801500ee37440018eaf0ad20fec235849f21b23d7a02dcd690b0e3d7c281917b08ce102c9f791f4804b04540d185cb22ca007e77591c6802b00347ae800b0bea004c7b080031d5e000416c801f002a374401280411ebe140c8bd802f0816038c02d8f6500864dec3c4856903a63be42f585cb1966330202dc0151ba2002c00f8025000201047af917b05b2140c01780e300263d840b2805b1df2090c0ea8e4f1eb60b7c174975b1ead016e00a8dd10016007c01281651da202dc0098f6100063abc0d185cb238e1fbc3fd825d0365010608f800a804b127c2548f5f0b0e3d9200ac0b705b2000c757800d1eba01240098f61001613dc00a805b08d601d43da80631ebe480c44c8ed1004a01047b48f57013a382c347406388d6000c7578001093a140c7b28f692cea0274768804101c5016e0068f5d12b2003403882d900063d7400581df0002016c7af850322f600bc071804102dd016e0018eaf009202dc03a87b505b2004c7b084f70002112c90188990d123b440128f570082016c2838743044a012a02dc68f1ed101060098f6103a659e4039401f816e00347ae801f1ba201044ac840c8083000c757800d1eba01240098f61001613dc23580750f6a1eec41b882323463d7c24e8f650c3a4a9200fc0131ec200347ae83fb0016000c757801f08d6127c2548f5f2e3a3d9200fc01f1da200947ab82d9001a3d740018eaf0082045477c809503a621ec7af840d08de018a020c01f1da200947ab826d1e7202fc05b800d1eba002c0de80131ec2000c757800100823d4417482e704163d6c7b58bbb2266152440080950126186471081ec8083007c76880251eae0b640068f5d0016000c757809700823dac1768f5b03b221ec7af805b02a2018e0b28f6480b7000c75781a92eb6393a020c0131ec2002c27b80031d5e382c2a481d30c323be40d18cc8804b000416f82db05c23d6c7a88f6b012e44ca00fc0bf00263d840068f5d07f6000c7578049001606f4048811310f245dc00a8dd102b6393c00f8f5705b63d4413882c10f61007e026826d1e72082c0404015a08a1eec11d400d8016000c75780251da2005443c90450f76003487e8dd0801b009476880031d5e002c00a88790fce1ffc00f8041016e478430c800d08d6004c7b0800102b6393cae885410a860c94283829a8083002c0128ed1002a000c757811300263d8427b81bd012201040a940158b220052012c00d004a37440518f68804b00540b28f650246003600f800d1eca016c77c809500c6074c01280131ec2002c27b81bd00063abc0008061007603bc03a87b50f7620dc4218e2310020b640f680e30a0e140c7b58f5f07fa59bcb6285f70e061332031c00b00063abc76880631ba200ec07780750f6a226400a4063801a3d9425181df04de103202dc00d1eca002c0098f6100063abc08a85cb2ace471c6e887f30fce05947688ed50029003600f800b037a187400681ed008303a4060400d8ffa1f0ca5b80031d5e002c0de801f0c3a01046e88e4f10ea12940068a6e808300ecad390c11309007e0018eaf03520302005c0131ec23d9c00584f509da3d7c7b1801f2cda3d7200fcf67003e004c7b0800b09ea3d7c2768f6309f23dac0208f6500063abc02d8dd10076569c3db87b30f6a434c000856907f610ac26f84bb0972393cab380931df2075c4708e0b1ea23d5c94c94231e71016e7b3801f00263d8400584f51ebe13b47b180411eca000c757849f230e3d742b4917b0f124dec7b480171891010e00181df02e501067b2846b230e01547ae400b803e3d94005846b1ece01047ae91870231010600f8f6500aa002e0208f6b00863d6c0dd801f1eca3d9c0098f610122000c75780010016374401d80ef2b4e045c3db87bb05be0ba43e188011eae238405d805b03ae393c3108ef9057a3d8c0d187db2ba23d72005c0411ed6010c7ad801f1ece077c001800101ee002c05482e901862382005c01f1eca3d9c0098f6100063abc031800b00ce3b447af81091ec603ec7ae856909b603e2084c0671ebe3d940018eaf2cda127c8bd8f5d26f615a44b940f79ece007c0ef800301ee03a407a8f631c9e3d5c0498e0b0187076c0b940a99ece01047b5851300863d6c0dd801f1eca004c7b0809100063abc00087cf0faa21bc3e188210ff602ec7278093009a030c0d180a91df20a9c0eb80e305e60c3c7ab40c38376004c7b080910f9e1f0c43787fb0176393c868883122ce059c8bc86191eae3d8c2a484a51ed2030c7ae40bb8376000c75781a9001221d40b381eb054e3d5c1eb8e948083010c7ad81bb1ece004c7b0809100063abc37c82ed01763d740848e4f008203a40d480090242045cb368f5f00ce0ff4867921b04121fec0b38f56822f018408b41218212393c00480bb1eba007c7b28f672cda04660918f5e822f42e4ad34109817604247ae410fa96e3d8a07dc49b230d02ee0218f5b05da06ec00f8f6500263d8404880031d5e15a403b8dd10176002c076810e81f3004c7b083fb00063abc024842b105a20cc42187df099204ec2e481a325523be2076c4df1b61))))) (q (q (q (ReplayFast.packedGroup 6 0x15e3758a7f0f5101567d58f0f1e5e3e0c7ce977f1ce9013e3478608809b080c0fd83c52392038a020c3c50081012612289a0808b2d94022908116f1011664a8bee80870f341a49648808319543768813258e1a0201ec02d012e007404c82530dde1b9a01dc0350046094a019d753114d007e3c3801e804b15342e9401f9996005c3c087771969006eb90821680270ca437983a9078629b49a78c1121da5a040e883791379003629a832b0891002e30596372d7100268ad953480073934474400180123c7400180011eba002c00a84971ec6004c00d8f60800700346e8801508d6000c757803b001600047ae84971ec603cc03a87bf10aa004c7b084ed1ed2007c7b280091e3a14a4295861b1ece07440224001802a11ac0018eaf001a374401d866d00063abc00f8f650ad200346e880131ec20fec00a803b08d63da401e8f3900021ecc21584df2846393a00fc01508d6000c757800d1ba200ec00580091e3a004c7b080910002127424c8f631ed23d7407987d100ba136c04e83fb27561ed43df866f1086215479c8ac30e2a28e43eb86c90b923d5c7b582b9226a144474f8f671eb617ec07e4015803e00547ae800d12b2374200fc0031d5e00346e8803b00f2004c7b0801f002a3d741fd80031d5e00346e8803b0f6e1ecc027401f8016007c2308023002a3d740098f610002137c0558e4e803f00547ae800d1ba2002c0098f610a06143c7b18f67090a1f4402e840d0f6a17dc5fc40158016100423094d70016143c3cd400d8016002478e800d1ec600547b2801f0802126c0b08ed1079e07ca00fc0151eca00347b1800b00263d840018eaf1eba01241fd848109b615a42158993106617244118f69002e16cc30c8340802b00241b5400d80123c740b6800b2d8e002478e82f700063abc7b28f5d0ad2004c7b083fb0092002c24f80091e3a00047b484871ee2393c26f842b105a1f8cb3a80251ecd002e0048f1d001605847af8dd112be000c757803b001a004c7b097491ebd00360048f1d001607347af8013000600040068f650b0e3d9c0198205002a3d8c282903524d21e2474b83c702aa1b744e195c7173100567af800d1eca002c0048f1d006605846e8847d00063abc01d80f300ea1ed43db87c31086161c7b3801f1eba055400a80091e3a002c0e68f5f00263d840018eaf18e2137477c8add1b7100ce7af800d1eca161c7b380091e3a002c0098f6109ea186431b8f6308ea039c0048f1d00263d840018eaf007603cc02e80751eba1efc42a85290037137400ad3f31c9d00360048f1d02c6002e7af80091e3a3b44006800b0b1a05b47b2400b801a002c76880131ec23d7c00a966f00123c740b6823e802b000c757811300263d841fe84f5000235a441c883d108a41142658ed526d65cec3648f671df23d6c04a900b26623e841c98562801b3b447af80131ec2000c7578dd1007600344bc80152cdd00366e8800b1da23d7c2c8858d1ece3d944af80091e3a18d40e880031d5e00ec0098f611ebe0ff427a800d1ec603cc03a87b50f7e20dc42188552d8a36e4265801b0a55007e0048f1d03a2004c7b084f50fa203cc3da87bf2406210c42a8ac30e2a23b400dc6fb0b92550c7b5400d80123c7431a81d11ebe004c7b080010a0a40d42a385c91ed236e404e884713f2433434796c48017000c7578ed10226004c7b08f5f09ea002478e800100163d8c0068f5d09be393c0498f712666015c7b385050c6e40442a383df295d005641e8841208a1efc00d95e6801b3b440058f631ebe002478e8001001a393c00a8dd1094a00947b381c7003d009631b95ca803f002478e80151ba205b47b2858d00063abc0098f612bce1fb442081232cdd00560098f61002a08747b2401580263d840048f1d094618fc0d9895f04250036087800b80263d840048f1d09ba136c72793f31eb90026000800d0012393c00592151eb9002e00680091c9e002c7b1861f00263d8402e806c801b002c0de80131ec2000c757800d1eba012400a8025003e11ac254849d1ba23d7c07780750f72323a00fc025002a00347ae800b037a004c7b080031d5e007c0208e4f01d2137c36c80810f8a1f042fb87e71c4621e40194041804a0054006800b037a004c7b080031d5e018c7af8055191e01043f3805a808300540018eaf001a3d74024800b037a004c7b08055191e43343dc8040803f007c00a80131ec200347ae83fb00063abc024800b09ee06f40268e4f00c63d7c02a8c8f008643343dc884509921074020c0752cde01046e840638002018a026c3fb09be1b64abc84c8808700540098f61001613dc0de809100ce01543e7401f80063abc0068f5d0092002c0098f6100863be408a81a30b96007c09d4043804a00347ae800b037a004c7b080031d5e35a402186190102393c03980ef01ea37447ab804d05920e2416387b080e7010c01280731da2059403b408189be202203bc0250c7200540018eaf001a3d7402480131ec2002c27b81bd0bea02446e8806121a21ee495480750bc64ccc2af917a80e700540018eaf001a3d740098f61001613dc0de80910002044c07681531c9e16447af8063a82e45ea021c0430a81016e9998165023e047202ac025001a3d740098f61001613dc0018eaf01de37440b28ed11ed2044c23880568087010c00a80031d5e00347ae80490026) (q (ReplayFast.packedGroup 6 0x315c3a8875316b62944369963d2ae62d0c5c08b10829716841ad80f8828f0504096806b002e48bc4c44145844600a209ec017027905060358017028216ac2d0840d0052088c0a28c57119a3a745af4145802e2dfc3c8878118ae58f4369414180d6005c64f80f8827b31bc10b413b8446155209cd057016504ce04d8d2e82573bfcb8f972482471ae4094412187b6435418182232d1a0b3a05bcbcb016d047e0a2814117c64a9c7d7411d97b23e5a08cc489029d045e3759232808b01145c741158ede22a2089c2af2415043e3d4827b1ff50426378949b048a2ebc1b6964f064a2e84b678a2281fb5c848e0405780ae470207cc0f90f0e2dea020c71d2792010207cc01701f103ee84e873709b619c207cc7810eee2d7207bc3cd069253c48f994d481eb08b4a2a40f38ede4132060ce5d260e1f4a05fc0b92ec102ee6b083e3184d02ce05d8bd10b8a02ca05dc017296a2ee2059cb9f0f0e2f44a2d8bb88017159c05f94fb12b6170405996bf016602fca7d80bb25a603040c9800a81df23246c140b3ad525ae474580b3017e53ec70580bb05fe038c083827706de05ba076c361152102ee28396b8816702fca7d96b90a0e02fc4ad85c300d636a4b5c80bf29f603b405985ed0c1602ec9ed96d912b616e42e0928d179e05248a296bf021a008471380291d86384c46480b10daa0b346c6896281db17b430596d9017e53ecb5c8507185e002e05f860b0f3e002cb5c81d514221caa073cd49018736442398d8c81834b4c61740bfad525ae430593ff176e3a2c2f689970dad02f678a82468177182c9a740b79e6e3cd42398dcc809b013429d8648802b2dc400a8b6680d301a45c74015802a2d32054c327241501f61d4894880ef03444f240639d422752029c50f256d005688f88cc8007005400180530a7253ea029c053002a17b437880630c16178a029c6f124c6014a031c55924a9014e00a85ed0006018ca9794050c8900de5528a93098229f200ac76f00ee014c03e86f10b72495401b8015000619fc82f806b0d0245140b780a3a3261e7a01bc0150006028c01b92a902dd028e029815f0ede1d9c2dc807d0146476c32a8dd900c6136400a80770152005c6f68fc51f9a3ef47d98ed909ee164477340a980a604b42dc807d0b86165c031947b0ada330466c8c8b028613047da403780a616e4378807d01461dbc3b391db0cb6196492a85c30b2e005400180a920f600da055c06b167d02a632a8dd9013a1e1404989951b4222d2051d4bf00b20074493405380a601dc03e80230006190c2f8801501465484b1381788147092c0294081abe61a02029c6f100a619fc03b80030c8617c403e801500d62f3c0bc405380ee2a840018643015617c4378807d2c1e00543b386590cb6195433d8c7b11b62d1c0bb8991006e4aa40518894802b01f403b80030de21dbc00a86812a421d9c02991db00cb17c49eb401580ee000c1368269048a4a2c3d880650f2a190cb0085b902ca01dc00186430b2e1bc4a4d80631b5601ac3a795e100fa1cb400a8e59010202dc05480172ef23ae205bcf211caa06a475840a985c608340548e5f1c7639cc7368e1901ea06f427b95ab0b22203c34486c0815324dc054809f05562d3409a8eb281532b4c5718ab5083a28fa040c081002e2a945498a7d149613047368f7d05563e62040cf831f3a39d499392c505c6206a032c6f100fa09b43a7853f2936018c1228dab0f624a2c3a495e104d2000c04080a902e64aa400a8971016e005c7c18f9d1cea4b1403240b7a55201e45528a9314fa44cc260839b1e163df47d3837d14c102a603e805100d601dc00180810c8617c41349145179e00ac5ff93ac81473c3c6638f2e81031bc413681f50e9d01f603b800328bd01de378949b00c623946d5860f0c222a2403e800315b201dc22487490a7e1e644bb805480ef018caa0807711ca2b64378949b1b56183c3088a8900fa1e24035876f065e445c03c821704ce09b46df8009075a409a03bc6f10c661d3c19286cd0c5a01ac3b78797075a1bc43a787470a2618446df911680eb0d2418f407384f650fa036c611182240ea033c795072e0e6c1a896da80071a0c001863f0c7618d41f7809d0132024c04a8fcd1f923f147878ca90b96266a001c0030de2019c31b92f90e9e025c049809d04ce09b4004cfc91bda3f2c73a8f830002123c004406780c61bc403985390c7a019c03a806d00ee02045c240859bc219ac48640818ede1bc4b3383af00064a2c11181df00c602041d594b1098e278cb06408187ba4ffc2274079813a23a445a8a4313620ddc50340778de201cc0318ead00ea01b400180bd0a6e14e49458749110a0274a728fcb227e0a7456840758de21dbc8144073863a1d1a036caa100c61bc43ca86410a7214dc033820100d6526cb278dab075a52047d292a92899000e945806b000607e40ff806d0bea182ca41806313f2085c52189b11c7a281a036c003042e1e7c3cd91d30dae0a3400e802f012602642e085b908822c82001c1f903fe18fc31b863d042e14dca9280630f3e1e6c9ea91a923f22e5c049800280cf3fac756939280070274001406392d6195cbb386f12c8a018ca1493ad0a7220943878fa3110a17b432283312015018eb2286570de25d9c8e0867f104a04cc9f280bd0f521c3c3a188852d69016e31d86310519) (ReplayFast.packedGroup 6 0x5e0c3cf952d06fe185a09ec06b002e0f340ab908b036e0f34845801700d606cc00b96f90279055e5b78afb2df23442021c01713060232000c001008619e40218157034f23445f7415782ae341c8408cde82af1ae4110404380021e1c021815716722f220abc7870356318c86a822318e9019e1de870a80871e1c63180010356010c4c18bc906720d5c0338223140e069c14b81570f2a086c03f8135198210e4597415780ce088c3778e891a2604b40d381b905ae0a4c5498f71026a33042dd93e502f205d42c9815720a906e6503830306460c046868c9b255e1ab40dc41a79d12344c3778a072e0e04a435691fd082a01fc8a683030646069c1808d0c834f4abc64d407f825a1e5410d813529ce3302033d0d500ce0a645e440438f0e318c00081ab00fe010a033d0d500cd010e0218d130b6e04a486a96fb17910556460907280ff1e1c0d58c630086344c1118d190c9e155409486ad26821bec9768c9a80873464b1a81292a1609ec021806796622f22021c6f5067243541ab8223025a2a4c9bc8cc10b76349a000c787000201fc0218afd18c6304c0aa80672ab21e72033cc1300ce06ec0d3918d1f4646fa0d3c1a70e5a26320ddc02715fa09ec18581bb0dda312a0ddc27b0252542c68c406798262bf438e8729034e55640339235054250aca8a41a795fa3434a668a9280cf1ca4503879f0c22019c1b141558f0e304c03f8d13158e2bf437c84072df604a2021c00100fe06ac021934d02aa2b1c37c81a7181e005ca9b41a7842e06561a483cd06e60654954839e832b1dbc01382f90ed648d40928c4282ab005c5f2804b2a6e1be43c0877529ca3172021c00100fe069c57b821704961dbc46a8349079a0dcc1b88f5902aa0f4c73081950085069e35c813d8f021ddc575407f8f0e06ac03f81a7027a2bf46898bc9182608b418595ef0b6e34640dcd6ff0251069e3c381ab00fe04f40dc934d181e005c185934d0342069a0dccccf15d504f609e8217027a2bf45e491c11a320a1ca858555025104f6111813d15fa2f24609830b2bde06e468c407f83562e74b90878718a2318a000c1ab0f0e0004631804b00fe006e00d8b9c80ff25fca8b4001a56201fc0008bc9152606ec0df41b984721bb432b81b9237d06fe19c80c91f163302064c5bb019106ee50382230472092c1ac812d026a33042dd84370afd000603f8017000106e614f8aee80031cb453683c3278e26dc1af88a31f563e0c4898f0f1016000203fc07f1a26005c4fb83c1036f3784687407f80fe027446a96f9140d01fe958807f15fa4bd45e4407f8d724d2cb7c822300fe267c57c41ab80d61e1c5b88017035506ce6f08b6a83571e1c0358b7103561ddc5ad41ab80d61e1c3c08b70834f341c9578c98834323443c0419f839a51120cacc7f2469064ebc78cf8831b14144bd418b8016348a0c4c41523dd05cea61812880af1c3402b416f9f161144780416daaea1cea0b5cb4d14b2027c55a41699872318c63e930b18d502360a88784800f001c5f78775114a5bfc0464091a90e2a52046c0070117005c0a58784800f1e1c0034089a9aa175c9ff400782d2001c4b688b3011a022c0d89229025a287c99c89d1244e05b2003c089251605b41a9800701220e840b5409182de022404680910f2e2fa42f88a05243a27420b7c78b0ee21e3c4e888b301120234048808b244e487448e8a050ee62fa20b4ca05011a02442e9855313d902260b7816901122814048900313d90226035808902e62404a8b88d3125905ce3c485bd011a024490e9003136905be0b4808d012227c44ed85530ba505b6035891c82d301ac3c3891d02d205ae469894082d301ac1d088b3123a023404580072dc2489c4e8414d802e19a4b7c8c81044601ac07c87810f0a16ac0a6804a82c3230c19783c302c22f5209cc13901f1059e53e8bf703ce328201bc971006e29e453e8a990a363f0201ed7670079059607b879c82c302740498097012a320c99388ba82bb19542c44085813a085c111808482b7354c3cb4153910a46820a7c2cd05ea09ca0a5c14702a20804a7b814f0b46052c0a38151120a08042cb815303b607749618177010e09b46284153828e0544100875d0b2e051c0a5815102a624144458ba50a0a145c00b83032bee29a419783c30e7a24ea0a9c14b028e05441d49315058a4f920a7c147029605445d28201002e4f1c1e18bb712ea1be438f8303029d05460a3814b199e01ac0a88153134505460358ccf02a2054e47f8dbf125605160a290d482a3051c0a585f10b2e4f542fa800b00d6333c00b87810ea6234464a85cf02f600a40a8822314ba315c4fd8b108297333c035814a829f1d0c39c89e68297052c00b814f02a6327c5af4153828a3a720a7c14b002e33d465d88d71199052e667806b029e16a420680290446051c0a5801702a609140a8415398ae23fc53d41518052088c62b8aab14a1053e66780290446005c62b806b169d052e667877b028e000c0358045002e32f452d8a8e828f05040a38ab300d61dec09e8004828f050412d806b0ef600146af80171d3a4d446678781245e088c3ba85690aaa32e20a0c06b002e05040968c89028e0504096806b002e052c74e82230f0248bc0a6c5550da5052e0a58141025a01ac00b8781245e2b120a5c147028204b40358017042e26ec111814b0f02))) (q (ReplayFast.packedGroup 6 0x3ab43b7876b0cb2045482f877d0122051a08acc1d04f102463b786f10e9202140b08103114600dc00180791abe01ac1d68797011e17ac8fa8199023605c2047c7990bae093a042c037000601e46af8c1102061bc4035876f012236fc9ff83cd06920dfc3ce89f920a6526c198925505421d3c3b58ad7020219640cb8c1d042e392c57a8b03156a2ba487a8a4a80f301dc04286f12a5a304400180370206228c031807916aa3dbc0ac80e280ef2d54378952d1822040c0488dbf00ee055a042c10300d6000c1308b550aae1bc4a968c11006e021c593808f02ae03fc042807881ff2d5c63b4079813a3a5c03c408f8de2040c7568b550aae54b46088003006e01dc031809d1d2e36fc03ccb291f2901de7b78acf01c500de37880372c7a314a01bc0370de21d3c00195cf020e09e400180370de21d3cae78107018e04748809613183a01dc5bb40378de2000cb09811d006e58f421b8b371a4a5534037c743021a1e743cd81dd05e20efc9758616806f1bc401b806f25d601da037c0370de2000c08e82492c261184037810309aa52cc0a3807700f2049410b4077ac26552432d867f2b521a02037c2c301fe4b84343403780d6040c03b94b30de2584c08e84d502a2052c01b85ef0ab25b842f480d7023e0eb41c5843d29d6045201bc6f10006047412494b30e5a040cb0984d508c20544a0e808f00d6052cae9872d02061bc4b09811d09aa000c124941d011e1d1c879803708260d7c136806f144a1a1c32d8027162e2ada047c217002e09b42098fbd1f923ae473a92c51f8a13bcbbc84dd011d052e04992eb00f2085c0a5825882a31bc4001811d00ee053684d8152828f10346678168823b1c6408e411f95520eb203bc00300ee1aca08ecb730e8d01de975807682075d9c386946280c7005c5f787850eee1dd40a5806b023e04745b08b5f0e3a018c081879c823b005c64f4103a392002c38e876f04be5a3c1b48bb080c7005c3c2814b0e3a19743bd86ed1026018c6af9059042e04749a296c70422040a031c0170f0a052c38e825f10261bb46f280630b2e2fbc3bb82172f3208442068387207a2e1c1348df8823f321c014406380c6005c3c2814d21da052a031c063002e1e14876814680c72fbc3ba8777002e1e140a886eb1d42018c9cb8c411575018e00b878502a23a84bc1859717de1dd40318701092a047c9344063802e1e140318150829b054409ec70d0dd63a841dd8300824b11241368412816b1dbc5574007800e02d2087c007215d042600390be8033001c00c40c5800e031206ec0070f5d00f600387aa801319543b78009013a00f4130946d271a117460e403d8012027432a876f29863e5c60196ed238210cc3c992a72a06511c24c849b01ba4864131866106e253cc84c40098caa5064a7286550ede1174350946d00121bb4bb38c1a801319543b794e50d4251b422e803d27da3f140848fc9021e126424d8275113e0b0c15c8008821f530c7d98c1d09b61e1c4d8410988d61954334849f092e37b4a6196a71f6644f465b40dd824a2a6a01ec0dd0caa085c3b7944708ba1a84a36806b183a1e1401e814a81bb195410b846b0cd23f3c352905911f609a422f845d01ba37b47e484f302063f2c24c96a7237e3ecc2ab84d5007e44fc4a68fc482071dbc2cb814b096a1bb4bb3825f08762d5caca902a81bb127424b8fcb237e052a03fc1830a4248da02bcaf51a0a015c67c830b2382325c11193091521015e6828af501ea2a42021c51f298e470437c8223021d006e3bc821e801b3e7c9ac40018002006c0068d1b0b8a2cf2006c0010036010c00680630095010e000801b001a012c02185c50de601ac5038b711a32344c57e822d00fe015c29c80dd0b763aa4477860f02a61d3438989f902062c9a06ecc9b1c8a330203fc0570f22037c06e8a071561015e3c88d19193601ac5b886f315fa08b4673864f1a1a557466085bb0cea10542bd87650ab6162404391508087000400d800d0096171467380010036003402585c51a26281c02189d71a3201ac64d80570e921d3c29e89f9036a1be46868b71140604f4111822d15fa2a4c0848c1301164274aaa907305be12ec13d898f059a0b3c905921500fd0426084943307523dc458f413d8e92281c3a7853d13f21be428b89d7272e04a409e8bc900d643545b8413d8ef234343278a930212304c84e95550cea4ef40f384df0c4e06bc2c3907310161a6a084d7092729022e686944f1825015e0358b7106060c9457e822d26122a4a021ca07272e1abc6868cc119ce1664ab4400d8116010c001806b00ae00342e28b711a1a2bf4609886b19822a4c64d808d813e484a02bc5c5140d0036378808d2a5a22c4006813d00ae042209ec0cb07a20642046c71b06321d22045c043000601dc19983c30f3a27e41e1832f2585010e3c38c628037010c00d90ed0115010e00d8043074228044e14043978e00a4035972116dd006e021801b034e342c8408ce4803701ac0468b330036012a046c06b011a04f44818b6928f22e6c5b5413d811a05145e1800302ba2e6c5e2408d802e01ac0468b13125e5be455c8c2b133e2f12046c017027a0ce40468f7707020c42046c017011904f60d0806b120605345568781185658aa021c043027a2cf4025800318b24204206413d827a085c1e681950f39055e1e686f10006) (q (ReplayFast.packedGroup 6 0x12c04c805d00520bcc6c180710a2245bc0618d43028e029c43d40c3805201c428880c30e862ff2061cd7d015600a4038851122de360c07d804a80e301c46c1802901561dbc3af876d0d4e23243a180e1005202ac3b7876d1b0623243a1804b08ee35f2014c05d005209ac6a04029818602ac3b7876d0f1600a47bf80ee8053030c01480ab00961dbc3b68d83119222e419281290d7a2c12061c75f0d4a01c6055805d0ede1db43b8826b1a92005c21f80b11a8501763b78771015610fc061903d00e2012c3b6816102be171c30c80e71f0e017424881471b11039e055804b0ede1dc421f8161018640f4014876d0f160c947bf94c501ce033c57490f115e901766ca8d9900ba3632073c0290156012c3b7876d0ee22b545718adb28762b7a061c0ab00961dbc3b8843f00e2056406140298156012c3b7875f0ee21dcc1538029007609b4a39826729b21194073416189265d0a0afcd8b09163672073c0e702b305643f48d4482b311c423f8d42828f122c2418d4680531dbc3b880ab087e1db40148d7681c3012c3b787711b1e120c6c34029805202c204cc0ab0ede1dc43b9802d012e00740178093088a0384129809902b2051c6a6415981561dc43b7876d02a7018c05841479ace0ab46b8409981c21dc4055876f0f16025c3af80990dce027402588dd11c64d4c46740e181aa02ac01784610f160274063804b0f1e0c94684854504da5d5a055c0ab013a360a05ecab306cd02ae05580e10179033e00b8d82817b018c0559461019e165c04380ab0ede1db405e8a810a0a144c2579465082a04a46c1953b02b2153c0a340bd819e165c04380ab017a037c3c687610bc6054c25784150a2a11ac3c5952d0eda04a43b8947b0002057c0b081592681057e6cf81598ad654ea067c0ab01be033c070907102a7382c3cd40e188be116c69240cf8a0a2c6205ec0df019e038429985c11d2204fcbbe40ab815617049fe950702b21e346668315156102ae0ac83030eda05a488b961b02be17d40318153015602f41d780e5021a05c40c683db183106361d7876d0bea0c0c3b789c7142a06341ed8c1e831b17d41d7876d0d5a04a449f87730eda1dc418183db010a2cac4b48c0d158230948309289264a17fc2fe82850852106c0988281021d05c63b6830307b6309a0afc06302b205a488b961b01560c0c8ee810d075e1db46c08d831afa1e641ed8d850e5e309a055c15302d2586c88b878d0ede1d8c3c7876d0f161dcc1b883732796437c6c180ab02be00cca9d925b1aca056c116973c82d31d8c60541618ede1db41b28cf882b31e3c4e140fb890635da055c26b168e05e43b88773139d012e3c3804a80cf193c07d404b80c602ac53c806718fa012c07e816080cf058419c806717e2056459e86c91f1631241ab812d187205a463594c10b2e49a4ae9416982c20ce47c58c4906ae04b461c800b2c421464631416182b22cf45d4816115a60e944c194d318fa09ec0b4950b025105a60ac8b3d1752012c0b08ad314ba0f341d294d3130631f40b4829504f60d244ca9449164a312409a86ce82d31dbc37c86fb0f4604a432a80be82c305640338bf1167a0a9ca668c6b00961dbc0b08165879a4ffc5db816482c3019c5f88159167a012ca668c6b0f26058400583cd27fe1e7463185f5081a154c2e7817b2382255c3404161844605640338b3d17e25334635830b081a002c9ff8c630bea154c1ad93630b9d019e8708b3f14f2019c624813520ae05845d44067809626dc0b08ba914f231f461c806718c61614206406798fa438459f816117520ce40338ad30bde15641ab95eb025a4cd20b0c9952a2d019e8708b3f02c231f4025806701fa2ea20b0c159167a012c0aed635274e2c040944159809605644728ad282b30a9c03b804a8207194c081415782ae018c3c38cd882af01ac46680630f0e03ac695415188d600020a5d5592c95051e68286ad19f1045632686531a6d03ae6818a572511030648a8240801f003c0fe871d0f3a0f9c1de8de5127e19741e280c1141d0206b398a5880a32f5c1168b1c801f26dc91680630f0e04a487686c900d60f5c08a808125263e740a3800f04ee1ec40288e7504a6315407582071f064c9c408400f8446083c0078011264e2c1c2db8b0c828f3e7413c82711e921ec40078e75226e3e0a040c1150f0e018c03580811e925af4a544081822a01ac01d8267058639d4040802d003a094a040c3e90636018c3c3812901021e1c0318fbd009e1c8c9a38d6b1f9a3b642c880ec822b02740fb81fd022904965a38a4c823f4d3c1e1908920a2377208ac677278d044e089835a82071de454b40ff823a5c4403c40a3831a075c77b40918c2a1e7a047c26516365b3a042c0630f0e3002040c69708d101e608e80e313f21d24178879c80ef1e1c6088003006e040c37880790b8e11aca9683ff010e526c5aa80771d3203fc0178093013202746928fc51bda3e0c7de8e750426333c5944079820602140018079159600dc6af8081165a27143c140818de202041ea879f03b6582404080cb0de2000c03c95ce81031bc408e80850206228c01b800300f2357c608876f222e038c3a4874f1d5a4404080810724aa02443b3867f0102023c82980a302ed023e6308883011e17aa048c6f1006e01e4608811d222e4954071874f020e040400191010206) (ReplayFast.packedGroup 6 0x1ac5c1937919a105161978a31294d050667c85ef0be2000469185f71a6e23dc67c412ba3a23342092cd39194e0dec0c98125096e48f443e85f50b2e4c5a092c06b170621c420a93d301ad048ea668c1e823f415c5eb41199bae1e7a07dca9f02f6329c1eb818b00d6002c0f38b83035a390c668812d0bde15642be807b19f2165c07d8d3881ff165c0a08bd720ae04b493489230bee000207dd081049a556a07bc3a5189d03c63c889ac81df1e1c0318c0c81cf002c0004007800e059205fc007017d01f6003807c81c3001c07b40cf800e2f82061c00715fd02f60038b448157001c4a440a5800e499204cc0070d3d022e00385e080f7001ca584071800e0862030c007204d0176003876a806b03e452c8b1d2c7e2d9a010c0210046199a017c035005e2bca01cc00729162e2a00bc6b50095004628e804a8003005c5db800100ba018c0308d1b140e2a4c0d58c9b0a3a00445e4835f20ae4de40968cc12c4222342f885b90ed210549ea83d309d2183c04d80e303fe25c2008c05d00c601840008d1b1936147401c80172df626344c18011200a2bf2030d28b002d017603180172516017409480031a261abc030804a80bb054456640398072005c031928b1825005e3c38039002e018c6094017802e01740388063152601ac5b8803911ca2bf40458113026a00dc660407180c6344c02e8a9320e60ebc8458001025201864c58c9a80bf239401b405d80d6018402e8b6f178e1e1c0a28d1a80bb026403880390002017402f4071813201c4000878700ba2a4a038c1e700021494038807b28b218aa04cc787002f343400b95e480f7394c2cf8ce680e31494716406180c601843c38d1a80c3018c03087871a1901860318061000214941e6807100f6079c4488a4880f7000429295270c4d01c61d2890e80c300e402fc787182501762d594e880731e1c031922d0072346c2b780391a36281c5e4805d0d66344a02ecafd00d64bd45b84039940e000401c88f3023d00e69e386f9002200e498c8d0c8073281c4794029816a3822008c6b50d7e04a2003c0390096001cba08d77090e360a003cd7f00ba004400380290f1601843a4807100720044a3280290f161d243b7876d0ee2012c4648d991b2211b402f4071820e18cc8eb406180ba001c25088b700961dbc3b68771019e10846bb405d8f36004601c8d8300221db402587712e8235dc24385c71afd0046003876f0ee200446be80390096360c24184771aee5cb46bc4039810e001a008c0070a0e2ff43b7876d0ee2017429c804b1b0610fc6bb80170841001e003801100521e2c3a787490f3200e43b183728073001c0ed809900221e343c587610a7a14e407f401f80c632fa003cd4100e2004439680290f1601ec6b98d810072356c04c853d0a72001c6bf861d003e125c6bb87491b06046404e87bd226620841898d74803f1dcc07c8771003e35fc6c0876f0eda35e42c380bd0182226ca2e40078a7a00a46b980610e5a1e2c24e87491b0635e404e84fb2266001c6ba40999a821dbc3b88098807300440388d4100f602940b18d7f00720734085853904090296014878f07860fb203dcd811aaa350403880a50b1616446bf8d79093a5b1c03d40a59a8201c4008876d0ee2029405585971abe05dc0ba846b22aa352ca9a87b50fc6501c6ab93ff23d102ae00880711a8202943b687711afe171c24e84a31af2418c6bb40a58ede1dc429c8099887e01ee0258d770916360a038c01100bb00a4bac4011805209dc0088d7d00ba350413080291ae6360c0318c31041e1cd404c82a700f601c41608d751a960b7c3d040998eda1dbc69c87710ee65a8406c8d7680e31dcc3b6876f0066088c1e6807080f7360c39a876d00c61dcc3b7803304461db43c794d300e343545ef405f887e363201fc6ad024500e601c803e8023004402ec02904f100fe025876f0ee212246cb40398a06012c8b7816080230044014876f0f1e1e2c3b98d411aee017c01f820f1b065a8402e8d7908fe012c25180710d121a346c2850705fa1cac01c88f50f4e0b4a01ccd7f1a8200a46b980f10ebe1dc43c587731af61b9c1608d4b007242a42c68d55033e0492038cd7700be01746bc847f005235cc3b787711242100c6bd96c510821efc03d405d8ede1dc424b913a807f00a413b4011802200a43c6876f0f1e1db43b8878b0ee635cc6a08d8505c200fc13b8d83041e1cc4904848b103a1ed402582a7106e231c49c815b1af212746bf8569113e04aa008c02904ee0174283876f0ebe1e2c3b9820f05fa01c400882c1014a1b9c04c872a814b1054ba392730b8212c2038c2fd041e0174014878d0ede1e3c3b687710f161dcc03880a51bf6231c6b98d4b1ade056c15580a780c6328a052c41500521dbc3b1878f0f160a9c44382d30f4e384c03189470d120e642cb8d83218a039420a80290eda1dc40ac804b1dbe57f41fb8d731a8235e46a59209007e1ed43db87bd106e1f0c42d8455014a1b0c36284fb262e034a04cc6891b0600a46b98d411af235ec01f91ba80e31dbc3b682611b06352c6bd84df19490176014878d0ede1e3c3b6878b0ee609dc3508889041e01746a58d731a82360c90488c92a761edc24e87c31afe15a40ad88c7054e44e490287a71af50176107876f0ee60044080809311121d7c3c582c10dce0c0493940298156)))) (q (q (ReplayFast.packedGroup 6 0x562f8928b00060064005800100d6088437586f30036193c11888ef0bea407c2a6875b0aa60054a5580f684634a2c00180190096107c11086f300160004375801b09821e6c2fa901f0aa603b42734221a516088409e801a844b262c0944221a5160894a1481290006088400c42258d92002c73f800109824a2c00180190e4a012c20f9397013a58447ec42219316012a10fc1a7045a06aa10ec3db033d086e0b383dd033d086619282190de60e94256940f15ca1d3a10cc3250006006403d82a904f60a6400d9703153902f62ae80bc842f1bcc3a442158376447c0cb4213ac6a04a2031c0632e61029603180a48033018c00c403580c600d208ac0630229014603180508423018c92d408180c602020aec06302b905ae031816a841f018c374405780c6015a0b3c06302cd0056031801481db018c076406980c601a205dc06301750836031824c8413018c1ba412980c604a2103c0632359050e0318142840b018c516420380c640620fec0632ad9034e03180d283f7018c4cc40d980c603620fcc06328f507de031979083eb018c6b041f380c6086a0f8c06324d507be0318e6483db018c4b341eb80c65af20eec06328fd076e03189b083b3018c48f41d780c624620eac063115d074e03188b483a3018c50d41cf80c628820e6c06313dd072e03189e88393018c4e941c780c629120e2c06312dd070e03185ae8383018c68241bf80c62f020ddc06319e106e60318b66836f018c5ca41b580c630620d9c063184d06be0318c8a8357018c57141a780c62d320d0c063192d067e0318bf68333018c658419780c632820cac063135d064e0318a7c8323018c54c418d80c62a9a0c5c063149505de0318b2a82eb018c58e417380c62d620b8c06315d105a60318b0c82cb018c581416380c62b020b0c06311d1057e0318d2c82b7018c5d6415980c62af20abc06317bd05460318bb4828f018c4a1414580c624f20a0c06314c904960318a6081ef018c57a40f380c62ad2075c06314b102e60318a908133018c542408980c6336a01bc0631399006e031803717ba006c9588c24806f018c6818aa5013234ac01b963f000100de03180eb1a06026469580890036309455285ef017203cc2fa8b0b006e48f469f84b7299632ba075c06300d6233404c80eb1a5502e603180991a56022400d8c25137617bc02580f30b3e00dc8438d3e8133018c00d8c25148623ca044c06300d6233400c8099045a0224585409980c6006c612809925622f7204cc06b21aa2332044c063003648b4612406d82f6060cbc68000803704941a483cd2796006c0368125079a0d24b6b97508037018c0368d3f154a006c69594cd161501b60318aa5003634ac09283cd14861e74acc879f2aa60dfc02d8b0b00ee038400c8793195e445c646809f0096107cae4405b879a1e7c1bf908b06920e949c288e500f602e404480bd0335006e031806b024a0f345218bb70f3e1e74aa9809900da006c03d832b00b618b4703401b80c604941e68099211604a400180192b321e7437c8d032aa62edc521800700361e4c025911719190266031800b000201ac46681251a06154c55283cd0f3a1e7c2fa83491a7e01d45858007061603d43c985cf003205ec1cf895704f6312a03ac3cd0f3a2edc0058349270a03dc03a900f01325b42075c0eb19b1049603181251a56018c00580011a06154c0318aa5001600045ee818300d6233419c9692824b018c552861902ae079cb2b80631a062f74552879f0bea18942cb86b72c620002004c32f063626dc09280092da104ae0318095013a330a092c063065e26642a08fc9065e26dc18d809d07825b42091c5590001037640280dc8243021c2e08baa81170174b658eb5081e0e9475a829901150246371809101c5035e06b8000823f178c00040ff9eda000207dc3072c9902c620e804a814b233455a80f9163a46b452c8b4d02d60114a12851f09d2088c20a8ddf02e500c62cd804a8033006405283af0061029608f8a9f1a4641cc60f403199f22a7c05880191a4601ac0188bd7024a047c5c18c1f1eee1e7c2fa80ff236500c667c811f183e00641268ca7153e348c05880311a72147c09196592baa2c1c2fa800101f63db2018c11f183e329c00c8d2301622a7c0358b83006234dc08c9073075e09340a0807b014a2c1c09680a88233165c2dd93f5009502962be92690a9a04640004031806238fc69c4031823e00641268d23194e00c402581452ab500c665380191a46147c08f824d016228c42dd8cf92baa00042f7855914e22b24018834f014902c600c8d2300d62e0c66893f9153d01963c8864b0241006654f8065003201ac5c18cd1282210545e680b0803301ac5c1811f183e002c000814717ae33442a88ca7145e34e47c59411066e0cf419d8425082e00649ff83cd0f3a21242fa86f9203e248c0958ac32472531c583406582a22c1c005800119f2154c54f8ca700d62e0c08f8c1f146228bc03289a31a710196097809f06164aec49a8e5726120b9410581df03ca07841158065219654720a8c00b0be216e43328af1000233e42a98a9f146229745eb81511a6e02ac9af85f5112e0c020a8ca9f0016000467c85531702329a0a2c59f19f1047e54f92b117ae05140358b831462047c09a8cd111e60494691400f801e3a3a08fc06b170628c4a8b811e828f) (q (ReplayFast.packedGroup 6 0x31e0d3800b02ea03ac0c180c701a217c40b9951b119a076418b40d1801605d40c181a700fa23340dc85532025031e0058034818711ac0e1404b889a012a05ec59f009502de2d2804a81471aec02540978b9217ca04ac5c9033900062f28000812717a400040918bd60002047c4d10001020e30a800080f7184c00040798baa000203bc561000101d62f7800080b717b40004055930601d201dc78702b900be00196d08047008c0174021869a030a005c0550036069c00580f900420004260803a8043016c00580f9004200640d38003008a01dc0fe887080ef01dc37c93c90006002c07c81a7008a17bc2ac817701d653049ec887080ef015400d80210032016c84e40719416000202dc003008a069c00580f900b6001459c817700df5304075405b834e015400d84c1000212dc00580f90006011491e80eb167217d40bb805983ce5962005c1a700aa006c00580010982008400c93e700aa006c0d3800b00021e6c61d81b88043084c37a81a70006011402a801b074a016c0b9824500de03e428f950b04f63b8c16a805901360082037c003008a015400d805f8df6002c06d800080b7000c022805500361bd41d293e501f23bd45a9804a80ab015437c8a330dde0e9402481a70252000c0228019006647f47bc81fd27ca03e202ac2990dde0e944ae86e50ece198c1ce8e150f35013e2dd857a8077400c0dc40398a3e069a016c005262d00ae38e93c880435c9ca4c8018803b165c2dd81fb0c55004eb7d8128801b062c0f3816280071e1c71f801d000200840068129003600ac00c8013005a000c0ac94350eb600e46ed80da800700840158019002600e40018e3f003600ac00c8013005a007400092f502ca130480181f0805b0074000806b0026008471f82070056006c00c9221098200e2009c02d0de61d2437c8e3f003600340948653003a0004010800300260ebc3cf85f50076032c027808f03e6060c83a92ef0341013e05981bf2616056a009c02d0de61d2437c8e3f003600ac00c909d003a000c01080131c7e006c00084c1043500ee379811d003a000c30b402d80561e1c192802d007600640358021000606e40b9800527e200e201dc021003201ac01d815902a204940288f0080774bd40b89379031500e603581ab02b64bd40d3402d864a000c01680390e8a0474037402d80421e1c016800d02520414135800d010e1dfc5a489f9009d00e6006803900962d242094039801a16ec593813f23a5007659d801d25d600e4065805f222e008400e92eb1056003405e80390bde156459d800300761bcc009874f0d6e55ec29e810b020e475426a8403009602dca598167044a083201dc01d25d600e4035895519a9007659d801d027a00e40659117003a1bc409e80390f0e015401d874c80ab0034001853d020e012cb66843f0b8e236a01dc01d0de200343c3813d00721bcc035873f00aa4b2c6b6803b26510156035800300aa232c994843e80ab0cfc02a84ab02fe012a02ac0830b8d00e659d8c11012100b6035801902c2051c97a81d8803b0074015c8e500ed0076035802b003a00b41f783250042004c001909b013a024c04b80950e921e6402a402b80d60084202800d003a1e1c0948147003604540b0865f03b1007600e8b3b1822003400180390f3e185429a802b00f100e600680030dc62e44015c10700965b3421f93b111b5007659d874f003a00ac30a911680572cec3a7801d0b7e1e7a00ec021080a289c451874f0e8e2cec001806b012a00740158093029200e49a7814d0f0e25c40e940398f321e1c095402d8f2a2394475402180b6008408b8dbf079a4ffc3ce955306fe038488b8b7c80430034035803900b6304403b8dbf079a0d2441593ff0f3a38441bf873f005a1774051807100ba008412989a480b71bcc202805a807300e403d83d112d60dfc3cf407b807203445de4039ab3200340018dbf0a6a012c71f80390de6239403d8bbd2b9e040407882230f0e04a400d9485003100e63c38038805b066c8078127005900e60638dbf0a6a012c0068129003600e4086807700321ac41758e9c807336fc00185350071031e0018dbf0a6a041c01cc9f92b961e6a016d06b00b900562a981b8801b1c4c00a8f53042e0054389874d00d60034016801d04a6027406a80c70126025c00a80030a8639342e28160801b1c4c00a874d211600349ac8003038a00e444f41c58e9a278417d969d2b0100e65ba911a802b00e42e2830321160ebc0e283c30029071601c800d14d6445a01cc00d26b2071401c8613222d00e60e2800d222e4d640f586eb2a821bcc3c8908b038a3ca4a3c804b06060ebc2fa800300d6143c4dc832f0f0e000400d821d0032130410a94712616146c00f81b901ee00e41168f4c83d74e5c0e2c7130006031c06a85430e8e04f6750809d00d61bcc3788787003600640f58e9c802b0f6c0e24003a516005400181db1345000e9458003003201ac00a81a7027a06ac1168193251601ac0d78f01034d04f6945813d002a01ac0d3819303f206bc9bc805b02b507e60058001251600540fc81a10aa617d40c985f100f64d7c0ad41f980164a2c00a819300d6069c000879f075e08644f9815a802b04f400a928b0016000400d84c103f21a2c945800b0002006c260800327ce006200ac00b00024a2c0018019002a1be43868f190035) (ReplayFast.packedGroup 6 0x2cc28f803b0752051c7478d9b07ea077c0df83c70072575403d403b82525e6c01f803b003104ae0c6815f0366046401684c100f90476096812300ea00b42c085970b7610540fd84e909c606a425b819113d6047a067c51f2ab6575408e40239306003c09a815b0006055c0db81bf004602cc2fb80590249008e09581470dde033c00c86572096008c02e82351649033e0ad800302ae033c096888d082a294c8fe8128819f000c0ab806b02ea051c5db83012dfe0d5c0668129066e47f406784150bce16d44e0412b82b601ac0ba813502a2154409e812b28d2006209fc4232ca621c4b118128826b3a2400c898302b6039c00180b302ae04d4b7f8128826b04ec09a81508277048c03a91fd082a013c2f34135aaba06fa093c1ff0b7217c4b5a8a7717f605e2090c3a51306534c1e682912df600ba000c0932a5e000208ec12300ea523a08dd4c30251041e0d781350325036608d919b0db649ea054c0d902d202a400c822d03ea041c89194311e35041e0b48199031a027c0fa815f0366023471d85931b8e04042dd8087286a41cc19b83af27962c9a054c18d01b206cc0b493c50151023604680888153057c0f38199013e0d4c0809799041202a206cc19902d2063404f80d9278a0404bcc91c1115a0222080c1fb0a8239ba06cc0d92562055a06cc169012f4bd400c40398f361c9c7554025834e19a402280f303ae0c2c01c81290066042c96891fd0b6e54dc39e8b6301f205cc20a85e70832109c26d82270dfa148c07387411746009201cc1a7008a03cc185809701f200e4957873b01461be4b48801b027657ba04bc0e72dfe3bcc00d40798216006202ac17701d600542fa8058800f01540034037812e022c00c80370406022406c89fc806f00dc0c981af03564de40b7815a806f016c03c8037020d016e0c5941302e100de114822f04461b2403c8129007e47f49688b630832034c04c803700b604bc01e8815051e4df40a883b70d0901e63c89619127e28cc25b85f500f204748e88150812f01ac0458019033e025c0da85f100b607b47988084812f067c0a0806b011600643c8809702c608b408094250ce604a204bc1b3033e05040458019012e06dc09094130109048603a963f01dd025e0cf8a33025200fc2db92d104460d1c042408b80d6012404b8141033e05dc0da81b3238202fc0b1808b2e4206da05fd1c10446532c2a59424812f01240358097008a069c07c80bf008603ca05fc06b0009025e02486570f2a03f40908097017e0492090c0b3017f4ffca6a80bf29a5025e0f38049012e41cc1d7879f0bea46cc31381fb03de5e64a6696b0816b06442fa82370c45025e07e80490cae5d9c05a809702425da44d08eb5011e08f2090c049016a04940a880b321ea06fa05ac04900ea022c092815b02ae02cc0df80618bee0162024c5f100b6048402481dd00c101263c8806b0cae02d40a081ed033e06dc02493c52eea058a030c127024217c402d80610256022c09ec125026a0542045c6570116502c4d0412b8cae0d5c1ad83370446022c713818902a1018609381210f2201ac32b85f1016a4f140308199031a080cbba816880c301ac2f887910cae02d4030879f075e4aec9ff815880c34f1402d85f10cae1e543c885f500c2173425b918d04f604ac0d5818b02e208144a8941082571e44a98412780b601ac2f88005008a05dc00a81dd01e605ac2fa830b0566152c2e6412180d617c402d80fd01d605dc00a81dd17190176953805c823b47442e88183013100e601c80f881e302c407840db8df2261c33b812901b6006a08bc0d32681045690e854b056104360da8e5702bd042e185803f255d041e2db8128807300e4022405780ae03ba082d1c1003104060b181b32abe05da02bc057037103c605b8dac812b01ac04a803100322e4c9dc80df82c223ca06ac4c10035032e018905680a7014c0ac40c7a0ae05640ad935d024902be111806b13fa1054a6180190846087a029c09f02b500c6100928b00a602bc09a80d5017200c40738193016236b2057c06b012b0764479405381be0cb4063809903922e4c06a812d01ce53dc065809514d2014c8e48143015e383a06fc06b018e05cc04c93150e3e0e841d7815113e6039a06ac12d0241032e06f80cb0c223aaa063c003120a183c09693c70786331448995c72c4102b620a85a680fb057c80181c080d301d408f402d824601d42be4015800a03cc0018045001702b495d400580fa05dc0018045034e03ac0058175054e001400a802d02aa03e2016c6c9000601140ec80e7127e060c09483010f3e1e6c1d786f907060e1435587590eaa1a646718016802b000c02281a701d6002c0ba807d02ee17d402c80f901ce060c83a81b8800b002c0758003008a069c4668069002a039c00280f901c200b200ac00b02ea00545c0400581d6000c022807d02ee069c07380f92982165cb1a8019000a031c25b8871082a07f403a857a800b048c00240c7823e01d40024069919a000c022807d02ee069c07581d90252542c034933f04f6036c25b80e701f2147c0f38f790e7659640198017060617d437a8f6f048a01dc1678795023d01f60d38003008a002c06380e701f2035403a807d269e038603a81230bea4c5c2cb888b0af6497c04940d5834e4d3c016c0e701f2000c02285f500590346391807b0f35))) (q (ReplayFast.packedGroup 6 0x1b449a192ba80170024005800f000e01ac008837b027205940cb8191013e01ac07c8003025a018c091807516fe4cdc08040118012003c0b281970036130400382871de2405c3ab86f90d15003e003806b0036039c06f82870022069c48880ea8017001c0358019012a03e497a81648013004c035800f01f2001c82b812d00120064b7f8129007e045c8fe812300ea527a004c00b0006022c32b800f000e01ac07c90570026073c00486ef00c6584c091936500b9004e003806b001e03e419c800b0012000c009812903761de42a992870032022c03f81f316d900560fd80170e6d004e377961906425bd2007d6ff001201ac00281290012002c0038339001e1e540f98e890032415c8fe8f8b025a105444681c90772054a007c6ef054e000c05593e5006d002e0078009800e0024005801102ca025c004800b002205940cb80030dda0104094801301a24f140c8809f002a584c0dd84692f3215040fd804b1d0100560b281970322027c0318028802700240058011037600240058011000e154c03f81908023032c003400b80d603e401880e700d6001c075816b12610026035800901f2001c1bd806b000605dc01280190dda195c07391c1237e2bbc4d98b888013001c1bd806b00060eb4004800b00325bfc094905721aa04b410f822d00b647f420a888c8017000c02482b680130dec0cb8165036a064482b830b01ea027c03183e300325e64008811c800f000c0118009000e039c958800b02be05940da830b158e005437c80210e71002e005800701ce00249588023000600cc0098169031a015c0d98113011a02a4096812b0035004e0048013004e006c010c09d079a5bec094803f002e006432b86ed00423dba013c0090d9200561a483cd2df60f4c01740138012004c005851f002a5e6c00d400b80124ac40054015800e0024958802300663de437c80150032195c8e0976704be092c0478c1d00ee017200ac8a10276016a006c12d0071002e00380e70046000c0cc81ab032e01540c94007800e01ac075800d000e008c004818b032602e4005801b002a4ac4094955f0032074c0a0830b25760ebc0138191018e470462d822301323fec1ad88290229009e0218078802b00ac0a581408017154c260911f2a0217d40058140801b001c001818c800f008c0048003009a0f346df800d002a05a40cc81c10366057c2a980070f3e1e542fa802706120c142e7817d0302447c00d96ff0252173425c803a804f00241e68003002a1e7c2fa80230382154c0b481990692173c0398f8e802b00246df83cd069201340358023000601840038bb70f3a1e7c3c987950df217d400a80f302c606ac07b85530b9a173c80f812f01b612e40bd817d003603941cf96ff004e04a401d830716c61cec1f18211002e068c8e0867f190a1374014403b8ef204241dc804b0b29005601d804d00d6005201dc009079a1e7c2fa8349009a00ec0d0819f20ea05ec1cf8e5704f6069449a403b80120f34030879f0bea000c00387930f3a2edc6df8349009a027c03d80ef20ea447c0bd801b073e09ec01d82b480f70c2c07a930901b6006411180cd23823e5c0174061801a00241e6804d00d6008c0018197036a059407c81d10376027c185855305660f6c984827b04160b94115812f290204340bd81e100f50036026802300061864006803300fa02bc030830b033e03bc02995d521d600640d193b880c3058c0d5806101ed02be30c80af03dd01f60118003033202a406a807c815f147c185819e801b013430c80230006015c006851f00aa07ba006c023009a186402b800d01da57540d290ea80af000c05d400d809a008c019873b0df200340d58055a99a067a006c06b0006139425b84c10036015c12f95d50032305c0064033800601ac0228055034d00560bb81a70372154c0358003008a0c2c00a8f8f0bea09ec2e6901f096e006c8c69305003204a401991fd09b6401203dc1e52196174a014c06b0cae1bb49e2802880a316e42f893d50c1e199400180e31562049a026d2b10013008c001806b02ae056c0ba8159001201340598051024a532c02984c10032006c7e896f1007d014e05f80d52995014603581750046056c001804d02ae05640598009036e014400c804300f6006a028c1b725760ebc059815b286a042c19b93ca809b00240ad802302b201ac0a3800302ae049402980af0be2004462d85b5003201442db930902520c2c02681b68023004494884e5082a179c25b84c10032006c8c68e27188e097a057c009004607740358175027a0544092800302ae014c0ba8159028a056c7c594111e02489c19e833b084a105c1118051015e00f48e081290fe6006c80f818f267d031e0088890801301ac0ba802302b6000c073815702b202cc0928721082a53340db80cf06b6031c1e1805103be00241f940cf825a035c09e407180ea048c070811e8077088c1168104807304740674023804604840ad80390006006c01d80b302ae147c03881292a161becbcd827b0e7600fc1818019048a526409982cc80e3000c00d81b7007602cc0ab851f0c96006cb1a80190c9e147c03d807109d24d4433a809b0146088c0439083029d01c620a84230bce01c40a8407b8982400c0df403b8006055c07384c1267e04a4b1a8019213a1be43cd8c3b037d00e65c98023003604840ad800302ae) (q (ReplayFast.packedGroup 6 0x400680130a3e0ce42cc854f0ad655748348415003202d43cd879f237e1be41d7801b001e4b7c0c54013835e0304083907c8023000c000800700d601141019056801f002428f86f50016001c1d4837b0e760c0c97980fd21ee5c84167400d800e01ac000801f03724de405c40018012001c1bd800300d600040dc81a1038202e400680ed01ee48ac25b800f003249b4aaf8efb04f604a4982801a801f014c05f8070801b002c1d480010172001c03581b9039a0fd46cd83c7075e01b486d4001801a00042a980090bee003c003800326be17340c681930316130498b9659002a006c2cb81df010e5e640bc8019025a470a006c0010aa600242fb800700160ea49af81d313850006003800b00120dec03a800d075202ac00080bd0012186400181fb001618ac0ef8e8e8003048c03a85bb005a15ec21880d9000100360078007001218640018011035605a400690568023001c00780030012186400880130326005c1ac812d035200740164017800e002430c800300d6088c10f82ad003248dc0bd81a501fe17d4313820f07e207ea009c007001e000c00486190022027c0c6851f001a0d6415682af22e64d0c39d4011824601d499b800f000e002430c800320ae04b401685bb0201003e03580090c32000c02281a701d6003c03a8123000a00340b581b1245605ec25b8092801f01ac0048619000e0dec01a400b8012004c003800b0042005c008800f0aca008c07780250186530405c40258396216405c944f20e601649be830d076617e450b40238012004c00380170bee447c00d963f01fa00640a080090016004c28f806b000e0dec00b95d503d243ac0c28187200612f425c963f03aa020486a80fb008e08a408740178012004c007800b000e0dec03a8123002e12dc03480930bea020c3144017801e004400480130016048c03a8871082a013a008c0090016004c035801102ee06e405e806e802b02f4add40118012186400185410016004c28f800f000e0dec00a92af0e76005c05186f90252006432a86a30d4a40f412f801b05ea008c00884c120063e4414380f6804740f40384015800e0ce40048013001e002c30c8357025a00547fe80ef262e56ec2fa812301ae02b403440158012001c009833906ae04b4005800f0616005406b80230b2e5304add80b88047003c004800700260ce41ab812d01ae002c28f85830f2a192c03289f303150056004800700260ce41ab812d06f6002c28f800f082a21c425b8015005a543c00d80fd003245ac8fe81292c96586437790672609005620a8871096e165c2b9955b262e0f642fa90db0b9601a2009c0090c32000c00981fb033e068405e93bd0325004e003806b034e003c00480150026105419c81a103260d5c096963f01ad005600780150446032200ac00700d643540d340138032001c005806b034e0ce41aa91fd0446004a007c0070042003c00a40138aaa04a2007c00f0012002c00386190026007cadd963f046d004e003800900424354111833906ae003c005851f0026006c07e8019286a04fc37782048027543c260841508464cfc08d8018801f001c01080090026021486a822301de55742cc800e8027001c01080130012008c04c90d5289e088c18193288047001c01083390012002c012802322e609ec01381e703d2078c0ea835721aa03ec1ed92bb026e04c48e3822304160c0c10287f30fee1fd4166803d102e031404d828f098648aa013c3dd00470024005851f0042001c30c80232ab64de411b4025800e0084004800b0a3e186486d80232ab606b411b4023875e002430c800b03ce0f6405a816c804300cc0044013801200cc00380090c32002c00181fb0026006c00a80211abe0214a608098804303c405b80b12ab64c5c2b88a3f10e213a4830856b037a03a42fa8137096e12ec303854d10c202443e1817b2bd6028200ac339020e0d5a009c00701fa002430c800303f615040058019087e054c0518fdc8017002430c806b000e000c0cc804506720d54111800b01120704b5893f1001f418400c84151c4e530c00d81030251002e0048003033206cc0358045000e0ce41ab800b025a00b400181190319002e0048003000e0704b1f818c8013000c00481c10012000c035815f01ce154c0038045038e06340c19057041216e42f88abe8013002c004801b000e003c0098019002a039c260909d0df21e6c2fa911f0ba2060c05c401580d6069c0ed800720ae04b4083962100a21da41e9401381ce001c035801303b6069c0c990570306041c2f885b90342510483a40138036017c10940118dea0aea007c06b000e002c1538009003603e40cb81d1039e415c86a80470446004400980190dea3e5c094950b002e003c99f4013802201ac07c800721aa088c00181f70aaa00fa008c06b01f2001c86a822320ae011c09681cf032e002c004801b000600449a88067082a034cb4a85e70df204a406b82150bea098453587a3118a1b8a008c223039e07440cb82a700321bd47cb81290df6542c99f8015001f0a2c25f88b10466044406e400b8012006c003800b001e065c0da816506160a1c7c78190801f001c00d80e7001e06ac07b85531702062a007c00f01ce006c0038287246e57741d78a63202e1b440ca819f098a0ec449a8e572d06201a007c06b02ee039c00d81a70982001c1bd820701e6) (ReplayFast.packedGroup 2 0x1e1c005800700121864000801100d600341bd8003034e05cc4fa800501d6153c2b6955d014e006405f80a48017001c82b80090c3200040088007001a004c28f80150bea189c0ef800f0132002c0d190db075e1e7437c89650e7500569a7800a801f002400880070c32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41974 : (runProg 6 (evenMask 217) (s41974,get4 s41974 0) p41974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h91 h102 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u84 (R u76 Z1428 76) 84) 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z803 76),Z4640,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1689 65),Z5615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,(R Z6876 u116 116),Z2423,Z2423⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3906,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1027,(R Z5014 u78 78),Z1027,Z1027⟩,⟨Z1829,(R (R Z5708 u102 102) u107 107),Z1829,Z1829⟩,⟨(R Z2608 u116 116),Z7017,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4283,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨(R u71 Z2007 71),(R Z5811 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2837,Z7338,Z2837,Z2837⟩⟩,⟨⟨Z606,Z4486,Z606,Z606⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5405,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2187,(R (R Z6558 u28 28) u92 92),Z2187,Z2187⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7648 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4668,Z859,Z859⟩,⟨Z1726,Z5643,Z1726,Z1726⟩,⟨Z2472,Z6919,Z2472,Z2472⟩⟩,⟨⟨Z268,(R Z4096 u78 78),Z268,Z268⟩,⟨Z1072,(R Z5048 u78 78),Z1072,Z1072⟩,⟨Z1853,(R Z5736 u102 102),Z1853,Z1853⟩,⟨Z2658,Z7073,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z424 65),Z4372,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),Z5342,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2045,Z5840,Z2045,Z2045⟩,⟨Z2864,(R (R Z7424 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z651,(R Z4532 u102 102),Z651,Z651⟩,⟨(R u126 Z1530 126),Z5526,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2248,Z6713,Z2248,Z2248⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7717,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z4712,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u102 102),Z5666,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2501 u128 128),Z6939,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4204,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨Z1879,Z5766,Z1879,Z1879⟩,⟨(R Z2689 u20 20),(R Z7156 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u76 Z470 76),Z4415,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5363 u102 102),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2077 u102 102),(R (R Z5990 u28 28) u92 92),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2908,(R Z7510 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z719 7),Z4568,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1585 91),(R Z5557 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u76 Z2286 76),Z6773,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3372,(R (R Z7754 u28 28) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z4977 u78 78),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1813 u107 107),Z5684,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2548 121),Z6986,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4239,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z5265 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,(R Z5791 u107 107),Z1937,Z1937⟩,⟨(R Z2766 u125 125),(R Z7288 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u76 Z577 76),Z4455,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1336 u92 92),(R Z5385 u107 107),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2128 121),Z6338,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z761,(R Z4603 u107 107),Z761,Z761⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5588,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2339,(R (R Z6840 u28 28) u92 92),Z2339,Z2339⟩,⟨Z3420,(R Z7815 u116 116),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5620 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2429,(R (R Z6891 u28 28) u92 92),Z2429,Z2429⟩⟩,⟨⟨Z194,(R Z4056 u78 78),Z194,Z194⟩,⟨Z1034,(R (R Z5022 u78 78) u107 107),Z1034,Z1034⟩,⟨Z1833,(R Z5714 u102 102),Z1833,Z1833⟩,⟨Z2613,Z7026,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z368 71),Z4291,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨(R u71 Z2016 71),Z5818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),(R (R Z7355 u28 28) u92 92),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z620,Z4496,Z620,Z620⟩,⟨Z1475,Z5410,Z1475,Z1475⟩,⟨Z2195,Z6610,Z2195,Z2195⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7667,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4680,Z873,Z873⟩,⟨Z1732,(R Z5653 u102 102),Z1732,Z1732⟩,⟨(R (R Z2479 u64 64) u176 176),Z6923,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4107 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨Z1862,(R Z5743 u102 102),Z1862,Z1862⟩,⟨(R (R Z2664 u116 116) u123 123),Z7077,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),Z4384,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5349,Z1223,Z1223⟩,⟨Z2052,Z5845,Z2052,Z2052⟩,⟨(R u127 Z2869 127),(R (R Z7445 u28 28) u92 92),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z663,(R Z4540 u102 102),Z663,Z663⟩,⟨(R u126 Z1541 126),Z5530,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2256,Z6720,Z2256,Z2256⟩,⟨Z3319,(R (R Z7737 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),(R Z4929 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u102 102),Z5670,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2506 u128 128),Z6953,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4211 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1118,Z5250,Z1118,Z1118⟩,⟨Z1893,Z5771,Z1893,Z1893⟩,⟨Z2719,Z7163,Z2719,Z2719⟩⟩,⟨⟨(R Z491 u78 78),(R Z4426 u102 102),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5369 u102 102),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,(R Z6022 u116 116),Z2081,Z2081⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R (R Z7529 u28 28) u92 92) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4576,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1590 91),Z5564,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2295,Z6785,Z2295,Z2295⟩,⟨Z3378,(R (R (R Z7761 u28 28) u92 92) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),(R Z4992 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),Z5690,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2560,(R (R Z6993 u28 28) u92 92),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5796 u107 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R Z2771 u125 125),Z7299,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u76 Z585 76),Z4461,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1378 91),Z5391,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2151,(R (R Z6410 u28 28) u92 92),Z2151,Z2151⟩,⟨(R u121 Z2963 121),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z778,(R Z4613 u107 107),Z778,Z778⟩,⟨Z1640,Z5592,Z1640,Z1640⟩,⟨(R Z2346 u125 125),(R (R Z6844 u28 28) u92 92),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7821 u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4655,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2437 127),Z6895,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4072 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5027 u78 78) u107 107),Z1051,Z1051⟩,⟨Z1837,(R (R Z5719 u102 102) u107 107),Z1837,Z1837⟩,⟨Z2623,Z7060,Z2623,Z2623⟩⟩,⟨⟨Z387,Z4299,Z387,Z387⟩,⟨(R Z1205 u20 20),(R Z5331 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),Z5825,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2855,(R Z7375 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z637,Z4506,Z637,Z637⟩,⟨Z1485,Z5509,Z1485,Z1485⟩,⟨Z2207,(R Z6646 u116 116),Z2207,Z2207⟩,⟨(R u126 Z3207 126),Z7673,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z4688,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,(R Z5657 u102 102),Z1740,Z1740⟩,⟨Z2484,Z6928,Z2484,Z2484⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4114 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5204,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1868 u116 116),(R Z5750 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2669,(R (R Z7108 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z450,Z4396,Z450,Z450⟩,⟨(R u84 Z1227 84),(R Z5354 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2056,Z5854,Z2056,Z2056⟩,⟨Z2885,Z7454,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4548 u102 102),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z5546,Z1555,Z1555⟩,⟨(R Z2267 u12 12),(R (R Z6738 u28 28) u92 92),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3326,(R (R Z7744 u28 28) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z910,(R (R Z4943 u78 78) u107 107),Z910,Z910⟩,⟨Z1782,(R Z5675 u107 107),Z1782,Z1782⟩,⟨(R u57 Z2516 57),Z6964,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4220 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,Z5255,Z1125,Z1125⟩,⟨Z1914,Z5777,Z1914,Z1914⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7217 u28 28) u92 92),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4440,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u121 Z1280 121),Z5375,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z6094 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),(R (R Z7568 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4583,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1595 127),Z5570,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6808 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R Z7774 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z4996 u78 78),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1821,Z5695,Z1821,Z1821⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6997 u28 28) u92 92),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z340 7),Z4268,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z5280 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1986 7),(R Z5800 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z7308,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4472 u102 102),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z5395,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6462,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7636,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z782,Z4623,Z782,Z782⟩,⟨(R Z1656 u128 128),Z5596,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u126 Z2386 126),Z6856,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7832 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4664,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z5636,Z1718,Z1718⟩,⟨Z2454,(R (R Z6907 u28 28) u92 92),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4084 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R Z5040 u78 78),Z1058,Z1058⟩,⟨Z1846,(R Z5726 u102 102),Z1846,Z1846⟩,⟨(R Z2635 u179 179),Z7064,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u65 Z415 65),Z4305,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z5336,Z1212,Z1212⟩,⟨Z2032,Z5833,Z2032,Z2032⟩,⟨(R u127 Z2859 127),(R Z7393 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4520 u102 102) u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1496 u125 125),Z5522,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2243,(R Z6682 u116 116),Z2243,Z2243⟩,⟨(R u127 Z3257 127),(R (R Z7691 u28 28) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z4700,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1753,(R Z5661 u102 102),Z1753,Z1753⟩,⟨Z2491,Z6935,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z308 7),Z4192,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5227,Z1103,Z1103⟩,⟨Z1873,(R Z5756 u107 107),Z1873,Z1873⟩,⟨Z2677,(R (R (R Z7135 u28 28) u92 92) u116 116),Z2677,Z2677⟩⟩,⟨⟨(R Z461 u12 12),Z4408,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),Z5358,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5860,Z2073,Z2073⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7491 u28 28) u92 92),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z710 7),Z4560,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R Z5552 u107 107),Z1581,Z1581⟩,⟨(R u76 Z2281 76),Z6764,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,(R (R Z7750 u28 28) u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z4950 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1790,Z5680,Z1790,Z1790⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4228,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5261 u102 102),Z1129,Z1129⟩,⟨(R Z1922 u102 102),Z5784,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,(R (R (R Z7255 u28 28) u92 92) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z531 91),Z4448,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5380,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),(R Z6286 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7587,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4594 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5578,Z1614,Z1614⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,⟨Z3412,(R Z7806 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3854,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5000 u78 78),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨Z2592,Z7009,Z2592,Z2592⟩⟩,⟨⟨(R u7 Z344 7),Z4276,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5287,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,(R (R Z7322 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4476,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5400,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2180,(R (R Z6542 u28 28) u92 92),Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z7642,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z791 76),Z4631,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u1 Z1663 1),(R Z5608 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z6864,Z2403,Z2403⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,Z4641,Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5617 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),(R Z6879 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u76 Z185 76),Z3910,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1028,(R Z5016 u78 78),Z1028,Z1028⟩,⟨Z1830,(R Z5709 u102 102),Z1830,Z1830⟩,⟨(R Z2610 u116 116),(R Z7020 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4284,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨(R u71 Z2010 71),(R Z5812 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2838,(R (R Z7343 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨Z609,Z4488,Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5406,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2188,(R (R (R Z6562 u28 28) u92 92) u116 116),Z2188,Z2188⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R Z7650 u28 28) u92 92) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4673,Z864,Z864⟩,⟨Z1729,Z5645,Z1729,Z1729⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6920,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z269,(R Z4100 u78 78),Z269,Z269⟩,⟨Z1073,(R Z5049 u78 78),Z1073,Z1073⟩,⟨Z1855,(R Z5738 u102 102),Z1855,Z1855⟩,⟨(R (R Z2660 u116 116) u123 123),Z7074,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z4376,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R Z5343 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u127 Z2865 127),Z7425,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z653,(R Z4535 u102 102),Z653,Z653⟩,⟨(R u126 Z1533 126),Z5527,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2250,Z6715,Z2250,Z2250⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7722,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z4716,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u102 102),Z5667,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2503 u128 128),Z6940,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4205,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R Z5247 u102 102),Z1114,Z1114⟩,⟨Z1883,Z5768,Z1883,Z1883⟩,⟨(R Z2690 u20 20),Z7158,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u76 Z480 76),Z4416,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1268 121),(R (R Z5364 u102 102) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2078 u102 102),Z5998,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2914,Z7518,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z720 7),Z4571,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 (R u91 Z1586 91) 127),Z5560,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u76 Z2287 76),Z6775,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3373,(R (R Z7755 u28 28) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z958 91),(R Z4979 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1814,Z5685,Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z6988,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4240,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5266 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5792 u107 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2767 u125 125),Z7295,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z579 76),Z4456,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1337 u92 92),(R Z5386 u107 107),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2131 u107 107),(R Z6342 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2953 121),(R (R Z7592 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z768,(R Z4604 u107 107),Z768,Z768⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5589 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2342 u125 125),(R (R Z6841 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3422,Z7818,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5622 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2430 127),Z6892,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4060 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,(R (R Z5023 u78 78) u107 107),Z1041,Z1041⟩,⟨Z1834,(R Z5715 u102 102),Z1834,Z1834⟩,⟨Z2618,Z7056,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z369 71),Z4292,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,Z5308,Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z5820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R (R Z7356 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z621,Z4499,Z621,Z621⟩,⟨Z1479,Z5412,Z1479,Z1479⟩,⟨Z2196,Z6614,Z2196,Z2196⟩,⟨(R u126 Z3204 126),Z7668,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z881,Z4683,Z881,Z881⟩,⟨Z1734,(R (R Z5654 u102 102) u107 107),Z1734,Z1734⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6924,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4108 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1079,(R Z5199 u107 107),Z1079,Z1079⟩,⟨(R Z1865 u116 116),(R Z5744 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2665 u123 123),Z7078,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z436,(R Z4388 u107 107),Z436,Z436⟩,⟨Z1224,Z5350,Z1224,Z1224⟩,⟨Z2053,Z5848,Z2053,Z2053⟩,⟨Z2874,(R (R Z7446 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z4543 u102 102),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u126 Z1544 126),(R Z5539 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2259,Z6725,Z2259,Z2259⟩,⟨Z3321,(R (R (R Z7739 u28 28) u92 92) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z4935 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,(R Z5672 u107 107),Z1765,Z1765⟩,⟨Z2507,Z6955,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z320 71),(R Z4212 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z5251,Z1121,Z1121⟩,⟨Z1894,Z5772,Z1894,Z1894⟩,⟨Z2735,(R Z7165 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z493,(R Z4427 u102 102),Z493,Z493⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5370 u102 102),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2082 u102 102),(R (R Z6062 u28 28) u92 92),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2928 u128 128),Z7547,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4580,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1591 91),Z5566,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2310,Z6786,Z2310,Z2310⟩,⟨Z3380,(R (R (R Z7764 u28 28) u92 92) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z4993 u78 78) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨Z2564,(R (R Z6994 u28 28) u92 92),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z337 7),Z4260,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5277 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R Z5797 u107 107),Z1977,Z1977⟩,⟨(R u126 Z2800 126),Z7300,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z587 76),Z4462,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1379 91),Z5392,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6422,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7596 u28 28) u92 92),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4614 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1646,Z5593,Z1646,Z1646⟩,⟨(R Z2347 u125 125),(R (R Z6845 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z7823,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4656,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5630,Z1706,Z1706⟩,⟨(R u127 Z2441 127),Z6896,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4074 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z5034 u78 78),Z1053,Z1053⟩,⟨Z1838,(R (R Z5720 u102 102) u107 107),Z1838,Z1838⟩,⟨Z2630,Z7061,Z2630,Z2630⟩⟩,⟨⟨(R u1 Z389 1),Z4300,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5332,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2856 127),Z7378,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z638,Z4507,Z638,Z638⟩,⟨Z1487,Z5516,Z1487,Z1487⟩,⟨(R Z2210 u171 171),Z6650,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R u126 Z3208 126),Z7675,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z4695,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R Z5658 u102 102),Z1741,Z1741⟩,⟨Z2485,(R Z6930 u116 116),Z2485,Z2485⟩⟩,⟨⟨(R u7 Z302 7),(R Z4115 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5205,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1869 u116 116),(R Z5753 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2671,(R (R Z7118 u28 28) u92 92),Z2671,Z2671⟩⟩,⟨⟨Z457,Z4400,Z457,Z457⟩,⟨Z1228,Z5355,Z1228,Z1228⟩,⟨Z2061,Z5855,Z2061,Z2061⟩,⟨Z2888,Z7461,Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4554 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1556,Z5548,Z1556,Z1556⟩,⟨(R Z2268 u12 12),Z6744,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3327,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,(R Z4946 u78 78),Z915,Z915⟩,⟨Z1787,(R Z5676 u107 107),Z1787,Z1787⟩,⟨(R u57 Z2518 57),Z6965,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4223,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z5256,Z1126,Z1126⟩,⟨(R Z1919 u102 102),Z5779,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7247,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z519 u27 27),Z4443,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R (R Z6130 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),Z7572,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4584,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z5572,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6819 u28 28) u92 92),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3386,Z7798,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3818,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4997 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1822,Z5696,Z1822,Z1822⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6998 u28 28) u92 92),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4271 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5282 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1987 7),(R Z5802 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),Z7309,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4473,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5397,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2164,(R (R Z6494 u28 28) u92 92),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7637,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4624,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5602 u102 102),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6858,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3445,Z7834,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4665,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1720,Z5638,Z1720,Z1720⟩,⟨Z2459,Z6910,Z2459,Z2459⟩⟩,⟨⟨Z247,(R (R Z4086 u78 78) u107 107),Z247,Z247⟩,⟨Z1060,(R Z5042 u78 78),Z1060,Z1060⟩,⟨Z1848,(R Z5730 u102 102),Z1848,Z1848⟩,⟨(R Z2639 u179 179),Z7067,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5337,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2041,Z5835,Z2041,Z2041⟩,⟨(R u127 Z2860 127),(R (R Z7401 u28 28) u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4524 u102 102),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1497 u125 125),(R Z5523 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2244,Z6690,Z2244,Z2244⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7693 u28 28) u92 92),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z4701,Z895,Z895⟩,⟨Z1754,(R Z5663 u107 107),Z1754,Z1754⟩,⟨Z2493,(R (R Z6936 u28 28) u92 92),Z2493,Z2493⟩⟩,⟨⟨(R u7 Z309 7),Z4200,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,Z5228,Z1104,Z1104⟩,⟨Z1874,(R Z5757 u107 107),Z1874,Z1874⟩,⟨Z2678,Z7146,Z2678,Z2678⟩⟩,⟨⟨(R Z462 u12 12),Z4412,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1244 57),Z5359,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2074,Z5864,Z2074,Z2074⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7502 u28 28) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z713 7),Z4562,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5553 u107 107),Z1582,Z1582⟩,⟨(R u76 Z2283 76),Z6767,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,(R (R Z7751 u28 28) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z4967 u78 78),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1792,Z5681,Z1792,Z1792⟩,⟨(R u121 Z2542 121),Z6978,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5262 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨Z2757,Z7273,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z573 76),Z4450,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5382 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),(R (R Z6310 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R (R Z7588 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4595 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5579,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2332,Z6824,Z2332,Z2332⟩,⟨Z3413,Z7808,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3866,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1023,(R (R Z5002 u78 78) u102 102),Z1023,Z1023⟩,⟨Z1826,Z5702,Z1826,Z1826⟩,⟨Z2596,Z7010,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z361 71),(R Z4278 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5289,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1995 7),(R Z5807 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,(R (R Z7333 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨Z599,(R Z4478 u107 107),Z599,Z599⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2183,(R (R Z6546 u28 28) u92 92),Z2183,Z2183⟩,⟨Z3071,(R (R Z7645 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z794,Z4632,Z794,Z794⟩,⟨(R u1 Z1666 1),Z5610,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2405,Z6865,Z2405,Z2405⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z808 u78 78),Z4643,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5618 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z6889,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3911,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1030,(R Z5019 u78 78),Z1030,Z1030⟩,⟨Z1831,(R Z5710 u102 102),Z1831,Z1831⟩,⟨Z2611,Z7022,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z366 71),Z4287,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,Z5298,Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z5814 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z7352,Z2848,Z2848⟩⟩,⟨⟨Z615,Z4491,Z615,Z615⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5408,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2190,(R (R Z6566 u28 28) u92 92),Z2190,Z2190⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7660,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4676,Z869,Z869⟩,⟨Z1730,Z5648,Z1730,Z1730⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6921,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z270,(R Z4103 u78 78),Z270,Z270⟩,⟨Z1075,(R Z5052 u78 78),Z1075,Z1075⟩,⟨Z1857,(R Z5740 u102 102),Z1857,Z1857⟩,⟨(R (R Z2661 u116 116) u123 123),Z7075,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4379 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5346,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,Z5843,Z2047,Z2047⟩,⟨(R u127 Z2866 127),Z7427,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z654,(R Z4536 u102 102),Z654,Z654⟩,⟨(R u126 Z1535 126),Z5528,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2253,Z6716,Z2253,Z2253⟩,⟨Z3317,(R (R Z7734 u28 28) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z4724,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1762,Z5668,Z1762,Z1762⟩,⟨(R Z2504 u128 128),Z6942,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4208,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z5248,Z1115,Z1115⟩,⟨Z1885,Z5769,Z1885,Z1885⟩,⟨(R Z2691 u20 20),Z7159,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u76 Z481 76),Z4423,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),(R Z5366 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u102 102),Z6002,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2920,(R Z7520 u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z722 7),Z4572,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1588 127),Z5561,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u76 Z2288 76),(R Z6777 u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3375,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z961 91),(R Z4989 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1815 u107 107),Z5687,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2551 121),(R Z6990 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z334,Z4243,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z5268 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5793 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2769 u125 125),(R (R Z7297 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u76 Z581 76),Z4458,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1338 u92 92),(R Z5387 u107 107),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2136,(R (R Z6362 u28 28) u92 92),Z2136,Z2136⟩,⟨(R u121 Z2961 121),(R (R Z7593 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z772,(R Z4608 u107 107),Z772,Z772⟩,⟨Z1634,Z5590,Z1634,Z1634⟩,⟨(R Z2344 u125 125),(R (R Z6842 u28 28) u92 92),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3424,Z7819,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5623 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,Z6893,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4068 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z5024 u78 78) u107 107),Z1044,Z1044⟩,⟨Z1835,(R (R Z5717 u102 102) u107 107),Z1835,Z1835⟩,⟨Z2619,(R (R Z7058 u28 28) u92 92),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z370 71),Z4296,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2853 127),(R (R Z7358 u28 28) u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z623,Z4500,Z623,Z623⟩,⟨Z1481,Z5413,Z1481,Z1481⟩,⟨Z2198,(R Z6622 u116 116),Z2198,Z2198⟩,⟨(R u126 Z3205 126),(R Z7671 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z882,Z4684,Z882,Z882⟩,⟨Z1735,(R Z5655 u102 102),Z1735,Z1735⟩,⟨Z2481,Z6925,Z2481,Z2481⟩⟩,⟨⟨(R Z296 u102 102),(R Z4112 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1082,Z5200,Z1082,Z1082⟩,⟨Z1866,(R Z5745 u102 102),Z1866,Z1866⟩,⟨Z2667,Z7081,Z2667,Z2667⟩⟩,⟨⟨Z440,Z4391,Z440,Z440⟩,⟨(R u84 Z1225 84),(R Z5352 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2054,Z5850,Z2054,Z2054⟩,⟨Z2878,(R (R Z7449 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4544 u102 102),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1547 u78 78),(R Z5540 u102 102),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2264 u12 12),Z6732,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3323,(R (R Z7741 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R Z4940 u78 78),Z908,Z908⟩,⟨Z1773,(R Z5673 u107 107),Z1773,Z1773⟩,⟨(R u57 Z2509 57),(R Z6957 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,Z5253,Z1123,Z1123⟩,⟨Z1897,Z5774,Z1897,Z1897⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7167,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z4428 u102 102),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5371 u102 102),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R (R Z2929 u116 116) u128 128),Z7552,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),Z4581,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5567,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6791 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3382,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4994 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨Z2570,(R (R Z6995 u28 28) u92 92),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z338 7),Z4264,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z5278 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5798 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2803 126),Z7301,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z590 76),Z4463,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1381 91),Z5393,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7613,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4615 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5594,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u126 Z2377 126),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R Z7825 u116 116),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4659,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u127 Z2443 127),Z6897,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4076 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5036 u78 78),Z1054,Z1054⟩,⟨(R Z1840 u164 164),(R (R Z5722 u102 102) u107 107),(R Z1840 u164 164),(R Z1840 u164 164)⟩,⟨Z2632,Z7062,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5334,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2024,Z5829,Z2024,Z2024⟩,⟨Z2857,(R Z7386 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z641,Z4508,Z641,Z641⟩,⟨Z1490,Z5519,Z1490,Z1490⟩,⟨(R Z2215 u171 171),(R Z6666 u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨(R u126 Z3209 126),(R Z7683 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z4696,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R Z5659 u102 102),Z1746,Z1746⟩,⟨Z2487,Z6931,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z304 7),(R Z4116 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5206,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1870 u116 116),(R Z5754 u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2672,(R (R Z7130 u28 28) u92 92),Z2672,Z2672⟩⟩,⟨⟨Z459,Z4403,Z459,Z459⟩,⟨Z1232,Z5356,Z1232,Z1232⟩,⟨Z2062,Z5857,Z2062,Z2062⟩,⟨Z2897,(R Z7466 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z705,(R Z4555 u107 107),Z705,Z705⟩,⟨(R (R Z1579 u27 27) u63 63),Z5549,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2279,(R Z6746 u116 116),Z2279,Z2279⟩,⟨Z3351,(R (R Z7748 u28 28) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z4948 u78 78),Z917,Z917⟩,⟨Z1788,(R Z5677 u107 107),Z1788,Z1788⟩,⟨(R u121 Z2535 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4224,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,(R Z5258 u102 102),Z1127,Z1127⟩,⟨(R Z1920 u102 102),Z5780,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2748,(R (R Z7250 u28 28) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4446,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5378,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2100 57),(R (R Z6194 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2941 57),Z7577,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4590 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z5574,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2323,Z6820,Z2323,Z2323⟩,⟨Z3388,Z7799,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3823,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z4998 u78 78),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1823,Z5698,Z1823,Z1823⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4272 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5283 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1990 7),(R Z5803 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R (R Z7310 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4474,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5398,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2171,(R (R Z6534 u28 28) u92 92),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7639,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z784 u12 12),Z4627,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1658 u92 92) u128 128),(R Z5603 u102 102),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2401,Z6859,Z2401,Z2401⟩,⟨Z3446,(R Z7844 u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4666,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5639,Z1723,Z1723⟩,⟨Z2461,Z6917,Z2461,Z2461⟩⟩,⟨⟨Z263,(R (R Z4088 u78 78) u107 107),Z263,Z263⟩,⟨Z1067,(R Z5044 u78 78),Z1067,Z1067⟩,⟨Z1849,(R Z5732 u102 102),Z1849,Z1849⟩,⟨Z2651,Z7070,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z4307,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5338,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2042,Z5838,Z2042,Z2042⟩,⟨(R u127 Z2862 127),(R (R Z7413 u28 28) u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4528 u102 102),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1498 u125 125),Z5524,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2245,(R Z6694 u116 116),Z2245,Z2245⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R (R Z7695 u28 28) u92 92) u116 116),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z4704,Z897,Z897⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨Z2495,Z6937,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z310 7),Z4202,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z1876,(R Z5758 u107 107),Z1876,Z1876⟩,⟨Z2680,Z7147,Z2680,Z2680⟩⟩,⟨⟨(R Z464 u12 12),Z4413,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1245 57),Z5360,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2075,Z5866,Z2075,Z2075⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7505,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z714 7),Z4564,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),(R Z5554 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u76 Z2284 76),(R (R Z6769 u28 28) u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3357,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z4973 u78 78),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1794,Z5682,Z1794,Z1794⟩,⟨(R u121 Z2544 121),(R Z6980 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5263 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,(R Z5789 u107 107),Z1928,Z1928⟩,⟨Z2758,Z7275,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z574 76),Z4451,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,(R Z5383 u107 107),Z1322,Z1322⟩,⟨(R u121 Z2119 121),Z6330,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7589 u28 28) u92 92),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4596 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5582,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2334,Z6826,Z2334,Z2334⟩,⟨Z3415,(R Z7810 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3868,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1024,(R (R Z5010 u78 78) u102 102),Z1024,Z1024⟩,⟨Z1827,Z5703,Z1827,Z1827⟩,⟨Z2605,(R Z7014 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z362 71),(R Z4279 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5290,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1996 7),(R Z5808 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2831,Z7335,Z2831,Z2831⟩⟩,⟨⟨Z603,(R Z4479 u107 107),Z603,Z603⟩,⟨Z1461,Z5403,Z1461,Z1461⟩,⟨Z2185,(R (R Z6550 u28 28) u92 92),Z2185,Z2185⟩,⟨Z3079,(R (R Z7646 u28 28) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z801 76),Z4635,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,(R Z6867 u116 116),Z2406,Z2406⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,Z4644,Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5619 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z6890,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3966,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1032,(R (R Z5021 u78 78) u107 107),Z1032,Z1032⟩,⟨Z1832,(R Z5713 u102 102),Z1832,Z1832⟩,⟨(R Z2612 u116 116),(R Z7025 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4288,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,Z5301,Z1191,Z1191⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u63 63),(R (R Z7353 u28 28) u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5409,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2194,Z6602,Z2194,Z2194⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R Z7665 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4679,Z871,Z871⟩,⟨Z1731,Z5650,Z1731,Z1731⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6922 u28 28) u92 92),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z271,(R Z4104 u78 78),Z271,Z271⟩,⟨Z1076,(R Z5054 u78 78),Z1076,Z1076⟩,⟨Z1859,(R Z5741 u102 102),Z1859,Z1859⟩,⟨(R (R Z2663 u116 116) u123 123),Z7076,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4380 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5348,Z1222,Z1222⟩,⟨Z2048,Z5844,Z2048,Z2048⟩,⟨(R u127 Z2868 127),Z7428,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z657,(R Z4539 u102 102),Z657,Z657⟩,⟨(R u126 Z1539 126),Z5529,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2254,Z6719,Z2254,Z2254⟩,⟨Z3318,(R (R Z7735 u28 28) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R Z4925 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1763 u102 102),Z5669,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2505 u128 128),Z6951,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4210 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,(R Z5249 u107 107),Z1116,Z1116⟩,⟨Z1888,Z5770,Z1888,Z1888⟩,⟨(R Z2692 u20 20),(R Z7161 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u76 Z482 76),Z4424,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),(R Z5368 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u102 102),Z6010,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7525 u28 28) u92 92),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4575,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1589 127),Z5563,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2289 u107 107),Z6781,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3376,(R (R Z7759 u28 28) u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4991 u78 78) u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1816 u107 107),Z5688,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2556,Z6991,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z335 7),Z4244,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5794 u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z2770 u125 125),Z7298,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z583 76),Z4460,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1340 u92 92),(R Z5388 u107 107),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2145,Z6370,Z2145,Z2145⟩,⟨(R u121 Z2962 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z774,(R Z4612 u107 107),Z774,Z774⟩,⟨Z1635,Z5591,Z1635,Z1635⟩,⟨(R Z2345 u125 125),(R (R Z6843 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3425,Z7820,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2435 127),Z6894,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4070 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z5026 u78 78) u107 107),Z1046,Z1046⟩,⟨Z1836,(R (R Z5718 u102 102) u107 107),Z1836,Z1836⟩,⟨Z2620,Z7059,Z2620,Z2620⟩⟩,⟨⟨Z386,Z4298,Z386,Z386⟩,⟨(R Z1203 u20 20),Z5328,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z5823,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,(R (R (R Z7360 u28 28) u92 92) u116 116),Z2854,Z2854⟩⟩,⟨⟨Z625,Z4504,Z625,Z625⟩,⟨Z1484,Z5415,Z1484,Z1484⟩,⟨Z2204,Z6634,Z2204,Z2204⟩,⟨(R u126 Z3206 126),Z7672,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z884,Z4685,Z884,Z884⟩,⟨Z1736,(R Z5656 u102 102),Z1736,Z1736⟩,⟨Z2482,Z6926,Z2482,Z2482⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4113 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1088,Z5203,Z1088,Z1088⟩,⟨(R Z1867 u116 116),(R Z5748 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2668,(R (R Z7097 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨Z446,Z4392,Z446,Z446⟩,⟨(R u84 Z1226 84),Z5353,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2055,Z5853,Z2055,Z2055⟩,⟨Z2884,(R (R (R Z7451 u28 28) u92 92) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4545 u102 102),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R Z2266 u12 12),Z6733,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3325,(R (R Z7742 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z909,(R (R Z4941 u78 78) u102 102),Z909,Z909⟩,⟨Z1779,(R Z5674 u107 107),Z1779,Z1779⟩,⟨(R u57 Z2512 57),(R (R Z6961 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4216,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,Z5254,Z1124,Z1124⟩,⟨Z1911,Z5776,Z1911,Z1911⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7168 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z515 u12 12),Z4432,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5373 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7567,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),Z4582,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1594 127),Z5569,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6806,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3384,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3799,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4995 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1820,Z5694,Z1820,Z1820⟩,⟨Z2576,(R (R Z6996 u28 28) u92 92),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z339 7),Z4267,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5279 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z5799 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z7303,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4464,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u91 Z1384 91),Z5394,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6454 u28 28) u92 92),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7633 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z781 u12 12),(R Z4616 u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1655 u92 92) u128 128),Z5595,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u126 Z2380 126),(R (R Z6847 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R Z7828 u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4660,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z5635,Z1717,Z1717⟩,⟨(R Z2449 u107 107),Z6900,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4080 u78 78) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5037 u78 78),Z1056,Z1056⟩,⟨Z1845,(R (R Z5723 u102 102) u107 107),Z1845,Z1845⟩,⟨(R Z2634 u179 179),Z7063,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z5335,Z1210,Z1210⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨Z2858,(R Z7390 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z644,(R Z4516 u102 102),Z644,Z644⟩,⟨(R Z1495 u125 125),(R Z5521 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2242,Z6678,Z2242,Z2242⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R Z7690 u28 28) u92 92),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z4699,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1752,(R Z5660 u102 102),Z1752,Z1752⟩,⟨Z2489,Z6934,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),Z4191,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5223,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1871,(R Z5755 u107 107),Z1871,Z1871⟩,⟨Z2674,(R (R Z7133 u28 28) u92 92),Z2674,Z2674⟩⟩,⟨⟨Z460,Z4404,Z460,Z460⟩,⟨Z1235,Z5357,Z1235,Z1235⟩,⟨Z2064,Z5858,Z2064,Z2064⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7472 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4556 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),(R Z5551 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2280,Z6752,Z2280,Z2280⟩,⟨Z3352,(R (R Z7749 u28 28) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z4949 u78 78),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1789,(R Z5678 u107 107),Z1789,Z1789⟩,⟨(R u121 Z2538 121),Z6975,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4227,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,(R (R Z5259 u102 102) u107 107),Z1128,Z1128⟩,⟨(R Z1921 u102 102),Z5781,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2749,(R (R Z7252 u28 28) u92 92),Z2749,Z2749⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4447,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5379,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2102 57),(R (R Z6254 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2945 57),(R (R Z7578 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4592 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5575,Z1606,Z1606⟩,⟨Z2325,Z6822,Z2325,Z2325⟩,⟨Z3390,(R Z7801 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z4999 u78 78),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1824,Z5699,Z1824,Z1824⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7003,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z343 7),Z4275,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5286,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1992 7),(R Z5804 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2821 u102 102),Z7314,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4475,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5399,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2177,(R (R Z6538 u28 28) u92 92),Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7641 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z790 76),Z4628,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1659,(R Z5606 u102 102),Z1659,Z1659⟩,⟨Z2402,(R Z6861 u116 116),Z2402,Z2402⟩,⟨Z3447,(R Z7849 u116 116),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4667,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5641,Z1724,Z1724⟩,⟨Z2463,Z6918,Z2463,Z2463⟩⟩,⟨⟨Z267,(R Z4092 u78 78),Z267,Z267⟩,⟨Z1070,(R Z5045 u78 78),Z1070,Z1070⟩,⟨Z1851,(R Z5733 u102 102),Z1851,Z1851⟩,⟨Z2652,(R (R Z7072 u28 28) u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,Z5340,Z1217,Z1217⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨Z2863,Z7418,Z2863,Z2863⟩⟩,⟨⟨(R Z650 u78 78),(R Z4531 u102 102),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1499 u125 125),Z5525,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2247,(R Z6702 u116 116),Z2247,Z2247⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7698,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z4711,Z899,Z899⟩,⟨(R Z1759 u102 102),Z5665,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2498,Z6938,Z2498,Z2498⟩⟩,⟨⟨(R u7 Z312 7),Z4203,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1107,Z5235,Z1107,Z1107⟩,⟨Z1877,(R Z5759 u107 107),Z1877,Z1877⟩,⟨Z2683,(R Z7150 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u76 Z469 76),Z4414,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1256 u27 27),Z5361,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2076,Z5869,Z2076,Z2076⟩,⟨Z2907,Z7508,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z716 7),Z4567,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1584 91),(R Z5556 u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2285,Z6771,Z2285,Z2285⟩,⟨Z3359,(R (R Z7753 u28 28) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z950 84),(R Z4976 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1797,Z5683,Z1797,Z1797⟩,⟨(R u121 Z2547 121),(R (R Z6982 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z5264 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,(R Z5790 u107 107),Z1931,Z1931⟩,⟨Z2761,(R Z7276 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u76 Z576 76),Z4452,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1331,(R Z5384 u107 107),Z1331,Z1331⟩,⟨(R u121 Z2126 121),Z6334,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z758,(R Z4600 u107 107),Z758,Z758⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5584,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2336,Z6828,Z2336,Z2336⟩,⟨Z3417,(R Z7813 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3898 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1025,(R (R Z5012 u78 78) u107 107),Z1025,Z1025⟩,⟨Z1828,Z5705,Z1828,Z1828⟩,⟨(R Z2607 u116 116),Z7016,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4280 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5292,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z5809 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z7336,Z2832,Z2832⟩⟩,⟨⟨Z605,Z4484,Z605,Z605⟩,⟨Z1464,Z5404,Z1464,Z1464⟩,⟨Z2186,(R (R Z6554 u28 28) u92 92),Z2186,Z2186⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7647 u28 28) u92 92),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z802 76),Z4636,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1680 u161 161),Z5612,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2408,Z6874,Z2408,Z2408⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41974 ok41974)
