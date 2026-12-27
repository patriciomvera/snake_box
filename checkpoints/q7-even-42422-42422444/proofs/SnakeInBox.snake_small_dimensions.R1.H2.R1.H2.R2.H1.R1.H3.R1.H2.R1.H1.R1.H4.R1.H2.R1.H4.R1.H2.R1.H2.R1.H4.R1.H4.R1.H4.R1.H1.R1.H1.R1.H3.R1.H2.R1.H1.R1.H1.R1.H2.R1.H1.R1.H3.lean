import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 8265006124671624741008) (lf 8265042148516679974936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231151776) (lf 8265060181606887161914) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1008928926708908190) (lf 7453160222693544607756) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 1044931881714614408) (lf 116560715268124) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166948361) (lf 963880279876485192) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 130849266401300) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675923) (lf 11543085067) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 954873083708637228) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989007) (lf 1117010363788755030) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 104464342564896) (lf 8523817079) (lf 8523817079))) (node (node (lf 102815008776339) (lf 14362001419) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414164371814629418) (lf 8486484157588052852788) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287348809) (lf 1103489671985922086) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7453340386469849055280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 8043744270026546003992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 125356808634426) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709890896033) (lf 114358605185036) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 918828891648401546) (lf 3539315) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550758563) (lf 13422362652) (lf 12550758563) (lf 12550758563)) (node (lf 128106595131529) (lf 116561923784780) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257893) (lf 792716003695263766) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 837769590141796363) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 8412697176895033917484) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 126459138850916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 1044923081460219936) (lf 2039929) (lf 2039929))) (node (node (lf 2214846491) (lf 15435874311) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 8412553067204515938358) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224275530) (lf 2007128) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 130855037943876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 136349643374616) (lf 12148056197) (lf 12148056197)) (node (lf 125908377215173) (lf 14228652096) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 10334978068) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 3506559) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 1008926169741606940) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 14363033686) (lf 1679437) (lf 1679437)) (node (lf 827469) (lf 7010483408616565243930) (lf 827469) (lf 827469))) (node (node (lf 819742003801809042) (lf 102263037575179) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 29140480991253) (lf 9150404814656219037748) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 134699301928968) (lf 6107619411) (lf 6107619411)) (node (lf 140753864720572) (lf 7453250308979743342630) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 14966579355) (lf 8264916047727113371672) (lf 14966579355) (lf 14966579355)) (node (lf 69823216672799) (lf 14228570166) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 1103509466953613406) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 7453367415764194721854) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143286557491204) (lf 3342681) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 981883680853491740) (lf 15503646887) (lf 15503646887)) (node (lf 15503843529) (lf 136352327729216) (lf 15503843529) (lf 15503843529)) (node (lf 1099005867797004484) (lf 96762929217556) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 5435957257) (lf 125353654517788) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 7896017206044386557996) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301325) (lf 16644735096) (lf 121510062301325) (lf 121510062301325)) (node (lf 1666396739890462770) (lf 127553684439066) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10330573015638421454868) (lf 981896874993221643) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841255) (lf 7896125296833490157620) (lf 105015642841255) (lf 105015642841255)) (node (lf 134154714497220) (lf 1103496267982045206) (lf 134154714497220) (lf 134154714497220)) (node (lf 3252619) (lf 7453277332776530870314) (lf 3252619) (lf 3252619))) (node (node (lf 87045020344130017658339344) (lf 8412535036313332006936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 860289795624386718) (lf 1035927978309894198) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 69825364451415) (lf 7453277314084833198088) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 8560289163674697580624) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 954875281389748248) (lf 6644080675) (lf 6644080675)) (node (lf 1597507) (lf 963886880972783674) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7453178237092054122508) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1116994970222805020) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9150593976835685220424) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 693636811892932630) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403111059) (lf 837768490630152203) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 8265060173910305767468) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16040714443) (lf 125358956118106) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 10738139168) (lf 8523800679) (lf 8523800679))) (node (node (lf 981871590588432522) (lf 14630469639) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911276715) (lf 123157382692916) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106505241) (lf 1103512761730449446) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326221) (lf 1071953475720118320) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 9150548914451132366872) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940559313576148996) (lf 12483280954) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1153045214564941984) (lf 7231979437793722482700) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 117661971955740) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 119860458373196) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 114359276273686) (lf 16712016101) (lf 16712016101))) (node (node (lf 84023517546404981246148614) (lf 1026920777309929483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 15436071014) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307046488) (lf 107763145932836) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 1103509464806129726) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 127556905664586) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 116559775629340) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 10737680404) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 864774695634010119) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 1026943867054456860) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1026940576035799130) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 91269800181786) (lf 1957999) (lf 1957999))) (node (node (lf 963870386419851410) (lf 981890277923356683) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 103915996995749) (lf 954865387663999028) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430150867) (lf 16442818572) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 107763280150566) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 774702707247513624) (lf 1318945) (lf 1318945)) (node (lf 106115691405495) (lf 9150548930943806783542) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 9126969352) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 8781560010671462629438) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110511187370117) (lf 3490139) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879637157) (lf 1116991671687872540) (lf 11879637157) (lf 11879637157)) (node (lf 15503909059) (lf 7896125307828606435400) (lf 15503909059) (lf 15503909059)) (node (lf 1099005867796758692) (lf 13959299092) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731940489) (lf 8455946251) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 7084369473998944649260) (lf 7449600047) (lf 7449600047)) (node (lf 990906280989769868) (lf 119861129461846) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007219) (lf 999883785980543002) (lf 2007219) (lf 2007219))) (node (node (lf 87971199107208) (lf 112158642372619) (lf 87971199107208) (lf 87971199107208)) (node (lf 135802505322663) (lf 963886880570130484) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721043) (lf 16442982432) (lf 52232775721043) (lf 52232775721043)) (node (lf 3350935) (lf 7231979454286396899370) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972785569808) (lf 7084387477402337886232) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 175926223028256) (lf 7527136375461634375738) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424664186910) (lf 114358336749576) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3244331)))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 963886878691082264) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 116560715825210) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7453232280287582666764) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702000933650442) (lf 116561117970460) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027399365) (lf 126457259802696) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 720658409657204758) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 963869282075574283) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 963886880033259564) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 14630764634) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 7453340377673756033056) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 15033171975) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 1026919679543509044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769369) (lf 1103489672657010736) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260687) (lf 12751405118) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 981868290106933272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853827) (lf 8265042170506912530496) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 999876089399148556) (lf 1859683) (lf 1859683))) (node (node (lf 647179) (lf 3539321) (lf 647179) (lf 647179)) (node (lf 3020251149) (lf 126458065109020) (lf 3020251149) (lf 3020251149)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040878283) (lf 855766398478565398) (lf 16040878283) (lf 16040878283))) (node (node (lf 100615582834835) (lf 918836583665713159) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 126455380754476) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 1103464381204840456) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905708437736) (lf 122056797306916) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375596055) (lf 1008889885857382424) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 864791192469504054) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 134703731114058) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 127557308317776) (lf 3490073) (lf 3490073)))) (node (node (node (lf 882795696314450053) (lf 3359063) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10847144907794593103878) (lf 1116987273641295900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 981890280339488832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806309) (lf 90165859352596) (lf 6778806309) (lf 6778806309))) (node (node (lf 927837191354318986) (lf 981868287690473483) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 846771849111306380) (lf 15301640220) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082885) (lf 1026943874570682464) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 7453250302382673575962) (lf 16040911055) (lf 16040911055))) (node (node (lf 48929945346069) (lf 12885426187) (lf 48929945346069) (lf 48929945346069)) (node (lf 134153036538020) (lf 954868686198931508) (lf 134153036538020) (lf 134153036538020)) (node (lf 14698602707) (lf 134701180551188) (lf 14698602707) (lf 14698602707)) (node (lf 17249018049) (lf 122056931524646) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342732825) (lf 8043591147639215128600) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691372703) (lf 981884782781349942) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 7453160220494521352200) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 1044939574134636606) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13490069641) (lf 3244383) (lf 13490069641) (lf 13490069641)) (node (lf 15637815463) (lf 116560446799900) (lf 15637815463) (lf 15637815463)) (node (lf 126458200129730) (lf 1008922878186094664) (lf 126458200129730) (lf 126458200129730)) (node (lf 13208400242012188368994) (lf 15972810772) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 10805715081) (lf 900814488306286603) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 954865387127128108) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 9150593984532266614870) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 738678305724858400) (lf 1859795) (lf 1859795))) (node (node (lf 87971199107208) (lf 125358553464843) (lf 87971199107208) (lf 87971199107208)) (node (lf 1107989974220161190) (lf 1035944474608189492) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12618104419557713788950) (lf 1103509462792863776) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3383707) (lf 999892582073565226) (lf 3383707) (lf 3383707))) (node (node (lf 106113677861009) (lf 837753102030815256) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691421857) (lf 8412580091001303466042) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025195679) (lf 7453340364479616499720) (lf 123710025195679) (lf 123710025195679)) (lf 3178801)))) (node (node (node (node (lf 1138821) (lf 3162431) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1035944472729141272) (lf 12013854883) (lf 12013854883)) (node (lf 1859779) (lf 8412697184591615311930) (lf 1859779) (lf 1859779)) (node (lf 123710025212113) (lf 7453277316283856453644) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 1116998268757737500) (lf 12550774955) (lf 12550774955)) (node (lf 14027399305) (lf 963886882180743244) (lf 14027399305) (lf 14027399305)) (node (lf 1621353597059760200) (lf 7453232285785140805654) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 29139004465157) (lf 12080021515) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766673) (lf 1117009267364134956) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 126458870415456) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 882793493800976416) (lf 16712130743) (lf 16712130743))) (node (node (lf 1279039888305635348) (lf 15301640203) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 855786745484361882) (lf 12080627764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12691900407449987383320) (lf 16443228222) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195157) (lf 114362363281476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1008889887871205400) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 8043699256020504772672) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876195) (lf 720658405899026452) (lf 1876195) (lf 1876195))) (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1008923970718318620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 13691240524) (lf 14698520779) (lf 14698520779)) (node (lf 15973761194) (lf 8781559988681230073878) (lf 15973761194) (lf 15973761194))) (node (node (lf 118209782161559) (lf 1026922976333217803) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550824099) (lf 7084369478396991160372) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 16442785800) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 7453367401470543560740) (lf 2105533) (lf 2105533))) (node (node (lf 12819112095) (lf 7379472332187444281368) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956063) (lf 8412634131997808754742) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867162) (lf 1103512764549021776) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 15972810840) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 864790088797028380) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 1008911878103760960) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778560549) (lf 11408850964) (lf 6778560549) (lf 6778560549))) (node (node (lf 3288473613) (lf 14228217884) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 16643981340) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 15302557796) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 111061009776666) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 13422362631) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578662) (lf 864790092957876276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 134704133701652) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 810731504266543128) (lf 53330676293661) (lf 53330676293661)) (node (lf 864796144299327662) (lf 1008906380545622070) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001999) (lf 7453223270889304653832) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 1044946171204403274) (lf 3162407) (lf 3162407)))) (node (node (node (lf 106507) (lf 3375457) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 1116992771199516700) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852101) (lf 116561655349320) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726957799) (lf 111056580591636) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027071633) (lf 981879282806915083) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 8265006130714777223212) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 747685504979615776) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 14228217982) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 117659824472116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716439) (lf 1103496268921569316) (lf 16577716439) (lf 16577716439)) (node (lf 3260681) (lf 114361021104176) (lf 3260681) (lf 3260681))) (node (node (lf 864779649745617040) (lf 9150449835259330035736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115557105825) (lf 954873084648161338) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610245099679) (lf 8781559980984648679432) (lf 122610245099679) (lf 122610245099679)) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 1008911880453030032) (lf 8412616101106624823320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933595480224) (lf 8412634134196832010298) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1008928926440472734) (lf 6125012663782550487052) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1269899) (lf 3539297) (lf 1269899) (lf 1269899)) (node (lf 127554490237064) (lf 981886979388424220) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729259970569) (lf 119860189937736) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911075) (lf 84672461881366) (lf 16040911075) (lf 16040911075))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 7896107278036934131756) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 107762877497376) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 117656200593419) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 119858847760436) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769431) (lf 1103496269055787046) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 909823887658270768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 1026922978078392378) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345375905) (lf 9395961868) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6862972516324592599178) (lf 1026932871938015260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035209) (lf 8265105227498765598796) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 104463671476246) (lf 16712016103) (lf 16712016103))) (node (node (lf 47832447000599) (lf 864791188308672523) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 119858310889516) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 136354743648356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1693419988264484952) (lf 8560289137286418513952) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 102266795671606) (lf 12953559213) (lf 12953559213)) (node (lf 1558297154224275482) (lf 16443490398) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 114362765934666) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 10201579544) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853765) (lf 1117009268706312256) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 855768595756695572) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 3539327) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 1026940568519524380) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1117010369560117334) (lf 44535388921925) (lf 44535388921925)) (node (lf 827437) (lf 7453205266386399789082) (lf 827437) (lf 827437))) (node (node (lf 963857191877664914) (lf 900825483422728199) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 169328347856932) (lf 819754096684089396) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839151171) (lf 1103509461182251016) (lf 5839151171) (lf 5839151171)) (node (lf 69826975096895) (lf 96768163708966) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12819095703) (lf 8412490000317058220056) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 1117009268035223606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 1103512766159634536) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 882809986475393086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143287027277830) (lf 3359067) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875298467) (lf 1008905279020367900) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909065) (lf 12885934144) (lf 15503909065) (lf 15503909065)) (node (lf 1099005867797004452) (lf 12751192084) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 3288604689) (lf 126453166161948) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8043591158634331406380) (lf 7449468971) (lf 7449468971)) (node (lf 121509793800333) (lf 1736830) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 7453340374375221149722) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421454856) (lf 1026932871938015243) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015642841239) (lf 8043699249423435006004) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 1103509462121775126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3260675) (lf 111062083518506) (lf 3260675) (lf 3260675))) (node (node (lf 87046200935750735069642768) (lf 8486322012608304431128) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 104462731952136) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 1044957166320730200) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 8412634115505134338072) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1026937275756085306) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 87970325725196) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 102263037575196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 8486529204579442917448) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 8191048005539336503318) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 864790088797028363) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827023) (lf 1026940570264436826) (lf 1827023) (lf 1827023)) (node (lf 8523800663) (lf 122056528871456) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983952621706) (lf 14630469643) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276699) (lf 1008905281033994292) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882073) (lf 16443064362) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 107764890763326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 963853891597418520) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512599404548) (lf 1116994970625966138) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005126304) (lf 7453340366678639755276) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 119860995244060) (lf 3288703019) (lf 3288703019)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 10067050518) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517546408279848181766) (lf 12214255627) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 125355869110316) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 111061680865316) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4228112411) (lf 1032203) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350219) (lf 1103496271069052996) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 130855440597066) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 963864884028997660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 9150548936441364922432) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258211) (lf 909815090625380372) (lf 7047258211) (lf 7047258211))) (node (node (lf 1433759) (lf 900803497686532120) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 15033171996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5167996941) (lf 14631469146) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291535) (lf 7453232287984164061210) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1253401) (lf 1008911876090232839) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574692) (lf 102266661453876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698586323) (lf 1103496267310956556) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563509310) (lf 111061815083046) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 35736342749213) (lf 6862999526919656341528) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405487) (lf 963870384271835190) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832804045) (lf 909801896485748744) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 936853182003937342) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13490004101) (lf 3539291) (lf 13490004101) (lf 13490004101)) (node (lf 11208532105) (lf 98964502642716) (lf 11208532105) (lf 11208532105)) (node (lf 15503909071) (lf 112163608428616) (lf 15503909071) (lf 15503909071)) (node (lf 1892455) (lf 720916) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 810742494416699403) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 100067101294636) (lf 11879702699) (lf 11879702699)) (node (lf 990904631520952460) (lf 9150566962934502342742) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 1044919782925336602) (lf 2023651) (lf 2023651))) (node (node (lf 87971199107208) (lf 117661971955719) (lf 87971199107208) (lf 87971199107208)) (node (lf 135802505322647) (lf 981901279079645236) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 1103496268653133856) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 7453340383171314171946) (lf 3449251) (lf 3449251))) (node (node (lf 106113677910169) (lf 954865385784950808) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047604256) (lf 954868686601584698) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658228184424664121374) (lf 9127526408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260715)))) (node (node (node (node (lf 548883) (lf 3440955) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 981901277200597016) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8412679170193105797178) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 93467883945996) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745468587) (lf 963875879145439260) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 136352864600136) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 7453223278585886048278) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 945853788618670227) (lf 981883680853491723) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953460911) (lf 981901278542774316) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412365) (lf 1117012562812010586) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 7674701306558673305632) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 15033171979) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 126455917625396) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426767385) (lf 1103496269726875696) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293455) (lf 122058542137406) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 8412724187497681911832) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 109964048269376) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1044912086343942156) (lf 6913040483) (lf 6913040483))) (node (node (lf 385031) (lf 3187075) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1736732) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1026932873683042380) (lf 13893214411) (lf 13893214411)) (node (lf 16040681643) (lf 8191210135125922136086) (lf 16040681643) (lf 16040681643))) (node (node (lf 118207768879251) (lf 918836583665713163) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550856883) (lf 136350985551916) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 1103472077786349576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200461544) (lf 127554355527716) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 6375858207) (lf 1026904284635299864) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211759) (lf 954873084379725878) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 134704133767248) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 130855843250256) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 94566456066076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412634141899923931268) (lf 8412724209487914467392) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 11140382740) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 1035911486507892760) (lf 1187857) (lf 1187857)) (node (lf 846773498580074636) (lf 1117018059967332380) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510062301387) (lf 15034122336) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911023) (lf 765696604954247194) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143619768329) (lf 105561572507659) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 8043645206227906461748) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 134701314785300) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 127554489745446) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528777241) (lf 8264952076524132401176) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 8412724203990356328502) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034767) (lf 7453178234893030866952) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 1044942872669519940) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490135177) (lf 3277151) (lf 13490135177) (lf 13490135177)) (node (lf 15637733513) (lf 1026920777309929500) (lf 15637733513) (lf 15637733513)) (node (lf 126458200178888) (lf 1026937276695609416) (lf 126458200178888) (lf 126458200178888)) (node (lf 13208400238713586335782) (lf 909831583300042772) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 11879456905) (lf 918828887084204043) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 8412553061706957799468) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 125358687682646) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 91270202834976) (lf 1859763) (lf 1859763))) (node (node (lf 10738671752) (lf 1736711) (lf 10738671752) (lf 10738671752)) (node (lf 1107989974220161174) (lf 14228553780) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104422856248672278) (lf 1103473179177041956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 1044928579018358826) (lf 3178761) (lf 3178761))) (node (node (lf 123705863905425) (lf 954868684319883288) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 105565599039546) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025162959) (lf 855758701897170952) (lf 123710025162959) (lf 123710025162959)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3211583) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 14228324376) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 119859250413626) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 104463000387596) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 774698310208405636) (lf 3359091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082649251) (lf 105561572507676) (lf 102816082649251) (lf 102816082649251)) (node (lf 15638012041) (lf 1008922878454530124) (lf 15638012041) (lf 15638012041)) (node (lf 1621361843598311496) (lf 7453250300183650320406) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 83417800140907063963435012) (lf 12080734260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460881) (lf 8412679162496524402732) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 136354475212896) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 909815091565248544) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279039888305635340) (lf 15301959780) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 1116991672091082804) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 16443277380) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 13154058308) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 125354526933016) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 8265060184905422045248) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789635) (lf 10066509844) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 1026938369496236060) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 981902380738756694) (lf 14698537163) (lf 14698537163)) (node (lf 15973564586) (lf 1044917583902081046) (lf 15973564586) (lf 15973564586))) (node (node (lf 118208171532435) (lf 1026922978950807610) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 954863188640710708) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 1103489669972656136) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 909817290588504100) (lf 2007261) (lf 2007261))) (node (node (lf 14966595743) (lf 7527046284777389129752) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 112162400469046) (lf 69823216705591) (lf 69823216705591)) (node (lf 999920078253801626) (lf 134705073340504) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 127558247841886) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 900818886352863260) (lf 15503515811) (lf 15503515811)) (node (lf 13893181635) (lf 125357211287616) (lf 13893181635) (lf 13893181635)) (node (lf 13134550210374361710628) (lf 909820588183601172) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 5435957261) (lf 119852807454727) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1032220) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 1117018066141511780) (lf 121509793849485) (lf 121509793849485)) (node (lf 974899) (lf 114359544709146) (lf 974899) (lf 974899))) (node (node (lf 48930482233365) (lf 13422362635) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578646) (lf 954873084245508148) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330785989) (lf 134705744510996) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195139) (lf 7674755353052736733222) (lf 3195139) (lf 3195139))) (node (node (lf 53328528744465) (lf 6863008534118911098904) (lf 53328528744465) (lf 53328528744465)) (node (lf 864796144299327646) (lf 125356540198966) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825498701911) (lf 91268592222216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211559) (lf 1071967769371279434) (lf 3211559) (lf 3211559)))) (node (node (node (lf 221195) (lf 3408225) (lf 221195) (lf 221195)) (node (lf 15637815433) (lf 100064014286876) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 114355115524116) (lf 16040927463) (lf 16040927463))) (node (node (lf 14027202705) (lf 1026915279751708683) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1035945570495938646) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 93469226123296) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 981902372551442443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1531963) (lf 9150548929844295155764) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 134701180977188) (lf 14967038103) (lf 14967038103)) (node (lf 3293449) (lf 11811881008) (lf 3293449) (lf 3293449))) (node (node (lf 1008894837821472912) (lf 864774699795087384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197630113) (lf 109963645616186) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708973774) (lf 675616911396077580) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 109961363914776) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231053472) (lf 112162668904506) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1004422578034032798) (lf 84671790792716) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1400971) (lf 3391845) (lf 1400971) (lf 1400971)) (node (lf 127555161342088) (lf 1026922976333217820) (lf 127555161342088) (lf 127555161342088)) (node (lf 57730333810761) (lf 8412724213885960978504) (lf 57730333810761) (lf 57730333810761)) (node (lf 15504007335) (lf 7010456384819777716246) (lf 15504007335) (lf 15504007335))) (node (node (lf 1812127763) (lf 94566456066059) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695947) (lf 123159932829786) (lf 1695947) (lf 1695947)) (node (lf 8121147479) (lf 111061412429856) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1026940568519524363) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 9150566944242804670516) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287348761) (lf 134701315194918) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260685) (lf 8191264192615101841456) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 29140078338083) (lf 8412679151501408124952) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 126456320278586) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153045214564942032) (lf 122055186694156) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 1417261) (lf 13690830876) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 117661435084876) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 107762206408726) (lf 15638257865) (lf 15638257865))) (node (node (lf 84022336846697872777953286) (lf 918834384642424843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 8412724198492798189612) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 15301853284) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161192) (lf 91270471270436) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228128799) (lf 15436177510) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 9150422830154240180278) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224209946) (lf 16443572328) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 13556711498) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 819749693805658140) (lf 15369281669) (lf 15369281669)) (node (lf 125907571875973) (lf 116561118478400) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859779) (lf 909811792090447892) (lf 1859779) (lf 1859779))) (node (node (lf 1302667) (lf 9328361479) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 14630469660) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 117661972283478) (lf 5436448843) (lf 5436448843)) (node (lf 630829) (lf 720660608680460314) (lf 630829) (lf 630829))) (node (node (lf 963870386017198226) (lf 918839882200645643) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 169328347856916) (lf 7084387492795500675124) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107586627) (lf 1103512759717183496) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 7453277330577507614758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 94568200896536) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 116560447389750) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832853197) (lf 7453115184498247565320) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 909831584239665214) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907717) (lf 3391835) (lf 9731907717) (lf 9731907717)) (node (lf 127005875364007) (lf 1026919677798285340) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430101699) (lf 1116998269160849472) (lf 14430101699) (lf 14430101699)) (node (lf 9003056068993060733092) (lf 13153894420) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5436088337) (lf 229387) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 98967589650476) (lf 4228243495) (lf 4228243495)) (node (lf 990906280989769924) (lf 136353669955704) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007267) (lf 855768597501820954) (lf 2007267) (lf 2007267))) (node (node (lf 10330573015638421438472) (lf 1026932874555457612) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 8265060178308352278580) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155184283844) (lf 16442933274) (lf 134155184283844) (lf 134155184283844)) (node (lf 3293443) (lf 11409227818) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919820304) (lf 100065759117336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 12214845494) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 107761266884616) (lf 69825364451359) (lf 69825364451359)) (lf 3162411)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 3422871587) (lf 112160387203096) (lf 3422871587) (lf 3422871587)) (node (lf 1614019) (lf 14228602938) (lf 1614019) (lf 1614019)) (node (lf 53332689952801) (lf 7453205258689818394636) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 900825483422728220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101532535098123517960) (lf 125357748158536) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870068535266394278) (lf 87970996813846) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161207443) (lf 116560312565771) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 9150503889449974857772) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1958095) (lf 126458467762266) (lf 1958095) (lf 1958095)) (node (lf 8523800631) (lf 127554087092256) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 14630871130) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 8486529193584326639668) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 1103509463463952426) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 111063425695806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 873787397950750852) (lf 3522881) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 55528894275589) (lf 8265123213309972791320) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953940561512800755716) (lf 954873085050814528) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1153045214564843680) (lf 855760900920426508) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 253963) (lf 3473785) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 123159530176540) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175202411205714526218) (lf 123158993305676) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016073) (lf 127553416003606) (lf 16712016073) (lf 16712016073))) (node (node (lf 84023517546408279781031942) (lf 100064014286859) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 9150611975841031946284) (lf 12550840499) (lf 12550840499)) (node (lf 114912724066449) (lf 16644030584) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284712) (lf 114360215797796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375596059) (lf 810731499300290584) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 105565330604086) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350171) (lf 134703328460868) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408153) (lf 13959364688) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1008900880973791260) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 8412697187890150195264) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139264549) (lf 87966836064276) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1695903) (lf 116558434230296) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 1117015860944044060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1117012568583372890) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291503) (lf 747682206444732442) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143619768341) (lf 1008911876090232843) (lf 18143619768341) (lf 18143619768341)) (node (lf 134153036538034) (lf 7379562419573154644020) (lf 134153036538034) (lf 134153036538034)) (node (lf 14295916739) (lf 134699570364428) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884026638398) (lf 114360350015526) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 53328528793629) (lf 7084360455804573614104) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691405471) (lf 119858981978166) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008927827197329612) (lf 74772696432648) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3244321) (lf 8191291221909447508030) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10268844169) (lf 3162463) (lf 10268844169) (lf 10268844169)) (node (lf 15637733541) (lf 837769590141796380) (lf 15637733541) (lf 15637733541)) (node (lf 117661570236610) (lf 963886881912307784) (lf 117661570236610) (lf 117661570236610)) (node (lf 61029942616163) (lf 14898937876) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 819749698637578284) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989720716) (lf 8412724221582542372950) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 1071941381092212762) (lf 2023635) (lf 2023635))) (node (node (lf 10738671766) (lf 117661971955723) (lf 10738671766) (lf 10738671766)) (node (lf 135801968320663) (lf 1008922876843917364) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856315822162) (lf 134700912541728) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3514795) (lf 855777393594843178) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954585) (lf 8412553050711841521688) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926222913568) (lf 8043645209526441345082) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195735) (lf 122054918258696) (lf 123710025195735) (lf 123710025195735)) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1008922874964869144) (lf 15235063971) (lf 15235063971)) (node (lf 1663171) (lf 117660227125306) (lf 1663171) (lf 1663171)) (node (lf 1585320401457250336) (lf 7453250294686092181516) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431523) (lf 1026926274868150300) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490495625) (lf 13422805064) (lf 13490495625) (lf 13490495625)) (node (lf 66527500755017) (lf 738672808166719510) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004465171) (lf 1026919677798285323) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 1008922876307046444) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 125359358771296) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130791) (lf 855771896036704288) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 123153758814219) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844155546) (lf 1035926878798266420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12691792317210438467608) (lf 134701986283568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326223) (lf 127556100358206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 123155503644696) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 9150485886046581620800) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 1071933684510818316) (lf 6778806339) (lf 6778806339))) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 136353669906460) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221763) (lf 126457528238156) (lf 120410282221763) (lf 120410282221763)) (node (lf 15235375275) (lf 909809594007109654) (lf 15235375275) (lf 15235375275))) (node (node (lf 100615985504407) (lf 963872580610506763) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 11543756844) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 1103473177297993736) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 7231979450987862016036) (lf 2105589) (lf 2105589))) (node (node (lf 10805829787) (lf 10200776728) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211743) (lf 109963377180726) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410684874907) (lf 1103503968455868496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 14898937944) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 819754091852234780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 909818389160312852) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957193) (lf 83571339624459) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 125352782102556) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1117015867118256224) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 7453277323980437848090) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48930482233367) (lf 116561654906887) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 8265006135112823734324) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 134701985955860) (lf 14430134419) (lf 14430134419)) (node (lf 141303889002688) (lf 130853024677926) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 35736342732817) (lf 98966247473176) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701915) (lf 87970057289736) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 8560226109981379395658) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900803498022609028) (lf 3318163) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879620745) (lf 1035927976698888220) (lf 11879620745) (lf 11879620745)) (node (lf 126458200178882) (lf 14228717640) (lf 126458200178882) (lf 126458200178882)) (node (lf 131407277777123) (lf 104459510726676) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14026940553) (lf 918828891312324652) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 102266124582956) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1026938371241181270) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 7453232291282698944544) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1736715) (lf 1269787) (lf 1269787)) (node (lf 1107986125593821334) (lf 1117009267901005876) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967038163) (lf 16443015204) (lf 14967038163) (lf 14967038163)) (node (lf 3211529) (lf 1071950177185234986) (lf 3211529) (lf 3211529))) (node (node (lf 123708011454617) (lf 8412580072309605793816) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744817) (lf 9150449853951027707962) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025162911) (lf 7674755336560062316552) (lf 123710025162911) (lf 123710025162911)) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3244351) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1117009266021957656) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 123157785346106) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490641) (lf 107761535320076) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918813498284261508) (lf 3391859) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452195) (lf 116561654906908) (lf 11745452195) (lf 11745452195)) (node (lf 128107132035269) (lf 14228750412) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 765694405930991638) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10182728842672787832836) (lf 1116991672963498036) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864788446912544912) (lf 117659287601196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 15033417824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 8191264183819008819232) (lf 16577781943) (lf 16577781943))) (node (node (lf 1279039888305586188) (lf 1117018061242564708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107381) (lf 954865387798216758) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 16443326538) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 122058944790596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1026904286380720152) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 112163071557696) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789603) (lf 82469277843476) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 3408255) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 14362001436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1008923978503028822) (lf 14698504387) (lf 14698504387)) (node (lf 15168258218) (lf 1071939182068957206) (lf 15168258218) (lf 15168258218))) (node (node (lf 118209782145171) (lf 12482723851) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 8043600170231632674868) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 1103492968507588616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007229) (lf 999889283538681892) (lf 2007229) (lf 2007229))) (node (node (lf 10671579287) (lf 954857689203441688) (lf 10671579287) (lf 10671579287)) (node (lf 69823216705567) (lf 981901279213862966) (lf 69823216705567) (lf 69823216705567)) (node (lf 990912328639266970) (lf 134705744511064) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 130856782774366) (lf 3326235) (lf 3326235)))) (node (node (node (lf 79791760533807327459983364) (lf 3227993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 918833285130780700) (lf 12282355879) (lf 12282355879)) (node (lf 15503794371) (lf 1026926276613275712) (lf 15503794371) (lf 15503794371)) (node (lf 125909316706469) (lf 93464394285076) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 119852807454731) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 136347898544156) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301381) (lf 125358553677924) (lf 121510062301381) (lf 121510062301381)) (node (lf 811059) (lf 10335485978) (lf 811059) (lf 811059))) (node (node (lf 48929945329673) (lf 13422911560) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512780695877238806) (lf 8043681235024925491252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 16442900502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 909818390100131878) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293657) (lf 7084369463003828371480) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144299262110) (lf 1026920779055136822) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825498701903) (lf 7453232278088559411208) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 999913472794493008) (lf 3227943) (lf 3227943)))) (node (node (node (lf 352267) (lf 3440993) (lf 352267) (lf 352267)) (node (lf 96768164659336) (lf 864793387331960860) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 117661166649416) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 122052099637268) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7674638256168252833928) (lf 1026915282369413164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 136353804124246) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 7453250305681208459296) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 1026938369496236043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576050203) (lf 8265123228703135580212) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650839) (lf 1103509463061299236) (lf 16577650839) (lf 16577650839)) (node (lf 3326217) (lf 122057602613296) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079192) (lf 954873082366459928) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305052832) (lf 7896125300132025040954) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8265145767599913156766) (lf 9395404812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375413))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 9150485864056349065240) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620096835744) (lf 9150503897146556252218) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1843297) (lf 7010456379322219577356) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3457383) (lf 1663115) (lf 1663115)) (node (lf 127555161325704) (lf 12482723868) (lf 127555161325704) (lf 127555161325704)) (node (lf 48933703852041) (lf 123158724870216) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 7453178242589612261398) (lf 16577847527) (lf 16577847527))) (node (node (lf 5570224147) (lf 819754091852234763) (lf 5570224147) (lf 5570224147)) (node (lf 1369129474381430828) (lf 8043699245025388494892) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 114359947362336) (lf 8121147447) (lf 8121147447))) (node (node (lf 837756402512576650) (lf 1026940571136852058) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414162721943142426) (lf 981883683269722164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 1103509463195516966) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 999895880608448560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 117657945423896) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 127552744914956) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 26941055131685) (lf 1117004865827602460) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8412697194487219961932) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 111060741341206) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 84023517438318590189256710) (lf 116560446799883) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 123156845821996) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573325) (lf 136354877866086) (lf 123709085573325) (lf 123709085573325)) (node (lf 206716307161176) (lf 7453232293481722200100) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 864795044787683500) (lf 954868686333149238) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1558295504352788506) (lf 16443621486) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 122059347443786) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 918828887084204060) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 8265105220901695832128) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859747) (lf 84668301131796) (lf 1859747) (lf 1859747))) (node (node (lf 1433739) (lf 837753102903230488) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 119855223881756) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 1008926177526284378) (lf 44535388921869) (lf 44535388921869)) (node (lf 200117827764268) (lf 90170288537626) (lf 200117827764268) (lf 200117827764268))) (node (node (lf 963870386419859607) (lf 963875879145439243) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 169328347742228) (lf 7527109350565335220276) (lf 169328347742228) (lf 169328347742228)) (node (lf 6107586579) (lf 1103473177566429196) (lf 6107586579) (lf 6107586579)) (node (lf 1720444884563640414) (lf 104464745218086) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966841503) (lf 9150359763266782461976) (lf 14966841503) (lf 14966841503)) (node (lf 96114251522628260181950494) (lf 117659958689846) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305045) (lf 693629111150739464) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 8191264200311683235902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10268778629) (lf 3440987) (lf 10268778629) (lf 10268778629)) (node (lf 1035927981531652258) (lf 12080021532) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503843523) (lf 954875284610973768) (lf 15503843523) (lf 15503843523)) (node (lf 1099004218327990436) (lf 13556596756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5436219409) (lf 1138716) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 6863008545114027376684) (lf 7449468967) (lf 7449468967)) (node (lf 936861435992506508) (lf 8412697199984778100822) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 8191210137324945391642) (lf 2007251) (lf 2007251))) (node (node (lf 88520954929289) (lf 13690830859) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1103509462390210586) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 127554758180906) (lf 3318163) (lf 3318163))) (node (node (lf 87046201075363972919787536) (lf 819738703521300504) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 1116992771602710582) (lf 175926223028272) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 111059801817096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 918817895323631640) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1117009268303659066) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 91268860657676) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994520702001000833034) (lf 918839882200645660) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12101532535098593320968) (lf 9150611991234194735176) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908841) (lf 7453205264187376533526) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 116560313278516) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381414416) (lf 918828890439909420) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 130852622024736) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 119855223881739) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 125356405981236) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287234073) (lf 16443113520) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 114361960628286) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 119856968712216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342723) (lf 7896107289032050409536) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214430625952) (lf 7453367388276404027404) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 385035) (lf 3506553) (lf 385035) (lf 385035)) (node (lf 3020251173) (lf 125358553464860) (lf 3020251173) (lf 3020251173)) (node (lf 12175256455500754599946) (lf 125358016593996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117020816129425608) (lf 7453340372176197894166) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 87421443301523) (lf 864793387331960843) (lf 87421443301523) (lf 87421443301523)) (node (lf 12148170915) (lf 1026915281496997932) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 1103458883646619656) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754200477940) (lf 11006574628) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 4228112407) (lf 116558433320984) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 9150449851752004452406) (lf 35738356244511) (lf 35738356244511)) (node (lf 121510733373595) (lf 1103509465208782916) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424537) (lf 122059750096976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 11543085084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 119859653066816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778806341) (lf 11006148628) (lf 6778806341) (lf 6778806341))) (node (node (lf 1695919) (lf 981868287690473479) (lf 1695919) (lf 1695919)) (node (lf 846773498580123788) (lf 123153758814236) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436448781) (lf 119860995539034) (lf 5436448781) (lf 5436448781)) (node (lf 1648378493358686254) (lf 93468823470106) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13745439023113) (lf 1026926274868150283) (lf 13745439023113) (lf 13745439023113)) (node (lf 134152566751396) (lf 7527136372163099492404) (lf 134152566751396) (lf 134152566751396)) (node (lf 14295916691) (lf 1103509461450686476) (lf 14295916691) (lf 14295916691)) (node (lf 17249018081) (lf 11140792358) (lf 17249018081) (lf 17249018081))) (node (node (lf 53330676293663) (lf 954862087250018328) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691372719) (lf 9150566945342316298294) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 82472499068936) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 999903577189843006) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110511187435657) (lf 3211615) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879637129) (lf 864791188308672540) (lf 11879637129) (lf 11879637129)) (node (lf 126457663258818) (lf 981901280421822536) (lf 126457663258818) (lf 126457663258818)) (node (lf 61029942616103) (lf 15570108436) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 7084387488397454164012) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 90170691190816) (lf 2023603) (lf 2023603))) (node (node (lf 10268885128) (lf 119860995244043) (lf 10268885128) (lf 10268885128)) (node (lf 855784546461073558) (lf 1026937275353432116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103367511432038939215151126) (lf 1103503965234642976) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 909820589123387434) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 102264782405656) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421873) (lf 8265006138411358617658) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025195727) (lf 127552476479496) (lf 123710025195727) (lf 123710025195727)) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1026937273474383896) (lf 11476983971) (lf 11476983971)) (node (lf 1728707) (lf 9150548933142830039098) (lf 1728707) (lf 1728707)) (node (lf 1585320401054597152) (lf 96766418878476) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 12885426204) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 1117002667207360584) (lf 15638077641) (lf 15638077641)) (node (lf 66527500738633) (lf 91269531746326) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004497941) (lf 12080021511) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686289) (lf 14228488236) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 1026943868799320160) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130775) (lf 8191210140623480274976) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888187405) (lf 15301640199) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 136351522422836) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 103972048137830297584074776) (lf 1103509463866605616) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3178773) (lf 111063828348996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 9150593950447406153752) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 7896125303430559924288) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 693636807732150292) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 3020201997) (lf 14228111388) (lf 3020201997) (lf 3020201997)) (node (lf 13758980291) (lf 136353133035596) (lf 13758980291) (lf 13758980291)) (node (lf 15973761226) (lf 8191264178321450680342) (lf 15973761226) (lf 15973761226))) (node (node (lf 118208171548823) (lf 981886979388424203) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388627) (lf 1116987274044571692) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 1103478674856214536) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 855774095059959844) (lf 2105565) (lf 2105565))) (node (node (lf 10805829783) (lf 1116976278524887064) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 900819989488533558) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867210) (lf 1103509466014089296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 15570108504) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 837768490630152220) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 9150593972437638709312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139018789) (lf 91265370996756) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214731789) (lf 109960491499548) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 15435874332) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 123159530422368) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 104463939911706) (lf 974947) (lf 974947))) (node (node (lf 48929945346057) (lf 1008916274136809479) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437260579116744491030) (lf 105565196386356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 2007060) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 7231979452087373643814) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 9150395792063801491480) (lf 53328528777233) (lf 53328528777233)) (node (lf 7084410014100092207262) (lf 9150593966940080570422) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034719) (lf 7453205256490795139080) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309861) (lf 8781587038866296668234) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 15637815461) (lf 12214255644) (lf 15637815461) (lf 15637815461)) (node (lf 1646665) (lf 1117009269243183176) (lf 1646665) (lf 1646665)) (node (lf 15638257891) (lf 107758045659156) (lf 15638257891) (lf 15638257891))) (node (node (lf 11879587985) (lf 963864884028997643) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 837764097147093036) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 126458199326806) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 7674593220167616217120) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 32437673631771) (lf 14228111371) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220062870) (lf 116560313172020) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14430134423) (lf 1103489671851704356) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 111062486171696) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454609) (lf 105563317338136) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744801) (lf 864793391492759610) (lf 141300197744801) (lf 141300197744801)) (node (lf 122610245099727) (lf 8191264170624869285896) (lf 122610245099727) (lf 122610245099727)) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 116558434123800) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1008908579568877626) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 111060070252556) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550791339) (lf 1008916274136809500) (lf 12550791339) (lf 12550791339)) (node (lf 114912455598217) (lf 1117009269511618636) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659657) (lf 7453277321781414592534) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10182836929063844724740) (lf 98964502642699) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 1117015861346893920) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577650871) (lf 8560226086891635212320) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302559) (lf 125352782102539) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 8264979114614571089974) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 16443375696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 126454038577176) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 963886881375436864) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892579) (lf 1044917583901540372) (lf 1892579) (lf 1892579))) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 103915460059301) (lf 1117010363385823260) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1026938377012543574) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857051963562) (lf 87971265249306) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 118209782210711) (lf 12483387450) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1103496267042521096) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 93469628776486) (lf 1810621) (lf 1810621))) (node (node (lf 12819095707) (lf 7895981166252251250712) (lf 12819095707) (lf 12819095707)) (node (lf 69823216672815) (lf 1008922876978135094) (lf 69823216672815) (lf 69823216672815)) (node (lf 999919527894007962) (lf 134706147213400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 130857453863016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 116560312565788) (lf 15503581351) (lf 15503581351)) (node (lf 14430101705) (lf 126456722931776) (lf 14430101705) (lf 14430101705)) (node (lf 128108474179749) (lf 11811553300) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288473609) (lf 123151744991239) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 954862088592195628) (lf 3154468903) (lf 3154468903)) (node (lf 114912724033677) (lf 15436775526) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 122056126218266) (lf 679987) (lf 679987))) (node (node (lf 48930482233353) (lf 116561923375115) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503480342) (lf 109963242962996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134155184283858) (lf 1103489670912180246) (lf 134155184283858) (lf 134155184283858)) (node (lf 3227907) (lf 8191264187117543702566) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293649) (lf 7379517368183718068248) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 126456051843126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909938767) (lf 7453250292487068925960) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 1044949469739286608) (lf 3260711) (lf 3260711)))) (node (node (node (lf 614411) (lf 3490145) (lf 614411) (lf 614411)) (node (lf 127555161342116) (lf 918836583665713180) (lf 127555161342116) (lf 127555161342116)) (node (lf 57730333745221) (lf 9150548940839411433544) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 127550328864788) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 11543085063) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 864785694911365164) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 14362329174) (lf 1712335) (lf 1712335)) (node (lf 2007221) (lf 7453277327278972731424) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 1026938372113596502) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 8412697181293080428596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951382) (lf 16443031590) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 127555160834096) (lf 3178765) (lf 3178765))) (node (node (lf 1008911880453079184) (lf 7896107267041817853976) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231151792) (lf 8043699252721969889338) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008928926708973726) (lf 909804095509004300) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p35209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc02f518b80a6054c0935189a24e212a8c3c2ab051d46163c580baa18f431c128518388de11dc02f489d916e2274370517380a645ca8c0c37d078545fe89387f4a2fb4304031517b881a11b28bcc0dd22ef014c03151758ace181c2fd5173806a016a875c05321d545c61f2830ca2df183429050d580a643ec43a87e1049e004400290d4a1f7014c3bd87a921f5207e449881e8ec302ec3b081e6a2db43bc3db516b90ea1fb28b4c1ab00f645a241ac8a3106945a61e1817b104221d43dd5103a20602ea8b3c78d017545968a283eca2c744a40f0516180a60354046805d22bf449c3c1515d820a0492145c37d0515456e2a085d10b4545662e88d16a2af0bbc1ee515580fa0a2a8a9c3b107cd454645e8811916e20428a7c8930fd54536046914b8fda21d43c35149810203b416290d6a28f07d43175145915220a23b4c769109d450e43a8764a28314f4309513f8e021c9284ac8bd10cb22dc432480fa12a203a454c8ab11511e4e3c980ba90af215c44088c0a0ab0c8c1a247e58fca4154182513d8416443e88790c4a1370f9c84d880ea27742ac1a151398e16176c3a5513786460d0a89ac1bf07c144ce19483bb070522e645d88b9215944c628180d0a25f03a487f51258646449286fc28d0176437c3f3512d91661f92895c8a30fb944a63e6912791461dda88ac057222944961a190890705448e45d880ea243125403a511f819a0f8288ec343223742ac3925119851a445e3f390f506114456019805aa22722d43c0511180fa015c10587f1221f0a34886c7db221722d43f3510980ae1fc2883c08101de026a882c1a1032602ec04791038f1622cc3bf510181b20acc18450ff8102011404d476981761da43ca478f8f1e02ea3ecc7d90fe143f63b383088fe3082c128475981761e2c3ac87f1061143ee02d8003024943e6046830521ef1e0487ac8b50fe543ce04390f189fa03423fcc7f9017543be45187a4a1db1e94451878e8ff31e4482381248ecf1d9c3fc47a191661e823aec0550eb943ae02d90c1817643043b950e991261ee2868d0d10fb1439e0d48124a1cb0be41ba50e391661f62870c8b50f69437e45a878ca1bb0fcc1ee50db8f92078a86cc1e101761d8686087c88ebb041405d878b0f1a1e3c3ac875d0ec21f243da87a503c605f42e88126a1af012c04d47a78f4e224c3ef50d5824a016c869c7a121a322cc3b950cf8f961e6645a8798a19b126403a50cb89fe0342864c7670fc1431e3f080bb0ece1e4a0c5c0830315063e041818ea18b082c127418f8212063a861c30501761fc4860c8b30f1542fe05f80c107c13fde041818e901b071c285860487b71c047fb43d987b6032c1ec455d8dfa10ec2e5855c8edf1dbc4065089a112203a397c6fd0e5d42f610c821b0ded42ee84c87718ee222e285cc06d02e142de0e98612a16b0e0c36f85a2a16704e41ba50b18e061a5439150af82f20662856c7010e9541d683a880ea157229c3ffc8b70ffd429637f90a48ed722a43b5882907cd1dc63b888a50e4d42a617f83e6a14f1c3c2b650a586560d32851c0cf0c0541fe38c907ea1431b7c1a2509f8e021c9a84ed03f0059426e3b88824a1331c343a5509783ba0fa284ac771104a0fa2849c3e906b6424641288079176201a847c1d907d14236090816aa10b0e74842480190020fa43b58828a11722e4844c8bb0ff9421e1908344a10b1bf4196834ca107048c1ad50818e2e41fe3a8907d8df21cba44fc89f0dc11ec643188bb0f7d1db63b687b0a0f721a44408814a0f322ec431507790c641d645d88a4a0e71dac405835a90a322ec42850718f8641be4558800a0db048c2b7506b85ea0a8a2a3c547084a005c41888b30ead41a62e284b909c9419e308853d915222ac43e45338a66030c29e46618df61982832c70d076e0d62831c211057e0a8a830c57b0aea044a82fc7370e7e171c0fe81fb03720ffa809c41520254176657905b996e1a4465a47338e9e1cca82cc30920af1f6482ac8b30fe1414e1cf8396a0a302fc0618600a09f142c0e2857b0bf920664598818a09b0e8c3a0504b818603340fd504988de1c6c236504791261e9a33fc46f0cef19dc33f86f6a08b0e74196834aa08706ec3005041819200b281fc213042a1bda81ec71b0a0a11ba81dc50508d940e607881b702ce07e281bc50f01a140d62e484e8a0671bac378857ea0631404817c1bb0bf940b63a88732a0571c54398502989e2147a813c5d50c29409607881b702ce07ea436c8b310d9080e2e484ec83fb080c05f81fca0472bf41cf8bf4a0431be4399501f8c3e4076280853aa037032c0ff501987f2405e07b831ca02b0bc436a5013810e141425f50118c4618843a0461d8c3a18643a0500f8dfe090c334500d8afe1c6c8055003810e103c801500b89fe12442ffc40d08dd17ee2ff80cd0bf53ffe27f8ffea01306ec30f85010c01401e27f849908dd401607a849f00e9400e26884fd097d400627f849908d93ffe24c853a9ffb085c1514885916e22127fdc5c90e813fe6294853101a13fde39287491feb22947f9c8bb11713fc6382858b0e4d3fbe08881889fdb334c2c18cc09fd71c1c3934fe98a9a153c0164fe78db60d0a7f2c32907560e02625c21705e6099a623c5d1186315042d04c2f985e160c2c38c30985f30bc2c68c46986b312c62b85811869) (ReplayFast.packedGroup 6 0x3d046ee8ef51c220df406f819300620aa42ef40bb81763b4470a8f411bbe396c793819501be01ec01991150eea22d43c0808f0d8a023205dc1b705b601f405d8e451d96374c704803300ae082c06f82a9051a1fa43f388a3116a1ddc3ee87f31d3e4314182814b076a05040148e9a817701f40db82db03560df472a820b05221fa445180bb0282052c77140bb85b601f41be820b05221f9c45a878d0fd2228c3ee877700ae06ac01480ff0f763d7c06f80bb0fe213bc3358dff0066460a6ffc66b09de37fc01891829ebf372c0ca8dc49cab01f47088e550552040c0ca828f229e05ea74cce991eed3d7603d8103032205ea74cce991ec53d6e307848723393d66322802c9e8b057c7b74f2782ba3dba77fc77711461fd41864e999d323d2c76c820b00fa0b6c1be82910fce22d43f98f0505560c2a74cc07d05b61ee41e38f4b04163a640a58ee311461fa4148837d1db13b8e3bb8de71cce3a7e06f91149d3306dc0a0801b1d313a6e02b807d0fd21f9c45188b50eee1f743c6805f0fe202ec23b866b09de11ba74cc0eb0102027404d81fb03f21d4c2e483a30e821b9435e47b98f723dda3f5c1b702ce05023dcc3c71e961ee47b1472b8e2e1caa3dcc2db00fa082c3dc87eb1c32382476182a91c970a343f388b50fe60c2a70cc20b05b6387c78280d90552064c3f64de19bc2064c0c88dfe9bc338340ca8e4a8fdb01f41be82910fda21d43c387bb00060232185c2db06151fae76c820b00fa0b6c1be829101d243fc15287ea90373c140c88e668fd71f9c45a87f305b63c14185c0e306151ee6105807d05b603c40db8167028203fc3dc87eb1c120364154828d0fce22d43f9830507c607e23f5c20b05b61eec70f87d9832a399a3ddc07d03560df48eb817a8f7303c481c902521fe1d4c1d183fe8f6b01f43e787cb112622d43f587b5232d1e9687a87e68bbf453414743c78bbe3e343ec8ed51e8a3d8474f807b03560df4082805705ca082c1aa82910f721fa43f387ed114622d443a87a510361eec431812d23020f1c0bd814b07c607442f08eff1f0a03c40dd81f88fb31f646f08e191ec53a1e06c8057040a0acc82c824e9c330b6c03e820b1c323a1c700837d05221f9c45a87f3055203641844e1986aa082c03e805705b6386470482a9221d38661aa820b00fa015c16d837d2231378616d8f411d963a64708807d03560df408282a9051e1fb443a87bb02f6065472a47d98fb23d8c76c820b00fa015c16d837d05221fa445187dd23723a9a431c1ab00ae0d548ae47d9808a03a47a08ecb1d3201f41be81ab0fb2039c0718f5b1dea3d746f08863029643326f0c37d01d20b6c7934863820a01543f487ed114621d43d287bb024e05fc2b3856b0b363d7c30f90308fb33d041be80e905b643fc79382a5222d0c2e1f2830a8bbf177c7c6406380ae018c23a87730cd622cc3ec406380b6018c01b847722f63f023dcc07b23b1177e6f08e9b1e8a3d046ee8ecb1d320b6c03e837d00a6037c0d581050f7205fc0bd859b0bbe3bd40a983e510c63d7c70c87e90fce228c45a87a50f96462c8ba81e69c33037c029807d05b60a44002805b0eee228c3fa917090c7041403e8ee3230d177e2cd80df00a601f416d8089039203ac79387e90fce228c45a87770f4a1e342ef80bb1ebe13bc70c81270ace150481785a10c3e218c7ae8f5b1176121c3df805d006606722efc7e7116a1e343f488a30f4a177a793c07d01020a441478207054a435c7934ee38fd21f9c45188b50f4a1e347ac81268f73037c1be807d05b61edc3dc88a311261ddc3f58291000a014c8da8e549d3747441728e9b1ba63b5474380df035e43540a78e449d370b9402b807b23aa06ac1728e9b1ec1378677191d11bc1177e06f805305b602ec2ef8e19024d3786771913d1dc601ec0d58de11e8a3d046ee8e991c220b6c1be805305520a3c3f488a30f4a457470cc1571eb937860d5807b00ae0b947b58de11ec23a7c70c837d0416041406a803105221fa43f388a3116a1d7c3d287dd0f1a005c0968255017610242b3866b09de11d27b5c2e500ae01ec7b591d586fa082c88cc2910fd2228c3ee90c49ed70b940d58e9ba3aa3a6a7acc5df01753b8e7ac8f811dc63dac6f88e2b05b201ec10580df0552446289ececb1daa3824768805705ca01e4154913ca3b305fc8ebd14f052147566ef80df21aa055c7b751d38c02180c2a885bca29f453c3dc482190ea2082202c7370e7e0ffa1fec4050e720ff28e8cf4b239f0d547534845904621123d9c8b30f65450e03c80d9056600ec04647e1802e450c3f051cd8202053409251cb8052115a8e4c083038246fa8e3c1b701a147160988112a00b012480251c385660364861425180ae09423c8c791017547060b68074a19703ec86551bf81f64692881d103012129b653683b714f946f618980d08f3b224c3ce51bb87ca07828dcc355218946de18b80d0a36b053c02d51b385fa44c28d8c50d01a146be0fc8628a35b130429b51ab85be4312420c8b5108146a604282eb01a1469e07b81faa34b140406851a38af60dd2876c0bb21da049a8d0c36707c1467e23e851aa33b018c8cdd12903cd2a361f28a8ca33314043025197852200440bd5195806202428c9d1270fd14646423851c8f2b1e5405d518f87c60c728c6c745078d1e2e05d878b1166)) (q (ReplayFast.packedGroup 6 0x1d02008c37d05c21ecc896919300220a428cac3f305de03b4162831ca3270df40d5817aa3230f7c1998396879b0f34068518b85de071c8df5187838e44f274cc207051a3a6411851858daa460e31f86bc9eef15242ae40bb81763dda8c0c1c3236545d6335846ea2e3050c014846ca2df0d4c70a516383c6023c8b0d1130f9502ee05d8f62a2bb104c22a514d8a1e0c1a8a5c36b06c61bda815c50b205544f617e9036a233142c2bd8472a22f18e435e51158f361e0a05dc0bb1db144468bb91890a353d7689481e28557142c23640bb81763d2c07182ab1eb93bf61568efca21f1e6c08e510586460e02881c4cd011d43fe2e5855ea1f313fc23650f586861ffc41383e6a1cf183c0f150d7824e411c3b150c789fe14d261ac0eb1869431606080bf07b941ae0158452a0c71e843cb5045907e436a81fc83f232140f60ad8fa49d97071c765503b824e45b40be4fc18d7a18e4323824a9d3f103423a40bb9d3e02ec7a580df1f8140c602d80311c3d40be10590e3225a40b6127829106a60dec1eb502b8af611d274fce9f1e09407e0bd914f05213ff61bd817a9d3f02ec7a58e9f1fdf399c0ae8fa49faf40fc1254fd5a1a238527c2d12700bd3c9e28685fe9d3f3c9c02580eb1d3d3b4606f84871da13a7e10582d71cce3a7c3b9912d1ffa0a32793cf2b01be0b5c1538f269ebf1d943fe40bb9e9602ec80f8fc0860f0bf436a40bb9e0a0c1c7a58f5f1bce039c07580bb010201147ea82791c96052c03a81b9111e12647c24fd581d6052c022807501ce3fba7c2cfd50cde3e147eb4f5f9ebe379a6ecce671d4e05447d243079bb20c1c80fc0d91c3d0c1e6ec83071e093ff6152809a860f0c1c6f347f389fe11d2183ce4b017606e47a5820b05ae223c14687e9221644ac3f9824f06a63ff413c830707c63ffe7d4866f1d963eaa7fec20b05ae0a343f490ef111e19ac07380a900ae01f47fe81671cce3a9c7d18f2b1f4a040c01f81270ad61d7c2b38fa70812140423a4ffd808a039c06980751fdf09fc2518fa29bb33d2c6ec8fc18416387c1548ed49f0b0bf48d84dd99e0a3d2c7af8dd89f03103424984549ed7012c07582c9013537660758f5d054a0a9c6ec804b01353d7e7258f5e9ec3009c085834d0495384670a87a71c213d7e7a58f5d84163b5616b8ed49eb7449c02d45df8342064401985de9e8b03bc26f809e9e83103422a4f27840e00d4146919300b53bf601d8207011a452c14643c780fa0a9c10383c69deb464c02f4ee385ae081c76ad1170519104e20984110ded3b4627a851c9d970bf41ef4ec3837207e274dc8070ff93a663ea87e89c8b06547224e5b90fe184245dc2d901b200ec15988ba9cab03e429a4c35a02214ea1bbc1430e3e0dc205dcf4b01760d4c1bb8f4b01760d4c61a8f629c970a948974c35986a3b62722c1030f7530d610582d91c2a1f6c885829106fa3e321bbcf811daa3d84170837d04160a443f4912b049d0dbe1b786ef06ed1d760d6875c985f014c7ad43c785ae0f1a3f6c2e10fd922ee03c90f8916f01e48e148b580f2440a459c057218d22ae06b91048a8f15142a348a3a07a15fa3ddc2e10f750a2e03e828a914303848cf489f89e645ba257c07f095d226e03c9160913330bc61a48978346473244ac1a32315224e03c9194911f0b7c888405f80a6017a02dc05300b50186029806080bb014c02e417b80f605ea127c057049d024603c8090851b01f4146417d80f605f20bfc07b02fd023603c808c895b01fc256425580ae0952129c05704a504b602a812c824f0154093412980aa04a2095c0550255049602a8124895701fc255408f80f2023a148c07d05210a3e03e828e8e571be439548899156227a42ac8ab10a920ee455883a901722ac40547af91561eba3e0c8b70f811d7e451875e9103228c444485d914621723eac8a30fa91e6e451879a907f22cc8c2475791661d5a417c8b3107d20b6417882c902f20bc40b4805905e20123e3c82f0f8d21fe440887e90d3220443447c591021f12443c899110d20f644c883c8ecb22ec3b248239046225a446c823111921de411887690c3208c430484f9046213a41cc823107121d643a8894911721d444547d790ea1f5a439c89310e5217e449885e8f9f224c3e7475b916a1d6a419c8b510651f4e45a87d28dc32284370476591361b82363c88f0d8d005e3b280168ec71d8c00b475f8ebe005a3adc75b002d1d5e3ab80168bbf037402985de9c330df40d582e10785385602b91aa9c23041402a90e69bff06847ae472f8e2e1cba6efc08520d51cce37c87329bbb1be481547f1810a418a3f3c6f920591f9607a8ffe8fbb03e480f44bf810e12fa051c0810145027e040809e8cc71bec331434f8dfe0d3a151c08505451ee60428ffc8abf1bf42af409d8102027204dc0810135028604080a08cd31bec33446658df61992333c6fb0ccd159637e85648ac31bf42b045638dfa158a1a6c6ff06990d4637f835086971bfc1a5472d8df21cb2398c6f90e611e360418fee8313020c0c441878106061a0c6c08303191e0637f90448eef105481d40bb81763e321e3c7e5051902ee1e387b91d3202ec7bb43b582be078a05dc2db01760ed47658e091da23b0c03c82a90416392a1dac1ab076a015c70c8ddf1c2a3bf406f803107ca064c7a285dfa2c6016a1dac07b05b6) (q (ReplayFast.packedGroup 6 0x1e32313c62d0e6e189a70cc08d22c2078a708c7e70e6607fa706c5510b8217b42db4df182e605026f3c1b5030d0aae206857b0555376606d803d099a02423ebc187031604442db40bb854e3b8a008cf6300223fbc05d87d7002137468dc90389b8b00d402f481b8c8e3d623ecc0cb03f11f5e733903d1e090f5e177831c8177379c76c80bb00223d2c0a580f707ae206c1f98ec287af46e481c8dd88523106420b86f6802300447b1422f845e1f5c3d440119db200441eb80d51c3e00441eb80bb0522037478280e11f4601640dc83f305de020406981f903fe1884311816f1bf2149c05082c70fb10a4600883d701c202940558f4b1f46399c081803305223e32463c3fb07f21d02148c20b00ae0df414887e9224e44ac3af80612212102423b866b0fdb13fc23743d787ae3b623ddc3550fd90f5e0088f4b01760f5c3dd48638a92158a3eccd9d0e810f5e4318de707ae387c06b8f0487af0fcc81c8e1f0fb20f5c75348639bce02ac431808105de231c0e18f0501ca432c7d148c7814a02ac78280e51f4609d47958ea704160414733803f118e1fa4725828c918f082c02b912b0ebe4424204866b200d218e0dc83f3041644bc152828d0fd244ac13d8e1522120d4c7ff481f903e38623ddcf4b0176004405587bb118d206e6e28f8c8f77206c6f387d90f7640e48dc8dc51c551eee10587bb1c3e44bc152828d0fd23e348d88ea68f7737c46e883551c210ac6868824e80c70cac1a540119ec63d2c05d801100c63b6415881a1033e0bbc16f820b0f76218c706803100b61dcc871912d1c2a0a441a9837b07c13786285847490c71eec158819f05de0b7c1f98de08f770ac472287bb01da02040d681a105de218c78e850b1bf139160d0819f05de0b7c8b98773205e0fcc782475d892611ba158c75d0561144e279883e8563082c16f8513051a0ac470f4de1a05e1dcc818475d8eba3c146f08e669bf3070c06847bba32a3caa3aec1b907e603b404082ef0eba1eea031ced900223d2c05d806301da03dc6fc8f8c9c5f00c423e84cd00ba38068af808e9bf346cc16f820b06fa144c1484df78efa213c2904dd3838a0502031c0111e96018c0d582df041639cc081803300b61dcc3ba912d0f320a440bb811c80c73d2c00882df0416018c289829106fa38ac018805b0eea1e646e98e728a270b7c03e80570fd2442c893912b22ce016c8bb910909de00dc01884770cd617fc717406381763d2c00880630a25375e178831c80c7375c0318f111bc239ca6fad09107cd378608180330322016c3abc7750f320472031c08105be082c03e8057036e39cc081803300b61dcc41f875709de102406882f100c63f242bd84fb1f8d375e16f820b00fa015c1be82910fd2442c8a491272256459c8b9805b22ee4424277803708ee19ac2ff8f389ba7040c6e5c195023937161058e1f1c8a399a289c2df04163714757837d05221fa4893917300b63a4c01885129b8b0b7c8da90d506aa3e32289d1491c0100467a580bb00223b6428980f31bcd144e2898de68ebb13bc06845138eba144a3f5c7a121b51d763ae82df0fd637823dac6390cc11d761f9903905be1f6477e83d71b95144e3da875d0f6a387c0e182ef0102034428981a1035a142c78e451383860bbc16f820b00ae144a3aece1f0102218c17782df041601f402b8dc50eba3a3c6e98dd70f261e448b587cf051a0784152918e9baf071c75b80cd05de13ec8c28eb88ebb020443182ef05be01f47828dd3019a071c7d3875d09f646147d54dd385be01f402b80d109de1eec1f190d89b8b218c17782df041601f402b91ab0a260a9406681c7051a223c3f4910b0cd643bc8b38dc51d6e13ec80a8eb89b8b04140938fa70ad63e92431c1a103523a3a3dac7b507e640e23ddc2df041601f402b878f0f2644ac8b5902c87af06e41f982ef05be082c0d48105203e0dec1eb83531c211ed60dc82ef1d4e0b7c10580570352387c289c07d010244bc06882a509de437a008cf4b05be082c03e805701761eec07980ed01ee03ec6e98df11bae37148d98df506fa064c3da901f052200440f1800322161dfc8b38513011d1eee3dd8ed88fdb015c44b87a9219238523ddcf4b041602ec43187bb0fd637dc6f882b10fd937de16f8de19dfa09d47954dcb84ea3a4a3f5c0891bc11eee10587d90f7637c47228dca8f773e3416f820b06fa1eec14880ff0fd244ac6fb916f0fd537de8e88e14918f3e3410587bb0206399a431c0bb1e960b7c105807d00ae467c46391b31d3237c46e2837d01020a443f4910b21de459c43184ef1ba203440e28df709f646146fc4e999c3e46cc16f820b00fa015c89782a5051a442c8b38f8d010213bc068820b05be44bc152828d0fd244ac022809d2292470c26f82df04f63cac7d48f970cae010c74c51c3a38607147d384f31f45470e8e78e14a3730c5489748c7a33e3d2c16f820b00fa015c4638df11b8a0df40d5808105221fa488590ef22ce218c27791c71ba1231e7a582df041601f402b80bb237238ac1be81ab05221fa488590ef22ce218c2778e01036e059c81c80d1118e0fe41ca51b985be082c89782a5051a1fa4877831520723e344318ea6a36b06ac0d48eaea36706ac0d08f10a36343bc43151aba25e375c0c88dcaa33f02ec17886baa33b0354018805aa32f0b8c3c751938b96) (ReplayFast.packedGroup 6 0x4bce01c80d725e54c3e378856290c7172c4314f5d82a63d7402d530d85660242985c5e7261321dc3d547698ed2147a983c205049d4c1638287269167082c459510985be4422981c8b9227d4c060aa81a303cd4bfe383911b210d49ce9399054a5fb229c3ff9086a5f71a8422a52f98c6e198a455c07b11554bde3ff8346a5eb172c8cf52f3832e4452978c54923a3172c8e852ef8e021d1a976c4b90d6d4bae1d890aca5d31ffc1a15115811e445408e52e790024152972c8330ee94a2e38c928aa1eb0c8487a4f5f9ebe0d0a971d17f06114b861d48378a5bf20cc21252dd8d5a1cc296dcdeb02aa373a96bd2d725b3054c0ac8e3aa5af39240a78e8c9cb71d2c72d88c0a5ab0edc84c92d387ce4b4641688c290f3214443c5093835206ac84952cf873e0e4a966c20505ce09427c2c51b1f0a212a965c04501d201d2964c01f004a00ac963cfe90ac14b1627884c30956109441a8842a587410423752c18a1a11ba8d0c2f923414afe26c92bd881e12fa95dc103032a05f295cc59f02fd46360d982e9231904b60d4810502594ade02a81b10f254ad6075809aa567107437b52b18b66404a957c2df04a940ee0d481050322053481d52ad83ba4aae78e87288d631ac437b52a99ff21892953ccb50d8a2cc2952c0f90c5147ee1cd91fa96df2dbc557caaf022e285a3d8c143004203420cdc7b103354a8e1cd8740a543152494fc71f0ded4a763a9904c8fe71fcc252529b8e3e15fa94cc1b924254a5e3808722a3c718e488b91e30d6d4a5625c84ea8d3f18dc34f51df8cc6198402791dea52717542d044458866111401651cb8036472a948c3b707d14a3e02680a2a307021c0429182a51b1c54945c7510e594a2611d8350a50f3d9c71382a91efd4a16376907c8d3f1a7c3305267819202f4043808124cd4a0e0fa816ca50322947f8527f83ea101a93ec52b0c5d49ee0398170a4ef021c04291170102009400c927692cb1b144b252798d921d2247ece491c82064c6fe48f591fa23d293bc4eb09d214ac22a48fd810e021447e5275868a49ce40288b10e4d23f6360911711f949c61d1926ca4df0c8408b8344a4d7171c8cf508387760f6a71cc8a70ffe44da4b2c087010a1b0c4b24e37810e020c2e1926a921f23644668117121d37ee71b8dfb032638e2389c713210549b60408085059d49ae2a585bca4d3020404282d08ceb19d437b5259810a03240638087230a1aea4b2d11712c9381e92c8e06a0e71c1c9344e2d9cea06547164ec1a0e622fa703ce071d811dbe3b7835aa4d30d6c393876f8ede22c28cac6ff2329499e29d84e8a4cb00c402e915f1125498e3838329068a3a6c1ad52618e0e0ca41d59092a4bf1b2435d525d8e2e41f2444c889117d47ce1d191f2a4b71cfc2034e439dba388c0c98f089c0f390c0cb8e06a4b3386c0c98f00a4af39ac76e81951c4549568698124a4a7087410f86f6a4a31744927c86510f6184a926c0fb0a711d76206875ca49717148f5524982ae04aa923c0ed057a027a922c1bf071a061a921c7090e91490607b923f8372034291ec0f7247706ec06852399f3611f47d652378a1a11ca91ac4ff0a6d48ce17582b924630844151437f86fe2272917c04700e9324634b8c90a45b1b0c692522b8d2a1a4464652299a46489e3618b32917322e44525225a42603440418396a12b3c747f5435fa12a168a1abc3570db60d7a911c031098e023a910c59f0955487e41187eea43b1a24133521b8e9e1d020bdc1a9020a05ea90cd1890a39485e8af808ca42b010408e5213810a0bd4068521181be016a3abc4810eae0172907c38b07b1483617783dea1db0154876520b820206540d4817b22da049a904c04f00594556320871d0ded0c6618c83a3012e0b3a3d2c2d7060a1e948aa520785ae081c153828ca40b06f40848148a407142c23951e18a0a4782900c71920f947fe076809ea3fb41bc41451fb87920ccc1c850bb877642ea8fcc2ef07c147de2879014a3eb184c43f88c0a3e70c5420351f184760d2a8f7c7510e8147b62e38562a3d715442dc51e9887a19828f3c54b0ab9479617a83dea3c70bdc3f851e1882a11ba22cc6a90e59113e227801f08b1477e2078450a3bb175430951db8b86152c2af51d9897238322d4c5e10b51475e2a58562a3ab0ec41c251d1888e158a8e7c71f06e547362a48560a387176c2c18612a37311042b251b58742090c1a851b38ea618928d8c07302e546ae19083b706b5467e2a4855ea32b0e843a0518f86560d3a8b7c3a1069945ae2238666a26b1c7c09c8372a1b70a6482950d98c721ada86ac3a9072540f62e284b90b6d40c643d8610a05f1c7c09c857ea05b1104330501f8c7a00b27ffc5d50b493fbe03984a49f931b7c1c34fc785ea0f727d5c1dd0c2d3e3631e863b00593d662a585b69e7307243144f2b873e1d0278ed14507d13c4614c86b89dfb18e43314ee785320e4276cc323070d3b0e18a83fe9d7301ec03c8eb783b2066a759d15b10ce3abe45487269d4f0bd41c691349d33020407580d09d2717142de4e8b809a0272742ce8503523a4a742ce8b1d0a06c47734e8b835e06ac0d98e8a9d2706b40d58eb29d1f06ec07c91a4912f00e402a80d71ce6225c3d0877e9ce7065c0464e4b8c7e1ada722c5c10b92062400d809c9c57011404e462d837a04240c345b18b62)))) (q (q (ReplayFast.packedGroup 6 0x33429a545fa49a03ec067831ca8bb04340a2466584861992a2dc5530ded516683c85a2a8af16042c78a10a3cb0e5c8f28392a8ab1544a14545386420d6aa28c1dd07d9419e8338726a89f00740158450a89b0914334544b99ae163463c5447849a2dd6190870706b12d6e5ba8b6d0b1a2d6a258c50109621392a22c5070c054e96a2393a528893c867ef8f210c1a3f8aa24d44107210a6e110829b01a1511e65e8cd50b0e31c2a22ccc30b0231da5f0c7010e0e1c0c5f054438c7a08dc3335393a72621f27e6c393072a0214a204f17810602141ca49ff8b22160c2c689fe98f73c5c2c5859318f53c5e5008587144517f606185fc9e273c4c7e6860f1e2d3c4e30586091e253f2e78a8fcb0c1a3f3aa20c339067600b2a1fc4eb01de14eaa1ec2450cc950ee08e90cf03c550e63558660a86f1c0493a54358df60ce431e86f6a06317448188c46a14342842d154338a2e1634308543184ee199a34ec69d0e6150be38e82610c6e1a84346542d8a7e158a969d2d30e9150ae2f092eea75718dc9d554298d1a509e286846ca84b1a8c396528d8d464a32a11c6a31bb9508615a93f0a83f170c8eb541d8bb642da433c85510cd506e0ec8612a833074c0cc5369a6d206629e4c5d527913ade08b81d11d6d190e38e86430ded505e2f085d519e1505622484eca8270ccc950539983b24e62a08c5e119d9503e3798390a81b161c676540b8c7a08dc33154098e361bdaa03c33307a60e42a02c5c30a96013c2b150d5a15a05d486a54038df20ccc38c86f68ed71dac3925401a0ce4a5a9ffc333073143d61db90f4a7fb013c22a53ed84c24fb28c8c18923220e529fdc5db0e8d4fe638c8370a7ef0c843888764a03f19a4331844b203d42a61d490a8a7eb1c741ba53d9a7b23faa9f1c70327c5028e02580a2a7e707d431453f186420d0a959c41b25654fbe1cd833307920e4a9f6c71d26a94fae025809ca75b13f43124eb7876e4eb21f5c7c7105a07641cf9053072205d41d48eb707d6022417f82cea7d342ac39153e7850e38ac16953e58ab206142dc53e38d221c929f0c33322a946460c49190a7bf0ccc1ea8390a7bb414c9edc391037e06229ecc32122754f5e82a834506422e829eac1d903a228ca9e9c31504fd4e461d19390a7474e8c39353d18d2e2d7a9e7c697154127d64fa8a94990b4f3c642859314654f3e2c6859114054f3606683dea7971b643a5453d8c2614f439153c98bb6339a9e3c8131d5f1c0475751ef874647ba9e2c3ab21294f0e1db9094a78305e476c53bf837e0f72818c865206114b629680d0a4371be490d5165a2ca1c9a9dec70d076e1d226b7cd6f220942268449104a7770ec489f907522094ee682a90ab227d107620e840f0cc14e0e9c188bea76f422c3a4469f887a1a7a9dac373276706f40848188a76303e429d53afa2761ca29d6c801210d4eae3508660a6ef0c549bb53a987aa0dca15cc28505720a0a9d3c5d50bb632ea9d2c5830b1a31b29d1d2f7114d4e86016833b273f155437b539d8baa4c0a9cdc0e7207d4e661f691450e4948e691c8deaa69b4d340b851ef8df247ba45cc8b90e4d4e5e1d88c14a72b176c309539390aa15b29c8c31505a54e3e090856ea71b14ac312538b8d42198a97ed2fd1fd54e2622593878492199a9c2ce631ce21d147365383915244fa9c0c1b501a14dfe02782d2a6fb08fc333537b847e19a29bcc23f0cc54dde11f82d293eb074c4fa537583b206629b9c1d918c14dc62c18a10a6df06d40ff536d862e0b4a6b7d1510e9135b66b686090c1e35ba9b5c1c90752100a9b4c8a90f8536ee3808707168535b66b6860d1b753e160708f84a55b164495650bb8e1a42ea70cc0d71c3137c60e28df0985f038461753678082047a988c0d726214b1620592c4a6cb154481743b581ba0ed289ec0812279372e0818dcaa61b00ec98652b9835a4ae294ac5c525294a8637e92a099231a44648510381b6440a9b1c0fb2469490617792409ce700e473945a98a8216a2717c0db1c5d177e0ac85de85170b84145489f81ca227a257c4f9095d226e018889aa67b13c499e533783824cda991c1c126454c5601c9314a4ef172493b51a18386468290ec2fb24394d861db9098912703544495353865a4d4a9afc74f24b916c60e085b08f730bcc3dc535d8096092a49cc93926b701ec03e8ed8a6b3143c9abc2f701a14d561998370a6a70e741c850d1a1a2016a9a8c6f506e94d3e196839d07254d360b98146a69703bc05052af854e0c2a8d1c20b255d38b67168ee49a57171c2af470f8e1e1c143858d2a991f1c7c8d14c8b991e48ac64552178062485a89ec0e922794d263d3812aa68f0814172824e9c5703a471553458a9616e29a1c0db09ea22d29a0c64300594cfe20690f8a67b102c26184aaa6770f841ef839b072d4ce633d92c0a42f035490b805aa66f141c2d98600a66b191425b86b6a42300cc908420f841e099a999c29905954cc6026809aa65f16142c58cd4a65b01242508074a65707ec94e81f88fab1e0c3ea8230a653172c2b147718ee21d1a988c03926214c9e3ed824ea64b1dac39453238b660622990c1a301c643b298fc6fb25394c7626890032637476c22841258362049298cc5c509d13d760d180dd1eb94c5e7ad87cca62b065c06b808e9b9700e46e553138f361eda988c19722c5) (ReplayFast.packedGroup 6 0x14c3c555a98e6614eaad3c0e7061214743fdc84f0ff556960198103032203740be953100b9568e0d8856b2a01469607a81c72349568624882aaab3f040c0d0817c843f0a8c10f86b6ab3b182c0d383b4ab370424991475780661d5a1fbc1a9024d0fc61fb83f10e81566607784fd09aa027400f84beab2f1aac77e55958d56564e31c9378ab2318e435c557faafe209a9a2c5c32689563e7a783551f21563606f805e884f20d4213558b8c7e3c42ac4c70b1d8244e2ac3d08b20a956169b09583a5a253daac0c4a70d6d55fe408957aaafb05e48ad557b86460e0aabcc59124e955de06e81e122520172abac6f30dd60dd23b2c3230ec955ce2e185b6aae3170c3a04ee7873e3b9aab7cf110532503a9a3c3a521491f8610287e1268d4dde1d19376a71b17249c6556b829a55aa89ec1c722794cce1cf9332a61b03649865363892e4d8a739c0d71ce554ae2e0952aaa130e74a84556d8e9e41f2887c151221d1fe602a87f8a1270684849556b83465402ab4c47d006e0172002c05b000a094284ec0472139559e2e3862ea3e30e948f855658cc2502c2225563874a1d02ab0c14906620d32aafc06d01a15576857907120a93c7678e8724aab70c8c93ac11724e95566178923c8f5b1eb4a7b555780e604e40b7543d866e0cd431b845d088a50f47e855559cd637ac0a78eaaaaa7175484c48bb9ef63cbc71188bb1e9d5546040808709d5553e04180870b7955368f087ed09c9552e09e9549a9f615faaa3c13d06e953a67e894e8aa8b04c41ba5543827240bc37a91ceaa83111c330553f8f6e43bc096553d8c6e54ee38e82612851027e074809eaa7318ec21c8660aa6f18f411b8259066a0882a9ac6f30dd60dcaa99c259044154c6870877499f31c0467c552f8b9e18a24edc3b113b554b60e383dc97672ecc5e14d07836a3fda675d41719d6341aa7cd4f918c9516e199947e99f71c7ca2d470f8e1e33ea8f2c1b923c94ede1d893b7226d54ae2f691eaaa533ccc71382ad1ecd4b5e96b92db1ba9549e21c95258a9a158aa91c6db0e9554861539104a73f1c6c9cf551f810602141cb551d9eca3dec1548e229f433e2c7ce87451f4154160439504aa37071c1c95519876e0ec4573551787620e0aa8ac5cf23d551563769454aa2752cc3bb529f8aa24a7aa88d4b308d9474e8e985baaa1f0bac17886b8aa1b0bac1515461817e5182a85c1bd0285440e01e9102aa130cb41a65507837a04240a05505881e00b2a81c0cf054554060808126a9ff0f44a35441b883612fa5dfc37506e2070c0a14bb3977e16345d9480190020d0aa48c0bf292153f6408889d0b3a0e0a67cc70f19f145a61709168a88b51142de516986fa45a2a7dc50b08dd46ae38691aaa9f330ac1d58be6a9ef0ec41f4437786ee0dbaa7acf911f6a1d147dc54f3820a4c82a78d3f11d3646aa3b7c7010ede427aa6fc71d1fa21bdaa62d4c529bd53be08081a321d937c620694e498f737c40b449ff93fe31eaa76c37529d7043437b54e98e3e4e7aa73c6630de60d2aa72c32f066200b27e8c3351fa13d160268f44a9c707140b84fd1866e00b229ac5010a693dce4fe859118e13bae7b98fd106fa3baa3b8c7010ee1538617d8266a9bf2fd41dd8baea9bb3e3c3078f00a993145c30b4ceb8bb633aa9d3d3a72991518e50e946319a90e161d8874b22a20e12a6dc71f0aaa0cdc37b54d98a82178485354d78b9e4e0aa25d44b19c9535609c836ea9a737ac90b8e22a9a31bd41b854c3a77a530c3a454cf9f223dec1f28f08a99b0ec41c054cb875627c2a64ccbd0bc2331a510ca21145a178451154c7946228ae2e88a2a974f2fac1dd8ba6a98b0edca61c3b11749530640588bea97f0cdc1b854bd8376180aa5dc1b907b952e689b83b1211152de71c913e99f71c0c67d5383a7064bba1e6c3cb079952d65bc858716bd30fe2c58a1a96072c042c989bc9423164c50849b993722c0c2c989be9373161c2c589b896232c442c589bc985b30b42c38c3e997732ec2c38c6ea9671c6c34654b1998628742c48c76a95f1c04a56c70519fd52ae380870717c952a63488b92a94f0acc90b54a58e9e480267cc70919f1528e06080bf07bd528612c8374a93f1034238549d850a48bc13f46938d26349a2b7c70b0add41b62f0906ca32b1d4c8ca549ba9020d2aa4cc3b707cd525e06e805ea0db150483654958a563fbaa49d2d10e910d7e38585e10a820d7c3a3549181861812676c52f0a4e0342519ca330b1633b2a47c5830b222892a46c583197d2c1e3608b0696c71b045b15169820645a29a0c6c1161d4b8638d86f70c8319049a0456f90a23fcc2a085e10ade1d2c09092e0a917178486a5489886a158aa43c70b02464d84a42c8570add435645388a510ca3fcc86a85a2969b2d3c7bb8b4c91731c0445c4eafa2723abc45f54838b062c42759c5831d65520611a8241005951fe38f90b2a8fb039ca3dc2dd0eb15166a2c87fca8f31e4443985e69ebf0c847af54778e1615042f0835f0e95328e2f08ca2a3eb47d43a5524f8b0a493c62354758baa176c67454739a22456c67f5471a6c2422c9f84a218baa176c51047ada3fa0d12296c7ff0f591496292852ca8df1744309546d852211d2a35c57f28d3142c300546784ea198aa2bd45718da16144fe54658186180aa31c58f18ed3ace3828eb2a8c3)) (q (ReplayFast.packedGroup 6 0x53da08ac327022a0d12b22c3b12afe53dab1dc509060d457e8af8892aad303c491740a988fa02a2974c2610d5d4aa63488a3ea23752a45c750c98372473a6c9c88525d21b7432d4d6d81c2037c6c94d65820204a2106c205041a0d0a6a4c70722364fc24b6c4d501de582a210c29923f5005e37e80170842045c55944218dfa1bfc5b94017802e1bf450d429ba5520342054cdaf009e592a00bcd6d0152019cb2596451b4a1be40548d6d00da019cab486fb0d5e09e4139827b1aea19ac00b8d9b007e1bec37e86ff197e25b45b4896b0842089c6bf8d8f05b2094455487db022a1d6a00bc03f0cd61cec37286e91b3611e46cf8d7f1b1e11ac23487e50a6e015c10282d92cb21304aa882510fb64324889930d1a9213546ce8e0d00fe102c00b80ff0202040c0168d5d1aca0a6c0c755698152591aa63c481090e36aa988c20521a30b641284db7a2264c526dac1a7262135b669c80a91ada052cb228db50df61be46d28d9b0d5e19acb25867b0d0201340278da71afe35246ba92cd01aa43426dacd3901521bf42408c749adb591437d86fd005e00cc0208d431f0234ea054c073015205ca6b5cd151acf1b046564d639ada35ac305860f1b69358626f8e8a9abf444c04743f784ce09f2054c3f7015201cc2bd816e9a6306bca8043f780e611dc0a596451b4a34e46d18497006601846cf87790c12217c2ca40a9a98e11dc0a586072cbe187c1fb859510b2217442f87a110961de4b1d807308ee052c2bd80a91abe358469888d981c255a2054d501015202dc8bb85211a7d0fdeb2f861f11b207b4303807308ee052cb2286fb0dfa124c6a18db7006601843b987a12cc217b42bd8d63020254041fb80b71ace3e140c484c12395598606786e50dc63a7c12f86d30d19597e39d87350c4a124439d87350c4a181c0398477029659142ca885f0ef2125c6d78d430082018246cc1ed2c8a1cec39a86fd2cbe18942948ff9092e3a640418d4f1ace065446c565f83da58e4372850b01a25976042965b810e1af2b2cc73b0e6a595e0f696558bea18a2553caa715a5594e39d873503da071c314565184f605bab24c7071e39336e37f86f90dfa2d6c37d8b190456336ab22d6452c91593e32a9470ac9b01247a0564b8df61bf47a05649ac7a1bec37e96470d2e3362b23c6fd18e94aa62f992a8ac8b58ec23196432c792a9e3608aa6ac871bec37e964199b258fe3488cdeac7b1be437e8ce0ac771bf466056398e761cd4b1bc53103e618baa63c6f90dfa3fb467e4a219442531c51c56358e3a0de2b19c63f0d7158c67a98ead06aa3e52b17c1b5234d58b614a9052a0d70074835562b8d4a0a0a8b9c0df22e558a607881faa9d353a401655598a1e5562396c7190e59546e0e0951a8837154420d41e58c1a0792b13c05301be589616b8790aae31bf4ab856238baa4bbaa42c70b290a1d2aa1dc101034650eab10c5c10311027e022809eac3f1524817491d87760ca41c04903ac3e240c48e50598566036482c561f832e2472701c1970322380ab0cc2e504a5534637694d0abd7035402f5397834a03943ca52db89fe11ca84dcfe50756426a96cc26104fd4a962e58564a2c34b449484e05a54a18924cecc49272e33fa48ece0b03223812481c1951d7d1f564ce8903045624720f4c0d7032e4c548b081e8807700ec15987d526191fde3e787f69b8f57acb0c8dc725b24b6ab0ec02508a50236018808cac3704140934dc79b8e26d40e496192bd605c2b0cc1c90ea6171c31795a10c51494e92982a2ac2f141c2d992bcac2b06fc1c687d6ac27141c95e4f5d80623d72b04d26b0b8e0714b00c55f0a9e050a6e3d6011b8e11dcb0456118b360622b07c2a905ae0c12b06c65f2ba5582e27e8536a62f4c5c0f35609a4d64cfab03c491267d5816018805c9b8f371c6954dfb817e033429b4dc78392035caf5817324d6065c0c980890ea60f8c2e386070a9e18a42d88dc71c8e00c40af805d0ef21f3c98081e71bf6067c0a15603821a0522b00c1c92bff1d4cab355ef803657baafec329070557ee572905515e957e60e08186abef07140a355f5809e00b421c95d2abd707243a985c72bd603d431755f3a1c21f2aaf8c65d2ba51e9610382a70f4957be0148452abd7171c8cf95ea861b0b5c18655ed89be38aaaf5c5c70ea6072431786290a02127c29b843521f157a62688536abcf20e43c450e78e324b72100c0f1036e08027e5c0e521cd3c4e7898fcaaa170424a8555e581e20802af1c505082a11d23f1c66f259a1f8c44686988c2313ec27a861086bb015402b835c8ebf4b2c13e4543a1de1d7c2a19500abc312e474953ad8bde4eb42db55df827205c2aeec37106ea0a141e7831b1bf14b8e06f92e300bd576e32a93d8abb311a47e8947eabaf13c428e55d58b224e8aae9c04f049557463a7872aab9f1c5c39855cd84be0342757c5831d5d572ea72834cab93129c36482890d752226444874aab8f141c25f55c58dea1bbc2bf55c3937a164458a55c18bce05f4870886eab7f14ec25984eaab7b07acaddc3d107f9018e1d08062ab730c54999538b8c724e2aadbc2f507c156d639f862aab67013ca8255b18e9e1cb2a78c70d29e156be2cf8ec89d831c347609098a1e306d404180f921e156b60fd81f90b92231aad5c0e70a391d8e20580430ec543760dc90dc8f17) (q (ReplayFast.packedGroup 6 0x3f2ab9fc15b242956960ac95a4ab5b03dcad650698c725b84b65929500960b04834500f8d56403ab9ec43d0cd14476348870322395cee8569739917a42d6408886521695cde0c3818d038216dab53c4f92d4d1f6606087d896e3009c015944f203e115250cca19022e2dc2b9ac0eb01415cce026915cae631d4c951572f81e24a623d2c0e307ca0df43d252e58cae01849728428ae5b13f425f572b89ee182c2f350cf82b63f2c8679214ae53040c3ab522189ee4882b93d1e10aee18fc37b57258af63e1ab91c25928fd5a96b52836ea17307c485c572184ba0f3ca6a56138b8e157c9eec6f50a9a153cb09452d873e0a64b3093dc82c3045c0b0852d210d5c7e1488470ae3b07f4784571b8dfe539437b50b38e36098485994d50272516c37a86e90de615fc862850b038e11a406894df05de019cb82827c96431b143608b20ae331af41688509257d5c5e6758d1e9917322c34986970d2a3482349c6931a455c5603986a5050d5c4e01582a305ee4cd2b88c6472dc15c3e14c839f05a15c361e493ef02120dcaab2c5490a9a54eaa26d56528163e34222944ca1174fc484593bca75304d419993a8ae171124994570987420d42b83c1d12555595e39c873f2cad5c16023816eae073e547b3837d1dc15c06559811716e54cbe555811716d5330e9978cc30b2232f291dc0870a0e48ea927c5d1249d080e295820299874cbc66156ff836a0622b7ecca90d823422b7dc5d119fd5be668294751a215bde1cd8400aaab06d4b145371a6e25bd438f91cf0afe0ccc19b81c11fed4dc69b883730e3a578a9b8c333066e063271dd3711481373eaaa96f71c7605746e756f782ae05446e45371a6e22852b7ac6ed0dea0dcab79c39b030d5bc631f86390d5d4fe63a8928b27f209c41ff48b385be22ca93ac32124e9558e37f9562addf10ec952502d8dd640b2a45c54129155bb61ad856b21315bae48e9133051a453e8a7817c8edf0eec19481230b161dbab74c1c70c055b9e14c86bcadcb4a5421a96e3805a191c15096e189721af2834c09b01de41a2b6fc73709ca441c27556dd8de61bac1b856db847e4e2a91fc4f3036620fa4f4c2fd247d276e4ed89e7076e0eec4f456d982021ef61aa87e0800f13cc06d84c70b3e05f43de90e9108a1e142558007011d144e072851299230e848524c8b9916324464956d78daa142435e56d5938639aab69c4b31c955b4601b847d28c55b3e206802cad8b5b1494e853aad9b0344012846ead1711ecb4556cb8c72199ab64c67b0eba4ce435796c78832199a7b9c40d1ee55b1629b85c90a7544c607d9130ad871a2436a56c187c63b2a869d0d3024d5afe17d868904ce11d41a9856702595af61aa824e8d171a1434586f6ad77462490f56b98c1213ccb4456b7892e43e2898c2f122615ad606e96b382be017244fc77d109e227a869d0d322ed5ac6070878aad5f143423a56ad83860522b55c0f7238d5aa627896a7881612b2b52c26f07f90956105835504aa1e9c09654eb821653aab51c63f29bd5a860098015024e1e9c128569f834a0b6c41f569d80fa0b843c75209882a4002209c413241154660e28142a8c7038402f521f81ce14828b6c2e3051a487c36748b380fa22ca82bd05704a519e6153888e82f704b48b6817a8ceb19e433a4f7389264ce24e1d4631ee6164c2c68a14937726ec4e186c514154d06361934093771b0c36089baa9f329245f8c6c316dd23f648188fc95df2bbc5f886c318bb2f7462e83ab18452fc63618baba9962eac1dd8bf0a9970edc1d88ba095df532c5748aef07762bfaa65d51915da0eac57b49fb8aea15e485e49e793b6532c4fd420f841e0a1a4edc9db13cd5316a6294f897df3fac5ee4ba997520eec5f75053873e414a586c6c11619570eae18b18ad373f448e75699826e05ba56fc13f253529264de8a49022e2b7ab4bc9031c915a560a9812aad27038c05d5691836e050a3fcc07d0ff15a3e3d1910b0515499606a9264ad1b130cb458849108212b2b45c4c32bad5a2607084870a42462402e412f825e044ab43c2e1207d5a16026964aa0a7414c0df839093bb07b431445ad838216b40c549db93b62772270c0ef09c214d25cfc3b1076e2e7a8e9c60123a60342b41c10f030d5a0632b8c72acff2f1460883ab1889584ea40834e8b57135c2d59612acfb076485754098a925022b3ac4910cc13d7e3838f5e9337597c4cd49a584c20a121ccc087010a020c1ca83990e7e1bd42de499ba306266c4d29674a0eb3fac83a8fe4acf7172c2239550a373171c8dc49a58d2226928b0d16126c159e6043808109d159d6b3a89a8a3a7032406280870106474ab3ac0c9004a1a3cb3a95cf08e959de04080850e720b423fcc2e10ff14b7638a92dcaceb1c543478730aa3f0e6ca8f507ba0f6169ab39c14f1cc51eb619187acace31c64398566f810a020c1999052acdb031c05e831cacd7021435e56698326078a395c7370e553b0e1d18ec2accf0214041839f072957e68f087ed09d14c3e099816ea2d7172c223930f22d53a4e01485571d2657e42db5665873e0af41778397037e0342b31c39f1f9a0a54a244fcd805a06147e656618c7200a414c833b1e22445c8298509030a12fab2fc085010e445a9c3c44d270d596614c839f2666591e168949381da027231ec63d047245aa193c3b12926) (ReplayFast.packedGroup 6 0x54ba0bdce05235d053e1cf87392f7e053c2e7817b0752123c45c925d1511123e0a797bf0b9e123c8f1873924ba2b62247c3a324d62a420bdc39f0576053c1d197bf24d617d40c58567091e15ec0bd448f95220ec47c8414f8e721cf439f83a3073e5efc4da97bd0c4a381431481c9265606dc0dc900d0ace05ec54885112ee253dc1d887ad156a20a475895d11076053c3478497091e2a720bdca7d207638f473a8e47076e05eabdfd26b156d40362a4900d23d954bebb891e324e70724a974beb98862a4438089f3022e49cc5f557bd8e7e1cf439c8e050c5206d49954b39968a44cc59c57bb89f60b740d381d50eb15ee608b8a1ea2a34bac8a897acaa9f0ea41b9552398864f461d891ebaa46545a3aecfc705991d361d595fc8cc74f445cb45f987620eac53d45f78bee2adc5488aad135e0ec484b45f7822e287c4f98a150a4b0764a7b43418aa2198a15dc2bb23b60d0464e42bbaf7647ac2fc85f70bda0e7c3a6873f0e7a5ee425c82bb0eba14942729319092a0b0c16480970d760a0417d91d28a4b1d342a8873f2a9e47ac2f685f70bf25eec25c82bb0eba402c29287e52f791d7625c875caf7b4a5412e82c905011d7639f875d092e139215dc2bb202a1aeabddc74d0aa20e7c8ed91eb2f760d04af08c9caf7717e438f873d2d064a7c148863f29f55ee62a8863f2bc25a0c94f53c7a78e5eb294dc73d0d160de28f5c74d0aa20e7c39f91eb0c5a4a6abdac4fb2f415dc6bb8909eaf6718e4bd8c6a926f140ee540811713d5198e33185b698bb0eac194903b26c11d368ed8341074a0e7c1d1873f19c615443a68bf3187a2eb41dd95e1207a05d42e7913322a242623a6c5510e9a173cbd885b68e9b1d3445e881118ba5ec625c8c9ca1fb55ac07182d90f5343f43d44c5d8aa216f40ba8c0d2f5a31723a6d36117762e8c1d8874b0e9a12e438486c91c962f7abb6c73f233d557eaaf827c85cb0b941708f3e8683476c1a05373946a27dc0ec89b49147346c9b98ad88cc715448f5862d11451166625826705f656421a0d7b106821ce438b845886830d04bd884c10cc63382ac3d58725d5198eaca85510e7e1ce463a858d19a617b49d6976c86835ec4260859b073e0e8cbd997b519c23104606866306461a3c3948ce3275e229c45288b1277220447f9882d0646545c1a097b7832253da1a0c3230762545c8a992eb035a0d02bdad5952f615ece1d28b72a3c70ec445c4c5da2662cfa331c6390cc6477c8f14bab97563172bd8d1db0d823362bd7c6c11a495eb61d8957aa79f4f3c5685109abfa0e04b0d87a722115ab608596acaf571bd4a2097ab0ac15cdeb9b85bcaf570cec1998443009211b4066814902dd5ea6087818caf2315042f0856c97971c1c3808bca9a2733ac6895669834259a24f4c0f913d15c360ee9790ad7b0cdcb8655a583425692b4ac2e52d7950260d19694a7f71c2c9fd4e938dfa502225ac4b51d25583e06c960eac4f01f4b1357a781be45da9d6c5c1275956ae27a95aaa8ab1bc4a2a57a589865aa2b8fc6e52e3d4fce07d97668c331d4c9f944e18c321382af8c0fb1bad52262e59488a87318e4a1c4215842a57c2b02c0d52c0957ae01895ea8403059c10050dd85de4372ad1c1512b45567e0c8959e8e1f1c843874f598b863d620c7c1bd031d5e8e0778d60a9db171c2b2510f8202443aa58c33729d951f627a947ca8ab155ca2a506d8e1641b2617c15f185d3d8600d8f608e1f1c043874a11942252c293ec5c924f912c62e284b08c870cd432157a1a616540299fc777267e13a29abc6b70d7a14349ab420f841e0a12a33c40d02de012424a80f108a6412406681ff080a09eca33579f81d63a2a95dd2bb2626372aab9c5492ae60622bcec0eb013959a606b9668ac3706a4b0d579b83d60ff21b6c02900560db40a08145019611a4133436d86ca0db4148408d85520232bccc04d081e136422955e989fa57a2bcbc1bf24250fd61f783f50e814d463769350ae3f1bac379971eaf2b1724295843d09c90d2e3a8834aaf2738449a65791a9ee4514ba84e5b8bb6396abc7c80b06b15e2e2ed978aa2834504982578d9d3e12929c7c53f271e5bd2bc5c1d922c15e262218560af0f170ca3557858d521cc2bc1d2d10e955e060a1810d1a555dfeb01855ea89b1aaca26577d887a4dee355937aae7b1aacb9e577b847e45aabbcc26106dd3fee37d8ffaaeef172479557758b8e18924f4c50313d14fce2e393f2aee707447f89771a28a53dabb7c17907625ceabb6ce050a6e1892bb5cd1102f22b6abb4cd1302f22b72bb3c5030a755d96085833ca8af1af435b8cbd85ee1b52508ccbd0b0e284265ec9fd0b1631b2638d45718e228542c48cbca1bf01f486f54dda9ba3e420b0c12302c15d8e1508220aec31aa4945575f9de63a5c0a98ddaaebb3cfc1be8f46aeb70be4133434b87420d2c377907caeb3173c9a257578baa42da848d09106b1579e194889ca29f154481e43418682545c08191052a2e453c9035279807a1094af3808e8daf18c436b92790d715d56b7097538de25782aeac7012ba9058e02a805302c55d462c8909ea0773b0445e88c30ffe2044416905529ee40eca8b4e399c72427aba7c8c30e955d36b6e868cae97160c9825749876244e2ba3c81b0d79108e63a842319395d1618d8406ae87068c0f1574182b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc7318dfd1cbe06ac16d8031116a399c53e82bf1cb20a3c3f4912700ba15ec6e74a7d9cbe014c15282cd0d6651f47384a7b873e0e9454082e10c3e39240e889ea94db0e941cf82bb03160b847208a5714da01146fe81931c9129b639f87390c5e03d48664a578e7e1cf4078932a94630e7c1d19657027227ec4f886f32b8a284c2f980d102de01a6034841526ad284e09c816c93f71cfc39c81f30c5e03d4aef49f1a26a51fc17c83dc93cf4a84439c40d1fa120ee93583a318811fde3698e4a8f7b125cb3a475d82f21d723ddc2890d921ae23aed45920a90a2e0bc973a833305e40cc412d813210fc10140118e8604b4b2b87390e7e0044312862f0be607cc14583a3073e0aec0c5813902de1eec0638069082a123e20c935680d304e41cf83a3091e5c14034804529f609941b790dd0eb91eee0f983dd01a25354042899b04e63baa247c0c71fa2123a3a1d26b0bf30e7c606428b825a00441cf82bb07460a949af828a8bd3013c32f8f8085171ce4b2b83d90e7e18bc0e486250b9e062c14585f9204617a45fb45f997464584615874321290a2e0e4828b0bf20eac84a8ee52b0a5da22fcc28b0bf22f4453d81791db91d0e935967e8bf3478c1d88a79179e05e4772428b85162ec45d785e9917249ac5d3428b9dba3e440bf83bb02f2314212ac17f14d900461cf82bb025a595c0c58edd00223dec39c812d0e7e0954314828b02ce05d40a582c7054a495ca69428b8bf2004409687390e7e09544ee8e0502ea052c30382bb0ace40cc74285e905160c4427f814b0c0e159c068899b2ca23f8c73f8ebb1fb2167c27b97a08bf3004409687390e7e09544ee86291c0a052c30382bb0ace0e7c1d187bb206617a486e828b9f0e3e0c2fc8ea0802304b439c873f04aa27743148e0502ea181c15d839f07460a2c3dd90330e8613fc2f4929907ba0be400847bb82720f623a1ceab0ace052c0d4961b0f5621dc3a18fb48bf306b441d428b825a1cfc39c82550c52052c30382bb0ace0e8c15285f92b320b0c16487bb03561ef43fb887305163dc441d8e9c90e73cf474a883b8b3e13dc985961a8517052c2b3820705161fa4877961b1d551fde7b78f3b1d6a081cb47961a8f7b159c0b38fa505b606ac6f5805301be3ed403d859f09ee51e23ddcfcf1f8a3db40d6859f09ee179c438887321de589cb0d8df320723ac22fcc5f91f211d0e2cf84f70bcd17e6096825502ea0aec1cf83a32a8617e47da92570b3e05fc54145f98e8617e47d247a5846608f401645f9825a1ce412a82bb0e7a15f42fc86f320264e34b9345f98e721cfc4ee8e050bf11d0e39c812d0e7e09544ee8e05057640cc2fccfa50bd31ce4879841520264e3414986b90da61fb212ac2551c4604b430f8f09034217cc2fa85cf0296181c1cf83a3054a020416380ef01a20b540b6813907b2533cb9280e3060a1fdc0f3417f8bf205fc54d42558c3e04b43038254891f1c7c872969a84ab052c1528f090326068470c80391cd505fe1dd8a6e825b49ac0bf857b0259053e9978a12825b0e7c15d817f0bea062c0a783a30e7e1ce409690c507ba3f1c0fc82fd0c5e390cacc86ba825b0e7c15d817f0bea062c2f983a5091e053c2b383a30e7e1cf439c82a504aa18bc99580d301e203ac07b8e2d0e86391c71e8e610bd20b6c72b83550f5204b23a1c2e107622d4408b89f285c30b8481d89ca8bd31cf47238e3d1cc239ec6e68dfd0356015416d8031116a39e42f4934311263a043c190ef13f61054b5f45e98982133495e8e7684ab0e7c15d818b2012390c040959905860b2416397a301de034412a82fb0d75095612a85e91d8a3a247728ed30f763b322f4c07b0322040c7488f151e363bc478c8ef900aa102c01f87bc84ab39347238e751ca239743d28e6082ff0e94247814f0576159c1cf83a30e7e1ce4bde86250c5205ec3ec80cd036e06e40bf825500f617a47588e2d00aa0414b0d959905860b24bd190471f8a3db479b8fc3040e1d8a2f4c3a3073e123cbde87390e7e189431487d902f603340db81b9074a0aec0a7817f04aa40ccae289db06a61c7c1bc96c30bd239f40ca8e312b321ada2f4c2bb0ace1d147408ebd032a04046b28e350f46566416190e11fb63dd41be92b884ab57147748ee50e8a276c776871f2d860de20bfc73f0e7218a40bd81b9039205fc7748ee51c8e1d0c3a2811705c20c9c5a8417f8e7e1ce4314817b036e06e40cf86250ace05fc0bc932f1cea0ec45a9925d17d505fe1708e751c7a09540828bed02fe0edca9f42e1822e2d2212ace7d1c7a1d142cf8e811cf21acc80984b72b32397429595f905c219ac34482551cad123e0a786070576159c1cf83a30e7e1ce4247883b2f7a1894314817b033e06dc0dc95c52066279c08b900d188a391c73a8e3d1cfa30441d58179025a4c242f449e7946227c40bc8ee513ce4a8450f483b891e053c15d839f07461cfc39c85f5031620ec3178a5714fa2a445188179214246bcbdc8e46a35f15248f650a1af46390a548c1d1022e31440bc8e4694fb20ec7844a5790760e7c247814f07462fdc4f881d1022e393241dc2bb073e123c0a7883b24d6304245ac4cf09e222d20ccc1990f861efc8379079214120ee0e4926b2f725574667448f874a49ac5bb414f874a0e7c1d1814f14d6295c52c848f26be29a2247c73f0e72) (ReplayFast.packedGroup 6 0x1cfc8cf82bb0bf2163454e8c6f03b205e4b22944a8f5355fc1f445f78e42004439f85f7233e270a2fbc5f9054a1ea42fb883b03ba232c46793cf2555233e46793cf0e51233e1d783ad03ba229c45788b110221db443f882d26b6058c30b8613119e0fb2465c83b0f5207742fb85f9054a232c381872722ca229c4588811105a4d6c84b83ad075e07743818727115e1db40b1887f0c2e184c467c0e709e61d62465c1990e7e1cf446585490ac6549c22696db14ea238c38f88ce91975b6c558483b936a17de3d485f905760a9408b81d92ee220ec51e81990bf21ea408b82a5057620ec46581d9074600441d2873f0e7a17dcb6d88d3143226c44f145f7aee242c445788b110fe20b4a648a0f25e217da465c73f0e7a232c50189fd13be26c6a9385490ac61c7c22688cf9fa218e437b483b940a076419186970e524ebc95588a7115e22c411383ad075e1f04408887f105a3ae430b83ed0a2a146476a87591db205e446747a98bf2004415d87a9145a26c40bc93c714711ea60088117159517e639f919f0bf11d0e1cf83a51695066639f919f073e0664606466d8baa0a2a0ccc3a303320a3ebb68c4084172a5c5ab811713ed066619487070ace0a941d5820b1fd6425483988a7114a55ac40888070f4606647f2420b87560ca438380110ace0e9439f82a5233e0a3c4088fe52bfa082c194870707560a3c40895fd02063f943ff872102b606444d7874306b6202c41483e701c60b5c18487f50f3619b452f47438322056c0e481030ffe0484ab5816b0f461e640398b5b0cdb4fc401f811c851f0eac19487071012209c1ac835b07d243f41f3420b87d2498441481512c36202c3d1819986b2442c0a7c2df04160a32034cb6d0baa2daa008c2bb0ace0e941528607002220ec9af814f0e860ca41d5806924d6066438389fb051e29e43ff881127e23f94afe82070206424c3d4866d18ba570405c96ea8cdb0eac53c88112bfa040c3ff93f11fca081c01f8707065229548b0866d29f9295639f87390392056c314811d0b9e1e5c76087a12ad519b638383ab064e59248b084fb0cda45b2147d26b03322adc2b3926b13f61c1c1d5828f199e202441388a702f22dd41f38725224a093417f868f044609fa4fdcb770756181c53c88112bfa1ea452f47bd8a1212fa3d4c3290e0e424c0bc8191265e0c9c8b097b524c106669358ce080d3053c41d874307560ca439c873f073e0044034935f0576159c1d287a903320d143fe87ff1fe6201c89188271fca57f49ad97690e1a1eb4a6193612356454c27d82e302aa53ca0cccb9b170a29a40bc9133102a205c3e288c3033249cc9b047a9829e20ec3a183ab06520aec39c873f00224d7c2b383a5054a1c1c4f88a5513f62e6453c88112bfa1ea40e494f7064e0afc93088290b9e0484405862520660d6423187bd0cde52a45c647a993360eac19485670c5218bc2e785f51ff20afc96a8ec105aa038c0aa87a92c3529e639f8739104e22f41f4927325d5295638383ab2c921c940e488a7114a18a44088ff30b9e57f49758a6b02f22e1a4fdc2a50ace004441d814f0e8627c44fd870707560ca439c873f074a29542c9869714f229ec97585cf0c520724a7b9261104e20a4408880b22120d6253dcb912db62e5253cc329117a22fc408880b06b244241ad4a55854a159c008883b029e1d0c4f883a516bd27ee1d2869516bd27c638383ab0652498c1a287fd0ffe201c891882716ea57f41f483e705b2424c082815501c61ea4093414f90760e9403482bb26be053c1cf8ba2829f27c41d88a7b0b9e29544fd958714f22f3c0bc814f2f5927ee1d88a5524d627ea52acb3d14aa0a2c5a049fb94e227ec5e1819122a129ee39c873f0c5207249358b3f14ee27ee5de81792c8927c69358bc4851f2044afe817924d6333a0a7c815102e21a446193cb0b4501a6935814f0e724974147883b05760e8c03489f10b9e27eca7b81c9142527ee413882510223fcc975952315b205e466649f1851e20ec03483b1029e595c39c925d02720aec1d2873f0c4a3814314902f206607242a984ff13f627c466681792c8a2e5a4fdc73924ba2b6439c873f0c4a04e427f902f0aa618a40e490331c0a0ec4b2b89f18e02555c3f6832712f21b244cd80d10d1e0994a59497987d2451489f406987460e7c0a79657027205b44fd816f12f227c437995c50be601a406842bf87621eb41f48827104a1f047f990ad03332e148578a68829f0a3c41d82bb074a0e8c39f873924d6053c53d82bf0b9e2adc50f81d116ee06646674a7b874a275e50f8ab7022e2dda0a7c3a50576004441d828f14da49ac4eb8ce114f6173c1d890ad118620b4a7b815b136a053c0c8973a94fb05e40a74a7b87461cfc39c82be93af0a3c41d83a507460aec536926b0e7e1ce44eb85cf057f18a40bd813f057d275e1d88a8313ae2a0453e8a5e93af2e1453489d703a229ea541d587143a561c3d681d115b12a064d6828b13a129f61d881d114f62e14ac190ac94f70ec40bc90af0f7e3fcc89191ea94db1ce492e428f873e24fc14749e79f1a279a518c13d022522d660286c118410a3e39f8739051e17d409f8629057f5714864428fa4d61ce439f83a3146200440bd839f0576062c41d83a50e7a0a9454082e11c8201ec5368dc900a629ec3178e692656038424390c501d6)) (q (ReplayFast.packedGroup 6 0x15fc99d919f24d605b497a946695572adc24a868504de0124b25840d04e609ac5558ab10192033c06180cd08d6096c7f4868b1fd25eac695816d0abe0f8420281fe956310345584ab7892a0124206827304d601d4061846f156311b454dcaab25ea2a6a555d2f908a92a6e97c84528d0b1254024868500ea012424a8259081a0984961949f0aaa53ec8174685881a1254024964b017a030c7e8846f08da098c3428a74952330b46214a8b80f201fc7044a8382f251da540c39f072129ee3828bca94f33fa42b14a7599f653a22acccc31c7510a602084288aaf15642ab802c94db06e40ff4a6b89ea14823fcc1af0ff129a607b83f30639298e31781bb0c49298631c8a5f8fee515a52dc6a90e592966b7385091e21295631c937c81fb07cc07e4a2d9fda338250ccd1519e6176c6924a0f98662a840ec8c869407096413e49fbab3e54c42fc49e38c8e0a5c35c49df82ae434a4eccc4b0d71274eb398de293a30e7c14c82ce939b0e9494449cb81ce5a2a4d8c1af06aa4d24b4a49ada06652ca481c08526b10e2e0df838b2d05238e05f80cd0a75095612a817f1515237ea088d1691bb17542e88c8091b71bf48c948d39fd63fd49de48cfa9f640ca441c8831e3e182479048838c163c8241dc04908ad203e2a8857e8f8f322c3578fb68847108c65747af89ea4e6a3a1c57b0c4917e601980dd02b2016a2fbc1511f59177607d853a8baf159c4ff8c890b0a281a2e9cb0b16ce32dc6578cb5045644721d7c2992b210eb64ff8a2918fe163c67842c98dde1bcc34642bb89d24cc4272428f851e32c43628b2c851f1b0c586422f8d861b0458541cf852e191ca994069866e4712008ca6d00d22b64008806914da073c39f822e839f073c0ec8069057629b41cf976d199a303c0bc839f00d229b40e78c0f051e0b221c1d09107d10e0610390de85931ce492e82c886fb2d4c52c817916890b261d28069172d0afe0e0818a851f5914672422fa33e33520ccc3ab101e1d3208dc549023504a69f490548237158c094961e80d31cfc8cf8069023617e40e7905510061f140cc82bb156659f482a87ff104e2aac2928cce839f0e8c147419980220e8c62a8069023617e482a87fd2246004415d8acb033205e46824199af5a34720c6c19d05b6058e98690f7220104a620694fa80d30e941cf873f00d2467c5a44069874a00445c4816302520aec1d283a30e42046c0348b5303b206340cc85cf057e2e1a0ccc5492c3e2cf41d592612c9242541f481210d1e1634414857f16ba22a438d902d17024f8c5bf418d85760e945b5806982c604a400882bb074a0e8c08d806903b25db45a8406982f242bc3df87c70f8a41e4441882b00d22d440c685d516b1063630985a50c2a16342628b4c80d305e429283e907da0eac1d783ad00d2173ca0d858d031901a6034961f168506362d2861500fe131427880e7122e40fa0b1c12900220aec1d283a302360e7c0b189cb13a2274c4e6817926ea1f14415852513b1058e3a1812900220aec1d283a30236058c5aa8b7d03a242bc3e2882b29ee2e2a0b1c12905760e941d1811b02c62d4cb868b8682c7074c2c88179215e1f0c3df87c711521ebc83c912311061c9c394816302ca42dc30b86d90db6122407085d70ba6169c1c1838700fe1314b434129874a1cfc8cf8a5e82371774bb6801105760e940e785f90e420e7c1d185f716b6063408d81fd16da04a453e8ec503a607644e64129874a0e8c52c89ad2e1a29aa08dc5f70252072408d41298bba0e7c15d818d00221c841d2976d039e2d6c1d185f902523b7492b817905862d4c0cc8f6506fa4aaa0c6c18d022200a41c0419996ba1a5c34a8b7f2db62e02094c1cf074a0044390976d16b60aec2fc83a314b2298c4678a6082370e7c15d85dd11a604e40a581cf074a17dcbb681990ace046c52f82a51206064416182c91d063b3c7638101025200fc103822e8237177409c8169073e0aec469814b074a5db40e785f90332159c7468ebf020204a43d1879902360ea441d817916d520ee0e783a500221c84bb68b5b0746296452d883b2555046e74681011d7e3c041b7837d04d63bec77782c3007e5a5c08d48d3af52062c0df91348bef0e9400881cf2eda17dc5b685f907462d444e7970d16ed233e4678a6a8bef555c2ee406996ee0ec4034828a8bbb073c0cc83a52eda2cea1c0c71f2f52062c9d980cd037e4a6c2374209803258720e7d76d074631040cc873f233e2f040e785f70e7e467c08b95571435077e1d88978839f073c39f919f0bee06640ef859114e2555c4d741df80221cfc8cf8aac839f17e4191801105760a940e781df11be2b3c1d887012ee2478c84f85e31c724f1c0d088a711622044a7e882d070208248a982d701c6437a0efc5f9057600440e788cf15b5073e19188db11ba2b0456383b12ee2478c84f85dd278e073c0ef88a71162040c0be8811105a43a41c0962522a5232e31b866690771a5456b96db279d17de41d85f70e7e467c2fc82bb11962aac55b88cf8baa478a465c5f70bf220ec39f919f03b25dc4671483b8e7e467c2fc8011057620ec6638179155920ee2fc80110e7e467c2fb93c719ad17de39f85f7233e17e40cc872100220aec5d981391076331c5568179119e232c3d448cf8e7e467c00885f90e420ec4a2548cb839205b241dc7210022) (q (ReplayFast.packedGroup 6 0x70c0fc83dd22ae033c4d290a50c0a126439c95b49cfb1c7473e4e819cfe1704130871d0d1e0cac73a83750ba643140e181f922ae269485284990e7218ba73fc45d04c21c744cd868f00e626941418e790f4a05cc80b8e7d85de0bc4ba64e79866e551273bd13723fa454a336c71d1d5e19b436483a92e9928660398b148ba709841b7871d06e252fc347899b08ba118c7e8814300d6032c05f89a505061e9418e41cd839a34520ebc3c927d907362e9950915a22e3c2e98e771a421c8464583331cf20f249f781751a4a073451d811703a64da4ba841cd9a4a11dc4cb8999029601cc89a8a1919e6160c8a0866d1bd607340eb86cd0d9645f273cc5d315a239dc69087030e42322c62d81d91cf228ec73dc1fd0b223c2273ccad119b211dc4cb8999029601cc73c8b5b83b245943938deb115e22c45ad917710fe20b43b986172836423c16d923e9cf3160c679871f233e04e42a493a92f0d39de13093ed07520f2462d8d25211e3abc4148cf31152516cba88a3a9ceb1e049a3839d0dfe0ccc4cd871d04c20dd47b082912935398e098816e9c87098438e868f06564d1c1b88375218a18b40e181ff22ae26948978e429cc30a44a9d4beba9622efa58ac99b0d1e1c7413089a50d1a0c4c18d86d1162a0f440684a199a4a173c2ea8a1926ca342258ac99b0d1e0a141b7831b026a03423b8c241231d174e390868f0ba6322c68a871d0c7e098434686c9191a34942c687710b9e17546849455207a14cc65785171f5919b62ed85830ee1174e66c8e611a2a19b458a8c910ba6172c5f54b1595a2118c58a466d9842316c6928ad116560ec433686c51a12479c6574e6199b2345473093471cc539c62ae905c9ccf1e9496c4e63984234945688b8f0e020c8cabc8a3b162a467cb0f87370b86142c30083d11d852c568ed8b149cc3336468a87210eaa39825b5c5db16d539866108c5b1a4a2b441d8866d1d5e342467980112ae1359696c94b10f492fae56885d31eee10ec8eb8b148ba71c846108b8f16560c8c36285d2962b30846798d651a1125661cf956e87970c9c4ac839b0796266c6458beb17ee0c5458a4e5d8aa64b825dbc1f72e890f2e5fb8bb5192a2edc45387ff12b20c9c5f583cb16be0c84621834287970a6418c839b065a4d4c82983a9079648941ed84b324bd310e11195b8962b0a64999958b0c7e1af418c823d0da212dc4adc3cd289125661938bb5188632544ac8c8b191a30cc33186c3160a195458a958a92b344fc45288b11fe6201c4168c8d12b625646198b5f15420edc9de93610d8646ac94883e709f606c40ea947a98870c9c6218bf6829b0534a1d4e578d92088c8454e518776554c2ea81792e71391e0fa83fc9c8317b44074e3d8b9218ba193c327192526b62f085411359385e1dd8ff32246385c84c4e2d8246562270bc5cf2bfa05d49a2432798ea0c9c70b8bfb192a2ed46468663154238d47164e3ba33e31f271ac3bb02f238c632a91249c5b476c6414a0f8b8e4a724d6c8890c9a51c2193cc75165a2ed45fd8e17192a0eec9158c8b13361a3c194870718ea30cc4598a0f070645841939261049a173c36481210ad626b463e4a0fac26283a70bcbb517f631d470b8c95154244fc98188a70b9e2044afe817502f24d14641475f862a1d7c9c84e1f8ea649fa459c3bb06521c044698feb278a229c45288b12176069c4088807105a13ec48e835922a6038c4594e1d8b92558a70bc3bb19292ede392913f0e0e2eda704c6d10da603426f9c6d10a0a392a6e6c7771c9504a608b81289b9314fc6954d6582f23aca0cdc19b0b4d05860e9858502c10b3674c82cc99ab0bfc9994cc78a924b82661cfe90abd0c4618891b6996b030480d4cb1836e051a644c0c3019a07e2640cc811912131c2618e1c99133e5c2668e1e990338847d184c91f3131fe5028591190d31be378956498bb4ba41434c51863646f2622d50b06e5310e19691f0985b206c7884c1182ea436a601c1d1022e4b9a3ebc7d70b752fde6468bed8d862c125f5cc6b0d8232325d8c44917612f4637983331d961ae25e7c299281e5b9a5e5d6e508924a525e2cbc5071a57825e2c4b92dc21aec31f914c977b40f437885c509725b84b0a85ba97671a848ef4bb188a657840c296e28baf206c37b43ad8bae0eb25d7c57d0e3a11d25cad4eb0285091e12394e6971b1d4c0fa8400971717248ca4b878bb63ed25c2c10516f92e062cd84be96fb166c0be4b778dea158a5b6c2432b2d2dae2c1914096bb10f4a1c4b5b81ba037c8b24b55834e078a5a9d58f1d552d462209438969b4bb4378903c96930a841cb4b438a961e325a0c6f7071e494a59ecb2b0d8a32ba596d70922de1bd42b0908506622cb437e95b3139a1bcc37786f516771adc35e82f724a52bce60186c515e52cb6197916e962b1b248454b0d8e2e5e12567c6fb286a4e82563d48316292b062638892956f020c9c04ab1956238840738e169563036406d8f7895571cd439e84068d0b3c8c3078fe08437086c342826100921254206821b0d0a592c555846d019a052408596030d152aae24a821b0d0a1034024827304d62a6a342c4950092592c206949f08de15f42bb80cf018601d409c90bd04cd086e24a8049081a09cc1358685156e2aac625949f29f611bc8f080c9019e033413380270432086c5b895730a92) (ReplayFast.packedGroup 6 0x26843488a3f0b161d4c56b81172ab64e8c612822b07923b0c5984165839a1a4414589a1039a0a2c3488c5f19ee0de451f8ff1116220b4457876d0b1652bc34b816515ad0de60e6828b0d22317c67b87211916082c4cd8cdf2c2652a41ee8c2506f2343469485e11d621bb43608e7087bb1a4467b94af0e420de468685410c9a22f44da8d2886f3479c50c428b839a0a2c67f828b06f20f741308c9113aa162c34785d923b62e0c2ae8b988bb332445b943dd8bb2162c1bc828b07ba098438e820b0c82215c8ed88531fe22e0c5a588a5066621ea42bc32b06e20dd40e1978090a72d5cbb98b988c830de414582610e3a2dcc37f832b06e20dd40e1863f172917661bc828b039a27549a386c313890de6145820b039a1a5c39083791d0a15ce331934717d90de6130871d1cf2266c3478e7f0cc61bfc19587710c823982145c1cd04160de41458cc10dfa171c361929d16390a2e1ee81cd295e0a2c2c585d285170a2c1bc81d707ba0734a57868f13de176461f91db145e15040bc864d148609841af8e910ae5176614582610d1e286c8ed8a2f148615762a0871d1d061784379885685170de40eb820b0ea60f74130871d039a1a5c3478e791d0a32545fd87771d8e320c2f0828b17da0ea4761437987ba098438e81cd0d2e157463e8c491cfe289c08b81d11982476c674955d182a1b0c58e837907520fa4413865525ed15760e6869704161764a57855d187e162c8ed89f7145e2d6c4f78a43066615042f0857310ca1b0c2d18c11138915ce2f0854104c2214c45e874b075258d4090857296b715040e694af0c9a22f452189b58bc24baa2aec1cd0d2e082c1ee85d9295e26d48ed855d0ba627da2aec3dd039a082ca578697260a229c45288af11621ffc3b6882d0aba2d6c0b2c11703a205925adc2610e3a27bc51783330ade290a4dac6970bb252bc6209305143622bc458811703a21db44168165a74645941f48165045a08ac16d92e28bb31a3c73f8c7518de34aa1eec3dd157a17646488a668bb317645ad858b13692d6e1ee81d7039a52bc5438ab323b62b142a0864d114e427c56d45d987ba082c0e686971d0a2a821eecabd041607342ec93cf136a3fc445388a50ffe2d6c5338e8107b92d6e4da858b0e0a098438e8ab323b615745628a87066615bc56d487b8ade2e62326c7ff064644dc326889c8abb37242ae45d99cfe4f3a2aed1370c9a1d92105c1cd0d22082c68c8cf70e0a160c2ae8a3f0bb2174c4d045d9839a1a441058ad68abb0734348820b1a3233dc2ec8c5f1342073434887211916337c8d881eb10f630949f78b430aba2866360905a90f707242c187050e42322c0e68691064634a42ed861310f61b04325889d20ba14fc2ae45d9839a1a441058d190e42322c67b8ad700e6160c38286970bb12686a5493470cdb1b0c59845d9829626844d18b5a8417073434b820b190e098463e8c950d1e19b22e9c1171ce9082e50c8ecb1d9a082c6778a350e0a174c0eb8c91183a556c5c445d3946a31547f881d1116220b41f483a90ba5082e0e68a191d9a082c51385d919ff2de49a386c31639176608b86552baa33fa105cecd1c9a1bf422e8261039a2864765871d13361a3c382820b03ae32442ec81d31aca2e642ed91f50d860ea457294bf062a399a6b2c7052ab619b461445d993361c74130868f0d86271431f83151ac9082e76681cd14323b2c1058e4313aa074c8a085db1731082e3828697067e17641058e758caa4e8a2ecc70503b24c148b29141115e22c42ec887f105a185c84782db0d861b04ad34e4d99a628647658ecd1c9a289c0e98e7503ae324460a94af2ab62de273acecb2e39393650c8ecb1d9a39340eb8c9116e61c1450d955b1819393650c8ecb1d9a07f47268b731c8739d47214e4d867e286c0e997011c9939f619983c9276a4fba50cc71d13361a3c130845d00e639e44d282831cfa1e9450c901702e528664cd871d04c21a3c0398a190de61184aee4ecd8d1e098456d8acb0cda2af242bc7010e3a1a34364856d10ae4bba765cecb19de162c51a4ecb8b22160c5134ec18d86293a132c6c31669073613281cd24d63362132c2651a491d762a0875c84cb33cc1328a3b0b163b0468492810e0a2144bc84ec5933639e4148802c84cb0734390826519163b045688d251d7a316c6848cf30bc25dbc6108cd91d621bb46954e95885e1392132ce9519e6099451d858b0e0a2b440eb8c212ab632445c74e9584ca28ec62d8ad103a233cc7f888b1105a0fa41d48d252ee64fb461042659d8a07343a981f51d3a308434782650e3a33cc568899b1a4a3a5464682610b0e39e43bb8ec71a1205e47418e9106bd3b1e2e094552e6d3a560fa875324fa3a546578d090bc20a2c36283a916560e8c2004ec598b61c746798ad11a4a39fc64682610b0e3b0468485e11d065dbc1998c209d83476c66c4ebd93361a3c0fa807302e204d475e8ff91fde189c6f0845b1d3d3af61e783131c8d3ac6039899b0d1e4ea4758825d04b23fe47f78ebb88863ad67f48d2a9d630a149aa82ff07520f9c96890ac9d4307dc18d83fc9d3b0f24b7b4e958b8218bc31485f11ff109961e782651cfa0ff2748c6c905913a262c58a169d0b07d48d8437986660de4a8592ce9d0717842a0837106ea0ea4090948487bb098438e868f065639d41b88375218a)))) (q (q (ReplayFast.packedGroup 6 0x37ec865515da46e1afa8abd49f21a544960f59124a2a3377c35e5147adae1ae28a2c2f70545450635c86bb010e206a892d0a522493c0e7818f068ec3035c3b0513b9e4a383c1568f3e86970d2c3f35125aac205ba88fc33102913cee79d8400a23b030406581fa800b037c16c83050fea449c8958004a21f46943144145874242940a2510b89fe1772884c2852eb60ffa0f3c0dd03cd0d2e13c834aa1ef140431450d3a1a643dc244847b1bc943de6f7847d1f3d2ede917835094531d4c5db458fa1ee163c2c08a28a1ef28dc2c48cf0a1a3081481190d099df43dc67751018a2e32da87ec5dd2762101a677ccef1a3a1784b7c50f7a8ea5becb7c50e5819e447a781c47d1e05434e7d88de909063e62866c6ad0e65432638a9424887b1aac220843c8b1733d42c58a3c944b164c2c38a24a16314ac85850c58d4a578a85ecad102f23422859d7ad2f6e4152858cfef0d4a326eaf184e498135e7c0b94bf997f2161c6044c999936160c64c50a18d3e3a0231ec3ab0e9a0644b244247848601cc3558665050e091cb3645738c7a15cc8e85093acf6424622391d1288615ca564c3a915914216738938aa0e70a2448e506783a227d23e9d701143508c63e9823098a71f6474c49f5952e077456549b393664f544fa8c52a0b3549423846658d561992097c33b025d2cbe31b8b2ea07f1c841934a6b81ce29aa5e7c70b2f21023606a808c96e3008c5b840a988ee02a20f2c0e503c9215e3a9885696d30e7c5e74a6985de29a225ac5c5096918ee31d8b68951701ec545503b86c65ab2817c54d291140b638596ec8a87041c2a1502385b2416280fd7190d71406e02b96d8a01b13c4b4647e180ae1f827fac03525c93fc628696c88f5f0b743d74fe3810259927f0c1ad2b813f6e019910e9fb31c1c93a4b71803a2dc27e7c1a72e553f360ae97289f8f17148eb4f1781c65a7a289c1a70a25001e0d68006979738dc5e540a9891202a21ccc3991f9907960d381e48ec701fc3b14ecd8d4a50f23abc15d0ead2b26b339662955b3c5ca244a958d423b324d9ca951366077456449e193c2045c5394aa9955a160c5544145828a0cc48b749eb93d6162c6044fc5812e4db27e1c46929c93e962ac8fb6943f164c50f443f885e10fcb8d4f978b26286a7c3c24106a13e0e37a94891f051e0619686ff22ba09043c04f83ae1653927bac62f0ab13dc611f8315050d28cea478a328ccb090c332834e9edf34943488d289edb01cc79d46658de60cbc19884450cc90b1616291fe9e7b4aa451d4f3ba69a070c0b84f3784825c22791c753228d3c6e3a981f524f930fe61f8cc09e332b5c3488ad09e2b05945ed869117bd3bee1d183151c3d3be6220937a974f3034b3f83b1174d3bc61908ba29ddf05945e04eed85b24b8a775c02d086229e243dd3c910f53ba689b93f117413b962cf89fa86fb0df459c4ed5888610c4a72495b8736256a123c3a5048d31be63782ca9da703ac16743cb8e420f2a767d76b18513b3631b95409d97164c2c68a34998f10142af41818dfa331a097c181025d237e46f8b249d8f1c043a44ec582ca2f6a75ed2fd17b93ac62c98a169d2332243134e8981860c72733c2f10509340e31b840d28512e4e2aa8cb2882310e4681416582ca1a3c31c93790f6a1044223844117261a5458286c518d52e4e0b2868f0c724de44cd87b5082254e4a058d03088e4a9a21ed1ed0cd215342a78e708823059434787b51dfa090c31c937908222b947338b930d2a10f45af4e6782ca1a3c3da86390df61c7413094b1081a399a21ec43d1d071b145b34411867e10440b2868f295e3bf41118e831982162cb8093a29d07059434787b50c724de47418cdf162e1a5463a843d0d8a3272742c6c519713a0e0b2868f0f6a3bf4122940b0df6266c38e8261081a3f447628a1a9d03578cbca4e7f8aae16da655ccab1ce1104620881649ceb334c2c88a1a88231c7c37d899b0d1e18e477e87b519a24de4a058e712b66104c2088333167539c612282370059399e4cd868f2716502c122802c9cc31004314918b0c5d39361e7836e9c87030406785389acb10dca744d038c6e11343314cff918e18aa668c6fb0c72536a650c6c519412d8609a83d506dd2b861a18b610d8a2b8265fc3d1026a0dba659c71f2a9532ae206866098df4fac1674c119bd639ac0ac8f0896d310dc3304b5b8cd210dc80f44b18962180a597c63b119d2c5606180cd03fd290e84f88b1105a229c40883b11c7254848a94a19965e1b1465949f79d1232fa4d0c1c923e9237e3628caa90f7237c681421f843e1aea42bc1f52acd214e37885b68edb02fca3246638dfa3fa4a6f464d88861592320d48d19a117661e983d501a10dd61b8837507a637e22e9c5cb0abe15ce2e58fe9089215922aec603038216f21eec4e52e6613a21bcc7010baa419a145c9cf0b162da2105ccc50b16287a0e6c323044644ea0b2c20b039a05943908c8b0d221c8466f8f771431082e0b281cd0d2e082c231926b18e9082e1058165039a1a5c39081d71922118c64a8bfb0cc60a2c63f86551c710a2e130899b28fe576437980671629082e0b281cd0d2e266c10584630515082e3908165039a1a5c1058c9515421c041bc8a050ba615ca1bcc99b21650a2e8598c7e8417118c0b2c1cd0d221c8410594af0516322c67b81651d7a) (ReplayFast.packedGroup 6 0x381c8d28ec1152e2b4c542907514e5375e6eb8ff104fd223e714888f1ed12cb679a89ff84864e2a1a5c4ed04760e741d2926b06961ddc3fb434b8476460c9ee84ed24d60e7431f83a50dfe0d3c377834a89db08ec2768235074a0e7420c8349048208d41ce83a50dfe2cb431f87771edd106678184190c8a27fa33ed1c50ac513b61a7832f0de608ec39f91ff24ce0e941ce83a1065a13b433e83f787ee2f8435c950f1e6d19f611d83a523fe1cfc933834f065a13b47c186ff073a1bbc37a86f3065e0cc47ae83a10e72432433e44eda25e012403284ec8cfb2bbc1ec921b02e632d415190191cc21ae204ac4b300a2025433e921d81a2543c50344ed8e7e56fc276521b93863e424b2c965103547fe1a78331065e1bcc37786f504760e741d286ff167a3d7677e86a12d9611647448be10092543c13e4f3584760e9459e4419a3c23c0c20c846528ad38a67b48f35055a38a270dcdd729c209fa1fbd0311bae0fdc17d827c9bc7378c7808ea31eba386a8fec74f219147e606793cc98b351cc68e445b88ba116a60fc6452e2643925eccc1f18b20eac5ec51f1a8ae033c5f050318182030c36a4cd78e1a1d24bc788be992f0f2c64b4ccf99ae33148188ccea3d7143436a4e619cc20a1a22dc41508b6515a8f1d6470595477e22d845d28ad0d062f68340a217590467042ed8d4a01ccb8a82ed0505259604280c7221523d64b288f49edf1af48a286b69d135b2ca828b3a97272e4c4e243519ede34b21a6c7d9202e09f414386a504cd08eea8483510482090c11d834d0de61bbc37a86ff1676021c74451d79cea33828e8c1d303a2315a79ecf3d14814716378965d1fd128de51b81d913f10bb6176831c941b28343608a3aa37b172490d51b78d822eea744c32d167919960678e88865b0cb4a7297130cc93c0e23792c123c2033c10f4dd59e0637528dac71508e546be3228be0a2b3032c05f831ca103487435c43f7863a0fda33ec0cb019a0a8c18e86b9050e09f433e86d49e6f1ee413e49ff88e6540c4ff44e789ce2c5a332c6f321ca53921d0d5090741108e8ac8d0a8743051492c866507420d444e68f372b9642042118b3c8d7f141435f516587fe09a41b7514188c203427c3c5fb1f0d4496b2e8a74a21719148a090410da944261368fb6a1fb1ab494550e5896e1af2840c6450d6e1af417b91249f8751142dc4f8799d63ed23fbc63f0fee449270fccb70d82348a0a9cdef02a63c3259ec22f1679344e3618d2299d733acb8b8d130ba234025f0c2a3228d2ede9278d0e97271b0c51d44e78d863362234cbe10e4905160a284e7074228a45db8e1f04ea0d420a2cc91139a139cb848275008e49640a283a1046a54241a686f50dde1bcc19894e508d22e4c7c38ddf21ca0c1c35c4f8787fa1014bcd902528d64784b9b4b9389ce09d402383a122ca01d485f83fc93a7274c75145f580522e4a273cc912e12139c1d092590bea0d34198832f0ea605149af83a10486520423486af221117d692c814509ce0e841a68a2906265c2419894811f860fcc12182772a121d4c2fa8b8b1f0d17d69af832724d6434c22785c90c5617d48fc4fc38ea60e8420081ef08ca03427c3cdfb23f137c625b911689cf051484084e6965b460c8ca44e799222cb41d08fc324b23e1c8f090fd06a20d346f884e700960e841a6832f236a2734357910aa1fb478427f900b21fa14ec39b80ef09d5442eb6f91089f872cb41d0910b24b20d441a69149066237c4273841529012cb66488b2c9f1f3aa47c783551e992cb6596908102892cb62998b2d1f0e54248da8327089e1abc8694f87a4b205141d08351069a09047e14df19f0e37c2003c103000d38fe206904882a705640a98e3ea34b26bc2c98ab4a32b18fc72ed39f1cba00b28c9d2bd28ad3a4e31f8e9296332c0c58c5165aad20d428aec16d25953e26966825105b23e223b7cc211a4a28ec5ed876f19e5454639b855ea24b48c435e4fdfa7de0f247e9d50b06dd398633e827c8b1f163c51a48e38eee238a4ffc77722b9051659681448f031ddc91b90d889d31f1c1d6c4e90759163e28b8a0c89d327fc2c744678b9613aa1a5c777167505161d08351028a0d2c91782752ad20ff405f80c1192254241f0434b828a08ec897834a8847021c25b95ca86970e8413a8e1f06964e9413c824308ce322c71984e90a66113c7ef8fd3099a108a274c243074209d470f806d047608d40238e61224a115420780290c8a13a48c9840505ea1e02892c77709cd398629d80c90a064cd4ae54467874209d4036823b046a011c92c95cb0eee18fc2338e612f364d5a730c3cd22a1203650887c682af3d3c0ab8e96828b05143bb92372e3e1ada0a2c145101a281e143868104f9203611d82350eee2032471c67b1c95203631f86bd0fee1e06a8482a2828b0e841a891250486465450887c7224a4654648925904ee09a41218313063618fc0a283f30f0207bc70495131c951e0650881fb11c6412c0da934f064e11b42069238828b44948ca8c9124b20c4c18d814507421e045c587531cc2459420085c1101a189a3c0c24325ae281c4718780940f0f2c50347819422452412187770f02113c91c47818c7e090c72586bd09ce1a1c3c0923291c7238c9f990f31c95465613b87e6a327541435e5125874244940b9517d8eee45be91b86b6a2cb)) (q (ReplayFast.packedGroup 6 0x3dac59e500d8c8a439267fc75319fd150e02a85429faf01947eb4bd1807e406a5e2c40b20190e261c48bd0977b2f145de4a9188ee2a42530c0cf14c1396e3858e5a9107173c4414ff589063fd27f1c0ed1fc548763608cb8a437204488251ffa27e22947f988a710ca204468a88b523b65bf485e96231db257247ff4ba9853259647c1801b003e507c8fe86f31752436a8fed6e714b212fa8f8c33f16de4ee46054a0f8dfa283a8ecd51b0c0547468db891d1169471614c8f1120a638248a351a587521b244ac519d8d822d9a7aec063171d2c1e37a948a8a634d2cb9a95fe81fb14c403780fc8b77020c04385ba8c870e843618b0688231bec71b854b283e190c2084b0f9eba2c3a73fd5051cfd463e38f813d0aaa51aa8afc3a905fe4c9287bd0f70c5d4566364958099531b146545141980a2d9c8598aa4a23f0964bb14cb38a821d9262ccecf18b1286638f8a1893cf152421c8cb3089a279a886c6a125b1432630c885723b64662852c5490e3e04e4a355081a97e54641b7506183ea284a80fc1c5268940661218fac9d073a0c5724ecba10e2f0263fcecb18fd405e5c4858d16bd403e0bc8b829fe3495c45d47d789724bb42e296e728ae143c06687d69fa70e7c14c901e9f2f457c8ce4f83acb20134b874f6f838203427b5cefd0d423c0a7b4c17302de06dc0a44f5d8d8a2cd27abc58d19593cde25c92ed28ae40c479ac50305753c0eb6586392b2e099a76acca90d8a2c8a73ac4a71ce93aee76c838706522cfa73ac6c921b131e67cb8c74943f287c63c4e298d1e3bf270dc5c10b71378e2c2941c9baf06c4bd04ca7ab22436415180cf25792db65b68af49793340455f8c171ca22f222fec0bf0bf931ee70a910d029d2f663c693b30afd2ea68298188858b012c1624b9f993a1b1458b4b6d8d8a3012596c5331f592c9e57586c517752c867fc862e96231b0464e419983b20662584c5c72a4d2bbe34787b48b1f163c5994ad38a565cb2539d2d71725291e285978c946f02f403a49ff84b209745f049cd852e478a2c7c6c5196d01964e680648487163c502406580ca090c4ff4a199fa60e4a3b8d34114310d3e9df952d0b710cae01684bd2e8d08d63618a4680cb0194273832b0ee242941a7873f046a15942af86f10a9e4f74a82966a93ff463c03249f99c121ae24fbc50f28ad26de76086c302f22c8a4b2c6c315d5223e61086c315e9115e3a684571fc90cc64d98331072d20ee4fb86c316210cc676081d906611a2e0aa83e889db2f645cf8ba889431b043618b0888af0a240ba9754873b47441ce81dd15990e865908ca6873b27e48e88a98872f2bec3618c5a869b1b0c3488b3086970e441ef8341872206fc1cb432f8d862c5a176cc3f19c1099e8f08f270d6d097e0678266848f0acc59942418a1e181211dc5c1068107ce51b89b6812b012403a406584760e74032832f069601cc0b7862d02e607b439f82ed04be0e841238095074a1ce40f9823504823dac44791cb0266043429590352bc218942598604869708ec032832f00e6097c1d08095073a0e941a582350482223c0b9816f162a04cc74f434b84be07ca1a4cd1506631b0c59342eda33e05cc0b781b72efd097e032832f00e60e84123809504760e741d2873f0e721a9419884a106920bb4120817302de07b431692592282033c12f828524661034231849108ae1894baa860486931cfc39c9636866308ec1988349046a019419786a500e60e8404a83a5073a1bfc3fb95b302e605bc65a9019021a1a2c142433180ca0e84197823b00e60e941769715018202fc80b8463069e447c0b4432f90760cbc1d0823b0e721cfc032809506960cc41d2839d16da0d3411a824106922bbc44791cb0a5618944b295f709d9259639c873f0a56189453191d903164182447d5b3083247c241dc09500ca110c1a5834d046a10fe8e28d2a869b07cc197c34b074208ec39c873f00ca025419883a5073a1bfc8c189ff065e08d41208349232a223a198c071200a2592197c9ff0c7e08ec8c1834b09420194352809507420e741d286ff069e1bd4377832f06622cec21f840f10760a1c1a691590282274e96b8a0c8943019404a91831daa3aec11a834e8697019411d873913a629cc1d0806504760e741ec83a516da2bbc7c895c31cea344a0f9c09500ca07cc250834a94e70254032823b074a10ec2208b3c93a71ab4810496594c607e4317488f8e7e1ce457784ed2bee051c0db862889db0f644e98b92812b08ec1d28065201e1cfc04a84e683e707cc1a7434b84760e941ce83a10695025604a8563046a09048e244198c8e25921fbd50f06390d2e1a786f3065e0fda196d2851a550c9ea71934c80cb019411d83a5073a3c0c015841883e708ec1d2839d07421bcc1978be10182543c70d89d904fd02565bb834e80cb08ec1ce83a50dfe460c032823504820d243fb91950eed01964ff834b074208ec1ce84ed23fa18fc8c183a50e7e1ce437f834f0dea1bbc197833116762cb419684b309725ea40328067012a400c19381ed03e64872193cc7b0c55019631f806515a62e9c31f860707b20c9cbcc804904fa4564a8790170282381c6f14327974e18fc8c1866b07b202547ab912f064e223a032c63f2306107c04a912f00ca29cc569c7b9210129ce5d383d90c7e0c9c6eb86b8864f0c9c14482a30fb2) (q (ReplayFast.packedGroup 6 0x15048cf8c1492f3299c5c18b891ca2588caa991a5169524ce89f88a70d8606042e5870115ca2c8c6a483210ca222748cf8541163924c63dd866d0c9a06044b288b58b9644fc4528ff3114e21943808bcd14ee2f54b1185d50d921d2c1d4919f12b22f1cabe8ba28f7744fc453881117820cbc1d18b731a92088c18a9333059641cc606466d830244fc4528ff3114e204438087210c9212e433688b50a963d64af087bb0b9e05d431f874b27060ea436489590d763f1c3168289189610ec3578ebb2c622e8a45ac66d1782060425c88b50de25b9c3d78c0c916b44fc4528ff3114e204438095e1207a05d42e791330e964e0c1d486c912b23032336c1810cda18fc3dd854b065d19b60c085c5227e22947f987011e6e1bc431886450c8e578481e85cf0e960ea41978965227e229470b85c50c921b0c336888f15ca4fdc1cd818507322f2c026942c8c9b06042e4864d253a283c5c58efb10a71f4c6ab47bba5da40f436494d68f5f44fc453881121061eec48e464d83022e2c36181810b9244fc45387ff114a1c045728b17151e1bf4b988af4830319240c043b98532562c369834a830301940c081290d82041c11187210f5e1a5c82d8cad17760f2c9ec8583187d060609486c1020e088c39087af13361a5c429905b177630f41e593d906424fc43fe8c9d0b8e193466180270426060465283b91971214e360822f141e32723d7c129020e088c6a491b68c830c8c7784615a1ca0c9a1d0c4a72525041e7b58107074232ba2f7c77500c10ee61db8528874301941d08119020e018c7b583b90bde316c1998165020e3dac59e8ba926663b9c320915e8bdf3dac083811907420ee40b28ad10bde1c1439288a710ca33646108d152afa476cb7e45ef820e3dac67943b987423dac2f78f6b020e0e841dc8c21023205940838f6b10a62b445c88cf506461c1439288a723b634ac40888651a1614fc37881790b4e0e1c25382890d790ee638083a102ca1c9408c83b9020e3dac42986150f5e08c409447af9ed6041c6104615914a3fcc453881114ca2aec54297ad136a4bac0ba9759158514a67f9880720590e864298f6b077204645b28f6b020e34947b58107299622d467991db217a51dc6844231914e22c43ff8811105a42ca08cc0650231066646193bc82330ee442985291ed6041c0cc86c502321ebc1188d25175205940838f6b23fd08c60b286c5164a1dc40ec913f03be25e445388af15e60ea43e087ff10ca21fc199823126ea0d140ce81750dbe132c26783932526185439f9515074108c61998117226a26ea08cc567020e3dac3d78b3d175234545ed8c2103b20eac601811913e242520ccd26b10a5046608c81d906421c1c1d5819924c20e0c40081772a02081411887a290a7041c92947af820e3dac56843b980c63dac0838c5a874f00441d3410780ca2c440838f6b16c9041e90e86c3168e2c44360810702ca018c89f8a5d114e229445788b10ffe20447f9887f105a214c5a785c3077242cc61e43b98e022fa4498893318022ffc0ec9399211e588c8ee9027077216343d74b4f82ca44fc458882d114e219440887ff23b62d3c8598c3b187255f48cf8c36969f2fa460081d9233e2dac5fe485390a62d3a5a3d21d16223dac5a38b6597522cf25a3c6c11622041c0b2913f116220b445388110ffe018c8a0913f114e1ffc4528701169e2fa4547d1370ca237243b2485396ca14945a345ef86662cf4b87965921b63b9c9998fe3003606fc0c4962114b217bc25d885294ff3b9c854933294bb44fc458882d114e1ffc5478a7f14ba454ca7b93bb226e038c7714aa58b36404a2c5c2892999041e03286c10b162d9c0318c3d17762a944b3921d06420edc75b86550c964f6484590f528e253c44008f5f0ad60b7427d8107264130fe2318ca48b171b0403291b70e0e1c9445388b10ffe2044416921d1ed62cf403191b7187a526466a914080c7018c3478c3f2035018e62e80631ed63492031d01b062a31742c5806500c63dac094933323fd31760318c5d0b163dac80d83151ace16442c68583214a1b047ae971507963b2c63450a59ed6018c2c5901b062a31746b38583214a1c8461f86af00e609f436083a3059632946258ecba3b63b2a852cc5d1ace16447aecf6b1419359e0318d669d9756f48524c5d98ba05943608ecb2bb62eea765c06516cd317690e9297114e20443808c5d0b16018c7b586c1167a2a941d1831526660b2c45a82892ab63b6488291d1141a05d40bc83a92b7a5bf4202854b233e3f0a62ec065233930fe1d1831527cd308e13082cc8b173dac5888cd88a533dac09442cd80e658aa094d19d171d018e7b5922518ba30fc0b280630ea63dac390901b07460c54761858b1452101c1d483c9079e0f4461182cd0a52117c3878ecb2eea173c981812917213b2e7b58c3f20361d4c76183c918ba059466e91f11eb931765888a0f2035308e35292d88b170c542c58c5d04f9162e715939082532b5451e858b0252308a61fc0651ed648ac7b592251d96493c61f87d316e64bf4777524fa49e494e7b58cd8a49f3dac76586970796118cb2050e580e64392765cf6b1d9648ae5078b3c9d973dac76592259df62cf2166d29905993b2ea5580651ed61c9445387ff1d9628ec5688b8f24de2f6a765d19d0fa63b2a8e8d1d12439439607a8536a037) (ReplayFast.packedGroup 6 0xf241cd93f895b72b6c1e880cd244e0c54add81c9036e54d4a2b84a71a3629045db8cfc95b70f4413094d121fd271e59489c703a6294254bca97118221fc68d8a411a5a33f46f18ad8952f33ac54b8d2c95af0f440668ad7062a1014add81b72dea54d48c9856295af03340658abb8daa087c25f802b235d2a3e39f8a8e952f33e43a54a8f8e6e1014200904b18a1073e19a81ce950f542c7e14a85818612cc29382ba94ef1c6437c8a658de21bd45f54a5daa16407c4d14a4f8d5a573a522c2610e3a006c2218b77177d28c687f84530ac128be0398261135a32fc2308c5093ef0ccc77344eb8eee4cfc27548cf8c8a233a4f8c13503da05c24d1c5c31345279668d91011925073e11981ce936f40f497696e12bc21db40e08902935b1a944d249a38a963f0a4b2c06d07ad24ce13093f4922f06448ad48b5a76605ba459c3352e452276199911e8f5f15545184697813229e208dcf770b96046a2a1c0670a851a460f795ba8cab098438e83fd2ef252fcb48464da0ae0c1231ec019004a1154aa845438132112402842c18b96403421a84b7058213aa258c315074628a43a985c90a563b0c203862514c60f3c2f9923b1d3240d222bc3c926a90f2e013833504b22efa1a8c4552a990d3612582111f8109964fb86b684ab12dc016422d9bde3e5c7134181a66a1ae4150802c829f01940a74177883e196a0a7c14f0d2e19241e584b102ee1a444cd81810e4252ac12a822d04ca115c190834d073e0a641be900d04464fc43fe880706ba150c1a887a506760ee22a1c2a506420edc87a94f1211651c440081a30d920b7427d80e32b16268c3ac434d869a1b0c5918463163a192c32a87ae88af12c40a7817713360604a5486c303322b92132c14f0c9212c40bb899b03023c54361819915d508b612a814f0d2e19241e58177030212e43dd91e704ca08b4671834d1c961b24845822b162d09960c081770f76259212ac14f02ee1a444cd84b10302317c3618afb03330e7c14c837d07724034132417782ee115c383814f0d2e192481f84b10302095431e863f0c9a066444e83ab0a865dac71845438756300c348868f1c6a22cc517846319d2160c66585431a09227660d84630c96195460a87af8a823d7a0ccc63f0f5e06648f38ce28f5f479c606464d97e6318c71a83bb189e4bb4b7086c9051235ba31ec14f0d2229948ed8cde88af053c31e8b3e84ab05dc0a7863d06421c1c34b8649207e12c40c082551e322b6c5438a970c7e06645628463135a2af20ccc45703324bb231ec6970c9240fc34784b1030229dc78a8bad17ca2e8c1d88c0313ca118c5e38eaf1dde2f542a1c43b292905de0c084b1029e1a5c324903f167e299c0bb94a916ae2d2c5cc8b83075605e4a3b846316f105de25c94a916ae05dc5cc8e4b0333205c364819886b740bc2a58bb1283d099619d87a4845b1b0c3dd8ae482ef2d5c5a58457201e1d320a7c4b10302053c0bb835b045a3524111837d04c908b6258814f02ee0d6c38384b10e4a2294403832106ba1b0c458882d1fe606046a4822306fa3b0457d890104590df61cf829926665c3c80680810132510455691f91fc50d6e5338b990e0e1c94458882d114a3fcc4da82a516ae246448b822da6c252649de97bb252105de5f28181029e25941cf913f17821eec45a8bcd24d62f1c5838d2a829f12c432682a506fa24cc383832125fe1c9445388a5116220447f98807105a26dc0a7863d18521c1c1ae9499277a4a449b0906501c60b6427d81cb127a1d620a7c7070e4a229c452880725fe3524113822d17e6318c408935b0ffe49bc190870707761ebc48e913316ea0d6c318814f02ee22742a187e8936f12c43838725116220b445388111a92095454b83e907ce038c54380bb1fc924ce1be893314ee2e8c5f28231227d24ce2588bac86fb12c40c08dbb0e4a229c4088b3f06fa27c45a5874d201e299a1becb59168a2ce41be87af02ea5d4a326c4b10302193439288a711621ffc408882d136e1b0c52292ff15f62974527863d15e224cc57b4a5d8c92115c4474a4595da291457490b315cd26de258864d0e4a229c40881810c922cfc52e837d169626dc3a64a5d90220e5c4f8c457169525e6b878a7f013251021bec37d16b11fee14c834a8ca7173c5a6464d8e021c1c4bc44b180ca0604326869713e219241e587fb14ba12c47bb85fb19de1a5c32483cb0876194c7ce4a658d2252a46948bdf1a1a309471a8ad694bb0604326869713e219244cd83cb0ff658fc31f8a5d053219b4806833b288202643d2970e94bb58fc34b8649079629742318fec94bb19546718b731c7230323fdc3a3054a0f8c26086070b921d4c5078f1b0a561d043e98d59062a3554073830f0ff6148a4f8c64d0c92060434b832f2dde0f2a326c06513e219345cc8a5d14ca2f9252ec64d13e20e8c52e81810b96283c5cc94ab17ca30a43928d49114e088c328881110ca579c8cf83150a7e316416595e1051205d475d4a659886352252ec64d19c527c63268264936b1b0c57249798d862bb2498d62322b24a4a3ddc4b92dce2da43788bbc8cdb0a647738a5906320f32326c0650c9912c625c854b1eee10ec7ac95e1038212c2326c93103021eec2e5866d0c9a44fc4528ff3114e20443808933074625e46a483210446194444e831526660b2c144891d1836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xda6086831506d20fcc8d08a7286d3043418a87b904e2001487e83690c9a476c35fc5fb0cfa05947868def1f7639bc0ac8a208cfb1afc56b464d800a043413483150f720da418d8a8f23b6096487e83e3080e062c0a1801b0cfa026c21d88fd020e2a9a1b4c31320965aac80a95350d71043600290fd08ee04341b4880d0ab237ac7bd83c9079e0f8c3fc8e6b06d600cc1e5958d22fe1932406c00521fa0da4142810d07920f4434791db1019225e3768a64901b0ea40c58a970bf633bc76f93031d9d0da608683c9000a43f423b83e323420da42ac87f99bd63dec06f87f91b9e02d477f91768bbf1cdc92d4369821a0da41e491a107a20f8c8ed84078316177a1b4c10d06d20d8437e904b28d9043600290fd021a101c2ac8f911ef63aac0d787f99d5637ac1a98dcf1cd6484408092548d7f2b6c6914407800a0434b7a8cc6855b041c70f410d880a0ff487e84772a1606dc0a1810d1f8617ec15685591f6a3e447bd8deb1dba39ac0d980df05b601ec019878b274e13dc2798cce855b10141fe81b72c01094e1a98f951ece39bc8b48ee0800b1fe41e8880d04c2094c002831b04f601d400d801f028655d4a9d400584a61fe41568753000a0f3c203873f221e18ba129c80d055a1d4c00291f30ff20f441e7871d07960f246ef825306361afa129c75323e61c741e58261080e269413e824b26ba583400d81432de64b5c9a888fd23da26ba002c80d04c21fe41e483d1055a41fc1f181f707e6527400292cb2ad201d4996801b0286379c9a891ed14223fc2002c7f907a20f3c15681f701a20fcc406871d07960984335907f07c609f444b82a504a64d446958dcf142237ac7bd80051e9d094e1e483d10ea6542c0a1810d275a34ac5088edd1cd6094c53e82e0912f0fcc0fb949d07920f445a7824b2c1a006c0a18de726a247b4508925704a520363fc83c907a20ab43a9907f06a620348f988bb259622dc18d827504f6322c03a8f0d1c4e007400d8ddf028639bca9488971d5922de45b89c697d3041c14749c78d5e52744e2c0c308e522ee45b83c907a20d4c45d8c510d5e322c2778f53050637bc7868057246603747b3807d1c2a0b7c895878f03460684756950b1dc122ee3578284916f1d4c8f983c907c646843dc89c5259609bc139826b1916389c7868f6711763dfc7568f3305ae01540d188b6938b0f243a991f30f72468412c8607138a0f8c138826919163c346f78ead02a63ccc06e803503464c5a4e2c6af19160a1c0a9935d250e2712406c7f9055a41fc0fb83f3101a1abca4e480d855a07dc83f89c700ea0124a76880c938f09643fc82ad07e641fc3e386af14220a1c2e389c7047a330a3fcc2ad0ea641fc1a98ec317d23a741fe840106261cfc3178629237e47240e2977906de5a9496b86af19161ee47868def1dc222ec7ca8ead1ece037408287f897d30ab40f78be90e3a0984bbc94bf02852fa615681ef1d4241fc5f480750036050cb7a8d2b10192fa615681ef20fe2fa43e386af191628446d285c7118d2fa63a98ec3080a2fa41b7827d0286009c00d824a97d309644e3c7c70d5e284414395d30ac922ee2778472903f3d840a146558d5e322c7ca8f7f293a0a1c7dd8fb11bde0b6c06f87b9169e06cc27980531ece4a1c03e90c284a73d3c1e483cf07c60d4c1f98f7b05b2094c89587f50c9a4b2cab488ba8c9b3d3c7bd82d91bd609f406f8305054a48c49ae951c855b41fc1d683e306a6207c9658e230caa0f3c1e883c92c523c2406b84e90cd61c7413083cb1e9e0ab415283151ef60b6432642ad87c60d4c1518f65234644ac3fa960f1ef609d413d8f2f1f6e0ab40b289c68cab0eb432a87c6903f41fc1d6881f0f8d238e0b283da903f1c7413081d70796195440f8f651bbe238c15c481f8caa0f441308f4f1bd60f8c1a98e152256438c3fa8773103e3c242fc8e6a903f469c0fd80eb1ef6583c711465584c23d3c38e83cb03ae19ac1f183531f225de432a96192a160c54a8687df1dba207c7b245df8bf64b5c5108ded1e163b7c2ef8e6c97cb1aa4b3849a18baa26825dec3a307e62ef25e5c6f1270e3fa25deced318dd2ba63a8872e886f2edc11f973d062a4ddc04c8bbd0ebe2ba413e88b31f1a10da5dec2590df618e452a93891ac92ba638f8ae8977716048fa4bb787464ddc5148e8b14a92ec6283862a975b2d0c69547af866e1eba57dc63915f65b2a5d1c7192b6110de033802d0c7610dc333c2790ccd2bb69af858f168e4184110c5c90df65cc43a9863919a22a144ff8c1f0896515c5768e71066a510c1108c5104fa0ddc268972f0c5d2d9e5b390fd1d02163a5b3c6fb16cd2e469f783c90736542c8b24b8b8ea6296c2c7844729d92ddea1c844119c12daea1c959719a210cc7384b678e3a3b34130863717d52d964ff8e4d17c12d6631c9146969f012c95a49e78d4254f2208d41f0822279a5a6c6a10c6e18eca9d444b983e00b4738844b2d952d1e38e86a1285e09842868b4518a22bb468187b4968b098431b871d0df61a84a588cab22191a9e3539670967f5c7ca4f8660967314149ab4b1d866631141c94b07aba6158a57dd44f17c12bde21b844b1fa12bce14c8ee707d60ea4461913895e341c40ce4aed87a204fc1b746bf8c7e382435f80d095d705e4abd4ae9866e551a573c0c309663cd410f4ae58666) (ReplayFast.packedGroup 6 0x12ec12181f1156d1eb6199951f27de0f24134870d88ae0dbc5b093b30976314234ec3c9073610049f783ff0666547c0da8c5109764ecc9b8445787920e6c1998a1908ad06060c090fe86530ad41f641218242324c194810718d61b043628c8d047e2c12194cc750652424c64643b9a1124152196c63927121bec1cf87bb05323c44b738df1155a5104b1d90db0cda414c1dc878d2d450ca60908c93029e31d43618b0512ba05860e785d282432a8463a832d190e048464a8161176a41fc9008c330e6e07648cf89c517ee31f45fd833315e505861968c87192a058461981d922c2476c2ea8c8282c30484646875117da1b041d188db18d504865f289a302422c3463e41218ace04845fd870d18660f6464a8bb507760ca40b08a051f2214a43fe8825210e53dc0e4816d240a3b5c0c88aa082432ed409087ad0e2a1a723d6c2ff0e1a30cc0328b5f0f5a1f9c35490208fcf173c64a87370e9e321c2ed85d518fa320c2a891e10b6d1eb664a83b706420d64a38824d04461aa413f470d8d521f9a090cbb50df204843a88411160a4a8c3628c6b0b9631d2208c23f075f18e414c96cb1fa65b847c1412180ca2d7c1908c950e1a192461983b721ea4b4c1f382230d9220a440591ab20ca048412687e3075e058450286a9050609fc4b2963082c3268c64a87ad17f627ac643816115ca30cc20883a9212e20947f9913918fa18e44e344118f5a2fec0a5816112ba31d438c833306e6296c39c8b1d072604fc09e8411031105864f58c87192a2ed463a89f5076e30cc5748c7d02c22a824fac321192a38b463e872f8e5e15248a843598e1a0d64a60909893d71aa439947ad8f5a0cb63a7832d18e91eb66438c7513d630cc3a88323192a1eb43978bb518fa0eec71649eb992a0ec46018aa0938f504c63a47ada94a321c3d68b051542074c08b955d20aa320c401854b0f8a50640ce81750116578463549c5935a38ea3d6d4a5190e2a840e981172aba320c2e18c950f5a47bc61949adab065d224d1c06516bd06062a786f1254a11240c048df803228da45dc82d100a205c85948b7849208e4016412582020492450caa9156921ee109976490770eec72d481f81d64faa406c9f503a6419c62a442399d6053c211887b19e9128625088de8fdb1fb486947f98422019412547d78b8a1f5c79b46d7a1b61bccb73458b8dba162c36b475fa22e298491846bf8a9210e42268ace8d2f1ddc96d949f09c91a461cf8639075e0a649c4900d155a510417e87fa8cfb19ec91b464d84da5b2a2acc4f109862282298c82f267913a601b805d11b2037477b442390f6108a21ec0291461101e901847325b63a421d6d1e5259d0db63a78e1c855b1abc6458def1cde3c340ac8a4085170b647434243836e2a1a028c05104860eb47c391db19c1090e38c8a7720fa1cdc2af82ac80a30a2c13084e92ce20144086827304c207f4299824318e2304480c424383fa13a437c95e3240611c41b68f5925ae090a028c26109d259c402882ad98e20ab2028c26d04e609642e584070d2e0142203c25908920f2e7f490fe85170a2c63894f91cd50f1e36a86b8848717ec299824314423eba186c6bb0593140c36a428b967a09848178470821b00140358fdf021a0b2421e830d05162d9a186d77d176d0b265a897610d561932105c2c90ac504360358fdf021a05941058005168e3c0c18689c5245d0c36035810d02ca001437d8897061a171c98f8b471e060f2c14283c70a62389ca7685c70df6371c4638f0c878f1bec1e395408797197c8f643c787ea5b72186c0052ec204340b2830c861f08fc3af430d875a3edc3508780821b001437d806b112e0c34bb0810d19c10c36bb083ad2ec20c347c38639136d01ae002806b04e609ac77e430d93ca2cb2035c00500d61aac7b8830d061e059473797610d5605947d2875304c2097452490a11e0609a45c8923101464a1a187d76116ed0c360028b5100d70014bb0806b14220ab2035c26104b2001403585c71e060914661405180a229e2086c5c7263e2e2a035c2612ec20eb48ed8f8702ca44247814005800a04340358fdf21fa0a2c670406b821a01ac002825d04b2181c23b83e3079601c413786911ff2034427783c707921f4c72f8e6901ce487c4268767061e0c341528ddf1cb10f2e87e83c7079246846e78a1d05170594105c7d31cd627ac10593b905150f1e3a98ec3079605941e3827110763eda1e5d0fd19c10f1e0b287531d863a8412e8691080a0ffc068839b0f720f1c050810704da39bc9438a48878f1d4c7618a84821b01ac086800486d33dfc79983c71ecd04362e38d2b29da1bb42a7844307963baa035c00521fa0da4002810d00e243f403585cb05920c5413a8be880d71bf40358cc304b2225c2af42c9a0be177a086c00521fa043438e826103ae26b435283cb062a0c4c14182a304960da400d8a45280a2efc2e582c908c2404c8c2410d800a43f408683698ab20ab63e98e6a821b0da47ef810d000a1bf444b831521fa0f8c33e83d107de0fcc156881f080e268c2e18187004e2c1a156c55f0b960ab233ed0fd06de29743fc81b70cfa1afc13b855f0b96018a3fcca8f0abd0da60868271000a43f41b4864d8ab23edc0b28ce086d30434134800521fa0da49f783c907362c74a8586ed27de58bc74e92d70e6e158c21d81071481)) (q (ReplayFast.packedGroup 6 0xbec625914685c31c443848be68593011430e82c7220d095e2d995c68433095c10c834a855b05940a7429b80fa465a12ecbe304a7053c5ed42478b3617ea10fc21f0443295431c95952db6099a10fc6392cbe0194035821f16d6565ca26810d046e0cdc098893316c9087e31c965f0df601940358221021a1c7c6688b471e0639c42a9821f1675090e628955e84430884b2f8b470f01088631c965f00d65c844598b4717c1087eb2f944d168e3c0c738841d04da0194b2f810d168e1bec10f836f00ca597c0868b470c721bec8a5976119a218e437d871f00c60194035802b003e154c67d822106ca090c1878e8904ee197c20285630fa65b52121c6390df610749bc8b3a8443007c37d8221081a1ed2110d65f0bea1c7c110821f06de10343264221805a3f44a50421f879e18e4035802b19f62f841b0830e83af040c09fc59f1fc1018e032806b027e0f3c1e881d7043e04349af822121ba31442f9846b24d6018c3e9829b1ff2189a031c13f07a2087c03281d7021a0884628846b062a0fbc1e7875300d62dac5768ffb16b248cc031422180ca075c10f810d027e0f3c035926b048618e45b58b45086e451c110923115f5090e03281d7043e0434935935f027e0f441e78243074628a4068846b048d090e03281d7043e043409f83d1079e090c068846b027e0f3c1e881d7043e0194086926b048603449af82478fa6117c14d424380ca075c10f810d027e0f441e7875300d628a40fb873f0c5e030c38f935f00ca33b47fc80f50486041c13e82610559090e39e87f104863f0420d8fd68487006c00f81872a562aecb9687f6843f04fc035824324e201ac09f83cf043d090e040808321ba23f447341d7827e0f3c0358efb03ae087e0648087010a461410f41d783ea3bec09f83d1079e1d4c03581d70486177c10f82470c56143c8c3806d230a1b549188e60848f087c28180d100da40c43fb8e608487075c77d813f07a20f3c03582432262087a121c13f07a231440eb81f51df60f3c035821f0a1e189a0ebc1f50ea6075c2ef862f048604fc1b583d103ae07d45558363256604c41b38efb079e13f467690e504fa39c459e4243827e0f440eb81f50bbe1d4c1e7862f217243ca0ebc1f5027e0f441e7831b18a243cc2838626827f1d4c0358ea11d8604fc0eb8b8d03ea391c39f83130486094c09a8c51048e087c8798bb0848f44c4287862a848701940418023010a006404080871336597c35e824b2dba09c4b81952911dd075e032810d010a008404380c5028654d435e413f9d42091c12181d7027e07bc164836f04ba141406842c9827e07bc3a982470486075c16483ff0a0a314214dc6af05350b26035862d2a5604f409f81ef0ea63b0c123824303ae0194935935f1d421cfc164825d06ee0cd41709003201210548098ad30896553436983c306d233821e1d4f513ae39aa1b4ca1f16062fc49c242e18ea61cfc3a142c9a47643cc312429b991639ba09fc7531d86091c12181d71d4210041fe873d0e7e0c4c129813f21e603442838cfe84a701ac1b795352ef227fa123c13903ea5a940b8424380ca008c3a98ec32cbe0064125935f24d6243c93b8e4f020e1f520ebd0610e3e1d4c761806b03ae1bd437486f31675075e93587531d86383438f935f1d4201ac1f191cf06e2063c09f826104ba1ee406891170be6075c1fe8405043e2b9c14d82c92e6a19543578c8b156248bc1b441d784c24d7c032827108be322c737970305c2094a035c33307360f24a8f806500d600bc5c6810d0e3e383473e402f8666547c03581d700ca47ec14f82a108424fbc1e4824707fa10141e183fb00c6059422b90d90d6e092cae986eb2dba090c01780471cfa09b4747859b1f523ec47cf90d32589115e0b283fd2e6a06d436482c92062240c0fd91350e1e1c944528ff308ae2e7c7ac8cee88af3ebc7d38e250e8e131c65c43fb8792091c1fe8421080a0f0c572858e878701ac199951f03ae47ec14f842107861adc37582431cfa3a3c98c80eb05750f0e16490310575091e572842127de0f2412383fb0b1e0f0c9d9836f04e209a477e922887f71084572824700d6075c8fb90d92451091e123839b0666547c1fd951b0a1631421fdc16527de0f247dd827704e2041c1b783c32765091e18d806b0666547c1e4824704d2115cb6e8b6126ad091e2e7842127de0f2412381b52c5e052c1fd8165020e13041e193b303120dbc00d827104de4ad47998e27056e08b21e1c06b03ae0f0a1fdc33307924fbcb1791350b9e01ac0eb842115ca33ac2c783c38b8a090c3eb42478b9e0c6c035839b03ae47ec14f842107922b94200873704861adc16482bb00c6163a121c6f10dd616dc73e406b83ae47ec21093ef07922b941bd83e30d6a1acc34e87370ea64cdc3d6806b07f6090c123806b0666547c9f783c90e19091e1a9827104de3bf49148165020e3efc7ca8f0d1bde3cdc0d9918d01ba4ecc410815321f63ab2121c3531f263ef47988f0b034a0ba41e1881d224e44ac9838f5104e209bc77e8fbb1bda05943498035292d01ae3d693ef0666547c34e8753266e01948fd829f08420f2457283fd04860dbc8e7806b03e22adc25984bb0142018c6758f311efa091c71247ad8666075c1e487ad07fa090c8e795e284871a743a987370e6a47ec35a8333053e4fbc9d9929f0b6a) (q (ReplayFast.packedGroup 6 0xc77987ab21de183c43087cd0b2e4c040b296c081fb3d3c07e846b1bb61b4c1d9446b800202f4024840d28823f4485f43b381fa376c1d981f11de6187400190470ef245e2001c1f11de6068c2b380010c3a03e47a680d328122254b0d835300063b2490783e308d507c62b380010c3a030c05f80c11d32383cb0287730f4207c474b961b07163b220f8c00106c6042c6e981f1294503f606180c1017a3d1c2bc8e0f01fa3bcc078923d1e860b6c0af81af0765057e6ed803100f21874069878a81fb3d1c0e4815f1bb603cc1fe8f4f02be376c0798f4307ca0b6c0d285791c1e187407c8f4d0c1e03f40aa83b38af63a5a07ec0790ec2252c4a180fd1191057e0d285791c1e01e42b380010c3a03e47a680d300a600c47a7860f02be11acb5a87730ef21e8441f87cf05ca0eccb3492491d923a5c1c7862c8af303e47a680e901da03ac6ed8f431de60f940d28c2f1e9d11ae307815f23365ad2000c0f91e9a0004235863b1afe13d42788f551e9615d42bc86b08c77064c7078f4f0d3a376c0758ef302be03e47a6860f2d12000c23585670326383c0758ef30d3a376c7a780010c3a034c2bd8e970346277a235c46b1e923d3c34e8ddb0326383c0758ef302be03b47a180010c3a030c2068de108da19ac2498f532f4e1dec4458699055a1a6a235cf4f0d3a376c0c98e0f01d63bcc0af80f91e9a183c0768f430002187420f84e90ef21df43e7884f14d615647aa8f4b082a18ec05b81e707c60f947a394a3191e1ddc6f0867b0949064e32a80bd01860004060846b1de648f47a1869d1bb63d3c30e80f91e9a1c44b0292650efa0aa44278f3f1da23d54359819309e23d2a388c69d0e1f376c386cf4f0da70574729465581f2133c7a6446b8d3a376c0188f4f0002187407c8f4d0c1e5ad40af87750ef2444c3e796691d921b4c7a4846b0982131c32a46d38d3a376c7a780310c3a5ad43ba911301f23d34266846a8d3b03a40788e0f1de61a7435ac1971ca51a760748e0f01f23d3434e8f49099a3d3c0788ef30c1e187406991030f12213c291469d8c3a1a4e24a81208cff3b2432ad6171e9517e60768284800303e47a68f51000210de3048f4e8327187407c8f4d01a64864af540019ea2000421b8f4b0bf2383c07681928bf33d4400084371e9617e46ed80f303273d0c16e82d703263d522fcc0f91e9a13cc32a8f4301ee17e232ac61d0c76212c326d1272bd517e607c8f4d09e618740698df71de600c430e864c886f03e47a684f3086e212c4249127222617e2326d6b51e9d17e630e80f91e9a17e470784c72bd6376c078846b1de517e607480eb1bb63bcc289c5f91ca510de30e80f91e9a034c28d84c71c1e03b490f8f42800303e47a68f5109e6002c70780e901da03ac7a1863b1bb63bcc07c8f4d0c3a034c21b80531096211c89385130002017231dc61d01f2487c7a6400b81f23d347a884f30c3a034c03c800b1d2e01540d8883f0f2a211c43b851b0982131c7a590130b36179c038c56b1e9d002e07c8f4d1ea213cc30e80d30186030405e800b1de603c4b558ddb1e8600c4b5d805e801701e407c8f4d1ea213cc31d85670c9a20bc289800b00e23d2c26384ac80e3014c6ed80710eed193630e80f91e9a034c3b988470a3613342638f491e961ddc7a784951bb600c4b59463b9ea2069c03c80f91e9a13cc30e80d30c9a20fca3c88470b36146c26084c70c7519360e4861d01f2014c6ed80710c4e255a30ec0f91e9a030c6bf84771e9e121c23c84851bb63d247a980f301d203c42068f731e86383c779846d1eaa183c2b382dd0caa3d4430e81a70cfe19342bb80551d2d195607c8f4d1e9e121c6ed84791e9211dc061840d08da159c0788ef30c1e03a470780d305563a5c0aa862b834618ac729461d81f23d347a784791e92121c6ed8049081a02f47e8944101e23bcc30780f30c4e18741fe84ed1e8d193607c8f4d09e601e4069876928f21304263859b0c77404c7a5462b832e1facab5461d817e030405e94411fa20f822f9c7f91e7d17b6240848b1e923dcc7a94553ab423d2225dd3231d91115e93282a903271acc79f40f981f23d5407a80fb050a19ec81840f99e9e115c7a480fb1e860b7407a8ddb00a603bc707803100f203e477980d309025ad43b981931ea213ec0d3883e8327034c07a80ef1c1e03e477984571e92376c01884812d6a12ec76481931f9a394a25dc77522261dcc22b8f4901f63d0c16e80f51bb6014c0778e0f006201e407c8ef301a612ec78b883f1e8e068c74b81090aa61324acd8f4a871b0e3479f455381220aa49228f3e897702fc06080bd09f23d2c95885b319da4142235d3151ca5115eb0384910186103482480fb1e860b7407a8ddb01de383c018807901f23bcc7a7815f08ae0aac74b846b09f23d2c26890030bda14ca235c1a301a643aa22bc0f51bb603e47798f4f02be159c07d8f4305ba014c0778e0f00f2034c05f8f510c1613ec0d3904528f2064c2cd8bd91d91112e7798ddb086f05647294421942a07644d7441b9ab61d021fdc16526050fbe1118e2887a318ec7388b5a822732243ec8ab7238e044a1e4c80d26e50f0e753902502250dde2438f8486d7543c63743698b9629e2195c1850655074e08b926f03a62bc21b3c0dd20890d965b7814f19c10d86a62814f17550d2e8c18e08861f) (ReplayFast.packedGroup 6 0xee0018f4902960004387932d092a527200ccddb002b121c7a740039c1e036c0a58001099a000c23b847d08f6376c7a9827900ea09ec792801f1e860acc98693390f0e3d543b382dd0611000e70784cd007a005400c80030076021c7a5840b084900ee6ed84cd01b6002c77980b724325b42001c0151bb6383c41c8002803300546ed8f431c1e193426687831086212c44995ab05523d5479f86b32d523d2a00ace0f099a00f40388019003e011c7928e5301223d4c32b80d31e864c3401d8783002a109a069c4cd007a002c77980b701a6133406d800b1de6052c3c1884b2206146c0ca86072aaa3b22048c4cd093609ec7a1930d0f12213cad593391ea901c60a5800100ea126c7a980711c1e09d47928657099a00f404880d3906a10b2048c4cd007a036c3c182b7012102de27a84f31eaa55647a840719ea60194707841f00163bcc0a580011e8601c476481b503f653b43e98e5280e3133406d800b1de6052c00080711396148c28e8f4b0c0e13cc7a8911d247501c642491130976440a037c4cd24f1002e729815b1e9d000e3be95ea800300040c98e0f01d2112c0c98e0f01d2376c0018f5100023bcc07c8f4d0c3a227c8bc400180063d4400080c3017e030474c80f71c1e3d0c729806f0f6e002c15282a9016e3cfc76481ad043a0a8c0ca81031ff9002e0378783017e03040618e991c1e03c46ed8031001603e47a680d31bb22b040488f491e96130495e406f9ca602fc06080c31d32383c0788ddb0c3a449cb02815d1e9d002e2cd800b00de3b2403884bb1c1d01c62cd806f1d92002c07585971de501be07c8f4d00063d442798001017e043c1c581871e8e0e3c0d98f3f00de383c07480ed01d6376c7a18ef32c4e18341f287cf0896079a037c0010016043c05f8187071e3cfc03e838b1e8e0b940018f51036601bc6ed80f10af101be07c8f4d00063d44279861d00625ac2005c0f91e9a000c7a8843700de383c0018071016a002a038c0f91e9a18740018f5109e601bc70780fd1de603c46ed80f71e86041400085e70ace01c474b903b1e8e0b6c0af41058c9a21c207ec0f91e9a000c7a884f30002034c05f860d034e04147a380fd1d2e01c42f388770fa2078c0aa8f4e80e3000c0388f50820b000c7a880f91e9a01bc707810503ca0f947a180f31bb656747a7410580063d440d380f91e9a1834279861d01a61f243e8886d109e17ac28d8745098e3d547a586b305ca002a037c0f91e9a000c7a884f30002034c05f80e901da03ac6ed8f431de6014c306806f01fa3d1c1fe83e505b607943e4923f0c4e253207ec10b034e40ec1b185670282179c0a588770fa2078a037c0f91e9a000c7a880eb1de6183407480d31d2e5d7cba187cd224e0eca001c0010c3a03e47a680d30006055c779863b03e23d240378ddb0e1e13a401b87730eea1de43d991130f9e03f476485f9220655dc0f18e0f0c0e03b42fe8f430b360f940be8f47020a18aa2fcc1571de603f476485978322394a07ec1f11e92187407c815700de1c3c6ed84e90ee620bc0008f4d017e043c0c4932301f915e635a8ef280df055c77980e91c1e1ad40f88f4901f23d340748e0f0002000c0ab8ef30c76440c3bf87b300de40ec1c594911d2e2e14764406f81f23d340748e0f03e23d2488187850f9e03cc7a180010006055c779863b0de61bbc30e80d3017e35fc7a383fd0af20f940378a9303c22e548408e97024629ba0f8c1f11e9d15e67a18ef31e8e0ff454641f183e2376c0748e0f02ae3bcc35a81f11bb617e407c8f4d0b2e055c7798001000618ec7e587cb2226183c0f88ddb01d2383c0798f4301a638640478579098e103c7a5463b834a068c7a3862ba0763a5a2fcc0e91c1e00e4729459782ae3bcc00180010de61bbc05f8d7f029605545ca8e9683e3055c779800301f23d3406180590e1e07c474b81a31e9e183c206846d09260ecc3bc87cf076a1ad42fc8e0e88d7569476441f180b2055c0018001021605cca8c41578006000437986ef017e35fc0788ddb02ae07c47a480bd0186030491e8f43017e3a6470780f11bb6187407c8f4d08d613042638f4b081e095c76485790976226a2bcc001018202f415282b305523c9479f8213009e5104151446b8c3a58143ba91130062034c932808f016e12ec76441f18186030405f8e991c1e03c46ed80f91e9a07c4764846b1c5e12ee0ca8e5288d702fc0788ddb0006000437986ef1afe055e0a58b9502ad07c605f80c101863a6470780f91e9a133405e923d1e8603c46ed861d016e1c3493240fd8b3611aa05bc0010de61bbc37a80c11afe0a9415484ba800703e47a68567016e3d2407e81f11bb623643b987a10af63d3c74b80031e8e34c4729446ba67a3d2a0f8c0fd0ace03e47a680d301d203c47078ef30af63d3c74b860f0c5503f607e80f11de615ec7a781551d2d03f66ed857b02ad02de2b380f91e9a03f405c80b709e23d2c2bd8f4f1d2e07c42bc8ddb02ae11aa2bccf470c3a03cc07884951e860ff477983e5186511ae00086f30dde1bd430e80d3018602fc06080bd1afe376c2358ef31d3248f47078f430062277c9718105054a0aa476484bb96823cfa235cddb07661dcc3d088952c3603fc25d43b39bb618748bc41f181f23d3407e857b1d2e3d3c27a8f551ee63d4c2b3861d01a611ac6ed815703e2)))) (q (q (ReplayFast.packedGroup 6 0xa9410a80012bd21ada05acf531336181c0098e530006000428180b504ea3d0c1548f3f0d660bdc7a580d103e207b47a38ef307ca064c0f440b58a06181c15280891ca6000c000913b04fe46a4af88dfb03da0f8c26081e91de501c600c803189163d3a00cc0130032376c24f81208033394c01c800302be1b1444d4013828200c414280311e8605046ed8013016a013c001865f0032226c15282a90be500c60a08ddb016a3d34018848904ee3d4a018c141094a0a946ed8013016a013c72981ab02063b2404181011d2e002407f8f4d01b600e4001800102be581426084c7224e3d2c207950504ae08447a88f3f09e600c4779807114d23d547a381b30535050605a8e530356040474b81031d9203fc7a682791ea6000c25d81bd00e6542c0a095cf02ca290205ac0b51ea605f40098f4d092a12ee7a78485024102d60be8f251ca606ac0808e9700263d3406d80390006000413d932d1e86059c15991431e9e3bcc3c3860f1c321d9c05a830882fb05f4252cddb0006485a0bec17d1bb6394c0d581011d2e040c76481bd1e9a036c01c80890006000489d91a900b61dd488992230a0a3d2a0d5c0131e9a394c01c8003094a023c25d81ab1bb512ee00984a5011e1a4a258c40f2636404a252cf4d01b6394c01c80031e96131c88a444b8a2e0482009cf4d1e92004c037c4791e9d004e7a68f490006394c88187830f36036c90a801300dd02360438e530072000cb02815f0982404c12b859b011a3b220d5c4cf02bd05f66ed8f250006529c7a140ed80023a2a018ce53032e1834018408f88ee103c3bb91e1011e16ac0be8f4f233e376c024838f08aa3d3435084851ea5023e23b87770ace478420780871ca6000c0008f51094a3b240d5844b0982134426b84d900923d3470780750072065406d919f011e11543c1908521de04cc07644a588ee103c3bb8001094a404c2d784b12bd23d32258c51108ee00648cf804908a1129623b87770ace4784282840f010e130426884d709b23d3470780db09e611d474b80190212467c024908508a911d603c8e530006000408081b121da540416a87a3156e444c98a8ef28897376c0be84770356134400c41ab881e404c9a28451089e013c7b5417d88ee1ddc0008f4f090e3d3480184d10b6654ac29a408d9ca6065408187730eea1ecc889817d1ca6065400081ad03563d447a385072532490404644279ca655ac3d1911309964c521b1ce530322040c0018f4f06c648546ed838f1e910ece00090f309fa394c3db8dff07663d0c8d482ef2eb90ece729810303421edc0be859b0006038c0f18f4f0c0e0adc305904f1ea10e3e2078049093e4c721b1ce5303425d047a682b701ba56747e685531ea10ade0d08e5302063a5c15b8ddb01ba3f6c7e687b71e9205f42cd9002856f07240b68e971ca6040c00190051e9248543cb87a12c36159c90442a381c646ea10ed52b1c3611d4b5b86ed0d1907c60008085230e3d44729800313d2140c779979701c6069c76481910b3e078caf9959e80170004005840d03e2012424a845508a2527c3bb96db0b920aea0f8cf4d001610340f887771e9608746ed80e11ca600cc303800320523d6c425421d8982131c228804d1c1d07c67a68ddb01c2394c01986070006000423b849300ba3d4c3b987790efa266c3d087cf109e07c429084ef09ea03447338f5483e33d3c3038e5303ce3d4431395a3036e3a5a0f3ce53000607140dd81c11d2e3bcc76481912e8503ae46c91890ab1002e7298f4900823d347a7847900163a5c08080eb1de6189c0d1850b219e064476481c103e103ae7a48f4d1e9e11e4303800301d6079c0058e971e923d347a784790eee31b47a5856b09863d44633861b09c9079e10e80031435002e00181e7036e0a0c81c8167119a002a141cf491e9a3d3c23c8607000603ae6ed88d901d61df4252884f0ab243147a541f18c0a166c2d992c51e95079e3138ef31e923d347a7847903ce05cc0f88a9d043b126c7f741f1838a394c00081970322383c7648045013a3914acd84e483cf394c001950b135e064476441e5806e5ad20c9c4c121c9042e0018477092a376c070810a830f12047a7403181aa000cb0280310ef23d443e78b54811b3cfc0468f42803300647a6415fac0a0354700415785aa03420a3c4c1099238ac7074143af46383a085c4c109b23d2c27891108063039400180312c0a1dd43bc91130f9e023c9119669098219fa082c481024103f62fd859b0006376c46c8773105e4cf47a58507297a538c30140f98ace15ac236850b1ea103ae00188d90efa213c3bc885f0b2a15642b380ea81db586c74b40eb8eee3d2a074c8d90986102c96f877481a712646ed409189fe4ec2001c0030e1d002e032810d028d000e0018f4d029640140058ef3012218842b280652e02394a048ce531e9e002c7798151204a3a5a01ec2c50505000e001800b1de6052c000870f2596126c7a78e5302a23a5c0db8065008a4b2c0408e2b01365bbc81c90251c225df41b284b1021900ee92082848007000c74b8f4f02a2394a001c0030296002c77981b7028600840a3800100ca04340fc400380163bcc0db80031e92052c000803b0282006c7298f4f02ba44846ed403b807a00ea038c2f10a12471a01ec00b1de606dc0a58d7f234e4d7c9358ce102ca3d4c13b95ad020d) (ReplayFast.packedGroup 6 0x120406e81e50ee61dd4893882f106610942648e0f0102461c7aa829b095e06840d1859b1d923a5c0c781090bb2374a052ce5300323d247a8800b1e96000c00080a51eaa44f48c38e0f0106132497981031d91029672980191e9201047a881c70002023c28092131e7e07240058f4b05c602948c5808301023b2447e8e0f118a132445540a580163d2c79f8f4900023d0c05284a304f23c9490387ef108a46b4b5340a59e9e3d247a9847f0932048200ccf51011e072400c80a19bb6401404ed5a102d900667a881c70002023c28092131e7e3d3c0058f4b00fe394c00180dd003217b47aa96072b420b8c2b394ef1d2d0066729808f2f46383c0cb8018811f3d3c72980031e9a183c0478ddb00665a22047c0131c1e3d3c7a6860f01ca3d440e4808d000202048c38f55038e002c7a5850b01a20b541778f4314d621345e288751e921b3c206849522e902367a7847708f24b2c7a48089855605b2009ce53032e004a02dc841048e4cf2025c55d0bf500f60658f4d1bb60384029800100763d1c0d78285016e46a4b4e8f3e80170224707803d008a012c7a8808d1d923d3c72980030002027426a84d9254a3d347a484790c12016c2ca85990ace15ac390800b1d2e228481281911de5016e30484f308f20114000809d0982394c081800310b6216442e87990f42212c90a95a30a36064474b80e71de637447a1403d80963d440448e0f094e016c047803c8097394c0468ec9020602247078f4f000235fc05084d509b2136c7a68f49009602946ed80e10eae064477981bb265605bc2bd828301f9029605080891c1e012c7298f4f09b23d2426a8f4d08f2136c0468ec9000235fc05281911de606ec9958073024102960448e0f014213649528ab28097394c0448e0f014213647a484d51e9a4a94260808d1d92040c000809b1ca63d3c02084790006007c022804b1bb63c9446c877510661e642169367045626f4580816f059a40aa050c0891c1e00040508e53014a3d240208507011a3b240448e0f1e9e000c00082a5014e007c022804b097e376c792859b09025694779923b05aa0a4c79f8207051a1fa489388d900ba00f601e8f4c814f022470780010139029604480ed1c1d02360448e0f1e9e021c000808d1e9a02947a885070b66070406892bf05aa3d2423c93230316006c087809d01363b9c26082a5230e0bbc7aa8f4309ea569a052c0a50112383c253808d1e9a023c7a780031c5613647a492a508f22a7403989ae814b022470784a7011a3d3404780451e9e182427980871ca6000c0008e2b098213647a4804108f2029428d884b21de20d442e95a3084a10b42cc8e970812053c282862d175e3f441ba40a5811a3d347a780891c1e129c0478e2b09b23d2423c8e5300821304897860909e605d400180a7014a03940738ef31e8606a415e91491d2e3cfc792856b040e375c2a3819a811f376c070805a811b022470784a7000235fc26a808d1ea2023c2d78e2b2696376c02d80df01ba3d0c77988c7058e40449b7408f81125664707408d8b665662044ce530072022477980d7032e05ec7a8808d1d92566c74b814d0c0e4cda046c0891de605ec7a88e53032e004c7a7810303420adc0e2808d0f365cfc1b18f490f96400c8708b7c811b1f341d94089894e02240be8f510376000491d85071bb63d3c0438415011a3b242d9878d0312062cacd801b021e0a7c0b7895b0225023620a80d51ca606547e6808d011e3d22044ce53000600046bf841501121264800900702be064c2b38e9701b63b246e590632c35036e31f8087036a43c410889f9053e341a044c1e91e9214140448f4f1ca635fc7a68013099a065476481b503523a5c10e80db1ea24ac42d982030c01036e06d84f30ad611d210ec4150a0a1ddc82482112646203c0c44211a3c21ddc04380270036043c8ca41e9882a021c7298d7f071e125402484b100261ddc8f092f5032a3d0476490850c6e009c0878e5c83571f747a841a9836a566c81c9025021258848d94193836e059c7a78003000235fc3bb91e100ea48bc2bb80491e4a019446594230ac23d244e189fd139e285c23c822b1e9a26f452b901082f7129c0be8e5300723d3c001800101ae069c0cb860b22c6004c26084992c15057e7298d7f0002582c26984c1082a14148248777094e000c0af8f51101e492c29d860702fa05ec6da8ef282f704240de90110c46059cb79817a82fb376c06a805a82bf166c72980030af616cc74b8ec903524aea01ec4d512da125c24c8ddb01be00f47a1405b9e9e3d2c7298ddb0066000c02d96b91e9902d672981b7037a11ac779405b9e9e376c00084fd00b614e427e8e530066000c0008d7f0982135426984d11c1e3d24240805d02be1dcc0cb819510321e847798ec92b462adc9b78e9705aa0f8c46383f10c5a3d0c7a3837b08ae06cc1e287451ea9016e7a78ddb00b614ac26881051e91016e30384fd0b9e3d3c0438e531bb600cc001800100b61dcc3bc87a110be568c74b80b51e9212042ca85990ace404c20a96b72bc6166c7a9863f02ca4814764821d1c3627ec704945d03da3bca05ac001092257a2038cf53016a01c46ed40b59ea6266c30382a50026022472980030002127c0249005016a44ec13f82eb063a0f8c0fa8ef303d2130477e8141889e41ac75a40b58026127c80280b500ca)) (q (ReplayFast.packedGroup 6 0x2ac00c80451bb601c4044cddb1e9200240e480031e9e05cc3058481140253b44fe40719ca600647a480410012000c23b805d0ef2217c7a7860b0b29011624c80451d2e394c03881031d9206f4050862c80e3011474b80711e8609d479280b3015600647a48009034e002c7a58e53000600040448f3f05ca0b8c1038f471eaa1d8c8c093f30f9e020c04086071c06078a044c0451d2e01c47a182d5010a02247aa82e91e8e070c865408980163d2c00484f71ca644c49f981bd0c0e3b240c8813e80e3000416d82d705ba3d1c79f8f55010a4602022c0b300163d2c00c8f490816394c020800909ee069c03f8003020255ac86b87a31082014c6ed84271c1e01140388f42808b01140058f4b04ea3c941038f3f248e130425640718012002c7a582db05ae0b747a38f3f1eaa07c43058f4e80a7411c3bc85128033014c74b8e53011a55ac87787cd0032000c04480ab2e86181c038847700163d2c2138e0f09be14ca044c00900a63a5c0468e530202002c7a584f7034e01fc001808921d9014e00c809b1bb602747648083037a014c7a740a18106000416a80d10a063d5417482e3071a3d1a029c05300163d2c00484f7034e01fc00180010c1613fc0ab8366813b376c729800b1e963b94004409b8032002c7a5800909ee394c7a7860b011a026c0eb8ec88137012403884770012173c0058d7f010606f408484ff081a581c8059049005a55cc2bb909d25f62dc2046c5672c0d01c67a780190012069c001860b00e2078c044c0d7028501c63e5911300e2394c00481a70032182c04495ed1bb501c67298009034e006430580891bb6383c73993150982127c02488d7153e01c40a082791ed5022601996b522520ed200cce53032e050a004c1c900163d2c7298f511e9e002427884f91e9a3d5400c80891bb600ccb5a87730f4202347a484910556103474b80f92ad502360e48f5100163d2c00484f11e9a13e47aa80191e9e394c0448ddb00665ad43ba88330ee644b4000840b084a130426484a91c1e56940408ec90382240c8988f3f1e86481c9f58f24811307247a8800b1e9600242788f4d09f23d5400c849901123d2401c81c50af6446487c867d1bba00a49648f5318ee05940a440399ca607240058f4b00063a5c0b681012596036c70740199e9e000423b85ed1bb602247a4847f1ea619f499c857b003e4702004cf4f1ea2072401c8f55001217b46ed80191e9a004c0468e0e803300e47aa8f4f001217b46ed84771ea2072400c8f4901130224802401980723d547a780090bda376c23b80191ea2002c7a5847f1ea602dc33e8e0f0ace15ec2138e96801300e47aa80191e8e06947a78f5100163d2c03f8e53000200246ed803301ba5ad40a387750ef20b6c17291130f9e3d0c481809d03ce0704707860f1d920af47a681911f9a3d147a4400980723d5400c8f471e9e3d440e4800b1e96394c00080a10012026c16d82e51e86240c13a81c1038a3c94764816d02060644052827b200a3d4c7a4865708165cfc21488390f3d02967298f5100723d5400080191e8e0284004809b05ca240c0e08ec90322040c0d28f4f03923d3400990cf1c1e044c7a440099ea207240058f4b00aa002474b80a51e9a004c70781131e92130c07e40a580aa3a5c2bd95a1093243e4964895481433d4428781c9000635fc07280d701c63d347078f43010244c413d81c51ea609d40b697a305923c9433492cb1e92493432b96ef142d026e7a880391eaa143c00c8f47034a3d3c0058f4b00fe394c00091670f2620fc88987670f9202747078081008a02840c8809b1d920a940e080d105e20c2c7a140a1834a002c7a5807f22ce444c41f87c9013a383c3c78835000641141518fcb0c0e3d0c7a693f304f6127c7a980a71e9102760d28e530006065c0098e73054607841528f4307c657c201cc0191e8e06947a78f510392002c7a5807f1ca60ba40528f49023a383c01c80d700260274050814780a6053204ece53023a383c0cb80d7014a3d2400c8f4705d206947a78f5100163d2c03f8477013a376c029878f1fb60aac74b409d88ee04747078013014a3d247a881c90002012404e8074823b02947a48f4f1ea207240a3815f1bb6023408e415f8002121c6b08f4c828f00647a382e9034a3d3c0058f4b00fe394c0a38ddb00a600cc06e814da1825ad20a3c0a51e923d440e48112823b5e8c7a64113892a0aac8ae40a580323d1c17481a51e9e002c7a5807f1ca6000c0478ddb014a01540048e9701b6383c05b80fd098238aa07ec00b1e96102c7298041000610944188837105e1e74255811d0b360644076d3b31d9102de20f8f4f08f211fc7a680b71ea5036e26492f2814b002c7a5807f1e9e00647a381a505d2023c6ed841f1ca6029423c847f1e9a3d4c05b8e0f01ae13246db9166816f11dc7a38f4f1ea2072427092cb04f615940b68f4307fa15ec88c83e50d462a42052c00b1e9601fc7a780191e8e0694174808f1bb6107c7a880a501ca035c0718f4d1c1e3d0c13d8f53093209d42708f250cd21594b4040a780163d2c2058e53008210a4212865709820b1479240a580163d2c03f81a505d2023c6ed840b1ca601043c78835028e1092047c0530902037486081e480333d3c7a881c900163d2c7298001038e023c28092131e7e00647a48041081602946ed817300a6) (q (ReplayFast.packedGroup 6 0x3a6c89b40198762238a00ac3b725a5004e249949e80173f54af5400991061a1479040038e060b82000c00b1e960024779801300023d242488f4d0032000c0208ddb002611dc729803300023d242488f4d01c201743be884f0016575c7a54001802611dc72980411bb600cc00185ef1ca6000c0208ddb00163d2c2058013006611dc0748f4d092e3d4c7fa8f25000220cc21284c109924fac70740138082376c0098f49030e00540098f4900820024779800b1e96000c00091cd13fa05bc2be80310982132470780390986431c7a64039898255b463b881f023100c600a8003002647347298f4913fa01040b781332d32002c7a580311ea213dc2058ddb00661094418882f095648842cd81891d9100c600a80131e9201046ed80030af615d40b78f4f0ac212044fe401580123bcc0188f4d007200540d5403980263d2402081871bb5005672980411bb600cc001806100163d2c27b8039002a11b401480131e92102c0048ef30ee620bc25592210b365bfc764403980623d3400080888063002c7a580131e9201046ed800308fa236407587730eea181c417805b267a23747a8401580263d240208ddb00163d2c00184ff0a163d347a8847d11b203ac63e87730ba214c2009c0411bb6103400985672c0e11b47a684ef0a163d447a784870071004e0098f4d00163d2c0188f731eaa13e40208ddb1e9e121c00a8f510073182401c40158082005401d80091de600040dd857b02de07ea00ac0131e9a01046ed801518f900ee0098f4d00163d2c0188f731eaa13e430380411bb6005401c4013800213fc29b8001008a383cb0384ff00163d2c0188f731eaa13e472984c109ba004c74b82ab0aee3d442db853b0c0e03b40818195027d004e00080451c1e13fc0058f4b00623dcc7aa84f90076004c7a8403b8082376c06a8e530066000c0d884752a023b243d181951abd00c60208ddb00023d4c01e8f4d00763a5c0228e0f0062394c0808f53133601046ed80032c0a1dcc3d081271a6206c47a38f5123160a12022c4df246900ee805960709fe3d4c4cd840d1ca601046ed803300123bcc0058f4b00fe000c00081b7055600c48e38f512b9e0b5427b803b1e8e06cc02291311e86037c87540459e8e3d447aa95110e8a18dcb6e8c96807713fc7a9899b0082002401d8ef2807b3d4c72980411bb600cc0058f4b000613c4070848900ba1df4427803d1d2e0aac29084371ea100f600180411bb63d4c2448e530066038402e87730f42449c288899b00123bcc00095012c3606c47648f510a1600f455b4041808a3d347a780411ea6121402940419e9e010424a840d00123bcc000804900ea059c74b80f91ca604040058f4b008a3d34278807f00063dcc13c827b1eaa3c947a182dd01ce43b405d81b1035e3cfc7a88f470a164a62029c69300833d3c0228f4d00163d2c7298f490082102c23c84c3084a20c441797a4808b126427f80091de635fc022960720160124802816700a63d0459786a11ea6502c4cd8e5d0fba5712029d2f524d63952022c49909fe0024779800b1ca6000c0228e97036e059c8129171259653b47068e0f135e4ecc0ca8ec8808b3d3c7a4849909fe00247798d7f008a09e479280531c1e38ac8978065186a0b0c1d1839f074e403487c40539ca6040402a800b1e96102c02080091de601fc037875b0f46014a037c00b1e96102c2648e53008201c4215810100123bcc0018227023e01bc3cb40719ca600240388ef2808b394c7a78f4900163d2c2058041093213fc0048ef300023d4cad4847f008a383c264842500e320c4037c7a100a7568c0d540459c564a9463b81650f6a053c639403980123bcc0058f4b1ca6000c01980e101d601747a4877d109e146c00cc4c1098e5e7c707401380121f747794009800200640098e0f008a3d2400484c11d15002600c80091e9a18342e781c90072189c4c84039801200647a6860d01ca002c7a584f7034e01fc3b480190026383c0228f49009a00e404080090b9e00046bf82d500a63a5c0388f5505ba01bc7a14071881a3c9c7b9850d284e1c6c34180d10aee5c6c37b8adf02762a6ca208213067901be16a80190026383c0228f49009a00046bf82e905c63d1c79f9247057a138c1fa831c80a7394c00c80091e9a1834072800b1e9613dc28f884b21de568c7a74045803200247a6860d00163d2c27b8e530816130c037804101ca011201cc00900323d3430680e500163d2c27b8e5308ee00e47a480410816130c022c51b109620d421240398032004c70780091e9a1834000810b1d150066022800b1e9600647a4800909ee069c03f8e531e9e023c6ed80531d9201c42cd808d276600e2046c00b1e9601fc00c8f49001213dc0d38045011e034a038c00b1e9601fc00c8f49001213dc0d380451e9e023c6ed84991e9e394c0058f4b001200647a480531d9201fc27b81a7008a023c6ed840b000200e40388fcf10de2104255808989fe46b2038cd7f0ace481427f90f908e6105c9f0862c80a7040c0c8859f2e7e4c4cacf404580323d2400485cf00163d2c00082d5008a159c0298ddb093213fc87c8473004a105c0688f4f00724b24a1181bd1d9216fc2cf8cbb1999014e16a800900a6022423b8e53000213fc24b8f4f1ea6568c4cd8e9700e20342044c01900b20222038c00b1e9606f4ad780b4808b) (ReplayFast.packedGroup 6 0x41bc83c820b105614fc2a085a5073e25dc4c185cf0e2e00842bf892d2766074c9f883ed11aa088c17f91cd02660b4c206804d01ad0a6e03d807f05363ae43df90791ffe098c4c5429b83822542146c6c1129d0a0e360892884c7476c4ba425f934e07044978945129a4d6c1b6890a84af171cab394ed1a565e8c80186290b622a2a12ac6c512d1092e47686c51249087636289668427248c1d889208423267c3608968841f1b044b0420b80f601f4891820b1292263c8ea89368417448c83c807b00fe01f47ff85a71f922502074c0e92dcd080e360896683f71d3448341dd8e661aa44cc41c1835e269a0ddc065123106267598c4702ea129c36b417facbe22dc4e6802c800f04f48e695ef23b61524010820324d605fc0038189037647e458a840d202613fc229804f020e07045b494c48383381c7898acc837704f48e685490042080c93591db02fe001c104840d08a60c440ee4007819a518495e81bb026e541c0fd81b711fa39247838f0b1c163afc0038f04837738fc2bf417fa4d6080c0108567041607140dd81c1038e23f40b681fb1c923c247058ebf1e023a340a8817f2415082e93591db28d1080e9358e2b027a00841018c092399080e71581fd040607ec0908dd501de431a101c0812bde41ac02696ce83f707cc0a789b283bb00449bf91cc827b118c0fd8021027a053c105413d83ba283c8e6844100ca07ec09e8f770042348c5068107044635ac094859104064f640f041dda4d600840ee814f03f6082e8e684411eee387a0eec1fb027a47342208f771c3e345462d8a3b03ba39ea101d05d1772282c97f8117154507ee8e6871709261cc209ed1cd0a925e247bb843103f6467c2e385c3027a082c101927b162a410a105c13324b200b2101c463233e170c2188f77206604e4809845f05261b5435b413d8c8e04f20fdd19f03f63ddc010873723e65e7c0dc83f3177a274414983e083f7467c39b8ec2827b0a5c09c40d7805a5104b164087810e0952010d1db0016008437993870a925c2c80986b7239a013c7b9810701ae387a09cc6b90f7a1af2010c00b0de659740058335258e21cc005c139004249ac95086450c8e3a4c38f80110a921bf48e690ff233e1cdc101813d001649a4083802d088607f431c8533240207ccb788c8b03f5002e027841320820214040899b24da09a4926827504ee002a101c54921fe49ac010813903fa47349508639027612544e94139a54204e4aab813a804349ac38f8549004204e48ed94ff2269008695086450c7200442a491cd0406013c51880210415080e8e685490e3e004437e92690406008422185d684073a4c2fa820284170c5493687a484071c7c00885490dfa49a42eb83152722024c026820a83f7279478f4021840632443d7871f0aaa04f42bf81c108be124424a84932d7a0afc2d68e410b6607ec1e791d30042083c32e86fb29b5083e01391cb2ba6025c98c40218042314414342038f5e1c7c2aa813d0afe070493591db231d07ce1ce81f283f704f419b91ce83e30d940f4cd570e81079e0dd903683cb152c8cc41e388aa013416941e18d822f6a0ebc50d197906be3a8907d0dd64a34810925d0d5a45f20d5c47108e600ac12f41a98fda04820d0c1210b1a06820d1c06502250686a06812083273cf4032803b022e3c6456c418f884227ca0c3c6390d722d64818836a82fb476c5a1843d03110506644814080a31c8487396710d5201420bdc91728dd05ce36d815f82ca1c920abd06f11524fc41f78724829b562c72b9332828f07744d641438e0e514a022d65f008905060da8c52827f1a7c5a6413b8c7e233a08fc5c915090476323889c823312040f2411380822e5a085c6d12da503f6ae7979281f308147c440ed8b7639fa075c64508b503a631f841881c311dc58c40db9c5a1b7ca4340d78e56467a06ac3b10b1502de38390f5076e088c05b40d384463daa05bce290ed502d60b2913e816705e483d91d4815717644fb40a7873e1fea052c0731169011602283ae814334b41d88c60813b1a54090409ba17627b2047d145194d0236035814e80170d4c7d88def1f6e389c7b38001090e002a044c70925a501c62ec93fe80df1d04374839080bb319468f81d915b9016e704958a80ab127c10740538b6a1e32022c6392dce08e41249661097a00b2020cb73005f00bc741804104422e3a020d19d005f0114017902f00a500be0178b8924d610eca5a8040808b00bc5c48045171e053c93594af16f2476c5c1816508925bbca5a8723114e219402a80991369015623384a7186217845cc4053808a2e3c0a791db170600bc5c4926b16f252bc0b2805300aa52d439188a510a22f3c5cc4055a4d6172c2958c9a80a7246c0228b8f029e3f440178b8924d652bc8ed8b830c7e198c13196ef0e3a2de40b294b50e462e642b788a4808301145c7814f02ca00bc5c4926b295e1c8c4528ff323b62e0c5bc843b086a11c46e68b990d9250aa017c045171e053c8ed8b8302ca299c37e891b00821ca445388af10ca21fc0178b790a92218c21a84492d462e6408d975713a900be3038a6728de55f40ec8b4b005e2d5a022c44715de2e6497894af16f2111c39288a51fe6229c4329069170617842a0942b1cea1682020c6070b06405c7bb8b78807b00ac00f824a8077446c5cb403981be481c01a8ef48063))))) (q (q (q (ReplayFast.packedGroup 6 0x88c3ff8129226e30820f1d3fd03c50aa60a78721008209745688fd914750a8e7588c8524d6289214fc10704460a6e09493d903c307845dc426384c63a0a076d3e501d90a360af846885070e7c65a8b15156e07fc1d683d50725095e21c96c6827f066c09f83330df61c7414889e6827f04fc0af88a70ffe3dac1119137181a04fc7b596db0506172c12b428382be229c3ff822304c744dc5b64257833618dca9386a12a7504fe032813f2db63a0a0afc165227e095ca56815e84af095c0108165227e2cd41318165227e48b2131c25725e2095c0108165227e2c3c0b2913f1d09097e2c68cd284af059489f8ce28417082c993400b8016435a12ac00b17a1094600593968497002c3f0421d80161e2a10ac00b2641084e00592b68423002c876420b80161d6a101c00b0f2907ee005879083bb002c41f41d380161e4a0e0c00b0eb101fe03f8da083774b5c0b48a40833750bc31b86fb0e3a117434494b12cbe42120c3c1f50c32215c2808614830b2f2c2af4173a3f25ba2093c8672af902d658986c3199102ce59180b18d863422057cdf516e902b63618b7e80ff005c6ab407d8cf61aba002c065000901ee9ec8b2680f314047b7407785320cac86d40458c7e5b82008cee705320ea41f5974e801f062c06580cd078d00368ab81208017011400780110016229c006815f0e0a02d44c1818704a901160dd800f8022002c453800d016a2414008800b114e00340af8705016a260c0108976801b24ac00588bd114e004405987070e4a26ac1db93bd26c21b24006866b0cde0114ac88c4b0001003600588a7016600447f588271012003c00680b1015a02bc367889121de44ac12883570ad61a2c09340458022002c45387070e4a20249f1866f16ea0772005c06502e601e40088077008a02d40af833312ee1c140058982808b0114111817300ee004408380b307c60df203bc811016601ec03b807d03f6242203ec077008a088c03c881100224d6c49087070e4a38a40a7819a80ef05cc03c8811002202d40af870500ee4d6c4a04077921a0084488404580f2004403e807702e61ffc0c2807f008a241c4928213050501163ff818500fe01dc0b9807900221c1c9f887250d1e053c48a8639008a54e48fe407f921a4fc4493407780fe06140b987ff01660f8c00880770d22053c0e0418580f21ffc00880b502be3f9c48f407f80f2004403ec07d10221ffc059807b00fd01f603e815e82e725d4032818502e6240448c822b133105ce0c2817303771b0c4cc41859ed6088c03281730d8a424c4b3417380f21ffc00888eb27e20d0c0b988ec80ff01fc3a6935b03a501fe48493f1124101f640887ff00f601f436d83870686242203cc1bb00f220449ad893c80f325d443287ff00f601fc0c2820300f2082c11183430dbe507c10886c50b4e2582108c07b00fe0842105c203041501e6101818512ea01e47b582570d861b044794079883e004419f87ff044608549f8825f04ae11041259413043a23c447b8587014600440b2865f00f238ca12fc0110ffe0d0c36e93f1110a1b0c32d816511d9095e47d86c512c5080e0c2833f12ea01e403e820304ae1124223843b069a1fe4bcc8e1284af25d43ff8203044640bc1a186df00ee172c0c28563283e153c7388256840725d40c2820308925b2c12f425790ca01ec03f825684bf172c224942d10ca01ec03f941f04af095c36182118b4e23e2101c97500ee45ac1018fe9023a00440a78998840743fc4ba4185816625d4458882d0ffe01dc14c8185201a25e41cf85cb01660a6403f807d04460d0c18f90db1dce0d041d483e705fe27445a1856309b23d8a0c2c7ff12ea004410988a51fe601dc1018107044650141a1831f21b63b9c0c283a9185a1b247638210840700441018223020d080e3ff8975042621941a186df0406095e03d807f0b4e2612109c3af04460d0c18f977b041f0114296420b820e00420c3d2f112ed02ce00880b3041626640c3814e84170044059820b227e26aa105ce2915de08fc48086c512ce111c4ba41dd80ca24520e9c065120d061e05a89aa8167254445388110166061a0e0c92927e224520cdc9391229061e00887211332023449e935b034502ce03288a70ffe087c48c892b01a64fc2026c299065a061a002c021000900460e08951009a0044480404d80ca24640268993134e1b0c0598be5133102ce49588e51d721f1441587c320de076419493f0809b269c36181dc802300444bb89a7009a00444ca874f11d2098c4c7807b00fe01e42e3919f130615040cd81c904ad00460268993134e5ecc4d3874f11ca098c0e0807b00fa02cc4a4898503a61cfc1d2839f0022244c49b897b07621c2c601838511a2173ca5289dd07b225bc5d68ed683a7098c4d391bd041d02ce4d3874f11ca013437c81d301661b044be80110e82171c4b840b3934e0704146807b00fe16a443488c10bc2150403e80b326c251dc1af83a90d922564a52892083a7269c0e0807b00fe074c4a291bd073e004412f8947102a21a42d441d3934e070403d807d053621ac434881711824754105839f03a61784a3b94a526c2084a14dc07b00fe16a410580111301082e4d3874f0df21d048de85c712bd074e1cf80111269013647281c104c6269c03b807b00fe01e4032829b131e254c48f8eb903b21f0c3df87c50336) (ReplayFast.packedGroup 6 0x37143be884f006a1bec37c86ff0226348c11592e301721b0428e402b806e09b46d2802b2c7900de01b86811b4900de00f8d8f006e0b743448da6806f00dc00b804f08ee096c13086ff003e35b434786fb1b3e0a1c02f8881111a1fd43be830928c657ac1528033057d017e23b866b0d36053c34c404f8df61bf40908085091236ac7a08689089e5a140278db90982352c01c8d78806f005c37d86fd006e04840428d3b089e5a147a08689098234bc0278d451a6600e616e8162806f35044cd80170e761cd437c86fd08c611841768a2d14c658e4ae6402b8dca059418789d8802f005c34780610055005e00b8061092e00ae00f8286802f00ac030801f0df61be401b86af0cd6005c69b8d33007234ec27f867b0d02351469a931121a21f6c697884101de25b429b80df1a7900e66998d41003e34dc090873b0df61cf437c86fd089e137c260863d05a634bc01c82b3261a149c29780e10f06594c89580d126220be469a401780c2048427f80171af612046bb917b0ace0d3200bc6fb0df200dc00f86af0cd61a0433d84ff01e6017c8bd96850ace005c06e8d5480bf048437d86f9006e1abc335867b0d0203cc24080d91b024c44871877300bd03ce27f801f1b2a36fc6c280f921a21f6c6a6884101de25b4b4285371b6236b406fc4c12d4d00de6a180371b79036600f8d3709023642015c0d9005503766a990d11bf9036600f8061140d017e37c86fd22e6164c670403982421bf412f8cda806f13fc39d873d0e6a048406e917b0ace005c20d402b805601840798d431afa007c6cb8dbd2016037401b81d70072363201bc01f1a86365c6be8da91b82370c06f803505b606cc27d821c80571b94b2e802b1d1e187c00f873d0e6a0ffc65a402b803e03cc6cb8d4300c235f406f900b1b5e00ac6b880370ef61d9c06c8280806f017c08c803681b3007c6cb8da907ca0b6c374873d255e0c2c06c8d8d054a353c17987b901de01e41c940f38df61be424b86ae805700ac69d80431a6501860308d9b009e01d637d86fd09223d02030c01f0df61be437e80611b4a442c66c8ce1134a053a030cd39092e056409040258df61be424b807c803f018403f80fb003e04840c981710a1a45ec09a8d3a803f01fc0b88061284e007c286877705e21cec0798075037a009487284eb057a46120decd9f00c201fc0b8850d22f6064c1b181208327064c13d8da4832703ec69c41718dca01fc03087770d6d03ee030812101f605662408da081f7018439d807f01f613acb428d9a81f7018437d86fd089e366c030812101f64d8c23e8d9e81f71bec37e8061089e03ec090413588fe350207dc03701bb122c2408dae806f36b42418dbc805700dc01a8d76804b09bc13d80fb004a018403f86e50dc61cf487c877709fe4b6c015801f0d1a01d417895f127e62e348c283cd2a190216241847b1a7d009603f80c900c20094236406180c20214372965a80c30564138813500c2064c03f873d0e6a06dc79d819300c206dc0ac827702e204d423b8cbf01b906de039819282e31a940ac4135867a056413b82710d4a064c039806108ee01fc0f6807f0e761b9c0b880dd038a06f40e181350b720d941b040dd80fe4d340db83531ad2000469c8d751b420374158803501720b7c1738d8b1b4e44c4359914d1b3e36746b184c506ed07b639d87350c520c9c4f88b20836f1b8c3748371269901860db81930296056423b807f0dc61ba439e86fd00e609c413b8d39000235d4102803500c21dcc87181ed1b320dc4b4a8d5d240a0e4c5d341ed81ee1b941779241297629641eb41b7832607d40f586e307e6052c0ac847700fe1cec37486e71b32126c69c827104ee0dc40008d75040a00d4030877321c65a546ae92051f8617ec1b28da283271bf437f885282b3064c37c81ed1b4a06dc0ac8a4102ca07c20accd391ad21cec39e873502b207a20dbc07f0e761cd437c86fd09323dd46d0419383da064c37186e9037206dc1b981f083271b94a8786f903da369407b873b0df61cf439a80d11be6064c0f441ed83da033406186e5167107b61b386e5069e58e41fb834f00e61cec39a831103da538c4ee434f869e0c441b5807f0df61b943738b3d136e33ba1b5c34f00fe180c6d1434f86ce01fc39d86e30dd21be437380cb06d64ea409a8da506e605940e3834f19d6368a1b5c0bf01960d9c03f873b0df61be4373836b037248f455b85b908460d821b5c36700e601fc7b6836a86c31bec374873d0df236646d1951b06c10dae6cc86fb0dd21cf437c8171037a0e4c1b0436780e60d9c189873b019a0dac7fc8f2286d701fc230873b0dce578c28585b719de368a1b3c31b06261cf439a8c5103d610046fc816886cb1bec37c842286c711ec6cd41f18e761bec39e87350df21bf437f81f0869b005c6a8433d8dca543a158c2050562371203fc56700fd0b3e149950f059d0cde032810c830b171c0c2432b86660042194c0d31a910c761508390860b1ddc9ab863f2e3d089e113834281b30364159830485ef057c45387ff008244dc44742c3958e1b1416142eb848a3daa172c33916910b86111806500f701ec74142638446098a16ac32d041d0b362e490b082472144091857085931ff49f8409d8d1e47a404e8cde858b019402042c39932327a15fd35d1bf90ade33387b4855750c43da4129820e)) (q (ReplayFast.packedGroup 6 0x2c8c8488ca88023004459180b100de017c5868d0e80df0044591803b189e341456281d900be343c6888cef19d21c2c03781210b02184c8fa887d0d860ea442a8d090c724e3ca01406f8d861a9c684401180be343c00890e702410046199801112664ecc86d40119a223434384806f0e6e11dc1cf803b189e3414562898d066627dc16a829900220f4c1ea919119de006c014802106a25bf2037c05f2402343a02fc05f0166005c01d87210eaa017c79596fd0b96332a02fcd1100762b146658d0502be22bc43f8c4f0c720764a0991c319d100ee02f8d0500c600ea030c0172eed017e030860719de00ec0d78d0f02ca34449c183fb05d201bc02f82a500c2057c457887f114e204438080651706306c562898919d20c8c9dc94b7077a160ca00853d0c2206440728381070d01be035803a80bf00ec035805f00ca01bc5918061007606bc687815f115e21fc45388111a2205943618c191586339c19193b9296e160c9ca8191055e0e1a037c0ad15c50186030806f16461b0c76a92f11a1101be01d821f016a018601d80211995017e10f803a809f066c5a3403b835e00ec6878049829e342201dc1af1a1e00dc01d810704462f346a4868f2b263b5201dc037179a0ca45778447199500de0328b82806b1c2c2b5874a806708d45514031820e088c0af88a51fe6229c43287ff00621dc4250864312621b7c2a08ae080630e7c4fb829923fa0f541e9802923210096323802705420ce417296e127b5002e1a9814f0016316a00ac14f1a49002e1a9814f1a4a1c1c1db803100161c941ed93031e3a229445884fb034e201c41683e705ba038c01a400b86a6053c0328033293220a44548feb1016209c3ff88250e0e005436492d500620edc3908ad1132e009469081132b160c8475b90f5022a2dd40a18b2b0a5208a411282e703625a84005403380620edc0198feb11a622e49e188a505ba069c27d80e3100e00d601a86ce806700dc3478353029e019401883b70e0e1c844cb8d2102262cac31f832106020c0c019824d00761b24a598cf30b0e14a43f182c8807701943908113056a422a01bc2ff00ca00c41a9814f0e420094690814d022500d641188750406084c02b8356806319ac1db87070e4201940188015293220a4454880b227e19bc5ba803a806301941db87070062048434a83db26063c7436686cb034e038c1a9814f0e42265c08981c1056a3522018c065076e0d4c0a787070e42265c56881131d6e00c43928f1d114a0724403803480630c841db8707006e19bc36686cb16ea0e0c40481d503961ffc01840378d2a04841db9243117e230c405882d07d207240e88065006b1c840898a3b028601cc8464031a8420702012cbab0e42044c6108641006a2f6c390811318b62eac380803125a6009405740318e422eac62d811318422f6c3208031132e1c0418083030066009476393b7117a0a9c90d4025849a1c845d58c5b022630845ed80311a4218fc521868f0d9252cc0128cf30ffa161c3f18ee88067335c1c1835909f61b3c0d3887503a500c6380868f00660bfc1818037009202ec0188b74806b2f6c4cb8c5b006a013c019c08907ce19bc019404f8e021a3c17f803705ae012466b838306b213ec07181a703810126347824d0cde09fc11193b6806f4414a5c88130446202ca23827e806b1c04690863f006a00dc88283b920ea204c40b88111016230c4138b7502861d24856902d07d20b640a88101007313ec10a403785121ae436493b70cf2335a01ac70125a639dc84d92d509f6081c8b640339052202c5ba4025822633cc5ed86410a51007e07381db0c2d005e00f81b7002d007e0128d9f003e01fc6e692da804b04846d08479004a366a00fc01f0066005c0398da10df21bf48eb4033803e005c01a8da5006e367c0198da0806f03d4bb34035803e048400b80251b3611ec3f28d9e804b005c37d86fd2c99007e00b86fb0dfa00946cf801f024200d423d964d1b3500d600f86fb0df201f46d2401f802e007c24d8da4803f007c012899b002e1cec37186e90e7a1cd437c862f14c618940788903230e079c1ff8d9900de0bec1b894c50696590a012c0170932009400b80351b36012403a40359b4a048423f8da08067005c7b9849b1b3600ae23c8120802f1be437f8113003e005c69c8d6d006e048401a802b0df609f414282230d1e1a9400082d90066052c8bb87730ef6438c3b383091a263524127828d21560832019c6f90dfe044c39d86fb0e7a1cd437e81e900663bb43618aae806f00d4015801f0df61be423b80371a6a00e469d804f050234cc357866b21a25a14697404f88ee1bec37e8037007234ec20693fc8073005c01b8d3f08f2350201bc017006e00e4a638db2807300dc23b86fb0dfa113c00b802b1b0600d439d840d2d0a4ff4afc8d4b1af219ac868403788ee00d401586fb0dfa11f424480371b0e360422796850bd23dcc2608d471ae600e46c4403788fa00dc0548d9b0dfa17a201bc035090e11dc015801f0df61be414086af1af619ac243847d08ee4c443ed91131b5a1bec37e844f09824c34b428d4c806b007c6c7402b802e367c015801f002e34e46b68037050e1bec37c86af08ee1a3c00f8d8f1aea013c15a8dc50efa213c01a801f1b1e1bec97180b905ba0b6c28e83db2f5d013e37d86f90d5e35d400f8d8f08ee) (q (ReplayFast.packedGroup 6 0xcbc019854b1a5500ce03286c3065e053c0af88a70ffe00f432489b50232041c11183470d8226ec08b803282330044b7789b90982053c0af812f0236292c08c8a52825f272408c89be8237057c453811725ee037c624811915fd037e0af88b1105a229c3e0816501bd04664528851179d037eb8381d101be0fb201ec32f029e00f40838115a4b204742e9403d865e053c0328649007a0ccc11796ef022a3a4c085846c822b19240a78065007a5bbc08d8470820322cc05940fb8e420b0a07cc755010903d6329801081e715049fd835f117a05d443283a10dad03be5dd812081cf4944abe40e582f20042070d1db0021037e1f2818c814717240514017802e413206ec017112d036600b96a281af005c1ee40bb802e449205cc0170ced02d600b8b948167005c53a40b1802e5cc2057c0172d8902a600b94da8147005c94e409b802e0a42047c01722a9022600b88c6810b005c3a0407fae9641dc0c4407d8a16012a03dcb7b022e2afa023c333041d007603d8015003a088c032804680f7005463c40478e42044c011d3d91781005600e801500fa0214011823f04f218e4aa08c7f00fd008e042801d00fa09d40238065002a0224b2f86391fd208fc8488279056e54e4afa807b0c72597c02391db0abe008c09c84050bbe51041e1407b81120054b2f807d003a09e4a9c823f00ca18e415b95f5225e01b484880471fd20214090807b0b1a161c8ed8023025e07fc0b68133021223f455c407b80ca005400e823f2cbe4244111807a8113007411b8014810b007400a8237002a007403e80472cbe3ad2011c639004501fe170801c80fb005484980152cbe007403f84390cba01f413380851be612c48bd911714be1afc1109230810b4124343850521b101fea768015003a0484299941f202608fc051923919023d5a03ec01d048a0052022c0170fae011497682a10aae19d200ecf6b002b053c00a800b17b5005600a84e700fe053c09082a300fe01f400e814f0111007600b808f0b8e0214008814f00fe005403e909f114e22943ff881110a202a49f8926b2e62007483685e10135007658d801d182502a63ff814f002e171cb9889e127ad023e390825d0242053c03e801500fe02140088c85011e02a4457887f114a201c7f988a710ca1c1c190835d016202cc69285d5217602ba059c7ff27e2204468b8b25003a3072058c121029e01f403f8085002232140478d1506f60c84383814f01522294403835d115e21fc7f988a710ca3494057c5d52aa6588c1bc91dd28660f041df86110a3209440fd884521d237fc7ff85a30a8a12b2047c14f0152229c3ff8ebd20aa4bf4008814f17a62e84a1b85d507361b7c18f90d4810b05140a7807f010a023a054d09f17dd02169358085029e01fc3b74085802e170cb98407f810a476c03f4085829e3364054875303ea559c30c8085233202b630c81c52505021697a8084815302142e5919f029e005403e81a1029e29ec008825325fa1c9c1a488a7115e219443f8ad102f633ca042cb3d002b053c0a28121010a0054054858d1a2902a60838223029e0a6a047cc85055102265ee8ad51fb228f200ac07d010a0054090825f19a6053c66e8701062a022404787bb080a177c00883a91341023e00a83a3062a49b4042807d024202244e88299012e0264806895b03c6033c08584b3061a1392044c25f0e42053c1d1825d27b2337484f8223114e0b2c4088289123a302a00ac14f010a34542608121002a023c0448010811f00541d1831524da1c840a7825d0a9604842c6909f114a3fcc2e58e17205e467cb85808f06b6304a047cc21159244e2044c58d213e22bc43f88a51fe61c04152814f0baa47741bc96230e96039428a82e9034a265c0ee86c6810b283c03fc14f19b101f60a78145171d01d600b86f729ca510443d816e80c30c741cc403b8332296478882cf0da900de19083b71001009e1918048803344fc458882d114a3fcc45388112f5a4eec0ef92eb22a600640d682e301c613ec86f40238272023c14e9230803b0abc48e4011803a02cc00889eb006d007600e801100461d3c6874023803a343c008802700c2008cb7e402780ea00740138d0e806f00746874027804601945c1802728463432013c011294a00ec68883d90e122b146848bcd1836190431983ab11764d7c37088c319d23e442b4874a804727ac008401d999601940088027029e057c0b288a7003a041c1118b630ffe22141a186dd02ee53b200ec01d131a174a00ec037004e053c19a80230c9200740594037983600dc013814f02be229c3ff9137064600ec6888c4f009322c441688a7102253dc8a996932999009e0328b83158a009c024977b0092004408382490472263475a4049a1263b52013c0b30092261cb7e85d3066a057c458803b189a007460c88bb1a2100762e98027003a40bc14a80d720a65bbc0be406fa6660e7c14c837d27be0c4202fc163033900460088d0500ca2e0c60d83230076313c56281d91a2214941d889ad104e2004674881104460e9c66594cd239a0a2415792f516465bf422691e2802334140328b831a2201bc562805f007600443548c4f064207641db880104463bf2008cd0900ea01bc1908ac5002200ec0ec83b710021b0cb7e822306fa2c8a03ac03b189d01be0088bcc80bf00ec0088bcd1a1e263400584111996) (ReplayFast.packedGroup 6 0x160c0138c4100723282013c01d0046139c1a98f6b04460b149ec825f024201cc6a4899b046e2bbc222843316ba18e43478245236203ec231855508b201d414286ef06260fe404483f317c201842e640239782338c00e8cd302be229442884e7173e18e4b2f821f007e2d7401a82eb18820ec4090825f0046088cb658efd018a2bdc05d8c0d004e01140084039a11602dca78803728e20b7401c40358c6e1a8409f80a907a100766718035188200740468b9e803b139c01a8c4100c63dac11186390e020b14047880511621c9400e809d173d00762738701058a00d462080631ed6088c047880511621c94577875f0c721d4c06a801d176607d42688e3c806b139c01a80d30045009e66f94d91981008e01180d50242427c45387ff09ce18e4175965f058a1c0403293a31c720d0c36e86df063e0c9460680a5016604fc6608cdf2e02009a011c4e7058a3dac1118022806b139c01a80bd024203562738b5d173d02f627385930b0e2f0406980bc818b139c0b282c52a6e047414493bb181902f60af88a70ffe139c31c82eb2cbe0b1489b8343063e33040598101014a27ba01ac2eb2cbe0b1438080b702ae0edc4098829117e0fa49de93610392069c07186c905ba173c27d959121b2189c1448fe51ed6088c11b94f11a9200d40aa82110d1e2bbc60680ff083a111480180ed09ae1142055c01915a102961509536811f4fc489b8b9c811b172405840878032349203bc019184101be31f965d0182032c14989f880d35bbc00a404980321c8456881130462316a016d14f0021009e0af88a510a222b4443816506a6161c85386710ce615c4173824f0f4e049200cc6c10031007e04780d88033006400f8027011a30f2013c0190e42301401381a2803f007c00c8cb8804f00640a78107039a057a00fc2ad003e0b1489f8323009252da00fc01f0032301200fc3e3055a006401386490e42007c003814f13ee0ea41fd83db0d92278c78886f11a5600b4008939d194500b6199966f00ee5014083402780322c4200dc5cb2aa229e200cc019003e08f40a781cf02ca057c45382c50446364c20f87ff226e006c606893f06d1006e0a7816502be229c16280190446364c20f88b1105a007c152839f066602343dd829921b627dc008834107521e349948c4119c60fa41f388e307f61794071897302310066043814f003e0064010801b2cde0e7c19982992e1e0d0404b8304803700640a7801f010e006c2a181cf0b96008481780271fd2036434b40278b96597493386f11a55003e013965d1c6e1bc40074027a05e00b47e88fe9026201a400780d902ea03d4aa7957a801f40bc2e5970b1a56499c06c802d026201a40ba818b1db206fc1449535001d006e052814f003e0064010808702ca1924390801b017a031406380c9230638dc46f81f90f621abc0088153004e27ba00dc019029e01bc00d801f039e0f2a013c019029e057c45387ff058a415489b801f004222940558651004e2af2055c1170ca2009c513406f803240bc0a7801f039e00b422492a48033007c92c80a5010e006414c806f201a12cc08592c10d75006605282c5029e057c45387ff003e073c6208019064a089a00cc01f029e05940af88a7114a3fcc16280d5096a496404382a50c921c84055841f252a006404c855701b21f1a06ac8110022303467183230e02545c9dd92eb01aa16741bf40ab858a053c0af88a702ca364c60683230092338a00cc12102ca097c2c3823b198a2fe44b58018814b007c92c80a3029e1924052800501bd029600f83a3062a0b2c149814f1f8a1c8492c808702ca1924ade80d102161abc79993d3050e053c0b28721010e1924357865904363e7a043c12f029e007c09680810132029404385c50972040c2ab81352e6d021e0a7812f025a020400f80ab044602640e79557184604d4043881b005a0994217811b19de19647ce413580e6398a052c01f0666436c3dd80a48157007c0968097010204bc162814f02be229c0b28d93083e04d419990db011a1eec05593b308be0ccc03982cd050605a209ac14f02be229c16287ff226e5bbc606412d825e052c0a78165003e130415281cf00e6555c1168135027204b429590351cc6021a09cc5fb19de38947cb8dec826b4a5425c849d263104be09796ef029e057c45382c525ee088c3ff905501be1724458882d003e0d1418f8c0d016229fc620412fadde0b1419f87d281bf0b1419f87d3058a053c0af88a725ee088c3ff90550e42130400f8ab3143630348eb80df2b72310208dc52b0b9212dc74a4103852e5c4207ac6eb0fad017e2e59414807f057c4528ff302ca238c856939d0d9203d200fc6c3003e2cd4380872100ca044c0a7815f115a221c45388110ffe22940b2808d15ea57ec89b86c1161600fc126826113fe2cc43188672807f00fc1a9800118f63b64882817502060ea412594d10c6a57843b28545002100f62db801080674d14008401f8d8619241cb801f029d009e3828cb2803f057c3248065003e0bdc44789b5004e2cd200fc14f02be22c441688af10fe059432486c3007a00cc7608397172623fca288591216e007c7d592ad09e60b6c0d981c0806700f4324803306621b040a7815f116220b445387c10d862be452689c107d20fb416d80651712045c02f92f68233178c16e81c0806700cc935832e8067)))) (q (q (ReplayFast.packedGroup 6 0x28c020401780ca044c1d180310ea61ff440191230f8a005c051812d01ea02c420880408237018c0d78065022600c408d87fd0251046e0d7808300ca044c01887530252046c09680168253421c017411ba2460e8c40187c5016200fc208811a81632bac9b590ae811b00c404680a5007e1d740694095810606bc3a980950b9202c476183fd039207dc30f808d0576068c0a18031022f0294aae803e816b00e41a240b1812a028c0e38095035e018c04683e105fa0bd4ac880ec812b06bc07c875323e6186c00b4083835e0c5407c87530b9202c40f79655035e02c40f7808306360c540768107152a4eac8508a11012a3042058c1af01aa020c0858c50815b06bc07c4083862a06bc056808301f21a3c2e48315062602c4a05950d16b1020e05680310c72020c73786ab04cd02b60d7831501d900c60d78031001501ee094803c806302b430c8117035e041c935806500f605442e3855f006e00c47da40ad822e06bc93585c7015a041c0ba81f703de159469580950dda1bc405a8dce82eb06bc05681070ea605d2056d26b10ae34ac05681e4806301ec2f0803082eb171c2b2862f0c524014b0492d6822f5bbc0d791b901e900c60188117003105c67d7859f1db505b6097803c81b716142ed83b701b505a6a5191f90a750596b7780f482c7036402485d100b105862ed814f2835057e01b803c824311f4090415988fe04820abc4870241054e245812082a31624090414f8b0204820a6c59b0c0905162cd8ff6802316f400841438972004209fc183002104e625e8010826317c4008412f8b860042096c5c1002104a62a88010824b085c092405ba306016a041c639055501e6041807881fb59c407e412584b2086208fd51f0cd9023eb2f832c808b168c4358869102e23049e84035808a023c1dd803480730c8c1908038823b1fcc0d44025a7d62ea200dc39f004a026426c801a81e71b24079411b8d82001a08cc8bd0e95001e0038d22822b001c5e4407b800e01ea086c0070375041e0038a408143001c0504103800e07ca02ec00700b904060038d2681f7001c4f240f9800e163a07ac0071c3d03b6003922881cb001c68940e3800e228a06fc007051d0366003941681ab001c4d440d3800e33f2062c007182d02f60038cf08177001c5fa40b7800e315a059c00718c102ae0038cb68153001c56640a5800e2b6204ec00714a1023e0038bc28113001c5994087800e2ca203fc00715f901de0038b3680eb001c68d4071800e2f5a035c00718c901a60038d2c80c3001c6154059800e3402024c0071a3d01160038ce48083001c603403f800e309a01cc007174900d60038c0e8063001c5cd402f800e2f8a013c007153100760038a888033001c56e4015800e2c7a007c007157d002e6708007803a006400a801d001e424c00583330032003c003801d020e23d411b82450c723fa4a09801f0f01006601a800f80160064007801d022a01a2007c0650082007400c806902be22bc43f96ef0242172c0078007004e00bc1a4858d072e467c0558cef283500be0138223005e1bb400e801900d2057c45387ff068e49ac2e5800b000e02ac08b8b9324b2047c2e9818127520a840128241175a1ce47028070805f007487f8018804f007400c800b2dde38dc1ad4019800e2cf2005c007003a002c00a806916a22cf2005c01d0016424c007815f000e01940438049111d002e0af88a70ffe00e4003c065003200bc083823f000e002c0af8129114d002e007802f020e08fc0058026800f011400e85c300b21914007802f020e08fc01f801d0e42001c00580650062094a02cc011001e00bc083823f003200fc14c839f003a1c84003800b047a2ab41d48ec51ad601fc9ce8cf4808b00fc1cf800f0e4203e201fc02f020e08f4119843f003900be00e8069004200bc11f8233007e00642e980831c6e2384b37893b01ca3b7201fc01d2dde048400c858712fe174a017c02f003a01a40af88ad107a0594b7781210b9600fc2b2841f091900fe00e85cb008a59e401f80692dde008402c88db09d60b1c50185d2808b007481780692dde008487c402f808a007401780692dde008409080190b0e06844bf81cf1d69011600e80692dde00842e5809909d500fe00e80692cee058201bc54b002100be849801c801f003c00e802f00d60052017c02f006b2d4400e402f805e00d400e8069020e08f41198315001e0e6c4e8926d103e3fa42ef855e806b01ac007402f801e01ac01a400f801e00448ed801c801f003c01b802f043e0112017c00f006e057c45387ff00720194408801d003200bc01f8223055e018444793c115a101868b5801c808b0064595403f801e00dc032821f05ed00e60328263020d00de01b801d16a2005201bc00f006b00740348b3c801f00740078069003208840328035002a04f45078a33053d00d6007801d24b201a418a8107046608f466185df080a07acadb8bbc801f073c1628039044600d40af88a71022007408396ef0a86003c01b403982be229c3ff801d00ca00dc89b802e806f088403b4035803a008403292590219009e00c81e0803b007400c822119b1008e01b860b28e1007658b801d19a6139c0118f6b04460b149ec825f0b2204845ae80270d8a2822013c01d00460b142738f6b044635244cd823727b2097c0908aef088a03fc5ae8cd30b22) (ReplayFast.packedGroup 6 0x14ca00dc1af000500660fe83c91c91005e0018d2918be33dc2ed814701b61c2c6128bdf0e321cb439c8b1d07525e0c84b40159f72182c7de4007800e28ac51c40078bc2001a008c09b01725522007c58519a5002e07596ae800b000c39b80052041001e2ea8a22800b000c35680030d5200142b0854d0042001a002c5cb0ab60824af7906b000a5b3a003c0030d5a1a8c2384005af121584001855f0e6e41f400180210e2a527a001c0070016000c02d8639000a0354584818513c60a5c35e803901c1001e00580032ef6016a002c0032cbe000c005805b1df201a4002800b004214cc07d80e101b2091c7ee800b004201d40a780d2800b016c00185730015000e07a80070006003c00a800f000a039404e4005801e002c00b80112dde001c00280e500ee021c0a7816110f22f3a002c00b00420012007c003003e003c00d8027004a00641d8801c804f002c010805907620312012c003003e006c007800b0042005c00881632dde1504012804900c201740a780e6804b0ec43858c1d029e4e4c0b0401b8016008400b801102c65bbc0018c49004e01ac05b88990176150438581270ad9003e001801f0022002c010800f1892009c0358a830175003e001801f00ca044c0058021002e00440b196ef001e009400d80c5008202f2012c00300c201740bc87a880372a0c3858c1d004a03ba007c003003e0194089800b0042005c0088163000e003c00c801d0152150438583232e92222445e864f0c9619446c940118016000c00d801f006e005c2e580210286011c008876d008a01e415d401b802e000c005802100d200ec069401781da000c00f800300c6002a00ac6c300fd001636180148007002c00b80050006008430c81312191005e00d81a3002e0014005802100d21784046401b801600142e387530042000c42b861903ea061c280803521ca27c200bc00b0042034a002c00b0042001400b801b005e045405e402f80d200fc00d8005005e01c41dd8a83015100be0178e51014900fe00b803e8037002c0298017000a0134005801b0016008407d8075007e01a4069802f029e20ea00dc10b0095005e026800b00b6005c2e596ef24ce5bbc31f829914b25b9c08f900d0632510400d80af00bd005e02d804d24b218fcb73800b175200840698017027203d4b3088b680b7013400580a301f10016026800b0042001402d80fb010a022401b8163048e098403780dc810b001402d80fb009a002c010812f02c6091c352806f010902262af800a80b7002c0708005009a002c0108163048e016c299808900df1a940378a2e8113001402d8533001600840b18247009a1a94042c33700df266c7dd405b801600840b1804f848e3eba002c04d0016172cb779267009e002c2e596ef24ce03b400280ed009a098400585cb2dde499c38e8cbf1cf2042c037824305821e92026c00b009a014e5a881648097172c01080370286012c023c143008d0136005802108e2013432291df009a1914005802122dd013600580212bc5011e01b816c808b032c8514025804a3072020c179008900ee01f80750166038c4d640338b9e1754016402583b2007200fc01f13a20a641cf8025280e5c3c13a833324b200cc08680f7238a09a4aba4033803e5c3c012833321b6042411e803a803f010401980250666436c14c839f280e4f7c4fb9259008200ec0888109003e451c3759575008e025c2ec84b30d76140c026810d02820a0c69581351c8a035a026c26f04d64cca023ce2b2f3a043201dc33321b60a641cf940727be496440d80e9228e014c00f4033813203d2012c00b053249641cf80470de60cec35e8033072a00ec01280bf0126584409c944080770a6437986b914b249641cf89d1202a0c5c01d86f305321af402d8aa5027d00ce14c80470de61af492c839f29460e2c1c48033004a00ec552402580360092023c299073e029c77390530182483417e8c6f13a2006c35d404183460cfc047804700d20354089839f0532023c0269633008202cc3648223211600ba010d2f500421cbc07a402180423bf4978823f0109020e0ae8fac8043467c010865f2399008601092f10e5e02aa010c0ad01420084397809525e249ac04193910111020e0458082815b1cbc0524021a39a1cfc39b92f100421134947979f1d16524c2018ba9217d028639780950e7e095c93592f101f614cc05091cd089a02940568e2b251e5e7c0b5813302fd02b6056872f24d6025497880fb0a6602840978e211cd2065c78381b526de5844036930e815b1cbc935809525e203ec2998e211db6065473440a183fa040c7834095827a5bbc042c72f01f100860428be500424bc40424021804203e2042d19f0e6e49748cf85cb0042037a022c5d5008a42d436c8118810703ec2998e2080c700fc93580d3014a01a40508d2b150600da020d6cb05a20b2c18b8e8a806b00d431440398a122e0201ad0f7029900c60b88fa2802f01d4ac580f300d1000e03281af0226010403185c90ea602141cd8017035e02540838031016a00e43fe8807005e020c001810101a61c4c01a80a3952a03b2001c00301a5020e01885c90ea602141cd80831e72045a041c14300f5000e001880700721c4c01a96ef02a2020c0a1815e810715040914041815a005e00b81af0149005e03281af0226020c018811b002e41541a382232b72)) (q (ReplayFast.packedGroup 6 0x334c5b98cd91982182c01186c3009e3e4c1118b170e723f1480e400f8002001c0068f91299e0eac1db93f30bba00dc4ac8c28801700c45e040098002001c017802d25b50016017800500890006000802119c6000401080450002004c0048021076e2f02004c00100d600242258021009e1cdc0098511001a00bca6e806923c217fc2728c9c80130004010802d19a5000600c8033000200e400980190a22004401980011a3a2f540328b89146a3adc56540018026006401285110016003c00b804b0e72003401780091e2601a4183801f000219bc00a8f0e803f010c03b975a802f004c2888019002257dc019807b001600347c88f0129ba3a8c0aa8a34801f006401280330a22004401780171a31002e007800b0752006401280410dde012c39c80130a220044019802f003e0e4462584951d3e0a1415c8036803f091c02b805d00c617442c28fb4801f002c00c8511092a00ea005c019004a0104376804b0e6e00cc01795e3001601f401e400b8032009400985110022012c39b802f0082002c3768563075200cc123801f19c6286c0078047076e2f1a00fd4f519c50066017949f00261444006802f00323c2423992030a1a01a47da862729ea183468e401980261444006802f005611cc90180690c4e009a009c01f005e00fc02c8019002601b423991e12e3e032406693568027004c024401f803201bc01f802f00ca014406488df005100660068a13004201bc00c400d803e01540064049809200ac0ab8de480933e6c0908dea801b007c0068060804f14342858f9d1f42182468e400d803e017c00f8069009a0034024816f00ce09cc0388b53004d01c600f800d004a00ac27f800680930034012802f02ce0122033c01f00d20134006816f04e600040338ea51f160d540134067805a0034017801280ab01bc030404d801a0094018c02f0009007e0068025005e007c02693b0803f007c0a5800d004a00bc003802901e2059c13c8273000200c47978eab040a11cc2b3802d1362020c7c84031801a00bc012800700620136016847280630034012802b005e00a4139800104f2007c0b3806701e2000c04180051f0211bc7328f8b1d4a3ca42048254803f007c0168030805300a46f581210bfe3e6a014c02b02ae17fc6f2401f801a00940178472801b01340188059005e013403a801f001a0044b03802902390036048800c803f01cc03a802f00821bac8be40038006007c0208071005e013437580790cc247a402a801116a20062038c01f005e01d459f40559c8601fc02a4017802e28fa024c049009e01bc0388471005300a47b4401b829e334a00bc01b002d020e00d8a6c8103006c0b4407f8036517a001cbe5000501ee00d817280a301440014079af62000a03bc01b024901d6ae7800280e3006c203406fa94a000a035ca4f000501a600d91f880c7006c276406180362c5202fc01b1911017600d89da80b7006c5d34059ace2000a02bc01b1339014e9008002809f4974001404d8e66000a025d021000501263a78002808f006c624404580363102021c01b07b1010639880028073006c62a403780361992013c02714e100c600d81fc802300c40014007800600448668a4f006e001c0708038807f439c00140398006006c01c8037002243340fe818f1e0d00ee00186ad149e508c3989021148e1bb4af18737007900de001801100631ab4527807325ba5e3406180cd01f90046001942300063eb401d91e1006e37a408281531f323ec42ff949f019a142c38b925d0e6e01ec01896110aaa04cc0878010806f006c020800100863cb401b8353007e11cc23880cd23f200a40a48f8e807f478401d806d00ce00fc8f586b724b2206c099813a8087000c7d6804304f2573a021d49f1f3209e40ac8fb08083000c13995cf2ce206aa01bc0051f5a00ec0368067007e47ac7d982e7260e1f7c8238041019a010c238949f00523e640ac8fb104f63de401b90231c41010e001803f23d63ecc17393070fbe411c02080cd0192081402b91e11f462c347a08f990816010c105935701fe206a020c03b007211ccb668567026e067c0958ea8806f020401d806d23c20c14001801b010201b4068850b00ce497423287372082139403d88b3013e00c41ef8037028900fe8f080c70196033c247846e8077000ca11801b00763c1c01c803f000a063a01fc00300364d7c203403b8036000c0fe8c890e9e4d7c8da907c800f00e4003804e807300e46f480831cd100e601c8f071f5a056c73440398006006c01c814b0076579410081b906de09ccb38403b800600e41a9814b219a2e8cab492cb04e609ec7968e2100020a2c7bc40398006052c01d935f196200e4754403b8036052c0fe40398bee39a201bd441052a2a02002c0050042527c82c4035a016158a019d0cd0005009e0138033006a338c00d8c4119a65e2c5e040358006009c4f590cd2846159c66c8b110b921a5a019c003294a006c0018c4119a6076401390e7029e006c30385671e12338c58a94bd170d00660328018804f009c0018cd9161a3302013c003004e334c9af8cc0805b4d7c001402799c60194660801b188207640138bc122c2173c2ea802d1621009e5b98b110d862c5c01980270e12337c017d4230005009e00d8c41065630341d888bb2e9d006600d87d3003100963568002803f1aa4001401da87e) (q (ReplayFast.packedGroup 2 0x1ce401f803300d60004003800300ca0024669800b001a3eec280807b23b2016c7ca400d808a338c5e08b732c9e3362005c5db19c50026002802500821bb48a8804a800b00bc00280530e6e01bc0008007201613fc8f0801c800b0004003800901020034002800b0062003c67183b71e02006c299800300ca) (ReplayFast.packedGroup 1 0x2802500821bb4025873700d60004003802f000600d46604003800a009402086ef0096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35209 : (runProg 6 (evenMask 217) (s35209,get4 s35209 0) p35209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z809,Z4842,Z809,Z809⟩,⟨(R Z1655 u92 92),Z5535,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2451 u127 127),Z6911,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1019 84),(R (R Z4969 u42 42) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1833,(R Z5679 u127 127),Z1833,Z1833⟩,⟨(R u99 Z2649 99),(R (R Z7169 u74 74) u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4243 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R Z5248 u42 42),Z1184,Z1184⟩,⟨(R u71 Z2012 71),(R Z5816 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R (R Z7444 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z637,(R (R Z4611 u56 56) u120 120),Z637,Z637⟩,⟨(R (R Z1469 u30 30) u61 61),Z5392,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2247,Z6418,Z2247,Z2247⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4868,Z859,Z859⟩,⟨Z1715,(R (R Z5574 u56 56) u120 120),Z1715,Z1715⟩,⟨Z2495,(R (R Z6996 u28 28) u92 92),Z2495,Z2495⟩⟩,⟨⟨(R Z297 u78 78),Z3841,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u117 Z1067 117),(R (R (R Z4999 u56 56) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1860,(R (R Z5716 u42 42) u127 127),Z1860,Z1860⟩,⟨(R u84 Z2696 84),(R Z7244 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z493,Z4315,Z493,Z493⟩,⟨(R u57 Z1239 57),Z5286,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),(R (R Z5854 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3071,(R Z7484 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4697 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z5425,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z6554 u28 28) u92 92) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7747 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),(R (R Z4901 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1752,(R (R (R Z5614 u42 42) u56 56) u120 120),Z1752,Z1752⟩,⟨(R u121 Z2547 121),(R (R (R Z7058 u28 28) u74 74) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3885,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5029 u78 78),Z1108,Z1108⟩,⟨Z1924,(R (R (R Z5758 u42 42) u56 56) u120 120),Z1924,Z1924⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7298,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4419 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1296,Z5325,Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z6014 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7572,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4777,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1572,(R (R (R Z5470 u42 42) u56 56) u120 120),Z1572,Z1572⟩,⟨(R u126 Z2377 126),Z6702,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,Z7770,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3732,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),(R Z4944 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1797 99),(R (R Z5650 u56 56) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2607 u118 118),(R (R Z7124 u74 74) u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4100 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5199,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1965,(R (R (R Z5786 u42 42) u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7360 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z569 u28 28),Z4523,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1378,Z5364,Z1378,Z1378⟩,⟨(R (R Z2186 u74 74) u108 108),Z6214,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z3322,Z7637,Z3322,Z3322⟩⟩,⟨⟨Z779,Z4807,Z779,Z779⟩,⟨(R Z1605 u127 127),(R Z5502 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2413,Z6833,Z2413,Z2413⟩,⟨Z3505,Z7846,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z821 1),(R Z4849 u42 42),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1659,(R Z5542 u42 42),Z1659,Z1659⟩,⟨Z2459,Z6926,Z2459,Z2459⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1023,(R Z4977 u78 78),Z1023,Z1023⟩,⟨Z1837,Z5691,Z1837,Z1837⟩,⟨(R u99 Z2658 99),(R Z7184 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z424 65),Z4259,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5261,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2019 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4637 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1484,(R (R Z5400 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2251,Z6446,Z2251,Z2251⟩,⟨Z3380,(R Z7729 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,Z4874,Z881,Z881⟩,⟨(R Z1736 u42 42),(R (R (R Z5585 u56 56) u120 120) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2503 u108 108),Z7001,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5012 u42 42) u78 78),Z1079,Z1079⟩,⟨Z1873,(R (R Z5729 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u84 Z2707 84),(R (R Z7252 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z517,Z4347,Z517,Z517⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2061,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2061,Z2061⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7523 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4724 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z6594,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,(R (R Z7757 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R (R Z4927 u42 42) u78 78),Z909,Z909⟩,⟨Z1756,(R (R Z5622 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2560,(R (R (R Z7072 u28 28) u74 74) u92 92),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z3997,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,(R Z5036 u78 78),Z1119,Z1119⟩,⟨Z1931,(R Z5762 u42 42),Z1931,Z1931⟩,⟨Z2825,(R (R Z7322 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R Z545 u67 67),Z4439,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1319,(R Z5330 u42 42),Z1319,Z1319⟩,⟨(R u121 Z2112 121),(R (R Z6062 u28 28) u92 92),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7589 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R Z4783 u127 127),Z758,Z758⟩,⟨Z1580,Z5479,Z1580,Z1580⟩,⟨(R u126 Z2388 126),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3469,Z7786,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z182,Z3739,Z182,Z182⟩,⟨(R u84 Z997 84),(R Z4950 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1805 99),Z5654,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2612 u118 118),(R (R (R Z7132 u28 28) u74 74) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4119 u78 78) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5209,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1974 u118 118),(R (R Z5793 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7392 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z4551 u127 127),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1385,(R Z5373 u42 42),Z1385,Z1385⟩,⟨Z2190,(R (R Z6310 u28 28) u92 92),Z2190,Z2190⟩,⟨Z3328,Z7652,Z3328,Z3328⟩⟩,⟨⟨Z784,Z4813,Z784,Z784⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5510,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2424,(R (R Z6843 u28 28) u92 92),Z2424,Z2424⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z4859 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5550 u42 42) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6965,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨(R Z1049 u53 53),(R (R Z4981 u42 42) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u99 Z1845 99),(R (R Z5699 u56 56) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2668,(R Z7198 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z4279,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R Z5268 u42 42),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2030,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7455,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R (R Z4661 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1495 u125 125),(R Z5407 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,⟨Z3386,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R Z4882 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1740,Z5591,Z1740,Z1740⟩,⟨Z2507,(R Z7031 u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z310 7),Z3864,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u54 Z1086 54),(R (R Z5016 u42 42) u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u117 Z2757 117),(R Z7261 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z522,Z4377,Z522,Z522⟩,⟨(R u121 Z1271 121),(R (R Z5304 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2074,Z5962,Z2074,Z2074⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7528 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4744 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,(R Z5442 u127 127),Z1557,Z1557⟩,⟨Z2334,(R Z6658 u108 108),Z2334,Z2334⟩,⟨Z3437,(R (R Z7761 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3716,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z940 u20 20),(R Z4935 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,(R Z5631 u127 127),Z1760,Z1760⟩,⟨(R u54 Z2567 54),(R (R Z7091 u74 74) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4019,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5044 u56 56) u78 78) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1951,(R Z5768 u42 42),Z1951,Z1951⟩,⟨(R u117 Z2863 117),Z7337,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z550,(R (R Z4459 u56 56) u120 120),Z550,Z550⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5342 u42 42),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R u121 Z2121 121),(R Z6114 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3303 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z770,Z4791,Z770,Z770⟩,⟨Z1585,(R Z5487 u127 127),Z1585,Z1585⟩,⟨Z2402,Z6758,Z2402,Z2402⟩,⟨Z3475,(R Z7792 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3753,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1003 84),(R (R Z4956 u42 42) u78 78),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5665 u42 42),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2634 u35 35),(R (R (R Z7136 u28 28) u74 74) u92 92),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 Z365 71),Z4207,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5225 u42 42),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z5800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7407 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4567 u42 42),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1389 u92 92),(R Z5377 u42 42),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2213 u35 35),Z6342,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3341,(R Z7682 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z801,(R Z4825 u127 127),Z801,Z801⟩,⟨Z1635,Z5515,Z1635,Z1635⟩,⟨Z2431,Z6850,Z2431,Z2431⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3606,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z4863 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5560,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2482,Z6986,Z2482,Z2482⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u117 Z1058 117),(R Z4989 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u99 Z1851 99),(R Z5708 u42 42),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z7221,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z457,(R (R Z4303 u56 56) u120 120),Z457,Z457⟩,⟨Z1222,(R Z5275 u42 42),Z1222,Z1222⟩,⟨Z2048,(R (R Z5844 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z7464 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4683 u56 56) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2268 u42 42),(R (R Z6534 u28 28) u92 92),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3413,(R (R Z7743 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z4888 u127 127),Z897,Z897⟩,⟨Z1746,Z5600,Z1746,Z1746⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7038 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3880,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5022 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1905 117),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7282,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z529,Z4399,Z529,Z529⟩,⟨(R u121 Z1279 121),Z5314,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),(R (R Z5990 u28 28) u92 92),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7540,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4772,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1563,Z5458,Z1563,Z1563⟩,⟨(R Z2344 u125 125),Z6686,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨(R u84 Z945 84),(R Z4939 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1764,(R Z5637 u127 127),Z1764,Z1764⟩,⟨(R u54 Z2579 54),(R (R (R Z7108 u28 28) u74 74) u92 92),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4084 u42 42) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,(R (R (R Z5776 u42 42) u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R (R Z7356 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,(R (R Z4501 u56 56) u120 120),Z557,Z557⟩,⟨(R Z1363 u28 28),(R Z5351 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R Z6150 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨Z774,(R Z4798 u127 127),Z774,Z774⟩,⟨(R Z1601 u127 127),(R Z5493 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2406,Z6800,Z2406,Z2406⟩,⟨Z3498,(R Z7838 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3758,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4964 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1829,(R (R Z5671 u42 42) u127 127),Z1829,Z1829⟩,⟨Z2644,(R (R Z7159 u74 74) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z369 71),Z4223,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5240,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7419 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4588 u42 42) u127 127),Z609,Z609⟩,⟨Z1393,(R (R Z5387 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u99 Z2232 99),Z6382,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3355,(R (R Z7692 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z805 u78 78),Z4836,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1646,(R Z5522 u42 42),Z1646,Z1646⟩,⟨Z2440,Z6873,Z2440,Z2440⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u78 78),Z4843,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1656,Z5536,Z1656,Z1656⟩,⟨(R Z2452 u127 127),Z6919,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3764,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z4971 u78 78),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1834,(R (R Z5684 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u99 Z2651 99),(R (R Z7178 u28 28) u92 92),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5249,Z1196,Z1196⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z7445 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R Z4619 u127 127),Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5394 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2248,Z6430,Z2248,Z2248⟩,⟨Z3375,(R Z7719 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4869,Z864,Z864⟩,⟨Z1724,(R Z5576 u127 127),Z1724,Z1724⟩,⟨Z2500,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1070,(R Z5006 u78 78),Z1070,Z1070⟩,⟨Z1863,Z5718,Z1863,Z1863⟩,⟨(R u84 Z2701 84),(R (R Z7248 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z503,Z4319,Z503,Z503⟩,⟨(R u57 Z1242 57),(R (R Z5289 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),(R (R Z5860 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7486,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R (R Z5428 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6558 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R (R Z7754 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1753,(R Z5615 u42 42),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z7059 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3886,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R Z5030 u78 78),Z1110,Z1110⟩,⟨Z1925,(R Z5759 u42 42),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7301,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z541 u67 67),Z4421,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5326 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2097 57),Z6022,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3230,(R (R Z7578 u28 28) u92 92),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z748 71),Z4778,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R Z5471 u42 42),Z1574,Z1574⟩,⟨(R u126 Z2380 126),Z6710,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,(R Z7772 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3733,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z958,(R Z4945 u78 78),Z958,Z958⟩,⟨(R u99 Z1799 99),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2608 u118 118),(R (R (R Z7128 u28 28) u74 74) u92 92),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4104 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5200,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1968,(R (R (R (R Z5787 u42 42) u56 56) u120 120) u127 127),Z1968,Z1968⟩,⟨(R u121 Z2949 121),Z7364,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4531,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1379,Z5365,Z1379,Z1379⟩,⟨(R Z2187 u74 74),Z6226,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3323,(R (R Z7646 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z780,Z4808,Z780,Z780⟩,⟨Z1606,(R (R Z5506 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2415,(R (R Z6839 u28 28) u92 92),Z2415,Z2415⟩,⟨Z3506,(R Z7849 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4853,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5545 u42 42),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R (R Z6936 u28 28) u92 92),Z2461,Z2461⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1044,(R (R Z4978 u78 78) u127 127),Z1044,Z1044⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨(R u99 Z2659 99),Z7185,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u65 Z427 65),Z4263,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u56 56),(R (R Z5265 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5827 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3030 57),(R (R Z7450 u28 28) u92 92),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4639 u56 56) u120 120),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1485,(R Z5402 u127 127),Z1485,Z1485⟩,⟨Z2252,(R (R Z6454 u28 28) u92 92),Z2252,Z2252⟩,⟨Z3382,(R (R Z7733 u28 28) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z4875 u127 127),Z882,Z882⟩,⟨(R Z1737 u42 42),(R Z5586 u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2504,Z7003,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z305 7),Z3861,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1080 54),(R (R Z5013 u42 42) u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨(R u84 Z2708 84),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z518,(R (R Z4359 u56 56) u120 120),Z518,Z518⟩,⟨(R u121 Z1265 121),(R (R Z5300 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨(R Z3118 u108 108),(R (R Z7525 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨Z2323,Z6610,Z2323,Z2323⟩,⟨Z3430,(R (R Z7758 u28 28) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z4928 u78 78),Z915,Z915⟩,⟨Z1757,Z5623,Z1757,Z1757⟩,⟨(R u54 Z2561 54),(R Z7076 u74 74),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z330 71),Z4004,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5039 u56 56) u78 78) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1934 54),(R (R (R Z5765 u42 42) u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2842,Z7326,Z2842,Z2842⟩⟩,⟨⟨Z546,Z4441,Z546,Z546⟩,⟨(R Z1336 u92 92),(R (R Z5337 u56 56) u120 120),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2115 121),Z6082,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7591 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z761,Z4785,Z761,Z761⟩,⟨Z1581,(R Z5480 u127 127),Z1581,Z1581⟩,⟨(R u126 Z2391 126),(R Z6742 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R Z7787 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3741,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R (R Z4951 u78 78) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1808 99),(R (R Z5660 u56 56) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2613,(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z4191,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1975 u118 118),Z5794,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),(R Z7393 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),(R Z4553 u42 42),(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1386,(R Z5374 u42 42),Z1386,Z1386⟩,⟨Z2196,Z6330,Z2196,Z2196⟩,⟨Z3333,Z7654,Z3333,Z3333⟩⟩,⟨⟨Z790,(R Z4816 u42 42),Z790,Z790⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5511 u42 42),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2425,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2425,Z2425⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3593,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4860 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5553,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6972 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R u117 Z1053 117),(R Z4982 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u99 Z1847 99),(R (R Z5705 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2669,Z7209,Z2669,Z2669⟩⟩,⟨⟨(R Z436 u74 74),Z4283,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1213 84),(R Z5269 u42 42),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2032,(R Z5837 u127 127),Z2032,Z2032⟩,⟨(R u57 Z3034 57),Z7456,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z654,(R (R Z4663 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1496 u125 125),(R (R Z5409 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2262,Z6514,Z2262,Z2262⟩,⟨Z3388,(R (R Z7738 u28 28) u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),Z4883,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R (R Z5595 u56 56) u120 120),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R Z7032 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3866,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R (R (R (R Z5018 u42 42) u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5742 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2761 117),Z7262,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z523,Z4379,Z523,Z523⟩,⟨(R u121 Z1274 121),(R (R Z5310 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),Z5974,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7529 u28 28) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4745 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1558,(R Z5444 u42 42),Z1558,Z1558⟩,⟨Z2336,(R Z6674 u108 108),Z2336,Z2336⟩,⟨Z3441,(R (R Z7762 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4936 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1761,Z5632,Z1761,Z1761⟩,⟨(R u54 Z2572 54),(R (R (R Z7097 u28 28) u74 74) u92 92),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,⟨(R Z1128 u118 118),(R Z5045 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1952,(R (R (R Z5771 u42 42) u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2864 117),(R Z7339 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z551,(R Z4467 u127 127),Z551,Z551⟩,⟨Z1341,Z5344,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z6118 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),(R (R Z7595 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z771,Z4792,Z771,Z771⟩,⟨Z1590,Z5488,Z1590,Z1590⟩,⟨Z2403,Z6773,Z2403,Z2403⟩,⟨Z3489,(R Z7813 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3754,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1006 84),(R Z4960 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5666 u42 42),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2637 u35 35),(R Z7139 u74 74),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 Z366 71),Z4211,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z5229,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),(R (R Z5804 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z4577 u42 42) u56 56) u120 120),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨(R Z1390 u92 92),(R (R (R Z5379 u42 42) u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2215 u35 35),Z6350,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3351,(R Z7683 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z802,(R Z4828 u42 42),Z802,Z802⟩,⟨Z1640,(R (R Z5518 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2432,(R Z6852 u108 108),Z2432,Z2432⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4865 u42 42) u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R (R Z6992 u28 28) u92 92),Z2484,Z2484⟩⟩,⟨⟨(R Z294 u78 78),Z3833,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1060,(R (R Z4990 u78 78) u127 127),Z1060,Z1060⟩,⟨(R u99 Z1854 99),(R Z5710 u42 42),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7232,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z461,(R (R Z4304 u56 56) u120 120),Z461,Z461⟩,⟨(R u84 Z1225 84),Z5279,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,(R (R Z5850 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z3058 121),(R Z7475 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4684 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R Z5417 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,(R (R Z6538 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3415,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R Z4891 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨(R u121 Z2541 121),(R (R (R Z7043 u28 28) u74 74) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,(R Z5023 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R Z5753 u42 42),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7288 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z532,Z4400,Z532,Z532⟩,⟨(R u121 Z1280 121),(R Z5317 u42 42),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z5998,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7553 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4773,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1566,(R (R Z5461 u56 56) u120 120),Z1566,Z1566⟩,⟨(R Z2345 u125 125),(R Z6690 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,(R (R Z7766 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3726,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),(R Z4940 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1792 99),(R (R Z5640 u56 56) u120 120),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2584 u58 58),(R Z7112 u74 74),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4089 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,(R Z5777 u42 42),Z1959,Z1959⟩,⟨(R u57 Z2941 57),(R (R Z7357 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z559,(R (R Z4503 u56 56) u120 120),Z559,Z559⟩,⟨(R Z1364 u28 28),(R Z5353 u42 42),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2167,(R Z6162 u74 74),Z2167,Z2167⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z776,Z4799,Z776,Z776⟩,⟨(R Z1602 u127 127),(R (R Z5496 u56 56) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2407,(R (R Z6808 u28 28) u92 92),Z2407,Z2407⟩,⟨Z3500,(R Z7839 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3759,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z4965 u78 78) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1830,Z5673,Z1830,Z1830⟩,⟨(R u99 Z2645 99),(R (R Z7163 u74 74) u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u71 Z370 71),Z4231,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),(R Z5810 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7424 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,Z4591,Z620,Z620⟩,⟨Z1447,Z5388,Z1447,Z1447⟩,⟨(R u99 Z2233 99),(R Z6386 u108 108),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3357,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z806 u78 78),(R Z4837 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1652,(R (R Z5529 u56 56) u120 120),Z1652,Z1652⟩,⟨(R Z2448 u127 127),(R Z6884 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R (R Z4846 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1657 u92 92),(R (R Z5539 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2453 u127 127),(R (R Z6922 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z4973 u78 78),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1835,Z5687,Z1835,Z1835⟩,⟨(R u99 Z2655 99),Z7179,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4251 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),(R (R Z5255 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5820 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3021 57),(R (R Z7447 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z4627,Z644,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),Z5395,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2249,(R Z6434 u108 108),Z2249,Z2249⟩,⟨Z3376,Z7720,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z869,Z4870,Z869,Z869⟩,⟨(R Z1734 u42 42),(R (R Z5578 u56 56) u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2501 u108 108),(R (R Z6998 u28 28) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1076,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨(R Z1870 u108 108),(R (R Z5722 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2702 84),(R (R Z7249 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z514,Z4327,Z514,Z514⟩,⟨(R u57 Z1244 57),Z5292,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2057,Z2057⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7491 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4700 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5429,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6562 u28 28) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),(R Z4922 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1754,(R (R Z5616 u42 42) u127 127),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7062 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3898 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R (R Z5033 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨(R u54 Z1927 54),(R (R Z5760 u42 42) u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7303 u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z543 u67 67),Z4427,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5327,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2100 57),Z6026,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z7582,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4781 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,(R (R Z5472 u42 42) u127 127),Z1577,Z1577⟩,⟨(R u126 Z2382 126),Z6725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3456,(R Z7783 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3735,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z961,(R Z4946 u78 78),Z961,Z961⟩,⟨(R u99 Z1802 99),(R Z5652 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2610,(R (R (R Z7129 u28 28) u74 74) u92 92),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R (R Z5205 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1971 u118 118),(R (R Z5788 u42 42) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7366 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4532,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,Z5366,Z1381,Z1381⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6254 u28 28) u92 92),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3325,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z782,(R (R Z4810 u56 56) u120 120),Z782,Z782⟩,⟨Z1614,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1614,Z1614⟩,⟨Z2417,(R (R Z6840 u28 28) u92 92),Z2417,Z2417⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z4856 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5548 u42 42) u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2463,Z6940,Z2463,Z2463⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨(R Z1046 u53 53),(R Z4979 u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1842 u35 35),(R (R Z5695 u56 56) u120 120),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2661,(R (R Z7192 u28 28) u92 92),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5266,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5829 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3031 57),(R (R Z7451 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4640 u56 56) u120 120),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,Z5403,Z1487,Z1487⟩,⟨Z2259,Z6486,Z2259,Z2259⟩,⟨Z3384,(R (R Z7735 u28 28) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3619,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z884,Z4876,Z884,Z884⟩,⟨(R Z1738 u42 42),(R Z5588 u42 42),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2505 u108 108),(R Z7005 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3862,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R (R Z5014 u42 42) u78 78),Z1082,Z1082⟩,⟨(R Z1894 u53 53),(R (R Z5735 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u84 Z2712 84),(R (R Z7255 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z519,(R Z4367 u127 127),Z519,Z519⟩,⟨(R u121 Z1268 121),Z5301,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2069,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2069,Z2069⟩,⟨(R Z3119 u92 92),(R (R Z7526 u28 28) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4735 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,(R (R Z5440 u56 56) u120 120),Z1555,Z1555⟩,⟨Z2325,(R Z6614 u108 108),Z2325,Z2325⟩,⟨Z3433,(R (R (R Z7759 u28 28) u92 92) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z4930 u78 78),Z917,Z917⟩,⟨Z1758,Z5626,Z1758,Z1758⟩,⟨Z2564,(R (R Z7078 u74 74) u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z331 71),(R Z4012 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z5040 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1937,(R Z5766 u42 42),Z1937,Z1937⟩,⟨Z2843,(R Z7328 u108 108),Z2843,Z2843⟩⟩,⟨⟨Z547,Z4443,Z547,Z547⟩,⟨(R (R Z1337 u74 74) u92 92),Z5340,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u121 Z2117 121),(R Z6086 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7592 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z762,Z4786,Z762,Z762⟩,⟨Z1582,(R (R Z5485 u56 56) u120 120),Z1582,Z1582⟩,⟨(R Z2396 u78 78),(R (R Z6744 u74 74) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3471,Z7788,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3750,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),(R Z4952 u78 78),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5663 u42 42),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2614,(R (R (R Z7134 u28 28) u74 74) u92 92),Z2614,Z2614⟩⟩,⟨⟨(R u71 Z363 71),Z4195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5221 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1976 u118 118),Z5796,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),(R Z7394 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R Z4555 u42 42),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨Z1387,(R Z5375 u42 42),Z1387,Z1387⟩,⟨(R Z2210 u35 35),(R Z6334 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3337,(R Z7656 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z791,Z4820,Z791,Z791⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5513,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2428,(R (R Z6845 u28 28) u92 92),Z2428,Z2428⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4861 u42 42),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5556 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6976,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z286,Z3824,Z286,Z286⟩,⟨Z1054,(R Z4985 u78 78),Z1054,Z1054⟩,⟨(R u99 Z1848 99),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2674,(R Z7211 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z446,Z4291,Z446,Z446⟩,⟨(R u84 Z1219 84),(R Z5270 u42 42),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,(R (R Z5840 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u121 Z3046 121),(R Z7457 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R Z4671 u127 127),Z657,Z657⟩,⟨(R Z1497 u125 125),(R Z5411 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2264 u42 42),(R Z6518 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3390,(R (R Z7739 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R (R Z4886 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z5596,Z1743,Z1743⟩,⟨(R u57 Z2515 57),(R Z7033 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3868,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u54 Z1089 54),(R (R Z5019 u42 42) u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1902,(R (R Z5744 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u117 Z2764 117),(R Z7279 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z525,Z4387,Z525,Z525⟩,⟨(R u121 Z1276 121),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z5978,Z2078,Z2078⟩,⟨(R u126 Z3200 126),Z7531,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1559,(R (R Z5451 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2339,Z6678,Z2339,Z2339⟩,⟨Z3443,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4937 u78 78),Z943,Z943⟩,⟨Z1762,(R (R Z5635 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u54 Z2573 54),(R Z7101 u74 74),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4047 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R (R Z5046 u78 78) u127 127),Z1129,Z1129⟩,⟨Z1954,(R Z5772 u42 42),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),Z7347,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z553,(R Z4473 u42 42),Z553,Z553⟩,⟨Z1358,Z5345,Z1358,Z1358⟩,⟨(R u121 Z2125 121),(R Z6126 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7596 u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z772,(R (R Z4796 u56 56) u120 120),Z772,Z772⟩,⟨Z1591,(R (R Z5491 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2404,(R (R Z6783 u28 28) u92 92),Z2404,Z2404⟩,⟨Z3491,Z7835,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3756,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1008 84),(R Z4961 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R (R Z5669 u42 42) u56 56) u120 120),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2640,(R (R Z7141 u74 74) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z367 71),Z4212,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),(R Z5806 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z7417,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R (R (R Z4579 u42 42) u56 56) u120 120),Z599,Z599⟩,⟨(R Z1391 u92 92),(R Z5380 u42 42),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u99 Z2226 99),(R (R Z6362 u28 28) u92 92),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3352,(R Z7684 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z803,Z4832,Z803,Z803⟩,⟨Z1641,Z5519,Z1641,Z1641⟩,⟨Z2434,Z6869,Z2434,Z2434⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3609,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4866 u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2488,(R (R Z6993 u28 28) u92 92),Z2488,Z2488⟩⟩,⟨⟨(R Z295 u78 78),Z3835,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u117 Z1062 117),(R (R Z4992 u42 42) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1856,(R (R (R Z5714 u42 42) u56 56) u120 120),Z1856,Z1856⟩,⟨Z2694,(R Z7234 u108 108),Z2694,Z2694⟩⟩,⟨⟨(R Z462 u42 42),Z4308,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1232 u120 120),(R (R Z5282 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2053 u56 56),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3059 121),Z7476,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4688,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),(R Z5421 u42 42),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2308,(R (R Z6546 u28 28) u92 92),Z2308,Z2308⟩,⟨Z3417,(R (R Z7745 u28 28) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z4893 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,(R (R Z5605 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u121 Z2542 121),(R (R Z7049 u74 74) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3882,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R (R Z5026 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z5754 u42 42),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7289 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z535,(R (R Z4411 u56 56) u120 120),Z535,Z535⟩,⟨Z1282,Z5319,Z1282,Z1282⟩,⟨(R Z2082 u120 120),Z6006,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3206 126),(R Z7561 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4774 u42 42),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1569,(R Z5465 u42 42),Z1569,Z1569⟩,⟨(R Z2346 u125 125),(R Z6694 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,(R (R Z7767 u28 28) u92 92),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z163,Z3727,Z163,Z163⟩,⟨(R u84 Z948 84),(R Z4941 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1794 99),(R Z5642 u127 127),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2596,(R (R Z7114 u74 74) u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),(R Z4091 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R (R Z5056 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1961,(R (R Z5778 u42 42) u127 127),Z1961,Z1961⟩,⟨(R u57 Z2946 57),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z561,(R (R Z4504 u56 56) u120 120),Z561,Z561⟩,⟨(R Z1365 u28 28),Z5355,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),(R (R Z6194 u28 28) u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3320,(R Z7619 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z777,Z4800,Z777,Z777⟩,⟨(R Z1603 u127 127),(R Z5498 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2409,Z6812,Z2409,Z2409⟩,⟨Z3501,(R Z7843 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3760,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4966 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1831,(R (R Z5677 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2646,(R (R Z7167 u74 74) u108 108),Z2646,Z2646⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),(R (R Z5814 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7428,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,Z4599,Z621,Z621⟩,⟨Z1461,Z5390,Z1461,Z1461⟩,⟨(R u99 Z2235 99),Z6394,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3359,(R (R Z7694 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z807 u78 78),(R Z4839 u42 42),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1653 u92 92),Z5533,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2449,(R (R (R Z6891 u28 28) u74 74) u92 92),Z2449,Z2449⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4847,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1658 u92 92),Z5540,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2454,Z6923,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3789,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z4976 u56 56) u78 78) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1836,(R (R Z5690 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u99 Z2656 99),Z7182,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u1 Z402 1),Z4255,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5260,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7448 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4628,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5396 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,Z6442,Z2250,Z2250⟩,⟨Z3378,(R Z7727 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4873 u56 56) u120 120),Z873,Z873⟩,⟨Z1735,(R (R Z5584 u56 56) u120 120),Z1735,Z1735⟩,⟨(R Z2502 u108 108),(R (R Z6999 u28 28) u92 92),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z303 7),Z3859,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1077,(R Z5010 u78 78),Z1077,Z1077⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨Z2706,(R (R Z7251 u28 28) u92 92),Z2706,Z2706⟩⟩,⟨⟨Z515,(R Z4331 u42 42),Z515,Z515⟩,⟨(R u57 Z1245 57),(R (R Z5295 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2058,(R (R Z5866 u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7495,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4723 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u78 78),(R Z5433 u42 42),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6566 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7756 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z4926 u78 78),Z908,Z908⟩,⟨Z1755,Z5618,Z1755,Z1755⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7064 u74 74) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3996,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R (R Z5035 u78 78) u127 127),Z1116,Z1116⟩,⟨Z1928,(R Z5761 u42 42),Z1928,Z1928⟩,⟨(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R Z7310 u28 28) u92 92),(R (R u54 (R Z2795 u53 53) 54) u56 56),(R (R u54 (R Z2795 u53 53) 54) u56 56)⟩⟩,⟨⟨(R Z544 u67 67),Z4435,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5329,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2102 57),Z6050,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7588 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4782,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1579,(R (R Z5478 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u126 Z2386 126),(R Z6732 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,Z7784,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3737,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z969 u67 67),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1803 99),(R Z5653 u42 42),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2611 u118 118),(R (R (R Z7131 u28 28) u74 74) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5208,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1973 u118 118),Z5790,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2952 121),Z7367,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z577,(R (R Z4543 u56 56) u120 120),Z577,Z577⟩,⟨Z1384,(R (R Z5370 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2189,Z6286,Z2189,Z2189⟩,⟨Z3326,(R (R Z7650 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z783,(R Z4812 u127 127),Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R (R Z6842 u28 28) u92 92),Z2423,Z2423⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4858 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5549 u42 42),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R (R Z6961 u28 28) u92 92),Z2472,Z2472⟩⟩,⟨⟨Z269,Z3810,Z269,Z269⟩,⟨(R Z1047 u53 53),(R Z4980 u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1843 u35 35),Z5696,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2666,Z7196,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),(R Z4276 u42 42),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5267 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2023 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R (R Z7452 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R Z4647 u127 127),Z651,Z651⟩,⟨Z1490,(R (R Z5405 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2260,(R (R Z6494 u28 28) u92 92),Z2260,Z2260⟩,⟨Z3385,(R (R Z7736 u28 28) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R Z885 u20 20),(R (R Z4880 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1739,Z5589,Z1739,Z1739⟩,⟨(R Z2506 u108 108),Z7010,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z309 7),Z3863,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u54 Z1083 54),(R (R Z5015 u42 42) u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1897 u53 53),(R (R Z5740 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2713 u120 120),Z7259,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z520,Z4371,Z520,Z520⟩,⟨(R u121 Z1270 121),(R Z5302 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z5954,Z2071,Z2071⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R (R Z7527 u28 28) u92 92) u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4741 u42 42) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,Z5441,Z1556,Z1556⟩,⟨Z2330,Z6622,Z2330,Z2330⟩,⟨Z3434,(R (R Z7760 u28 28) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1759,(R (R Z5629 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u54 Z2566 54),(R (R (R Z7085 u28 28) u74 74) u92 92),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z332 71),Z4017,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R (R Z5041 u78 78) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1940 54),(R (R Z5767 u42 42) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z7333 u28 28) u92 92),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z548,Z4447,Z548,Z548⟩,⟨(R (R Z1338 u74 74) u92 92),Z5341,(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R u121 Z2119 121),Z6094,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3302 126),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z768,(R Z4789 u42 42),Z768,Z768⟩,⟨Z1584,Z5486,Z1584,Z1584⟩,⟨Z2401,(R (R Z6754 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3472,(R Z7791 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z185,Z3752,Z185,Z185⟩,⟨(R u84 Z1002 84),(R Z4953 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5664 u42 42),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2620,(R (R (R Z7135 u28 28) u74 74) u92 92),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z364 71),Z4200,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5222,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R (R Z5799 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7401 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R Z4559 u42 42),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨(R Z1388 u92 92),(R Z5376 u42 42),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2212,Z6338,Z2212,Z2212⟩,⟨Z3339,(R Z7674 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z794,(R (R Z4823 u56 56) u120 120),Z794,Z794⟩,⟨Z1634,Z5514,Z1634,Z1634⟩,⟨Z2429,(R (R Z6846 u28 28) u92 92),Z2429,Z2429⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4862 u42 42),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5557,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6982 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨(R u117 Z1056 117),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u99 Z1850 99),(R Z5707 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2680,(R (R Z7217 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨Z452,(R (R Z4301 u56 56) u120 120),Z452,Z452⟩,⟨(R u84 Z1220 84),(R (R (R Z5274 u42 42) u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,(R Z5842 u127 127),Z2041,Z2041⟩,⟨(R u121 Z3047 121),Z7458,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z663,(R (R Z4681 u56 56) u120 120),Z663,Z663⟩,⟨(R Z1498 u125 125),(R (R Z5415 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2267,Z6526,Z2267,Z2267⟩,⟨Z3412,(R (R Z7742 u28 28) u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z4887,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,Z5599,Z1744,Z1744⟩,⟨(R u121 Z2535 121),(R Z7037 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1095 54),(R (R (R Z5020 u42 42) u78 78) u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u117 Z1903 117),(R (R Z5750 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7280,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z526,Z4391,Z526,Z526⟩,⟨(R u121 Z1277 121),(R Z5312 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),Z5986,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7535 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4749 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,(R Z5453 u127 127),Z1560,Z1560⟩,⟨(R Z2342 u125 125),Z6682,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R (R (R Z7764 u28 28) u92 92) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R Z4938 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨Z2576,(R (R Z7103 u74 74) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z336 7),(R Z4076 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,(R (R Z5773 u42 42) u127 127),Z1955,Z1955⟩,⟨(R u57 Z2939 57),(R (R Z7353 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z555,Z4485,Z555,Z555⟩,⟨(R Z1362 u28 28),(R (R Z5349 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),(R (R (R Z6130 u28 28) u74 74) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨Z773,Z4797,Z773,Z773⟩,⟨Z1600,Z5492,Z1600,Z1600⟩,⟨Z2405,Z6787,Z2405,Z2405⟩,⟨Z3495,Z7836,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨(R u84 Z1009 84),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1818,(R Z5670 u42 42),Z1818,Z1818⟩,⟨(R u99 Z2642 99),(R (R Z7148 u74 74) u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u71 Z368 71),Z4219,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5234 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R (R Z5808 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7418,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z602,(R (R Z4587 u42 42) u127 127),Z602,Z602⟩,⟨(R Z1392 u92 92),(R (R Z5381 u42 42) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u99 Z2230 99),Z6370,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3353,(R (R Z7691 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z804,(R (R Z4835 u56 56) u120 120),Z804,Z804⟩,⟨Z1642,(R Z5520 u127 127),Z1642,Z1642⟩,⟨Z2438,Z6871,Z2438,Z2438⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R (R Z4867 u42 42) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5571 u127 127),Z1712,Z1712⟩,⟨Z2489,(R (R Z6995 u28 28) u92 92),Z2489,Z2489⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨(R u117 Z1064 117),(R Z4995 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1857,(R Z5715 u42 42),Z1857,Z1857⟩,⟨Z2695,Z7242,Z2695,Z2695⟩⟩,⟨⟨(R Z464 u42 42),(R Z4311 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨(R Z2054 u56 56),(R Z5852 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3060 121),Z7481,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z705,(R Z4691 u127 127),Z705,Z705⟩,⟨(R u126 Z1535 126),Z5424,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2310,(R (R Z6550 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3420,(R (R Z7746 u28 28) u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),(R (R Z4895 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1751,(R Z5608 u42 42),Z1751,Z1751⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7051 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1107,(R Z5027 u78 78),Z1107,Z1107⟩,⟨Z1919,(R Z5755 u42 42),Z1919,Z1919⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7297 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z538,(R (R Z4412 u56 56) u120 120),Z538,Z538⟩,⟨Z1288,(R (R Z5324 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨(R u126 Z3209 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4775,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1571,(R Z5466 u42 42),Z1571,Z1571⟩,⟨(R Z2347 u125 125),(R Z6698 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,(R (R Z7768 u28 28) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3729,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),(R (R Z4942 u42 42) u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1796 99),(R (R Z5644 u56 56) u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2602,(R (R (R Z7118 u28 28) u74 74) u92 92),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z340 7),(R Z4093 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5198 u42 42),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1963,(R (R (R Z5780 u42 42) u56 56) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2947 57),(R (R Z7359 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z564,(R Z4515 u42 42),Z564,Z564⟩,⟨(R Z1366 u28 28),(R (R Z5360 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6202,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3321,Z7620,Z3321,Z3321⟩⟩,⟨⟨Z778,Z4801,Z778,Z778⟩,⟨(R Z1604 u127 127),(R (R Z5500 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,⟨Z3503,(R Z7844 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4968 u78 78),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1832,Z5678,Z1832,Z1832⟩,⟨(R u99 Z2647 99),(R (R Z7168 u74 74) u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨Z387,(R (R Z4241 u56 56) u120 120),Z387,Z387⟩,⟨Z1182,(R Z5246 u127 127),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7438,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,Z4600,Z625,Z625⟩,⟨Z1464,Z5391,Z1464,Z1464⟩,⟨(R Z2238 u108 108),(R (R Z6410 u28 28) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,(R (R Z7695 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z808 u78 78),Z4840,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1654 u92 92),Z5534,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R Z2450 u127 127),(R Z6895 u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35209 ok35209)
