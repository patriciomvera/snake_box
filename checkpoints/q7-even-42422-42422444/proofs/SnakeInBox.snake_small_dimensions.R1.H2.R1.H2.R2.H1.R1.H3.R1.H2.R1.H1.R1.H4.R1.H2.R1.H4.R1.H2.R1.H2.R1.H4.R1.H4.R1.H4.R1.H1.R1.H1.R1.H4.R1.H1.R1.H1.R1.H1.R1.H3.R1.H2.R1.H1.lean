import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3892674567) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 126452293746732) (lf 11208532131) (lf 11208532131)) (node (lf 5973352517) (lf 1117015861346893920) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 972852292208558088) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000833945388945089052676) (lf 83569997611032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95668988559498) (lf 918834384642457654) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966989007) (lf 1103503963892465676) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 8191327228716233981974) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 1026906483658686492) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 1008926169741606970) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 138000520839200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8191327250706466537534) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 918833285130780716) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356244535) (lf 9150593979034708475980) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 1130514568956166192) (lf 122610177917086) (lf 122610177917086)) (lf 3490133))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 954862082686664756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 5534689831825006821388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 864774695634288664) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 8486367065097252634678) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 138001058529300) (lf 123709085573325) (lf 123709085573325)) (node (lf 136356019617974) (lf 101166076461092) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117108257235077) (lf 7084369465202851627036) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 131948912394298) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493337) (lf 1130496975964553252) (lf 123709622493337) (lf 123709622493337)) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 105557411708972) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 864796144030826654) (lf 9150566961834990714964) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 138003608961118) (lf 6913040483) (lf 6913040483)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 981890277923356679) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 864790091615698996) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138928) (lf 828747003226963980) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1140957193) (lf 8265096191712208519192) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1035927978309894198) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1130500273559961622) (lf 5839151171) (lf 5839151171)) (node (lf 1941725) (lf 972878685991010346) (lf 1941725) (lf 1941725))) (node (node (lf 84023517546408279848181766) (lf 864776896133988380) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 981890277923536960) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162411)) (node (node (lf 120956816359564) (lf 1026926274868150316) (lf 120956816359564) (lf 120956816359564)) (node (lf 13624713411) (lf 1080980467258097748) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1103496271069052996) (lf 125909316706469) (lf 125909316706469)) (lf 3441009))) (node (node (node (lf 9731907717) (lf 131948912394247) (lf 9731907717) (lf 9731907717)) (node (lf 11879620745) (lf 1035926877187522612) (lf 11879620745) (lf 11879620745)) (node (lf 130305886822541) (lf 1130488178260787212) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 855785094202769428) (lf 2056437) (lf 2056437))) (node (node (lf 936845489248239752) (lf 8486529178191163850776) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16174817457) (lf 105561572507706) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834406084) (lf 1130496975293464602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 107764488405060) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346057) (lf 9150566931048665137180) (lf 48929945346057) (lf 48929945346057)) (node (lf 9150449853405433594008) (lf 1008911878103760960) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825498701915) (lf 1130500274902138922) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 14966579351) (lf 136347495612460) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1008926170412744794) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781927) (lf 1103503968992739416) (lf 16577781927) (lf 16577781927)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 119852807585799) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1117024657037197356) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 1080989262411546724) (lf 5973254153) (lf 5973254153)) (node (lf 131957302001868) (lf 882806691161735176) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 702640716170477700) (lf 7084360455804573614104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 1008906378532044854) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1130534357749841932) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 828753601236353050) (lf 8523817079) (lf 8523817079))) (node (node (lf 83417800140907063963435012) (lf 1116978477548273692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319140) (lf 119855223881786) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 138001863180320) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 7969903274725300846660) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1026919677798285356) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 9150611993433217990732) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1103503966308384816) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391835))) (node (node (node (lf 873787397950750852) (lf 112155286781959) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15369281699) (lf 1026919677798334516) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 137997836353544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 6124985642184786214924) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187979) (lf 1116976278525132824) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 7822338321638029361206) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1130514567077117972) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161176) (lf 7453250308979743342630) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136348821) (lf 9150404801462079504412) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 131949851967546) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671256) (lf 1103486373316771876) (lf 123159866671256) (lf 123159866671256)) (lf 3211553)) (node (node (lf 1286173) (lf 119852807700524) (lf 1286173) (lf 1286173)) (node (lf 4362592289) (lf 1008922873220038740) (lf 4362592289) (lf 4362592289)) (node (lf 7181459523) (lf 1103489673596534846) (lf 7181459523) (lf 7181459523)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 105561572507659) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 8855355988668131672116) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104460) (lf 1130517864806744072) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057660081) (lf 828753600296828940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731785) (lf 9150539907251877609496) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 1080963974583681078) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1130514567211335702) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 7453340383171314171946) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985504407) (lf 864776897476165660) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 105560230510656) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 1130507971215212582) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 4228128799) (lf 1116998268757737516) (lf 4228128799) (lf 4228128799)) (node (lf 1728707) (lf 1080987063388209238) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 134703328591940) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391859))) (node (node (node (lf 1138699) (lf 702645110525100056) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898132620) (lf 1130493675819008012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 7969903248337021779988) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 1035911484293300248) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1008918473160097850) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1103489671180615706) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 972891881070067792) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 1008892086894460956) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 1035933474525855808) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130514568553513002) (lf 69825364451415) (lf 69825364451415)) (lf 3195211)) (node (node (lf 53328528777241) (lf 119855223881772) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182341) (lf 9150612001129799385178) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274597) (lf 134705073422430) (lf 7047274597) (lf 7047274597)) (lf 3473791)))) (node (node (node (node (lf 548899) (lf 136348770959404) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 819754093999734836) (lf 15235113123) (lf 15235113123)) (node (lf 7047094281) (lf 1080990361923174502) (lf 7047094281) (lf 7047094281)) (node (lf 62129856929871) (lf 101164197412872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 918820095354028164) (lf 8412526029114077249560) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 24741897609229) (lf 1116992771199549494) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 137998641659924) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8191327230915257237530) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108257235091) (lf 7527082315773431414812) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 1035953265466703930) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901717) (lf 138003205521440) (lf 8120901717) (lf 8120901717)) (lf 3162391)) (node (node (lf 85231410240267290920763402) (lf 1116991671687872556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96114251527134608856825886) (lf 9150666036628746534988) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025212113) (lf 1130534360165761072) (lf 123710025212113) (lf 123710025212113)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 7114014727) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 1116991671687921716) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 1103475376321282056) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 7010429357724455305228) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 8043645190834743672856) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 9150539923744552026166) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 134700107366420) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521802424) (lf 909828290939273254) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230220957885309074) (lf 85767678803996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 8265060184905422045248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 1103496268921569316) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195173)) (node (node (lf 15944730714125) (lf 7114014764) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 1026937271729553492) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 1103500668712976446) (lf 15504007363) (lf 15504007363)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 1117009265149542484) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652258) (lf 8265096207105371308084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306155323595) (lf 134699302060040) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507124760752) (lf 7969876222341210996748) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436088337) (lf 1080947480969527320) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678124) (lf 105558888153146) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972254741) (lf 1130525562327777302) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 972878686393663536) (lf 3187075) (lf 3187075))) (node (node (lf 100066162573463) (lf 8486457122796149047324) (lf 100066162573463) (lf 100066162573463)) (node (lf 106115288703129) (lf 8265123235300205346880) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 1103496269055787046) (lf 15101305045) (lf 15101305045)) (lf 3260721)) (node (node (lf 6375596059) (lf 116554004594732) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 1117018059967332438) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1130525565817438282) (lf 61029942616103) (lf 61029942616103)) (lf 3424633))) (node (node (node (lf 614411) (lf 702645113209454616) (lf 614411) (lf 614411)) (node (lf 58827026571307) (lf 8855464075059188760628) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465227) (lf 1103478675124649996) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 972859988789952534) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 810733698323677212) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 1026937269984591930) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788950) (lf 1130522264061280282) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 119307280507017) (lf 8855473069064303984668) (lf 119307280507017) (lf 119307280507017)) (node (lf 483357) (lf 105561572851776) (lf 483357) (lf 483357)) (node (lf 105785658228184424664121374) (lf 134701583761450) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440973)) (node (node (lf 87045020344130017658339344) (lf 1035953265466703916) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1026937276495052932) (lf 1080983764853407834) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 138004682096744) (lf 66528037642341) (lf 66528037642341)) (lf 85771235459100)))) (node (node (node (node (lf 1335429) (lf 819754091852234763) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 8855256909476329340980) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532535098593280008) (lf 1117024657037197418) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 69826572574799) (lf 7969930263337716285448) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385041) (lf 810731504266543128) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 864791189785149494) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1103475377126588436) (lf 7583965261) (lf 7583965261)) (node (lf 7986667575) (lf 12348882976) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 8486313007608072929308) (lf 86321931657349) (lf 86321931657349)) (node (lf 11437512784544503578646) (lf 125352782102586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288921) (lf 16845176864) (lf 6510288921) (lf 6510288921)) (lf 3293463)) (node (node (lf 87421711769747) (lf 100061329932332) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 116555346788436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 134704134553680) (lf 123709958095064) (lf 123709958095064)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 9329164346) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8043645206227906461748) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982156300426) (lf 134702523547656) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129856913457) (lf 7969660049559096819724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695903) (lf 864774699795087384) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 981884782781349942) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 137998775877654) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 101166210678822) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 85769020981276) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8265096213702441074752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 1130525563267301412) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 86321998758028) (lf 918839882200645676) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953518256) (lf 1080980466318524500) (lf 12953518256) (lf 12953518256)) (node (lf 1603338648727339076) (lf 138001460822078) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3309935))) (node (node (node (lf 319495) (lf 119856096428122) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 9150539922645040398388) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 1103463281961631756) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 828747003763834900) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 981868290106933272) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 1035933474257109050) (lf 12953460911) (lf 12953460911)) (node (lf 1531272257522401300) (lf 134700509429786) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 104465953521726) (lf 3252619) (lf 3252619))) (node (node (lf 13745439023113) (lf 1080949679992782876) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 981890280339488832) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 134701315325990) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 10671579287) (lf 1117009263874179116) (lf 10671579287) (lf 10671579287)) (node (lf 6778691653) (lf 1117019159478976598) (lf 6778691653) (lf 6778691653)) (node (lf 16040911075) (lf 1130525566220091472) (lf 16040911075) (lf 16040911075)) (lf 3539321))) (node (node (node (lf 1663115) (lf 83568655433752) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1035926878798266420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1103489670241091596) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 972878684648833046) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 918820090991181852) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 119852807929914) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 134701180551200) (lf 5973401685) (lf 5973401685)) (node (lf 3195149) (lf 7969876249829001691198) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 1116978477951549468) (lf 119309428007061) (lf 119309428007061)) (node (lf 434221) (lf 8855392030659290234956) (lf 434221) (lf 434221)) (node (lf 1008928926708908190) (lf 1103486374122078256) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673)) (node (node (lf 1335331) (lf 125352782102572) (lf 1335331) (lf 1335331)) (node (lf 15436726466) (lf 1117012562812010586) (lf 15436726466) (lf 15436726466)) (node (lf 61030076801099) (lf 7969660047360073564168) (lf 61030076801099) (lf 61030076801099)) (lf 85771235967004))))) (node (node (node (node (node (lf 155653) (lf 3892674571) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 131948912394284) (lf 11476967587) (lf 11476967587)) (node (lf 7047094341) (lf 1035953265735155812) (lf 7047094341) (lf 7047094341)) (node (lf 16175177957) (lf 828753600028393480) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 1116976278525018136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11678343306) (lf 954863182198292534) (lf 11678343306) (lf 11678343306)) (node (lf 16040730831) (lf 1130525561656688652) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 972859989864153110) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 1035913683047645212) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 1026940568519524410) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 16845832224) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 972881980096708670) (lf 3211535) (lf 3211535))) (node (node (lf 7969822186296669536392) (lf 954862082686615596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244527) (lf 8486529206778466173004) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 1103496269726875696) (lf 1843297) (lf 1843297)) (lf 3359063))) (node (node (node (lf 1335443) (lf 105557411708935) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 98961818337332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829174300739) (lf 1130484879457419272) (lf 58829174300739) (lf 58829174300739)) (node (lf 110621361578709332299202606) (lf 5682263784414951669772) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647199) (lf 1026904284635545624) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 864791191127326774) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 1103486372243030036) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 936838889426518052) (lf 2039929) (lf 2039929))) (node (node (lf 117110136316053) (lf 7527091322972686172188) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091735) (lf 136347495776314) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026649) (lf 1103478676735262756) (lf 136903762026649) (lf 136903762026649)) (lf 3293467)) (node (node (lf 981871590655615114) (lf 112155286781996) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 105015575691422) (lf 1008922871877861460) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 16443179112) (lf 7181475939) (lf 7181475939)) (lf 3457381))) (node (node (node (lf 10000343173) (lf 105560230330375) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8855301945472603127860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1103492968507588616) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 7231817308207136849932) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 2214731789) (lf 8412670144302153367576) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1116992771199942710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151123) (lf 138001058545686) (lf 5839151123) (lf 5839151123)) (node (lf 137455329968348) (lf 999900283755282474) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 84023517546408279781031942) (lf 8043645193033766928412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1008911876090413120) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195179)) (node (node (lf 1302559) (lf 1035933474257109036) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 1117009264277127252) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1103500669115629636) (lf 130307497435301) (lf 130307497435301)) (lf 3457393))) (node (node (node (lf 10268778629) (lf 136348770959466) (lf 10268778629) (lf 10268778629)) (node (lf 12416491657) (lf 1080962874132316212) (lf 12416491657) (lf 12416491657)) (node (lf 8707854109071898132676) (lf 134699569905676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 972878684514615316) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 8855464059666025971736) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 954875276826345530) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834406036) (lf 1130500273828397082) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 972888582535184458) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 981870489130188828) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341803) (lf 8486529200181396406336) (lf 4228341803) (lf 4228341803)) (node (lf 69825498701911) (lf 138001058709546) (lf 69825498701911) (lf 69825498701911)) (lf 3457353)) (node (node (lf 14966841503) (lf 1026940568519524396) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8855446081551400173658) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846502) (lf 134704670769240) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 119856096297004) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 131949851967532) (lf 12013854883) (lf 12013854883)) (node (lf 7046995977) (lf 1117018059967381604) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 7822230218754297856024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288703019) (lf 1026920777309962294) (lf 3288703019) (lf 3288703019)) (node (lf 1827023) (lf 1130485979774369812) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 909828290133966874) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 85770363043868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319124) (lf 1026943867054456890) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 138002265882656) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 7969930296323065118788) (lf 3326223) (lf 3326223))) (node (node (lf 50031738724379) (lf 1035926877187244076) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 8855473095452583051340) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457315872) (lf 1130525564072607792) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473755))) (node (node (node (lf 1089541) (lf 119852807700487) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 1035926877187293236) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 1103472077786349576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235950) (lf 6272559594774731063308) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 83571339903000) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 918834387998048310) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 1130517865612050452) (lf 132505178579089) (lf 132505178579089)) (node (lf 206716307046488) (lf 828759099599880230) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 117110136283269) (lf 864776894657544220) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669463) (lf 136347898544186) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867454554264) (lf 1130507971080994852) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244321)) (node (node (lf 18143888236565) (lf 123151745237036) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1026937270387376212) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130511271360757822) (lf 15504023779) (lf 15504023779)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 981896878281670732) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 9150503893848021368884) (lf 15503581351) (lf 15503581351)) (node (lf 1495237412451287052) (lf 1103500665089097736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507124990160) (lf 972878683977744396) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 3288473609) (lf 954846692342661144) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1116992771602710582) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 1130517865746268182) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563509310) (lf 7674701312056231444522) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003801809042) (lf 864776898818342940) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 1080969471202082880) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 1103489671985922086) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 6375612447) (lf 105561572507692) (lf 6375612447) (lf 6375612447)) (node (lf 1859779) (lf 1117015860944044118) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 1103512763743715396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3252619))) (node (node (node (lf 106507) (lf 8412417942723020161048) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 8412724202890844700724) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854107422429315212) (lf 1130494775330652172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 909808495569223700) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 8855473066865280729112) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 112157300195386) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1130511268944838682) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 114361558171728) (lf 3383707) (lf 3383707))) (node (node (lf 101715094462613) (lf 8486529180390187106332) (lf 101715094462613) (lf 101715094462613)) (node (lf 532539) (lf 8855473088855513284672) (lf 532539) (lf 532539)) (node (lf 69825364451407) (lf 1130517867088445482) (lf 69825364451407) (lf 69825364451407)) (lf 3260747)) (node (node (lf 53330676293661) (lf 1026943867054456876) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839618) (lf 1035947768177016922) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642343) (lf 138003608305758) (lf 66528037642343) (lf 66528037642343)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456077319) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8412535051706494795828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159817) (lf 1117019159479009382) (lf 7047159817) (lf 7047159817)) (node (lf 62129856929839) (lf 1071957875511640072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 139275) (lf 8486313005409049673752) (lf 139275) (lf 139275)) (node (lf 3288703013) (lf 100064014319670) (lf 3288703013) (lf 3288703013)) (node (lf 6510223439) (lf 1103472078591655956) (lf 6510223439) (lf 6510223439)) (node (lf 8523800663) (lf 101166210138144) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626131) (lf 7822230220953321111580) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 125351439925306) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 134705073340448) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 98964502642732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 981901273039814740) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025179345) (lf 138001461477438) (lf 123710025179345) (lf 123710025179345)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 7114014731) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 98964502691892) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410416439491) (lf 1130496974085505032) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 7231790286609372577804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 8412580072309605793816) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 954863185017077814) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 137998642249748) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1121531563521802424) (lf 936849888703545382) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7822230218758660702340) (lf 981870486714007580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8412634137495366893632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1130517866685792292) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 18143888187405) (lf 131948912001068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272048) (lf 1035944469642133588) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 1130522266477199422) (lf 15504007331) (lf 15504007331)) (lf 3211631))) (node (node (node (lf 13221798021) (lf 136348770959446) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 8412670159695316156468) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082829) (lf 137997836943368) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506990543024) (lf 8191327223218675843084) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5436219409) (lf 1116976278525362200) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 981890277923356730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522516036) (lf 134700241584150) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 101166881767472) (lf 3195139) (lf 3195139))) (node (node (lf 100066162565266) (lf 9150539909450900865052) (lf 100066162565266) (lf 100066162565266)) (node (lf 136902151184565) (lf 8412697187890150195264) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1130517866820010022) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 4228112407) (lf 1008922871206674476) (lf 4228112407) (lf 4228112407)) (node (lf 6778560579) (lf 125352782102614) (lf 6778560579) (lf 6778560579)) (node (lf 13208400242012188368994) (lf 134703731245130) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3449251))) (node (node (node (lf 1155211) (lf 810731499300421656) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 9150611980239078457396) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1130500272888872972) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 819740897712635932) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 116555346772026) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856315822102) (lf 1130525562596212762) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3260681) (lf 1071978769453793374) (lf 3260681) (lf 3260681))) (node (node (lf 119309428007063) (lf 1116978477548781596) (lf 119309428007063) (lf 119309428007063)) (node (lf 532533) (lf 1080969472141819968) (lf 532533) (lf 532533)) (node (lf 123710025195727) (lf 138000118644778) (lf 123710025195727) (lf 123710025195727)) (lf 3457357)) (node (node (lf 87046200935750735069642768) (lf 125351439925292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026937276964839556) (lf 119855224012890) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584161893) (lf 5460866824533992112136) (lf 7584161893) (lf 7584161893)) (lf 810733704162213916)))) (node (node (node (node (lf 1597573) (lf 98959939239947) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 819754096684089396) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 136347898544234) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 8191327221019652587528) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 819738698957897752) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8043645207327418089526) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1130496974890811412) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130791) (lf 130854232637472) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 8855247889082935050268) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512780695877238806) (lf 126450951569466) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 138004682096672) (lf 66526963769369) (lf 66526963769369)) (lf 3162395)) (node (node (lf 120407194837147) (lf 1026920777309929516) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935550638) (lf 1080980466318360660) (lf 105565935550638) (lf 105565935550638)) (node (lf 123709958095056) (lf 138002669437008) (lf 123709958095056) (lf 123709958095056)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 918839882200645639) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 8265006135112823734324) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981896882577490058) (lf 138001058430984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856716849) (lf 8191020978444014092300) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695919) (lf 7822338305145354944536) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1008906380545622070) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 1071957877524906022) (lf 2056413) (lf 2056413))) (node (node (lf 47832447000599) (lf 1080949679992553500) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8412670166292385923136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558295504352788506) (lf 134701181108260) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711)) (node (node (lf 120956816408724) (lf 954868679756480556) (lf 120956816408724) (lf 120956816408724)) (node (lf 1597507) (lf 1117009263874359380) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 1130534361105285182) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1117012563684425818) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 954862085505450036) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301325) (lf 1130484879725854732) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 101165002129428) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 8486511163792654336024) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 105560230330426) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 137999044313114) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 1071961177267748926) (lf 3285391) (lf 3285391))) (node (node (lf 48929945346069) (lf 1116978477548617756) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711688377) (lf 8412724209487914467392) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 137999850209318) (lf 14832738461) (lf 14832738461)) (lf 3211583)) (node (node (lf 12819095707) (lf 116556688949292) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 126452293746774) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 134704133898320) (lf 15504007335) (lf 15504007335)) (lf 3187075))) (node (node (node (lf 1155085) (lf 981868287690637336) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 9150666023434607001652) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1130514566540247052) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 999900282413105174) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 954848888547016732) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 125351037157434) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 137999715434528) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 882809987549134910) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007049) (lf 819754091852234796) (lf 119309428007049) (lf 119309428007049)) (node (lf 434205) (lf 9150539935839179931724) (lf 434205) (lf 434205)) (node (lf 123160269373598) (lf 1130507971886301232) (lf 123160269373598) (lf 123160269373598)) (lf 3375445)) (node (node (lf 2617548835) (lf 126450951569452) (lf 2617548835) (lf 2617548835)) (node (lf 1884354) (lf 9150612004428334268512) (lf 1884354) (lf 1884354)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459)) (lf 1116978478823964700))))) (node (node (node (node (node (lf 286725) (lf 9328607276) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 136347495776300) (lf 12013838499) (lf 12013838499)) (node (lf 5436383241) (lf 8855473108646722584676) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 765686710423339016) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 83571339788312) (lf 112710479126669) (lf 112710479126669)) (node (lf 11476942986) (lf 100061329965110) (lf 11476942986) (lf 11476942986)) (node (lf 1695947) (lf 134699570495500) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 101165404782618) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 85769020866588) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 119853881704506) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 138001460477984) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 8781623061066245931070) (lf 3244303) (lf 3244303))) (node (node (lf 972878684850667656) (lf 981883680853491756) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 69823350956091) (lf 1026932872340865100) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018337) (lf 1130517867491098672) (lf 53332690018337) (lf 53332690018337)) (lf 3424599))) (node (node (node (lf 1597587) (lf 105557411708939) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 981883680853540916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979639883) (lf 1130485978969063432) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192058063) (lf 666609712812425228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 83569997725720) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 8855301946572114755638) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1130507970007253012) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693419988264484952) (lf 972867686445547556) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99516339626117) (lf 819740899860201500) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505339063) (lf 8456585274) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930329) (lf 1130500274499485732) (lf 136904298930329) (lf 136904298930329)) (lf 3326235)) (node (node (lf 981870491076804746) (lf 116553870164012) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 8855446078252865290324) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 16845832296) (lf 6778806339) (lf 6778806339)) (lf 3506533))) (node (node (node (lf 11074084997) (lf 1080969471201902599) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 9150449850652492824628) (lf 12282290339) (lf 12282290339)) (node (lf 42336231399437) (lf 1130514566271811592) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792259289136) (lf 101164465258508) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 3288473613) (lf 8486457120597125791768) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 100064014712886) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1130507970141470742) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 101166479114282) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421443301523) (lf 8412580074508629049372) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719513) (lf 1026926274868330560) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224362949183415074970) (lf 134702523793446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331)) (node (node (lf 2214846491) (lf 105560230330412) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1117012562409111638) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1103503967650562116) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3482023))) (node (node (node (lf 10268844169) (lf 702645107706527768) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 1116991671688151092) (lf 12416589961) (lf 12416589961)) (node (lf 8117504253868195217548) (lf 137998104789004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 101165002719252) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 9150611964845915668504) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607889) (lf 112155958018106) (lf 132504104607889) (lf 132504104607889)) (node (lf 9002984002601856041108) (lf 138001058578458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3482023) (lf 999910180299456586) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 8412724189696705167388) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228341787) (lf 9150611986836148224064) (lf 4228341787) (lf 4228341787)) (node (lf 53332690001951) (lf 1103486373719425066) (lf 53332690001951) (lf 53332690001951)) (lf 3490121)) (node (node (lf 999903581552459926) (lf 119853881704492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 138003205652568) (lf 62129454243941) (lf 62129454243941)) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 125353654517804) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 136347898544172) (lf 15235080355) (lf 15235080355)) (node (lf 7047159889) (lf 9150666049822886068324) (lf 7047159889) (lf 7047159889)) (node (lf 62129856929895) (lf 972878683709308936) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918813498284261508) (lf 810731501582188568) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131661) (lf 1035927976698921014) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 1130488178797658132) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 972878684917268506) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 810733698726395932) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 1117015860944044090) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 138002668584992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 972885278631592004) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 98963160465452) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672799) (lf 9150621000632472748108) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401054597152) (lf 134701986414640) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490139))) (node (node (node (lf 872488965) (lf 119856096297018) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 98963160514612) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 1130493675550572552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1080995317645164718) (lf 6493920523659648335884) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 7822284261949826400280) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8412670160794827784246) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1103500665894404116) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708437720) (lf 855785095410728998) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6641530511650192507012) (lf 918820090991296540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 7822338327135587500096) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354006204568) (lf 1103489671851704356) (lf 136354006204568) (lf 136354006204568)) (lf 3277089)) (node (node (lf 18143888236557) (lf 125351036928044) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362477601) (lf 8855464092651374805076) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 1008918476045942860) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 918833288486420532) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920055308) (lf 1130522262853320712) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990128) (lf 101164465848332) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5435957257) (lf 981868287690981400) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 918839882200645690) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1130522263792844822) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884026638398) (lf 7969849217236121141290) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86871620378770) (lf 918820091662532636) (lf 86871620378770) (lf 86871620378770)) (node (lf 136901614297241) (lf 1116998268757917760) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853197) (lf 1130511269750145062) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 2080595991) (lf 1008918473160097836) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1035953265466703958) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 1130534361507938372) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375481))) (node (node (node (lf 221195) (lf 8486204919017992585240) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 9150593965840568942644) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707854109071898083468) (lf 1103475376589717516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 972858890352525332) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1080947480969691160) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1080976068271767610) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856315822162) (lf 1130514567479771162) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3178761) (lf 999917876880851032) (lf 3178761) (lf 3178761))) (node (node (lf 119307280507029) (lf 8855464061865049227292) (lf 119307280507029) (lf 119307280507029)) (node (lf 483381) (lf 1035933475868033088) (lf 483381) (lf 483381)) (node (lf 69825364418639) (lf 1103500667370799146) (lf 69825364418639) (lf 69825364418639)) (lf 3342667)) (node (node (lf 35736342700049) (lf 1117015860944044076) (lf 35736342700049) (lf 35736342700049)) (node (lf 954875284410613892) (lf 8855473103149164445786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584161895) (lf 1130534363252768862) (lf 7584161895) (lf 7584161895)) (lf 702645106632753159)))) (node (node (node (node (lf 1138821) (lf 9329164332) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8486322028001467220020) (lf 1351717) (lf 1351717)) (node (lf 1477237858288402500) (lf 9150666050922397696102) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 69826572574823) (lf 7969876220142187741192) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139271) (lf 8855247886883911794712) (lf 139271) (lf 139271)) (node (lf 26941055082509) (lf 7527136373262611120182) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 1130493676355878932) (lf 7583965263) (lf 7583965263)) (node (lf 8523800631) (lf 118759604551712) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670547) (lf 810733700605444124) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 1080989262411497530) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 138003608223776) (lf 66526426865689) (lf 66526426865689)) (lf 3227927)) (node (node (lf 85232590957989897477251082) (lf 100059450884140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691372719) (lf 1008922871206690900) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709890961617) (lf 134703329247300) (lf 123709890961617) (lf 123709890961617)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 9329000506) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682161262724) (lf 7527136372163099492404) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8043708269824413548682) (lf 1103478674856214536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 8486367048604578218008) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 100064014549046) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 1130534358286712852) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905573990584) (lf 972878685722574886) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7822230220957683957892) (lf 1008892084880883740) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 8855355995265201438784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1103500666968145956) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 2214830101) (lf 136347495383084) (lf 2214830101) (lf 2214830101)) (node (lf 12953567416) (lf 8855473099850629562452) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 1130525565012131902) (lf 1876069) (lf 1876069)) (lf 3244399))) (node (node (node (lf 73735) (lf 1008926172627337306) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 8486457135990288580660) (lf 12416508069) (lf 12416508069)) (node (lf 112713566560397) (lf 1103512759717183496) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 828744804740546580) (lf 974947) (lf 974947))) (node (node (lf 9731940489) (lf 83571340132376) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 1008911876090232890) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522515988) (lf 137998776467478) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 909831590682116158) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 1026906483659030556) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 981890278997311552) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 1130522264866586662) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 6375596055) (lf 1026937269984591916) (lf 6375596055) (lf 6375596055)) (node (lf 5704884293) (lf 126450951569494) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798886) (lf 138002266128458) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473785))) (node (node (node (lf 1269899) (lf 83566776385560) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 1026919679543509044) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 138001058463756) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 7453250300183650320406) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 85765799641116) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1117009263874179130) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 137999044902938) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 130854232637544) (lf 3293449) (lf 3293449))) (node (node (lf 101715094446217) (lf 9150666010240467468316) (lf 101715094446217) (lf 101715094446217)) (node (lf 532525) (lf 1116998269160849472) (lf 532525) (lf 532525)) (node (lf 123710025195679) (lf 1130534359763107882) (lf 123710025195679) (lf 123710025195679)) (lf 3490125)) (node (node (lf 87046201075363972919820304) (lf 1080989262411497516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843523) (lf 9150666044325327929434) (lf 15503843523) (lf 15503843523)) (node (lf 8121032805) (lf 828743704423596040) (lf 8121032805) (lf 8121032805)) (lf 85771235573788)))) (node (node (node (node (lf 1204363) (lf 98965375107124) (lf 1204363) (lf 1204363)) (node (lf 55528357404677) (lf 864790088797077556) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829174317131) (lf 1117024657439916144) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030076833839) (lf 972852293282758664) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 253963) (lf 7084369463003828371480) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 8265006136212335362102) (lf 3288719399) (lf 3288719399)) (node (lf 7584096337) (lf 1103478675661520916) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 118754235842592) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525703317) (lf 9150395794262824747036) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 1080990361923141690) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 1130494776941264932) (lf 8120901657) (lf 8120901657)) (lf 3195163)) (node (node (lf 120407060603027) (lf 100062672109612) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550622) (lf 1117009263874195540) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958062288) (lf 134704671424600) (lf 123709958062288) (lf 123709958062288)) (lf 3375461))) (node (node (node (lf 4630683653) (lf 918839882200645643) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8412580087702768582708) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1130507969201946632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454063665) (lf 666609717644263436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837191354318986) (lf 9150503878454858579992) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12819226791) (lf 9150611981338590085174) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1130494776001740822) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 936839988938145830) (lf 2007277) (lf 2007277))) (node (node (lf 84022336846697872777953286) (lf 1116978477548388380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 9150539929242110165056) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066907) (lf 137999715991588) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 120956816408716) (lf 105558888153132) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033730115) (lf 116556689129556) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1103492972534120516) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473))) (node (node (node (lf 13745036271621) (lf 119856096591962) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416508041) (lf 1008905279020646452) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323533) (lf 1130485979237498892) (lf 130306155323533) (lf 130306155323533)) (node (lf 1666396739890462770) (lf 972858889278324756) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940553) (lf 9150593950447406153752) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607919) (lf 1080969471201902650) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 1130493676758532122) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 936856486981271620) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 85770363387932) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184537) (lf 8855446067257749012544) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (lf 3244351)) (node (node (lf 14966579355) (lf 123151745466412) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1117024657037197398) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577847527) (lf 1103512764549021776) (lf 16577847527) (lf 16577847527)) (lf 3219847))) (node (node (node (lf 42334217805837) (lf 1008889885857513496) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 1080962875072053300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1103496267310956556) (lf 14027448523) (lf 14027448523)) (node (lf 9224480056518695862450) (lf 101165136936982) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 85767678689308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 7114244154) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 137999849668640) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260685) (lf 909831585313407038) (lf 3260685) (lf 3260685))) (node (node (lf 828746454143238280) (lf 98959939239980) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 368669) (lf 1117004865827684428) (lf 368669) (lf 368669)) (node (lf 1008928926708908190) (lf 1103489672657010736) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391829)) (node (node (lf 2885984291) (lf 1080990361923141676) (lf 2885984291) (lf 2885984291)) (node (lf 1884366) (lf 8855473106447699329120) (lf 1884366) (lf 1884366)) (node (lf 1630363545429098570) (lf 7969669054559328321544) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98959536521227))))) (node (node (node (node (node (lf 286727) (lf 105557411594247) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 8456585260) (lf 15235063971) (lf 15235063971)) (node (lf 7047159877) (lf 9150621013826612281444) (lf 7047159877) (lf 7047159877)) (node (lf 15906676941) (lf 855785093397463048) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 810731499703140376) (lf 112710479093893) (lf 112710479093893)) (node (lf 95668988559498) (lf 981884780365168694) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966972619) (lf 137998105378828) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 882790193923620890) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 1080949679992438812) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1080983764853276730) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 134703328296992) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 1071961172301643838) (lf 3260687) (lf 3260687))) (node (node (lf 972878684850651272) (lf 1008905279020367916) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 69823350956087) (lf 8855464088253328293964) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 1103500667773452336) (lf 53332689952801) (lf 53332689952801)) (lf 3490135))) (node (node (node (lf 1597603) (lf 105562444922938) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 1008905279020417076) (lf 12148056227) (lf 12148056227)) (node (lf 58829979607107) (lf 1130488177992351752) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 1080947480969297944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 1103489670777962516) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161192) (lf 828755801064947750) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108525670533) (lf 8855256896282189807644) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 1117024657037197370) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 138001058660388) (lf 136354476007636) (lf 136354476007636)) (lf 3178785)) (node (node (lf 981871590588432522) (lf 5771837484) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362592305) (lf 9150593983432754987092) (lf 4362592305) (lf 4362592305)) (node (lf 7181492323) (lf 138004682702958) (lf 7181492323) (lf 7181492323)) (lf 3408231))) (node (node (node (lf 13221568645) (lf 105561572507655) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 864790092957876276) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104516) (lf 1103496267042521096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507191877809) (lf 882782497342226444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 8855392002071987912728) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 9150666024534118629430) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1103489670912180246) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 7231979454286396899370) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 100615582834835) (lf 8486367050803601473564) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 1035933474257289280) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 138001058676774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260715)) (node (node (lf 2214846487) (lf 1080969471201902636) (lf 2214846487) (lf 2214846487)) (node (lf 1663171) (lf 1026943867054456918) (lf 1663171) (lf 1663171)) (node (lf 1099008066820260004) (lf 1130525565414785092) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359091))) (node (node (node (lf 83572548509828) (lf 702645108646051864) (lf 83572548509828) (lf 83572548509828)) (node (lf 101166882275492) (lf 981883681927544884) (lf 101166882275492) (lf 101166882275492)) (node (lf 8707800064226900869260) (lf 1103472078054785036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 1026904286380720152) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880016) (lf 981896874993221690) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 111063023288394) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 8486511165991677591580) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959775259) (lf 1026926276613275712) (lf 3959775259) (lf 3959775259)) (node (lf 52232909938767) (lf 1130507971483648042) (lf 52232909938767) (lf 52232909938767)) (lf 3162443)) (node (node (lf 35736342732825) (lf 1117012562409111596) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311429) (lf 1008926171754922074) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 1130534362850115672) (lf 66527500755045) (lf 66527500755045)) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 9329000492) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 819754092120686644) (lf 12013887651) (lf 12013887651)) (node (lf 5973352457) (lf 1117018060370149476) (lf 5973352457) (lf 5973352457)) (node (lf 69826572574827) (lf 999900281473581064) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918820095555379338) (lf 8264952076524132401176) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3020251173) (lf 100062672142390) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 134700106776596) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 101165405372442) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 7084360458003596869660) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 123153758814266) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 134704670638112) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227925) (lf 972891875701358672) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 1080962874132037676) (lf 50031738707987) (lf 50031738707987)) (node (lf 96111964126363120197550110) (lf 1117004865827848268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212121) (lf 138000521297968) (lf 123710025212121) (lf 123710025212121)) (lf 3211615))) (node (node (node (lf 1409359877) (lf 123154631229498) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 1080962874132086836) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 1130494775062216712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 828743704692031500) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695889) (lf 864774697110732824) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 8855392018564662329398) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 1130525562193559572) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905708437688) (lf 882806693175001126) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7822122132367603810436) (lf 954848888547131420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 918839882871832640) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007576) (lf 1130514568150859812) (lf 136354476007576) (lf 136354476007576)) (lf 3326241)) (node (node (lf 2214830107) (lf 126450682773548) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1130517868430622782) (lf 15369789603) (lf 15369789603)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 1117004867103031372) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 954862082821095476) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082885) (lf 1130525561388253192) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367919390896) (lf 1071957875780075532) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288604689) (lf 1008889885857857560) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 954868679756480570) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1103503964563554326) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 855777394668585002) (lf 3162371) (lf 3162371))) (node (node (lf 100065759912082) (lf 9150503880653881835548) (lf 100065759912082) (lf 100065759912082)) (node (lf 12953526453) (lf 105561572687936) (lf 12953526453) (lf 12953526453)) (node (lf 14832853149) (lf 1130514568285077542) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 4228112411) (lf 112158642372652) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1080989262411497558) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130517869235929162) (lf 1892455) (lf 1892455)) (lf 3408249))) (node (node (node (lf 352267) (lf 9150287705672744402968) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 1008905281033994292) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695823) (lf 1130496974353940492) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 101165136347158) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 9150666008041444212760) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 1117004865827602490) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130517866014703642) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 118759604682840) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462601) (lf 9150611967044938924060) (lf 101715094462601) (lf 101715094462601)) (node (lf 483373) (lf 1080969471202246720) (lf 483373) (lf 483373)) (node (lf 105784551419033653416149022) (lf 1130525563669954602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391821)) (node (node (lf 53330676293657) (lf 123153758814252) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026932878448541828) (lf 1035947769519194202) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8121032807) (lf 134706147213416) (lf 8121032807) (lf 8121032807)) (lf 83572212318232)))) (node (node (node (node (lf 1204357) (lf 819754091852234759) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 819754095341912116) (lf 55528357404707) (lf 55528357404707)) (node (lf 1477237858288402440) (lf 1117019159881777254) (lf 1477237858288402440) (lf 1477237858288402440)) (node (lf 62129856897103) (lf 909801898499457032) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 253969) (lf 9150395792063801491480) (lf 253969) (lf 253969)) (node (lf 3288702989) (lf 7822284278442500816950) (lf 3288702989) (lf 3288702989)) (node (lf 6510223437) (lf 1130494775867523092) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 122058139484192) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 8264952078723155656732) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1117018059967332410) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967257) (lf 16442523680) (lf 8120967257) (lf 8120967257)) (lf 3277079)) (node (node (lf 85232590957989897410068490) (lf 864791188308672556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 1026937269984608340) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 138002266783818) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 136348770959418) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7822284277342989189172) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 1130500272620437512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856913489) (lf 7674512144379207122956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1433759) (lf 864774698452910104) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8265123229802647207990) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 1130488178931875862) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056411) (lf 999900283486847014) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957885309060) (lf 1026906483658801180) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 954868679890862144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 1103503965503078436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 86322065875085) (lf 8456192044) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567408) (lf 1035944470984310868) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 134702925938750) (lf 57731139018789) (lf 57731139018789)) (lf 3285391))) (node (node (node (lf 188423) (lf 119853881704455) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 8855392017465150701620) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323589) (lf 1130534357481406472) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7969669061156398088212) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 8265123213309972791320) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 1026926274868150330) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1531270608053633044) (lf 1130534358420930582) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 972881985465417790) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 1035913683047989276) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 8855419045659984740416) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1130525563401519142) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 6375858207) (lf 1080980466318344236) (lf 6375858207) (lf 6375858207)) (node (lf 6778626117) (lf 1080990361923141718) (lf 6778626117) (lf 6778626117)) (node (lf 13208400238713586335782) (lf 1130534361910591562) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3506553))) (node (node (node (lf 1400971) (lf 954846689523761176) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 8855473082258443518004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 855785094336987158) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 864776894657429532) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 116556688949306) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1130534358689366042) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 7674728344649111994430) (lf 3178765) (lf 3178765))) (node (node (lf 119307280490633) (lf 1080949680932519964) (lf 119307280490633) (lf 119307280490633)) (node (lf 532509) (lf 954875276960628812) (lf 532509) (lf 532509)) (node (lf 123160269373646) (lf 138001058758704) (lf 123160269373646) (lf 123160269373646)) (lf 3178833)) (node (node (lf 87046201075363972919787536) (lf 1117018059967332396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1687746) (lf 1080983765792981082) (lf 1687746) (lf 1687746)) (node (lf 8121098345) (lf 7453151213295266594824) (lf 8121098345) (lf 8121098345)) (lf 981870490002604060)))) (node (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 918833285130829876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 1103458883646619656) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324303) (lf 1071931485487693832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647175) (lf 819738703521300504) (lf 647175) (lf 647175)) (node (lf 4228259887) (lf 8412580088802280210486) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 1130500273425743892) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781943) (lf 972878685588357156) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516071190661) (lf 819740897981153308) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 126452293746746) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 1103475378200330276) (lf 136904298930389) (lf 136904298930389)) (lf 3244315)) (node (node (lf 711654513434574986) (lf 100064014286892) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935485086) (lf 116556688965716) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709823844560) (lf 138003206307928) (lf 123709823844560) (lf 123709823844560)) (lf 3391845))) (node (node (node (lf 4630814725) (lf 105562445103168) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 8486367063997741006900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 1103489669972656136) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138960) (lf 8781316788803793485836) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1187857) (lf 954846689658306584) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1026920779055136822) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 909828291207708714) (lf 2007261) (lf 2007261))) (node (node (lf 84023517438318590189256710) (lf 85770363158556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 954868682575216704) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326247)) (node (node (lf 990878240020267148) (lf 1008911876090232876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 9150666041026793046100) (lf 1614019) (lf 1614019)) (node (lf 1603338648727093284) (lf 1130514570298343492) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 1117015862219309152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 1026919677798563892) (lf 12416589989) (lf 12416589989)) (node (lf 121509793800333) (lf 1103466580496564236) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023669) (lf 828753600833699860) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 1008889887871205400) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1116998268757737530) (lf 12953460881) (lf 12953460881)) (node (lf 121510330671253) (lf 1130494776270176282) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 972885284000301124) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233367) (lf 981870487788011548) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622809) (lf 9150593972437638709312) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 1103478677137915946) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 12819095703) (lf 125351037157420) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 136347898544214) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 1130534362313244752) (lf 16040911015) (lf 16040911015)) (lf 3416479))) (node (node (node (lf 80999653353768227677749252) (lf 1026904284635430936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95668988559498) (lf 864791188308705334) (lf 95668988559498) (lf 95668988559498)) (node (lf 1712335) (lf 1130517865075179532) (lf 1712335) (lf 1712335)) (node (lf 2040053) (lf 1071957876451164182) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 981870486713892892) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 8456421434) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 138000118136864) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 7969930293024530235454) (lf 3293453) (lf 3293453))) (node (node (lf 972861642219094152) (lf 864790088797028396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 981896877409255500) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 1130511270421233712) (lf 123160269275294) (lf 123160269275294)) (lf 3473749)) (node (node (lf 2886000675) (lf 1117019159478976556) (lf 2886000675) (lf 2886000675)) (node (lf 15436726466) (lf 9150666047623862812768) (lf 15436726466) (lf 15436726466)) (node (lf 1630363545429098538) (lf 101164196823048) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 98965375057964))))))
set_option maxRecDepth 524288 in
private def p32204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb479287cd0fc61f1a7d1c6b703c6076c6f68cf70a6a3e0a7c7c9e31aea27747c783af1b4d3e3e1d289e31aea26dc503827510263e840378d911f1e078c6f68d1b1f0a033c7cb4f8f87463e361a183b893c701dc7d149dd9f4a0e944ee8fad1f4201bc4f18ded1f1e02b405980bb05320af41598d5d1b2201647c64f8f80de0e8c1898323065e357402c81ff054608ec39c86d90e0a0ee47d082df1a363e3c05e846f0902029c0688dde9f1f346c35d807300ea32240de8cf7035a1fc24f1c06f1f4a0e944ee8fad1f423e144f183a306260cbc6ae805903fe0a8c11d87390db21c1405380bf1a36030c0688c891bbe01cc7cd80bd19ee11f429a8dd693c73e1435b80b301760a6415e82b31f3635746c88cf700b23e5c29a8f8f018a278c6eb4fb588a610e27d2cfa513b9278e21c8ddf08a632224eecfad0d6e27746f68fb5073e02ec2c041438286038c07489e29f6b335c02b8fad1f420e947da80ad016602ec14c82b3057236446ba806f1f193ed67d68fb693bb335c02b8fad1f421adc2b489dd00e214d467b8075034e3e8c0718d7502860e947da8fb787460d0c6d34fb580ea3e8405680bb05323ece1598f8d1b21050e02b839b073e0c4c14c82bd028635747d8c71903fe08ec7d7c6df0e7927762b085690aba3eb435d86b71bae01e47d18d7513ba269c1b38cf7034e009421e847d0b353eb635d86b7015602c405c81e303b637b467b8d1b0ad2158429a8f891bae10e447e89dd037a114c2cd4fab8fca1eb63ef87ac9f531cf47d3c0a70dbe1c227d2c6e307353e6e35b8f9a9f470ae41414fa19a363e7e0e186b7038a071c67b8cd71f3b01d47cd4f9983fe08ea7c5c5811bd91ba6374839b1ede3e2c05980b701760a6415e82b3057235746c88d7500b201bc7cc8f9d19ee071468d4f9d8d6e069c0798d1b038e335a7cdc0f3034d3e661d28f8d9f1a346a7cbc2cf1f2b029c7c9c74b1f231f6c3804f8f8d6e034c167874b0da21c0405384711f053e3635b80cf059e1d2c3a886d10db61c0439680a71f0a37b42be858303ea06a47c481a319ed3e2e3748f6f0d721adc3388661074602c405c81c303c6077c0ed82831bda335c67b8d7500ae03a447f8dd7087a0f042e248ff99ee346c7c48f8500da1aec35b853513ca26a413a88ff032606f40dd871d0e42012404686d50db610fc381876b0852029c1de80d11b9a11646ef4f89835206ac0d68cb519123e1e02480889f0b1adc23b8f839eaa375a7b7c0ab0fd302b41d146e98dd219a4330834b0d5d1f0e3f486410dcb1b943e14f2387720e7a4fcc6890d923c7c35246e98d7219c433085c513f237c435c85ef0bee1ba432589eb13f91ba633886690dd23cea4fcc6710cc21ae44fc85c48dd31ba42f149f993d627fc6f886b90bda282479d864a93d719c4334824d0bc5278e3c28cf6901b08bc5c647858d6e1bae03a81a68dc3122c2c046cd8d123c8a1cec37f13f21b841ce89f70d121b243f086eb0f9a1b34374c3211b4d1b8e1918da68d9b27e434486710cd21a9c2f185ef13e10e7637486b713c627e41bf839d0d9a1f843f386eb0dc61dec3c2880d09ea149428f89df10fe275468d8693097e13bc0ab84d4901b3dbc370439d8d6e278c1ce89f88dd31adc4f189f913d615846f681e30dd202ec2be439d8ad2277a1cdc39d016e0e6a370c80d135a3e0c15e86710cd21b842f189f09f070a0c1d18d7503b60d9c67b46e193361adc4f189f906fe1a5436487e50dc21f244d682ef13e6169c32e84bf13bd3e06160863301720e7a7bfc6b9072a0b847b3c64d0ca6120c31947598a2e12742fb84b68dd3078c7b383a2841b1ba43ac420b8416083433e4f7d8cfe0d6c3574f7786e22402373c6e70fad3dd67bb87e09ecf0dfc4f5855d1eea27dc4fc86891ef21f8437587cd1ecd3dee042846c9ef31a2436547558fbe1d527b9c6851ee53dde37587cd0d513dd67b883478d3a19fc1a386ae9ee70bcc1854f6f9ede3dc64e0836b13593dbe34e867f068e1ac27b6c67f0d5d1ab633f86ac9ed71a243544205840a00a23abc7e30ead3da62c4877d0fbe1e527b3c5170d513d9609d83188f071f8c3c14f63876e0b7617282dd01793d8633886631e591ef615b82808f2f1f843f187bc896f1a942c487d10fa61e5a257c4af015e12da7afc6810b8a1b042704f5d8976134a7adc017004a0fb27acc07704063d5e15c82809eab01e424283c708792e36342834f06112e0e5c18f550bca17c45c64f559722179c5c54b8397122e1c2f58b829ea70b4c7a8c7351e9f1f6c3a54579891607842bc4f4d8f6e1c5a103c0b50051081610282070cf93d2e24283f69e93192c32982b51e8f123c05e46b38d361aca7a2c471093d3d0e2a9846c8d6b19fc35a4f418b221b0a79fcc450a6a313a79ec685045e173279dc47f0af70efc1fc45778af602e42bb4f3988fe12d279bc47f07f13cd606e80669e6711fc1fb4f31846608ac0144f2f8ce61994796c55b0d8509fe104827e9e571a9c2dd8f298f9e1e7e3ef879e8a77108429d4f278bbe3c4a792c5a30cb93c8e3538f218d923c7e3e68f1d8fc61f825e4c68d0a121aa25d2cf1d174a13ec5e44f1d8a0214345cd4f1b8d1e1aa278cc4c7099200a278bc6110c26029a78ac2cb0c893c4e10482b704a12d0e282851716853c465a684ff16bd2e0624c849d1701) (ReplayFast.packedGroup 6 0x1b405387050db21ce46c785d1047a07e40ff82871ac13e6e04f8073000e350c0a18fff1f363fe2800c2b91f593ffe036806f19c635847fec78505723fee01182869ff33fd41558059014e1c1436c87391fee0c4c1d182b91ac207fc7fd4ff780b208ec7cc81f91eae35827cdc0731f35027e0a18ff5000e350c155805918e6278c0358d61013e3fdc7fe8ff9014e0e8c0598f9b9a0207140e38ce31f3633027fec1ff0556016438286d90e723fee11e85d11b1d3fde7fb8c72813f001c6a189e31ac207fc63981431fea0aac02c831304761ce436c8705013e3fe603581c31ff1027e6a189e31ac207fc1558059062608ec39c86d90e0a31cc0358ff5013e3fe60538ff7818634027fac6b708f23f3e7aa8d80813f027c7e38ce3038a34027e3c0751f35282e35b8580813f33040e38d00800f0af400381c31f5902564fe809f1405001e0a18fcf012a001a04fc61b1415001e15e800707720e6c1cf832f03c635dc153806f18ea0a340628da1198611ec02b80a70e021b443a582d30c723692003c2a700de278c15e8255064209741cd83a3074a078c0ef809f1f8e001c6328c5d18d23e446104fc79a02349461b8f911981001e037828d018a001a04fc6b7013e11e47aa8fc69f9f278c15e81431ac60c847e783a29fe71c5409e4ff19eaa33b27f7c0e91fbd3fb602f800302790b5616a80a69fd701fc1678fe98df23f763ee874c9fa701e423e80bc812b025412a8095057a01cc13f81431fba070c0f181df03b60ee41cd831304ae330c7e98d769fcf3f8c0534fd39f723f4a7efcfdf014d3f963e5871496d72dcc5b7861b16d53f8e38a8fe18f961c127e9cc3b00ae0a840658d0319ca3f4c0ae80e91fbf1c1c7a6813c9fbb0af479142d58e120b5436fc6df0ea53f6e0e681d119a1001e15086b7059e3e5c3a5800700ae1b4465f87411eaa09e47ecc5fb19913ee6036806f19c1025615e80951f713f5e69382891ac53f563b4842a9fa31f6c3884095857a01cc13f81430156070c0f181df03b63f3c03782a7012a349465d8cdd19f634e4067847b1fa227a40ae8d2704ba30b27e8c073035206ac0448049192902560a182bd00e609fc7e782a700de077c0f181c3012a34046608d8b08f63e447e88c3693d3015c4f44fd184ba35da7c8c057006203240ae89e580be029c7c886ec812b050c15e807304fe3f3c0fe82a700de076c0ef81e3038602e435b8289012a2794190839b074a0b3c3a58f550da21d0413c85fb1992015c7e349e59fa2025603986b7012a033c06989e51a1a3ed46854fd1854e01bc7e8874b0da21c047e9ccc31b42015c23d80a69fa30a9c03986b705a618ec6618d9b00ae27947da8d969f9f076c0ef81e3038635846708cbf1ade33fc150806d00ae11ec06780a70e021b443a58d6305420c841cd83a505ae3f3631c8d729f971edc39049e5854e01bc35b84790bf6279413c87430daa1c0c05380cf19b614d468a4fc981563c8a7e3c2a700de36046978d0b1ba20a24067847b1f2d3f160fe806f08b2114c6e68dd7007e0ef40094fc3875e0c841cd4fc19ea20b3a7dfc29d00b2029c7cb8705074a1b641cd8739062608ea7dec3a506260e6a7ddc2bd1f730e8c1cf832107713ede0e6813c9f671f6c39a4fad87463e341cf4fa58fba1c727d1c203050d3e8638e87dd0e05050e0a18da69f1f1c9c0f949e781d2015c4f347f9819e3e3a3fac6bb00e601d40de87f904e61fd27cfc39f017a0e942378f8f83e23e260538f910e4d3c9635b8f1f80ea068a506cf89035a01cc64449dd873621ee1d182b30771050e4f18d751a36050c6c883af07360c4c191832119ae357402b81ff0546097c132823b1a7e315c39a80310192057440ac6d10dda017a0a1c9e31aea050c1448d3f051a32240258073053621ec35b8d1b1f3e098c62b89dd035202240558f6f03460c4c191832119ee335c6ae80e903fe20524eec055019e3e7c14d806f13ba078c0ef81db1bda335c67b8f8502ba27a607480a713cf1c0438187050da21b5436c87270e3a1c540f981930abe04fa4eec29b00de0e8c1cf832306420e9466b8d5d02ba07fc36d48ff83b61e1243dc14313c635d403780ad016602dc14c82bd056635746c881ff05120a3469f8c89009602240d4887b07360e9468d88ff04c6315a47fc6db02aa058c0ae8cb519ae03ac0a546db819e3e7c02c81f10e4e1cac39686d10db21b6c38087350de21d44053823d00be0b5c2e784950066377c79d8dcc90f7278c6ba8143056636441448d3f057a35740ff829906260c8c66b826318ae346c02c823b0e6a1b4437680cb1f3e20540ae800300bd205602c815d027a204e11d88098e2e1edc39d470d827a017c371c7110fb61bb21cec72905db1f74386414385da20241ce839b0dc61adc17689e910120e741cf82bd07363e844f18d750cea19a41bf8cd7066e050c1a583490d26279c43d86c91e3e2f22404c6b7101620247d089e31aea02ac0f181df03b637b466b8cf701d223fc7c1439d874a278c6ba86b705da26a44f28275101620247d0806f073a3eda374c43f08510bb67d089e31aea01bc4ee8813102a26dc50382751f460bb41d28f8f073b02b405d8fb285db0e6c37189e31aea27747d1839f057a0e6c50389b71f421ba41ce86750cd2335c19b814306960cfc1a484bf141a264c442868d1792)) (q (ReplayFast.packedGroup 6 0xb1404950439a16071c664502fa05e32dc0e28cb8a06f070c67f81c5038e33847e38cbe98d340dc6348c6ea0831adc7aa8d68a07f029c4308f98a07b1f2c39c503b997e326c619903982b204f281bc295051a348281ac72b1ffb1f2c37848ed80b223b2034c06900da01bc66f8d4103b63ff2807c5fb1a9d40160ae81f098231adc23c82cc85a3038c0748c108127001c35b82d101260b367aa8d4e81270b3400380932005025606980a681270b4416681430126001c35c86710cd2404c04a82630c9a178c8118cc9188a375431c85d111d60574685409585a2024c00381430d7219c4334864d0bc602546978d3d206a18e42e88d21200a403a81ac0790d6e0ae41438027087a02e4819c39f20530d0c1d140958d6e3d546ea90290c720252818c0d50f6940a614489e31ad1304647f8cde8db302e41d146d1819e032c61442d18126001c0a182d10da217ec36c80cf18211b660a186d10bf640a4168847900e2024c00386d9038e3042813cb6916d618545b8501386b20d241cd4c118d7219c4334864d0bc6304468c46d983fe0a2c7df46d1a052409c1688059028611e403880930542278c8098cff038e029c38286d90e721b4461982631ae634842e881fb04791b4602c81c7014e1c1436c87390e021b44376815d00be00146b985d10479404e4f19012a05f071c0e68cdaa0530b440a182cd0126001c81489e3197d40a62fd9028a05b1d0c815cfdd05a540a635c86710cd219342f18cd5182318e42e88c10a04f001c166900298d30a2463442d1800e0b446a348ed805e017a168c00719fa050c0038093059a278c6a085fb197a015c23c807105421ae406781c7014e1c04368874b0c9a356c31c8f9505ae0a241d28d1d0736098c1a48c2f02ba23b2166c9e3000e0b4416690231a9d40963ee86f89f2b3e5416950238d6e3d52166c143059a0b4435b85d11eaa375242bc3131f310b460ef8fc7059a001c0a182d119be174467a42d18286215c0ef82cd000e0b442fd9023202a355a811c5cf0d721adc29a8bf30c2a2fc4327902188fe0ff280fc0cf19f90b460a1885703be3f1c7dc82cd01260a2c168501d9e3a1e7236ad0151bb10b460ff80590bf60a8413c87410e861b4436a874b0e6e3e64189839b074a0b4430a8a0686cf0d9c582485783be3f1c7dc82cd0286024c15080070d6e350467080591eaa40548098d691ade11e40e88535014e1c0438187050da21b5436c874b0e3a1da439c8857203a08ec189839b074a0b5c30a860d17e5407635b8f551ad211e435c800d002207ec0c9842f085234840d4860d0c3601f45fb885d18de193c80dc0d9202f012c044485780b211e415080a70e061b543b487010da21d2c7df82d30022183421742cd83be3f1c0a180930542001c35b8f55202a0b344f18d411ade33846b4847b00e2404c02c81df202a35bc0e88857014e3e5c38283a50db20e6c39c83130481404e0678cfe90af077c80a8d6f0a6a074403880591f8e215c05380bf019603146198c6f1fab3ed4803485780e2016438187050daa1b6438e87690e72090411e8313001a00447b783a3032610a405981a9087e01f40478c6e859b077c80a8fc70286024c1508007059a215c2fd901119be3f546ab501180de01640ff809f04f21cdc7f0c7dd0e853f560a180070126077c16688570bf61adc33886690a6a178c5f5485780de077c80a86b71eaa3f1c6768d4f1ba207440ff847b20251ed60208066859b01bc80a86b71eaa3f1c1508289051a1ed431d8639059a215c6768d4f1ba2074402c809f08f63ea2430cfe10e71215e35b84790bf621847ea8059202e215a7eac4790bf621840378fd50db21ce404f8d5a9fab1c1405381d10396336a430c06f190634e46ab8dd900e6012c02c80d9011a027c21f84590e6e371c36a83bd1fa91ed680a8fc70542404423c85fb0c421ed436c873910c2355c80cc059013d218635c864d0d6e21845f8809f202f14d466f501180de405435b8f551f8e0a846768d4f1ba2016404f847b03a21ce436c8705014e034c8088dcea02b122c50550118d6e3d547e38ced054211fc5058dd108f6074480880a6a00b401460850139f7e40460678d0aa01f27ec500900d8c1e0252805c7010fb61bda804c0c5052a0b4a803c07300820222800cb1f0c1e2c6a7dac6bb1f36019c0b481ba9f371aec0208043037d363e23e8fb498071c1405349dd83f20a1a04fc1ff0479024e00381431a86027c7cd8093017e363c0ef90011ac2401c60189dd1b0a3fde0688d0093bb01040ef8fc719c601cc4ee87370daa40246c58481141527760ef82ab1fee0c4c4ee500980e63fd43b4847f1f6a36042fd8535085a10fc0464fb580e61adc7da4d8f9f36363c803cc371ff303246804d8f800e050c04f8ff920023e6c05f8d77180701046a18d6103fe01cc7fa82ab00b21ae433886690cc2098c32685e31b1e34942e385d1011a08f439c86d90f6a300c6c2863713fa1884802c2731639300e22c84531afe36042db85fb18053fe66608f9b017e024c04f8143000e350c15586710cd2076c6718d0101d203440648d85186e400c13185e31b1e17447fc50038cea19a419b8fff87720e6a7fcc04100e6016469281fb047a1cdc36a86d31e6e0eec009803f011a11646bf4f9b813e01cc0a18ff5000e350c15580591f3602dc0e181db19c6) (ReplayFast.packedGroup 6 0x1d1e3db8746a0a31e140768fc720a2322c838c163197141ae3c986fea02f01cc06b90168f7b08243de47498e92004c834c7930db941867e380b903ba18bc66886c519ad416600b8041038206927c4cf8903e9413e3db87069a23344465c8167184934460b0815f185133366668d1102ba3132815c16b07693dfe323862e8dcf1b9c3c04a07875e0e6a4fdc6890d4d1e263ef87888fa31f4c3e8499d8e12029a440cce71f8e3312407cfc719c91df63c3879b0fd50b1e3ef877c83471adc1638881133a203c4fd8fc7140e35ec66280571a0a033c0e381a3016e02e40ee8db51efe359c143827f004e352421e829d1b5a01c423b8f950c6a18bc7a7cf4f1b753dfe14d8f7f1b7618cc2e790110bbe35227bfc47b1efd068e7e38a07198a34140e380571af6203c35d86b7034e068c01280ed038241946b3902b209e36ec7bf846f08f210f46d64f7f853601bc0678f7ea09f1234819c6b9017a18bc06c8652a05735ec6b3829b00de033c40786b7017610f46d69033057e352480881ff0b9e09e431487430c6a40aa819cd7b1ace0a6c03780cf1b7611e47bfcf951e9f18e46dc4d3d850e359a503cfc71a7a3dfc33a8669066a0d0c5034d3d874a281a562c3a5158a34f459247418e823d3c1674f7f876e280a503c9b1140e0e144e249fb933a22041638ce713f626c45038385138a0d0c1d949fb93f6339a501cac515b527ee83b89b0933b22041638f7f0f6a338a440c2c70cea19a44ce905b140e22047e3906903b640cc1cf833705c20934501862b20b227ea440c2c7133a22041cd8a05875e3392440c2c7140e267482d86610cd222041d782e113c6280c670904f049a1abc67a89fb0bd62812827ccdf054640442e7906091030b1c4ce8cdb20b619d4334839f03be32dc827833720260994613815d1101413e82d839f03c633cc0ef8cb7038602c466d825304b6413c13f8cdd184e050c6708fb908f60a9c7c8499da0d6339c4d886610cea19c433486b9140e0e141c489c5133a0b841a18a030666094c1268cf50b8e27ec2f289f2a0d726c433a86691f8e41ac12c833b20e241de503838913392b16562838107122dc2562cac5070a2a8a838d06b136236e41b586710cc2097c35c85c7138a0d6c1708a0313e617c4502506b9f8e26c433a8669066a281c4ce83891b253d9e2f182c9891a18ba163c6750cd20dbc59282c70592416c7b38fc720d2076c819839f066e0b841268b211636418631590589ecf0b24163836f19ca336c82d901304ca412c83b88a485930b1c1b78b250cc219d433886b90592339c672825f19ba171c589821b145a2e3419f8adb1a7b0e1c547483384a60cca164cb250cea19a47e382c9066a2a3c1da906b15b50b2633086710d72097c2e38b1306ea2b6c1ad834f05c22c8c5168d3d16410b1e1b78b250cc219d433886690d7241e48308fc720fe0b1c6bd83b715b60e1c547833b067e09545168d250b8e086c58942c7a0fe0b1c56d834f06f228b2163d07f1f8e2c9433a86690d720b2c59082c7070e2a3c19d824d04923d9a163c2c9058e41947e38833106233146b3907105120a346a48d2b18ee07fc131905d04fa30f4652874520be05643e586f100bd41fe7e38b250cea19a41d9833515b62a3c835c3871b2541866728ce306de41e46738835164a1adc83080ad016e02ec8358cdd05120a546708c61050a0aec00c8cf7011a1b14679857d20fe2c8416583b715b541fe35c84a70c9d41ae1b7907919ce338c830883504aa098c61380cb20d6337c05d8ce719c60a7c4198831164a338416181ff20fb09f43a287430f961f7439c874d1f32027c1c385cf20f70b5c31a8628a0c30a7c1b78833106a20c4592828319c20a248308cdd184e09540658cdf19ea07fc13e87450e861f2c3ee87390e9a3e6404f83870b9e174416b8cf70c6a18aa83cc9e320b63dfc6708ce52026412c83088a519b641de65b815d184d3dfe82d81db1efe40cc6bb50758d26158c36550739b2641c612a82591a560a246bd506fa04636b2836cdad08f236ea832c07520c941ae1018284a0d3416c833c1db074541961428283004602dc3c2506383f20a1269ec21b0be234f2830c26504c6338c1448cdc9f8f07647e3505d80ea1adc82e505f80ea1adc016802f18ee329482ec0ed036e069282dc2c10566024a82cc61502853dfe0ed8fc70cea19a41628093058240cc1d1839f1efe0cda828c15d02b232423f0c7e30fc23de27ffcce10bf633b279fcf3f184d3c8e329862e8f6b1ed41628fff0f6a41441628093058219d4334833703be3c8a82bc4830179415614d829d1a81414e247857ca0a30b1404983b9209d3dfe1268f7f0c55413e1cd824d1f011ed64f182c50f6a024c160904b206602e40e181db03c618cc3178fb90c6a177c35b8cbd1a8233f46ab80570536033c7aa8f9508ee353a826c4770599412e0ef83230745412606a9006a08f03b447f4f87815602c47c35045a08a411c62d81ab18c1411e0d981ad191941166488cdb036231923dad0130f693efe0678c648f6b412482390450582278c8198fbf0156031406787b518c9325664a815719754126823904513c61b447dfc2c1053a016481980b903c618bc31a81db1f723efc7ca904108ee35ba7dfc2c1053a01640ff8fbf08de18cc31785cf0c6a3d4c04f5047a08a0b040e19032a08b))) (q (q (ReplayFast.packedGroup 6 0x15435b8cdf00da03a484787170e2a1edc3e587070e3e06440c982cd00da070c33a86690a6a355c0f1833b1a922b141c18425014d08de0ee823708f642646ab447b817202dc84a88490e1a11ec37c470d80de01c482046f9a12a3e1486181db0386015437c8d6719fe03240ae8fe7014e1c1438687cb00063fca7f3d095017202dc15688251ae91c36861909519fe057406488148df3430c0ed8fc7038602c402a86b7217e1be4838815d1a0634148758c91054a00b407680a7034a1c040d487db0dee01fc14690e08df342fc7c290c303b6070c02a86f90006417c09e82a51fcd1be685f8f852186070c05880550d6e1be40d280e30e1942fe02d80c90da2030486f8d008df3016c37c90bf03b61be487781c321e301544f250ef854a0a6c6bd46f983b6070c05c80b700aa1be486f8815014e43b615282a7104a36ea40ac055102943ae632905d1921437e0c481a3017202dc06480cd1a1a31946c790df1a151be60d481890346070c02a80c10df209c44f246f98182076c0e180b900aa01fc37c87dd0e06029c15282a71b763e462ef83fc909342547c290c303ba076c0e180551b6a34546b780c900de0a947c880a70e021c143ed87cb0e4e1c5442483ab1b4209646c54f9183ba1adc8734f85a18608dc0ee81db03861adc7c28d571b6a345484a8d6f1b4201bc15282551a723e44873d0e721d33d546e850e7817202dc23c88251bd943962fd8dd09f0b08dc7c29099a13241946a05099846e435482690c319fa05740ed8d492132070c02a806f054a279286ac02d005e31ac82e8c96a09b1adc8264f85817202dc86a847b88f620947c250e3855a35d2870c2591a01437e2fd8f7f1a35437635c85df0c99435e1d582d6a1ab1adc86a90d721ba09547aa8d96a1bb1adc7aa8d2ea1af076c86a906f212a435c82050db9eaa36b286bc06f21aa430c0e186b7054a3e4486350d5a12a430c0c481a303b6070c03890d50bf6359c67f82ad1ac60954690cf911a41435618990d521ae177c86ccd3f04aa369a86bc0b9016e094431982011a7d435603890952186076c0e180b9016e20946dd8d1b1aea0a947c850c3846e06240d18fc7197a425465f9023199217ec66b9081817202dc412c5df0c6508de0ee81db1f8e070c05b8055104a08dc65c8cc519a2032415490c12186029c38287cb0e72277605b80b11f3208ec4ee8cbe846f016c11b9081217f03243688d00a10320940ee8fc70386015485f82a9219641c40ae8c911a2a4174632806b21a61cf43c99080a1a702dc0588f99047643464ee8cfea19701547f687930e7a08ec00680050e1908de41281dd038602dc0588055217e0aa486582371a2a05747f687930e7a3e6411d90cf93ba35ba7f6c0550dea1c647f650cba17e0aa441281c3016e015406480c118ca41748508c9119fe05640728f99101204f211bd0bf055220940e180b9016e015411b87b70e0e1cec11d82410016173c0538633218b11ec7c24237a17e20947e381db0cea19a411b833b0312068c86590c5219e4342430c861048143465499065133e09cc67f50cf817202dc3628d1b0c5e191c866cd1908223432865c72d0e2e42fc4128fc703b619d43348237067602e405b86b7157243243628a9b10920b843178d1aa17f20947e381db0cea19a411b833b03ba070c05880550d6e417c6828db50192057402f86ed0de21bcc3ed87cb0f6e1c4439590c5027a050455c80e30ac642fa864c6b715720e1454350c79eaa342a862c72d0e2e070c05880550d6e057409e814101c6157c85fc1a5035207ca85ec70719171edc3af4849838602c402a86b702ba04f40f880e3217d209685e81890346076c7e380551972331406482a919160edc85b83ab20c220941c48848a0c33f1c65c81db198a0eac0ee8cd12182070c05b80a71f2e1c043ed90650e9632fc16b82730c6a41845704c8b9f8e077466890c103b633141548cb9019206240d181c3017202dc05880550d6e430c05387010fb61bdc8628c5d005a431c8388c8b01da06940d48081087e10e48328cc9197e110c2fd8ccb1efe335a863cfc7218a317401681dd19a243040ed8cc5055232e406481c300aa02dc86189e4902b205438050c59f8e077466890c103b633141548cb90192070c02a80b72186029c38087db0dda4174645802f02c6017a861c06f00d632fc8508c5ca1831adc23b8f55199142f60ed8055062e417c68280c902ba017c37687db0e0242f415190651acd42fe0d481a4a17b076c68280c903ba36d40e180550d6e3d546d68071217711dc05350b988ee41ba85bcd7b062e330285ac2b320cd42ce07481cd00de0da418b8191211e3f9438f50b1958a2b6a857cd251ac201dc7d150ad8646281a855c0eb214942a615a8632a147428c67b50a784060a12852c1e10299428e1b48d74a14301cc141500ba016029a84fc7dd213b1c0c0534fa186d2029c7d08190a1370ad43255099819233f284bcd6106d235ea84ac0770f7931d60d481ad202e31d2142c077050941c60ac90709a2340d40f84ccd9a2233327b3c6710cd23d9a849c0c90182340467d901718c942467fe86faa11f03a409e508d83b6422e159839ea11301bc13b508786d628b2842c78501da0702841cfc70cea19a40be90470669420638480a708ee41fe8118d0aa0f3015406481c703e204f483bcfe50e55) (ReplayFast.packedGroup 6 0x8dc65b806d055203240e180550d9e1cf43c98709014e10948118cc88d9f0aa411e85d119a9161602e81e1197a277411b8cb700da078c66282a9197203240e180b9016e015435b8585047a173c3198cd71eaa332423c80a70e061f743a186cf197e0da42fd827c93bb02dc05881f903fe0a1c65f458580aa01740f081e3198a08dc65b8cbd197203242c2806d055219d4334833b038602e405b873d0e6a1e4c3ed87090e96277485b83b705ae280c31a8f170c5e335a4eec1e100ba32e40648237196e01b465e81e3198a0aa40e180550e7a1e4c38480a70e721f2c3ae8745017202dc35b86cf197e07fc1b4839104fa187c66b862f0c8e332c7aa847119911b3e05b80b10505161615481c3016e02c44ee87390f961d741c7836900d30a0c65f405d838602dc02a80690b0a1b3c02e82a9062e349c66680c121a6319439c90a10f9633fc3ae90c2999b0dfc09c823703ca070c18b82a9219604e402d86b7199a15dc2c990cc9aab1adc23c90c69a9b42f405346f1817202dc319862f0b9e18d437882409a4f08dc66d405d80ba01a46824cf18bf6359a391c29d017202dc319862f0b9e18d411e86f19ea20b5a02ec0690f9234543678585046e336c02e86f1017202dc05880551a060ebc68080cb0e46346c319862f0b9e18d416b874f0f961ce411e809f21a1279e1438cfe8e47182c04946cf80d208dc36787c90e46336a3e4c1e31a091c8e03486cf1a2a0e9402e8d048e231f7c3e4865c80bb1614034839b06260174378c2a313c633fa02ec05501d2408c685853508ee01b40e180b900b6434c39e87930e121b7438c8723014e423c0c986d100ba06a484981fb21311b3e2c28069027208dc33a866906fe0c5c19d90c9158a336c36781e48db701fc835873c8d9f0c5c15481390386015402d86cf199a423c38b87b70e76434a367c06d0386015435b8f551a1615dc21285931a1a033405387050f961ce4869458580d233f21c1c6b721920e041c38b0885a31adc54d8b5907122b4a11fc56915a101a61c19071047e16140348313140e351a034c585070641c411f81e31aae41341688069046e337c0ae80c9038602e405b8055211e41e43888717035a1f6c3db8c6b0e4e1c1c85081f7014e35042c382a71aa63dfc6ae4585a0e2078c1c1823f1aae0b440ae80c90272070c05c80b700aa1ae480180930c5e356c329858500be102c209802b005a00bc6a68d5518d6325c22c83bf09ba0fb22c2c6ed0de21f6c3e587110e5604fc4f381f6847f057406480550d9e404c11f872b0e5a1f2c3db86f10e721c1c3a8805f02ba02e405b80550b0a42bc151809f0c2f173c1fe4585805a0014000802b0192070c05c80b700aa0a7467882d7014e08f40d486350c2e18bc36d423f8d9e078c0ae80c9038601540fb81f1035208fc38887170fb61edc376874b0e0e1cec02f802b00020014016803319e2362c2c3858499e3070c05c80ab016e02c414e82d7014e08f431a8617011218bc6444585815602c46398d7f1fe6361211fc1c3019205740f881a903ee404c11f831307361b3c1dc81e3046e01546938cdd19e616144f38cf1027e038c0728c8d060f013c18381790259404e11f831307361b3c1dc815d019208dc0e180b70162015437c86ed0de21f6c3e587110e561d3c0fb81f11a4e338c14e82cf05120a0c6704d278352078c0e180e9035606b409f89e718eb320c7c38cae93cf1adc2af856320262362367c23f0626078c0ae80c9046e02e402a8a0719ca368403680e913ce349c01881fb0df21bb43ed86cf2131279e11b8ce500da057406481c300aa429c63a8d6313ce0a8c05384772046365a37cc0550df141c66d981c320e2437c0ae80c90552432a86fd071027208dc0f2838302ba337c6a480e921be41e463581a903563e1c64b50c386d20e3a838c139046e07948388cdf1a9206bc11b8cdf02ba03240e180b70162430a86fc23719be057406481c3016e02c40d690c39f0a0da485fc2831a813e16074806d1f0a064284cc01308f70eec1fb4383874a0e0c189839b08f641c618b8db29a7b02dc05881f903fe34f26d9c139046e36ca7f9c459011536ce0f280b90d6e15dc8388daf0b2636cc2048ff2a0e302e42028ff39b563f9e1df83f69f0b1adc38e87dd0e5224fe0f985830aed11ee1d2838306260e6c0ae80c9046e070c02a86bb19be352403680e907020e1c6a388ab08f606a40dd8191023a05e438f871d15ee35543e587dd0e2a1ca409f84f703e511ee11b8cdf015602c435d893f035606b40f58c9718d62c3c0248179011635542cf8459081235321c1c15d046e070c02a8383047e337c84787110fb61bb423d46f98062017a23dc0c9015602c402a805f005600b40448c6a847f0574064823703861be411f8cdd214e11ec670423f82ba032411b81c3017202dc02a81fb21963fb4155879319ee1cf411f484982ba032414e90ca8df301540ae81c3211e1c5c3db873b0e221f6c37680c9017202dc37c90cb00be0aac00280310e1a08fe11f85cf0c651c366ba90a71a7d1be60ae81c3019211ee15190ca87070e0c35d8237037a01540ae81c308f6423c38887db0dda1c5c3db873b02ba03240e180b9016e0154865805f05460aac002823f2142173c3198d7488f705740648237038602dc86582a3214233821c1c2370352057406481390386)) (q (ReplayFast.packedGroup 6 0x3ee40e180ab0162015435b80a70e061f7438e87430ed231d47aa81af1a361f246858b6f0bf610ac13d843f00fa023c6324c75846e017484a8fb90386015405387050f961c5438087db0e4e0b546b3904119fe32fc6ba906f202e34824f4c23700ba42547dc81c300aa43ec8738ca103ca01a40a182a7014e1c0438287db0f961c9c38a8c7513d233447de8d1493d331d402e909521f608dc65081e500d2050c15390e71f72070c35b85351eaa342c664815d13d131d60d48c7503521adc29a8f551a1606ac0d68f8799523e1c63d4ca180ba439c84a90fb046e3ee40e180550d6e077c87e8369054a029c65087030fba1c743a180690322003413e90f5202637b287ac23700ba42547dc81c300aa029c38487930f721c1c3db875f05aa02ac05b86610ce21ae429a8f830d8a0e441d282e704a643d431a85c70c4617a458c50e7817202dc35b8825218a439a650c1a900ba425487d81df21fa0a9411b8fb90386015405387070f6e1d7c0348ca118eb34540d581ad18e9328687e82a506d21adc29a8f830d8a0e446508f551589328635d81ab03d6079c58788ab0b3205cc0b68ca09f071adc7c150fd8d6e36d47aa85351b5943ee82085351add437e6b382a71b7524fe3e490df02ba24fa7dec15d03e23ef484750f9817202ac05886bb0d6e1ae4044808f0036013421e8462a1ef33fc0d58c9aa1eb09646d250f386fa09ea871c05d212a08dc84cc1a31ffe33da83fc5fb085d3e1611b805d212a33840e180551f0941be02e909519fe08dc67081c300aa1aec63781bd035a258c6b78f8583c232fc0ae908f1f0a0e040f849638d6e1b1429a8962a04f0a948714fcd82ba3e127a7cfc31a050b5602e80b9016e0b547a78d7b104a001a7a7c05d05aa02e405b8f4f1fea20946c84f4f80ba425416a8d61054a08dc67183691f72070c05c80b700aa1adc05387030fba1c743a18f551b0220946c88b738bf609f413d800d06fa06425b7c2a506d2003c0088197084e09f216ac06905aa01740038d0516de017484a800705aa08dc68d8cdb19fe0edc1b48adb0bf641fa5b7c05d05aa001c1d38d0485ab017405c80b7213218bc00382d516de0eac7a74b6fa132017405c80b70c5e001c1db82d516de425484082371f9a2dcc67b90bd1ae92dce11b805d212a3ee40e1805516e53f3611b805d212a3ee40e180551b762dce7cb86198c2218645b84b6f817202dc3178f4f059602e405b862f00ba425411b8b6f15b6280c851824d204d2dbe16580b9016e18bc02e909516de2b843078d75051243625b7c0b9016e18bc11b805d212a428c1398fcc85ab017405c80b7213218bc00383b7212a08dc35b82d520de2dcc5ab8add16de09cc6ba8ce11ace1b140c7818b071235bc0f08cbf20e7057483c506fa12a0eac8398d6685ab017484a80b9016e4264317800721020edc11b81c300aa41bc7dc82d516e62b745b7861f214636ea837c3ab1b7643cc23c906ea1e708dc02e90951f72070c02a8f94a1c3057484750df9b6a078466250d18512359a864c701014d431e6c78daca17b0eac1b489a0a1331ae4034864ca10343bc14f8d668b0b029c7ca87010fb61d2c86b8d67051234aa034d08100bb08dc0e180b9016e01542c2806903be3ea431786352132017466f8cfd1a92355c826806d0192029c38087db0e9642f486b8d42a17b017405c80b71f5218bc3238d5b0822354a02ed099017202dc7d486330b9e161411b80b100aa017485e8cf31a2a01b406490c9219e362c1d5872303f207fc86350cf817202dc31786b70c8e3764866cf5508e23742864c1c3014e1c143e58739016e02c44ee809f219d431e1438d6ea17b426405c80b71f5218cc2e78237038602c402a86b7217a336c0648ff121820a1c01381f9087a27740388ceca1833ee467090bf83fe27727f8c6b708ee3fc285ed099017202dc7d486330b9e18bc0e180550d6e01b485e89e7217e277423b90c6a17f032c0668d010c8e34324f3c0b7016207e40ff89e6a17b01b402e9099017202dc7d486330b9e18bc0e180b100aa1adc0648f55217a07e4006800503fe0a1c82084770a6a029c38087030e0a1c1c3ed87dd0f961edc376871d0e721e4402f8197032609041c481e90ae142f631a89dd047a11cc23b87351b9e1f6c323874b21ae36027c9c0a707563e4c16b4d3d86d22c0202ed099017202dc7d486330b9e01a40ef858500ba070c02a88811a0a34f46da806d019242e44ee5099816e01a40ef80b121320aa415190af8506359a84cc0b700d2077c0588d49054a42fa849d09305560ab46a450939aba0aa46dd507185c20eda835c47921d1404e2fd90e89fe70eac5ac46cf8d9e27727d4c0b91e2f19c43348d7f8bc60ff2693c36516113356362836907520e42562c6b7158a3412666c5fb16092b1668583690bf614d458246cf8b9e0fe2034c05d016202dc367806893bb3ea411e46cf80ba161466890c1197a277411b8cb700da070c05c80b700aa0a8c3678cd70c6618bc2e7823d0e7a1e4c38480a701960334660864719951b3e02e858519a208dc65b86b72046332429a83678bf60d9a2c2c05d03c232f44ee8237196e01b40f18cc5055232e406486750cd20cec0e180b9016e015435b858507562b141c18cc10d9e335c319862f0b9e191c11e8ccb0e7a3d543c98cc90e1211c405346cf93ba) (ReplayFast.packedGroup 6 0x362c5068d6f083e073c7ed8db520960e8c197826c883f0a6c06586330b9e01544128d5703fe027c4ee8739084a1f2c3a2827c883b0b2c6e8806d00aa37640668471083a02ec14c82b5057e0b0415d8d8b1aae36d46b781ff039e107a3e4c6290c6a0a2c7ca441d859637642468a0d1ade10743aec1c51a2915ae16b8f511f31107631985cf0596374423880cd00da01544128d57054642fa16ac3af1b410b2e16a82c121fa107416a853503a2063c03686b71eaa0aec15f82b5053202ec02a8d691b02353c06582cb0c4e375479d840b1b7d0b2e0ff86290b9e08f44ee87390ad61f2c59487450eba09dc1658390883b0b5415f82b5053202ec29a81d100da1adc20e8f5500aa373c6c08d4f019a11cc0ff841f814e277438085cf0fb618a43a5863505160b4a20ec2d50576342216ac53500ba015416a87c9090618bc31986350c8e173c506841f1b5a35a46c0839f01960a6c1d282d70e9e1f2c39c841c8f93017435d86b70d7212346d980790f9136ce246862f031e0b5429a805d0d7636b46e7839f1b660b742cd8d0b105f161c4174db38d72194a684c53520810b5629a818f00ba0b54241862f0c8e283420f8d691b02331405e807318f60a344024cc59b0235a41bf80d91a160edc650cc7b18eb0a3485e441f8d6e342216ac05d0d761adc35c82d5054a107c03c84890f9310e421e80bd07823314236441f8a6a074403680551b9e033423980a70e0a1f2c39c848d0c66173c20ec825013e353a172c15502990b5629a81d100da0b5420f904085ab35a403b87bd050e07e420e418f8316063c17282d518ea0b043e48db498eb334402e87c91b6a0e8c1cf8313074a41cc68a46d78c6a0b5a16ac18b031a01b402a86d71942124463a8299056a0b0415d82d51ace42e46bd80c1005a0a34805807e98eb3284241805d0d6e18bc63a8d0980f212ac21c4c758dae14d4172818f031601744f48c751b59328636b8ca1058243f2650c6b9194201e435b848908721aec21e83c108da017405e8cc581ae40ca650c6d70a6a0b940c7818b00ba27a46d682c118eb0e8c1cf8313074a41cc68542e585ca1f246da82c120963682562cdd900da11c45068d6f054640fa506c07705051f261b4847b1add1d262e7848d0c650b9636b90fd058201741cf904b0a6a1d2403c8489017a18bc1728fc88e9336b41608748895712ac05e4749a096365a36bc36921f611ee03b82bb0505107e03b82bb050e009c35b84890879107602a8dcf1a9e12340668473055208de31981af8b9e277202ec0b7017208dc0d780cb0182033402e8ce318c233bc6c78f7f21c50b566da8daf18ee14d486340699ade31bc6b585351b1e35a202ec1af0196032402e8d011e9e06bc06480c118ca03346868d8f1a16017484a8cff00d2346c2fd86b71a0a0b541b483bd160a342420f845915d50b560d780c9018231940668d0d1b1e342c02e909519fe01a468d85fb0196340404c82371f72341456283691a2a078465c80e905aa094c67d42d580aa00c40fe874904f906be02e80b9016e1adc0d78f55104a438a0f2ccd71b7603a41b48196835f06bc11b805d212a3ee40e180b9016e015435b81e503c607846aa806905aa3d5420e847b0e3a1f7438180a71f0e41b41b48b09160a3f3430f8d1a88f7064c0ca80e906d2331220ec0b7017201740f18d55046e42547dc81c300aa1f2465080a685ab01a40f281e103c606bc11b805d212a3ee40e180550d6e06a416a847b1eaa3e1c83680e906d22c2458281970c3e1c7c68d8f830f9606b4238841d0dae32246ef8ae71f8a436223dc1a905aa01a405b80b900ba07940f18d5503c206bc11b90951f72070c05580550d6e029c38187dd0e3a1d0c3b48a0d1eaa11ec074819706d236ca23dccc519922dbc83f42d580d202dc05c805d03ca078c6aa81e1212a1f2463a41e580ba42540f28069016e02e46aa8143054e0b547e18d6283cb01a402e82d521ce06bc11b90951f72070c02a80a703ca3f0c0a18fbd0d6e3d5411b805d212a3ee40e18055014e1c0c3ee8769035e11ec83f8d9688f702e423d4fbd80ba3e1684a8d6283cb1c1c3db87910e061f743b4871d1f72070c05c80ab0d6e07947c281950326003c7de83691b763d5483f8dac9f7b1c1c3db87910e061f743b48d67208233fc6b78d7508521b1421f85710b06161c2588d6a9f0b070c05580b10d6e06a47c28a0d1f7a34147aa81ab035a36b46528c770bf60124216843f01153ef635b836916122c147aa86c521c928365068d1a9f0b1adc6b38cff21ee35bc6ba86c50ae207ac0f48b5920562362385c70b014d34861b485fb21e527a66688535199124fe6f685351f0506be02e81c3017202dc35b89e903c607840d78d55127e3e147aa882520da0da47c38fcd1a413e1e66b847919913e1684a88250f91355687690951ace2094813493f835e27a40f0823700ba42547dc81c3017202dc02a86b7014e1c0c3ee871d0e863d544128ca1127e064400680e904fa3f6466b493f93d206bc65087010fb61c9c0f1855d03861adc1b4893e99431c143e587150e021f6c39381e300ba42546b38f8519fd06be0d78069194234866aa8d1a994306a405581ab035a283423c90231f0d1f2682084791ae906be4f481e300ba425403481af04f7409c86f41af93d2078c0f08069031606a411b805d212a)))) (q (q (q (ReplayFast.packedGroup 6 0x20e47aa8dad19e202f415783671acd33c635b807719e221627bfc2b51efd437e1dd823720d711fc6d742378776017435b823708de160435b8fc9218a41ac6f64fc988de1adc15a862f1eaa191c6ec84771b9d08de7a783bb1f9208da78bc0df190d08de03681cf046e3c5a866c1ad12c508de15a862f0c8e28346a98d6b055207fc11b4fc98776063c35b80b50176123423f8dd91bbe1b145848369050635aa6adc1ff1f920652386c7dd0ed10eee1dd805d0d6e1c342c04c8780ee0abc05e4b7f80f210e2386c48b07771b3c1dd84111b711b3e35b847321990eee0e790df031e01b402a8c872126029c38387b70f220eec6ab8d5d0d8a15c42c38cfc87771adc7aa806d039e015405387030fba1da40c783bb1ab61c1c3db87910e061f743b481cf031e01b45bf870c877701b40e78055077600443674d5b86d22c2469e907f21c5321e35b82b50c663d542e78a0d21ca356c0e7818f00da017402a86b70552029c38187dd0ed210446ea8d730852110c1b48c87105a035c05e50e5a1ca356e2088d5aa1cb00440e7806d00aa0aa44ee50df831e01b402a86b708de437c6da81d11eaa12346d690931072029c38187dd0e3a1da4872800f032e0dc40c950e5a0fe10a46b38443072231da86fc46f031e01b402a86b7039e123484980a70e061c1c3ee87b70ed21e447aa90dd21be2dfc1b4907f1612438e3628dd096ff124435d86b70d72438c3628571092e10a45bf9041072211a2871cdd11ade10a41c884431905437e02a818f091a11bc03681cf2126029c86f87050f961ce41dd801107f6173c11e50dd8e061f743a1871d039e01b47c1870d16de437286fc6b71aae3574693c6c51a4d437638187dd0ed21c740e7846f015e02d40c7806d1f061c342148369087e110422181951b9a32240d4804d011534f624886bb0b36063c35b8ded1a361c342c38d3ca1b320e47d6c2c100ba3eb2863c0a71fc604fa791c6b905823c8a85fc189038a40bc68290a1865e0e8a83ec6b720df01e421e50018c6a2c9430a90011639412e2fd8a8ea07f0ac405e503399fe0e44632502b98fe0e446b54b738e3a1d0c5b95013857e3c8a7a1c0790d6e10f41e084390d720ac466280bd01ae3d0a7edc3ab15b53f6615f862f0c6643747e6c2b1104906be02a81ae846f015411b4fc986fa09da5b9c369054a073c0368b729f8b12042478dde9f7b01745054f87843e0dcc1674f51890216020c7c18f1e9f017480a470d8e0a1f2c39c87010fb61bb46ba80770f7a35741bf909300ba015438682af03f61be4143823b02aa008c18983170296335a6e3c317219536ee14f82a91a85348635b805d0597123c2c0418fa0460b2c0c780c91a290e4615790a0831f0b2c6e883911b6a063c165809305ab017415982d5073d0e460c782cb1bda11e40368055039e0ab405387030fba1c743a18391212a35bc2fd83691a4209f400681908723063c1658ded08f201b40e78055055a029c38187dd0e86355c1c88d6f0bf60da40ff827c87230b2c6ab818f1bda11e403681cf00aa0ab405387070f6e1d7c6d98d8b074e18d431d8dd9141a02b405d84b3087e0d941c88479014e1c0c3ee87690c1e1854215801113b90e9e15680a70e021f6c3a583a705ad36ce03b82af0505342631e8df0998b01e46624cd58782035c2364cc588fa037c05e4839828636ea20ec02d01050b2e35b8f550a6a0b2c6848535083a35a41658299031e375c86281d100da01541b486c510720ac46c080cb014e1c1c3db875f07230e9c1c84839831e14d46eb841d1ad20b2c14c90c503a201b402a8db3083f14d46a781ff0d8a0da40e8806d0e061c1c3ee87b70e861d7c6e3441d85960a640c785351bae43140e8806d00aa0ae41578dad1b021b1406580a70e0e1edc3af841d07220eac685441d859614d415c83651b590b2e20e818f0a6a375c86281d100da017402a82cb1ad20a9c20f88391b5a0e8c1898b29014e1c0c38287070fba1f2c3db87430e2a1ce43af8f4f19a920e66b483690d8a20e405e80df198936ce0538b298192342a20fc47f08390b2e0c785351bae43140e8806d083e0b2c6d9441f8182428463d441d831e14d486281d100da01546e780cd083e0a6405387070f6e1d7c5948d69083a342682d8dac883b14d420e8dd69653373c6eb86b905720abc6d6864f1b021b1431d83651651107e29a8dcf019a063c6eb90c503a201b402e80551a1236cc20f4f4f865e27a48708d0a961f375c1b486c51b9e1aec2cd8d0b0b0e2c3a66ac2a700ba353c7a78dad07460c4c66a4f4f9a9e07fc15381d100da0da43628dc784ee0dd41c84db380aa01dc3de82871a9e009c0fc82ab0d9d342629a8dcf019a063c6eb90c503a201b402e80550596107e6b482a7014e1c143e58739083e43f41d1831319aa353c1908d9699ab01547cc441f8a6a375c6e786b906d21b143258b290c6e375220ec1d1054e14d466a8d0a859702d40c785351bae43140e8806d00ba01543de82871a9e008c0fc8203055634bc05380310e021c143ed87cb0dda1ce402f823b02aa0c4c0a583a313d20c5c6d6418f8d6e3d54165818f00da01546e8841d0906107c14c82b5057e0b0415d8d8b1aae36d46b780cb03fe073c684842520fa2c92684c05513ba173c79d8dc7081637aa20fc41d09060b2c6e8818f00da017402d862f0c8e) (ReplayFast.packedGroup 6 0x2fb4693882500da015414f80a70e021f6c3a5847b20823504374863521ae33fa374c06d00aa029c38187dd0ed212340c7862f0c5202b40d784b300221ba2693c1cf038a341268ecc6b203634725f6c2cd08f635aa412c237104a024c4128b0786fe08dc30590d8904b0b3411b8d8500da01546bd81cf160e364415680a70e0e1c243db87930f221ee423f8d7b1b220ab40e7818f1f7a362c41286c51ac215c45068b6f8b0602b479c86350c2e188a583c237059a36142418f91046e35ec0e7818f00da01546dd8d43014e1c0c3ee871d0e8611ec6b090971ab50b36166847508e21b3c6908f828dab1adc7e742cd846e0b340498491046e1ae4166864f031e017435b8bed0daa2c1c84a8b6f1a4e3f346aa4b078daa017435b8d3d059a424c5f68491046e1ae4327818f00da015458388391a922dbc7e4905580ee173c809d06313b92c1e166909300da015405387010fb61d2c5f68491046e1ae4327818f0d6e349c31d8bf7160e37361c282d69a4f0b3436a84051fce373236acbed092208dc35c82cd0c9e063c809909504f62dbc0e786d496df1adc41c8d670c763d5469346d580da015405387030fba1da43a1871d212a124411b86b9059a193c0c781890d6e122c66686d516dd404e24582d50d6e063c1668491046e1ae43278bed1eaa424c05d80b5202620e46d6863b17e217ec8575013891602ec05a828300da015405387030fba1da43a1871d092208dc35c82cd0c9e063c0c486b7199a3f345b7cf831aea428c5b78b07093210a27e6c6b70c761b145fb4bed892208dc35c82cd0c9e063c35b8d7b1b222fb48098fbd1b161b147e681cf00da015415680a70e121e4c3dc87070f6e1e440c786c50ae212743115013846e01dc3de8d43055a073c0c7806d00aa1adc05d848b050e362c0fc86c513ba3f365f9860d17ed0b3624882cd046e123479142cd892208dc166848d1e850b3602e86b7091a34f42488fcd091a063c03680550d6e0b346a48f5508f60a746d68d67014e07fc38181af0fba18cc314871d0ed202cc05686351f2a0a341448c771a56012c0468089087e06a4216827303290b3624882370d72194c036805509223f3414f80a70e061f743b4871d091a063c35b862920260da40cb8b07001e003424c81af08520b32809c48d0c5e0aec7ecc4111ae53f3611b806d0d7235ec0e7848d08f63e446b08d431b7607fc0d786530c513f2631d88589e871ae48094d279b5a17ec5f84bed8d6e425c6c88b05161221763078b0690b31adc5fb8bf10c362fb2412cd7b21ce3642153d0550546350a11bc18f00ba1adc11b909505620a9c2378d27104a43147e4883908f23d0c06f80bd10ba187c42c4fc9a18a063c02e8f85a02a33327a1c6b71bb2373c7a1857c9a4f11bc23a84711f223e0a153c237056201747c28d27046e0ac484a818f00da062402e80550d761adc7e4839f07460e94189832f1fb220940a19079054e029c38287cb0e2a3f3406f8cc5017a01cc42c81bd0bf61fdc68581ad18f541e602e8d6b19fe32fc06f815d01d202f483c8073035a31ba7ecc06d00aa42fc86f82a7014e1c143e5871508fe3f3602a8d0d21c2332a7e4cd27046e0ac484a818f00ba43b44128fcd1f923f648794fcd9b5e20e406f8cc51f9a02f27ecc6b71fb143ce35b8d751ace35ac36280df10ba02f2876c48b091a42fc86f906b199a439e35b83690d8a2c2286fc48d08fe377a85fc47f1ad53f661b48b09105a1b1405e80df1bbd349e11b82b100ba349c7c2c1cf217d34f62c082d49a4f34f411b8d271f0a3f0c7de8da09f0b34f47c2823700ba0ac41d1832f06260e7c7e1837f1a4e124484a818f0d761adc2ae90df0b3620e486e862f05ba2164405c273101534f6693823700ba34f47ec8fc9202a36d27e6ccf11b593f2684a818f00ba1adc6aac581199b1adc6b78ded1eaa0da46668dd09a7b01b402a8d27046e0ac46aa80a7212a063c35b8fcd1a7a3f227e6cd271f9a08da69ec7070f6e1e442ae8237212a063c35b8d3d0d8a2c242b883690b0e33fa425c4431095349e11b82b1212a0174693837f07463f0c85f8313065e12340a190df80da01546b182a7014e1c143e587151986423c0ae8d02a0ef41dc0fb4f85846e3f0c7c250dd8d6e2c24580856315f1349e693848b05a9349e11b9095091a063c35b8d271f93359c41c8f5506cf0d9c6d64d27846e4254246827b00da01540538491031e1adc35c90dd0daa349c1b48b051612183c3258b069a4f122c6b746d58d6e349a16ac1cf03a236d211bc05d046e0b545f186d5202a3f2236ac2b30286431423c86d5198a40546e84be388de282c36742d5846e063c86f82d517c6050c159805d073e0ebc35b8d9b1eaa037c6cb80bd00ee21642fd8d6297c70acc02e839f075e3dfc6cd42d5a1be08dc159805d073e063c35d86b70922282c2cd82d519fa355c2c38be717c2215416e862f17c6183c0a142d58eba0acc02e839f06fe0b5441c90e585c218ba86fd0df046e0acc02e839f075e11fc6cd50df80ba437c80a875ca1bf08dc2468143056601741cf83af1a8e017480a82d5a1c6124402e82b307460c4c35d859b21be0b52871c05d05660e7c1d78d02a1bf01b402a82ab031e1adc2c38be717c2186c430c861014d1d760e8875c87770a8c7cc4237877608dc6d780df031e017435b90df1efe)) (q (ReplayFast.packedGroup 6 0x63c35b807500ba069c07680e31f8e01546ba8ded199a01bc86287170f6e1c1c68e80a69a4336cc36a4d1d8192346a42ec6bb0d6e217236ac00f21310d9e00781a30d6e1b541b3909521be42fc2fd8f5508fe373a678ccbf20e633fa63fc00f034601746778cf7198a3ffa1b3c00f0daa31fc0c780bb016a1b3c02e86b7212633c47e381a70046038c07682871eaa0d9c23f8b0699e311fc6774c7f817602d400781a300ba1adc2408fc5090e33bc6e781a70bf6008c1438d6a8dab02ec05a86cf00ba1adc24586d518fe3f1c0d3802317ee3d542e79095204e003c0c780cd08de068c02a8fd900de029c38487930f7233c42fd87bd1baa1b1431b862299e310446f846d5801e122c0c786cf2126033405d80b500ba1adc63f8fc7034e008c07180ed050e3d541b3c46f001e068c02a836700de029c38287cb0e2a33342fd8d4f19921b546544ccd80aa335c65a86d51ab90d9e23780bb016a015402d83671a8232fc0388317014e3f8c81d4c7f817602d400781a30d6e33dc7aa82831ffd2f8e0e98cd719922c262fd8cbe8dab0c5c81c46cf801e017435d86b7056a1b5436b82b5001e017435d86b7091a2c2424686cf0dae003c02e884b18fe2f8c6664c7f856a31fc3174ccd856a123431786330b9e1b3c36b8b07001e017402a86750cd2405450682dd031e0b3419d8fc719be0aa4860484b8d761adc35c807500e601e46308469109633b263fc05d05c640fa5fbc6750cd2094412c833497db0aa46a046cf856a003c02e86bb0d6e1b3c36acce700ea3c940d380ed091a1b52367c6d7056a003c02e86bb0d6e12343678b0999de217603a8f25034e03b436ac85d01791b3e35b86d7160e12347aa82b50c5e1b54152806f001e017402a9015031e1b3c05387010fb61ddc58484111ba92c2631a86d7160e003c0d184211e8a10446f585871a312c1e06480cd1a1922c6017815900bd1b5636b86d490bb035c0e046d789063dfa168c00f00ba1adc6738d6700ea0b4236ac2b5141a3f646b54367801e017435b8ced1ad20b467fd81a6831f074c0eb8cd11f8e33ca007c00f0192032c680818f001e0324871418f801e032c0648d010dae063c00780cb0182033416886d50d6e217463b88391b1e0d9a42ec6b700ba003c05f818f0dae0da441680cd05a2032c06086d508fe02f416c89a906ea2b4a36bc00f01960324680800f0182032481946d58d6e36146d78ddf20560da458285fb0dad0b4616884831efe003c2b5c0cb1ff10b4600780cd0182032c05f805d1b0a31fc15a8073046f123405e400f846e003c0498b07001d004602a856a801f003c11b818f0d6e004416881e50daa0da45828b090c3e0edc68d876987562b4a36ac00f05a21adc7aa906c85a3003c2378f91001e11bc02e86b705a242e41c1c5811b690b4602e901507061adc0c7801106d20b4411b805d1aae1b5454382cd062e0ecc668835902a11b561b4818f0d6e19d4334833306862b4c1d58d14870700441b4818f0d6e2c24007856d15f10b4611b800f00ba1b5423b90151b150b361c182d08023003c2378237031e017400890c503ca0b343b48479202a1ef2412c3ab05a11ef635b90e88ed3017435b86750cd220e46ba8ded00ee1ef42be8593076e346c6f383ab02ce0b4445886e986920cca166c00f059a1adc6ef84790daf3d546e741e59fea3642008c00f08f6410423b8d211add003e11b800f012608dc7d6800f904a0b3411b818f00da017402a86b71a4e079484a9081014e1c0c3ee871d0e861da436b8bed0dd236bc41c8f551b5a33c42fd907f085a003c008843f032609e40d4828d18ee036404746e9a102349c03686b706d220b40cb819510ba003407381a904ee0a3414486e921ce3e12374ccb5191234fc02786e890bb1adc5848b050d72193c42e8dde97db1b5c1668825046e079484a818f00ba1adc35c8d751ace43b42c08ccd0d8a19346b98b6f8c722fda36bc2cd1a4e01b402a8825046e079484a9081014e1c0c3ee87430e3a2dbc5f686d71b5d2fb61668237031e01b435b8369105a065c0ca800d01ce06a413b828d05121b5c6558c7f1a663d0c02780af01112dbe84a8d6b0daf120c7c841e5859a349c412818f00da015435b86d72126029c38087030e0a1f6c3ee87cb0dda1d2c38e87690e722dbc0f28daf1a9220e47aa8dad013e41fc2e783bd1e7636aa0f2c18f21261adc1b48b05204607948078d5c83cb349c036818f06d2065c00180e30d6e2c2402e80551f32027c02f83131a7a05540a581e496df0b34693806d00aa1b5c8498b6f20d635246b3905507f92dbe1668d2700da015436b9093014e1c243c987b90e0e1edc3c8818f17da35746a08f4f1aa611fc6ab8a0d0d8a2dbc2b84bed9a4e01b402a86d7212634745068bed0176185a69ec6b70c3618546e68b049a3b1b5c4128237031e1adc6ba8f4f199a1b141db8ff319fd2fb603b90128dd3036404446d79a4e08dc03686e921de1b5c5f68d4903fe06bc79d8dab081636e25f6c06d00aa029c38187dd0e861c742468825031e1adc1b48b09105a065c0ca800d035209dc14682891a3a015405387050f961ce438087db0e963e640d7838720f51b5e1668d2700da015411b86e921de029c38287cb0e721c043ed874b091a20940c78d531b5e07fc7cc81af062618a41c186d68dd31ba423d8d668dd3) (ReplayFast.packedGroup 6 0x17ec4188b050a6a2dcc68a87dd0e06029c06180a1190515ae1b4901501b61adc68d893f1f6a028449981ad191110f616c80bc87070b6c05e42c988fe0b246d68b0f1ba10b2635d859b08de025c1648db51aae37b468a8dd900b2034484f8b7285931adc29a90ed0592341441c85870bf62f82164c6b706d2439c58085871a350a9e00786b7187a311462b83690bf62c1480a8f3e84071b5c15a800f0d761ae410181a319da309c6778cdb01b6123405e901500e6212c2cd8cf308d210842c3884c84071b5c15a818f012e3ee42468633202a173c1018d571ba234546ec805903fe11c4138c0d113b9080e36b86bb202a166c15a800f04063cfc87e853501b60da46e78d0b105e02f2101c6d70d7640542cd82b5001e1adc86e8369187a36bc68280db0b0e215405e41af801e30a40688c48831f003c61982651ac5028606d8fd4812f025c15282a31a91025e5f68d6680bb14d46d0400d84ee00340ff81971a9e14d46ab40119ece18aa007d0230022063c007805d1f75003e050818f0022017415e83a3065e0c4c1cf83a5212a21740078097091e050a050c18f070600468118011035e063c0508092801f080c00781a3206e17ec82140a1831e017435b82c1073e0e8c1d283130596025e35b807500ba069c0718f2503523f1c101809720e6075468a40979972072c6684011835e063c0078cdf19c6278c0078203012e02840c7805d0daa3384160839f07460e9418980110c6a0b22101d023031e003c0d1805d0d6e080c84a82bd073e0e8c1d28313065e09c45838b29054e01d479281a70ad606a407186d719e217ec0a14271831e080c02e82bd07460cbc1909095087a1adc367807500ba069c0718f250352063c1d18313073e0e9400781a300b641448418cf104ea09c443a46cf831e01741cf800f03461b54670829b04ea09c4671848d0c5e201416e443d831e080c02e82bd07460c841cf843d07721adc03a805d034e038c79281a9031e411c15e83a3065e0c4c1cf83a5212a015442e905119e202bc237806f1f3e029c648802f102910f60c782030707017415e83a30642003c6724203831e19d43348203054e3f1c2b582d1a11a42d41d78336854f03240078cda8407063c02e86b70cea19a41018299073e0e8c1d2831305a201d47e38f25034e0cdc0d4802301c60ebc14382a719e10b460c7805d05320e7c0078cdf053a28146714203835e063c04982d108de080c03a805d1e4a063c82381af058202f466a8f2285a3063c101905b0d6e01d402e81a701c6008c79281a91f8e063c02a839f07460a1c1d2831320a233c403780a70e021c143ed87cb0e4e1c540f8813d1971080e0d7818f06fe003c6768cdf040611e486c4203801e33b4038818f00ba015405389e30e0a1b5467087cb05821ce442b83a2835f063c007805d0cea19a4159839f07460ebc4078336831f1adc0c790db001e063c4408ce70d6e01d402e81a701da32940ac82d10ad6417c0d18071035e352484a8d6706ce17ec41c8383040643c21c1c46f1f2106be007818f110206bc101c1c71a0906be168818f1af6003c4408ce70d6e01d402e81a701da32940ac856b11da1bb43ed8701053a01c402a80a708de11dc1c1418f8d6e3d5400781a3035e063c84a86d51f8e2f8c0d7818f212a1b5435b807500ba069c07682d10ad63f1c8138055040633246548d69005e05640378815014e11bc86285811ba1080e0d7818f212a1b5435b807500ba069c07682d10ad63f1c813805500e2080c053846f08ee11e47c54203801e068c84a843900aa1c043ed86ed040617ec4588c9a84071c043ed86ed00aa22c465a418f801e017435b82030dc2063a101c2d1035e424c10186b700ea01740d380ed0ad63f1c63f81af21260b4410190650d6e01d402e81a701da038c7e387171999080e007805d19ee1b546718ced19be01c423c820305cb40540c74203819601dc0078055014e1c0438287db0f961bb439c8203196e0c5c831823a8407032c007820301d63234476816319b5080e03b800f00aa0b9437c805f19ba00ac019820300520efc67542e580ba0b9221ccb0919ad0fe66c08d610bf636420d7c48d1f22123421c848d00ba1adc2c082d1091a1f2403a8fc700ba3c942b586b7034e03b468e82bb1b7601540d78d4121aa32f464b8d5700de056482689e4835f0b4424687c900ea3f1c02e8f250ad61adc0d380ed1a3a0aec0128dbb087a0fe436781ff00de01542e781af013e11dc39e8cd1195e1e4c18b81591fd9347602e86b90c5e02f43298cd58d76335221ecc9b087a32fa3e4cdbb001e017435b8ced19be1604007847b19c207fc0388ce3019601540c78cf31fe206bc3e44cd581b2070263fcd4f0d9f3324654843d862e05648654439801e017435b8581031d0d9e87790811ac10b4600781a30d6e1b3c1b3883905a217ec86d42d186ce0b441578d6686cf1b3c02e86bb0d6e1ae41b38d1d212a0ac442e8c7f0daa124403c8439087a335481f4d1d8d6e3d54367909306ce017435b86750cd234847e3885d0676160468e4ccd80aa335c6ba8d5d03a60c5c7d88ccc9a3b0abc7e3800f0346063c68e871720821ef46a78cc90d8a0c5c5498273133d1c5e35b807500ba069c07680e31f8e003c0d1805500e211e42fd8d41193632fc0ac8317027a1c5c3db8707014e032467f4d1d801e))) (q (q (ReplayFast.packedGroup 6 0x1c1418987cb0e72098c11d81fb1a7d1b8600786b718ae30a479f8c4f07561b145ac441f876e1aec0de841f0e3a0eac38b86e100b2211c3628d568e3b1aec0de841f076e19d43348d1b1a2a14d44b182e5059a411419d804302ea03ac19f812c8e2f0eac370847903da320c0d6836512551b8635b8ded191214d40d68942883f003c62b8c29083e313a2b8c3b7001e1adc61b8d431a0207946c8805903da1b846c5439180b208f20f6cdbb039e01b435b86750cd214d436282e5059a2d6419d816f11b207bc0f68571014e413c3c8427786de24aa0fac00f18ae30cc61485fb06d23f6a006c47b014207d40068d4f1ad207fc02c8d811a160eac0678722801b07d405c80b70c5e18d431985cf015602846dd81cf00da19d433483b7001a078419d82cd04ee0e441b487170082019c0aa871d0e8a33f480f8cbd0756435c02b8adb0ea610947d3474586d2073c036805903fe027c39e87390f261f2c384874504fa10940539007019e06a48598cb88e3b36ec0e78d43198242dc02c809f1012423a38bc00f185e30dc6148c2507560c5c53f439183c20e4213bc0a1076e19d433481f5017202dc319862f001a078419d82cd0b9e36ec0e7806d0d7606f41c883690e2e09dc67e8c7518d509de02c809f03fe016439e87390f261f2c384874504fa09dc212828d1f7e029a38bc6750cd20cec6a18d01216e1c5c63943919b7635846a08cff197e01641d580cf062e1bc2006c0a1076e1ae41c887690ca600346ab8535109507d605081f51ad20da46c086b7076e342c1d582cb047f1adc5698ae1047e3742138cd69194236020fac271090602846dd81cf00da003c35b83b70e3a30bc6a08d4319fa03741b483ab019e208c56d8ad3084a14d40538d570e0215f43ed85830e4e07d40fb81ab035a055464b8c6b0092019a38ec27109061adc2c0800c80d31c1c053400d80b202841db8dbb039e01b41c8876900d20da4426884b0a6a34541d580cf15b6109405387030fba1c743a1800d051234e41318da0909701041db86750cd2212a426c0410cea19a46c5853510970b94166833b02de3cd2034c04100f603741db84910cea19a46b08cff00d22094172833b02de019a3b4c6bb037a1da41b4884b109a14d468a8c751905213635b8ad313520eac1468c6490971adc6808c731b1606b429a89328ed31adc6b08c6f19fe35bc0d683ab0a6a250a1c8c00f0d6e30cc61b8c291e7e0da43b4427184e235041b480a11a861adc1db8cfd07562b4c29a82cb1aad0256238809485cb19d4334833307660b32138c0a104e236ec35b83b705ca0b2c06a8059039e01b41c8836910961c0c3ee871d200e1ef40d48195032203a44f4484b905e36146868dd9019e42ea417c471014e034c7fb47bd81aa3f521c8c6bb0b361adc6b08cff1ade35ac1d585350b0e2d42172c0a1076e1aec35b86b908d206f416586bb0d6e166c17283690f7a14d44998ae716022b4c4d4807d03d63192172c6bb0b3635846378cff1ade35ac22183ab0b0e2cc2138c00f18660da435b82cb0da9028605080b1016e09c467382e505064262172ccdf055201646768071038602e405b80b10dae18cc67785cf08e20b941c8828718c207e441742e599da1b5c6778471016e02e431985cf19be070c17280d119b50b961548059218109c613882e4905f031c4ee48158d72192c6ef8c891be2110c5c1480f8bf642c238bc1ad123d09c61388fa901411b3e00786bb18ae3cfc6278c2921ce30cc1c881bd083f4334610427181421b5c1388dd51b9e02e42018fe71b7d09c605080b701620a0c33a866904e20cec05080b7017218cc2e786d700da070c04b8717101e0da420f8cbd1aa633f402b80e908e2034405387030fba1c740c881a921f1107e007841f062e1b3c612441f81721b5c35d86b9083d203e03681c31ad633fc6a08cbf08e203443e4c059062e218238bc6bb0d7211a40de87c906d215ac40783171aa633f438b8c6a901f32e4665871718b91f266b58cff1a8231bc65f8443035a0c5c491441f8ad63f9c2314271814202dc05882830142078436b806d012e107c3e483690daa203c6ab81ff04e1203e29a82cd04ca0ed2138c05903c202dc05c86330b9e1b5c0e190cf1a2a09c46ec47c98d76166c35b8d6b19fe43ec6b78587156e2f9c1c48b008f7b320c68a8dd90e2f06b4221892c8dab1aec2cd800f0d6e3cfc6278c491852161c580456b8d6e2a3c54384211501107e05081e10dae1aec2cd86750cd20ccc132800f1e7e313c619836921b90b96007818e85ab0da482542c981be11fc05e42a781be120405e40a19b660282101d00b01050286050820305ca339a101d01505a902867dc800f0142080c84c82a7031e19d4334833b0d6e0da41648d4f1992375c18b8a930d8a1b846e842c986d219d4334833b0d6e107c164856b160a10e42fd83171ab915ae20f86b70b0215aa367c26519850b2624582c88ad714d44f483171aad107e1b486b7150e2a3c29a85fb0dc237b20c7c18f18790a9e10190990cea19a4050833b0d6e359c6a08cbf1aea0c5c37086b71ade43ec3628ab8831f09946c940a1831e080c84c9015054e036c04b86b7083e36b468290fd107217ec7da80a112be06b463b441fa02a42647dc856b0d9e353c68587bd00b24314873841f014e02840618c7a8d9f0da480a86b708f2) (ReplayFast.packedGroup 6 0xe9e33486710bc603b43c2836581720ff2143c6710cd206bc2f180db00ea1adc17380b7050e069a172c0750d6e0694143c0251e6d0a0e033827b808601d435d86b720b107b61668439084207b418b8d410bf63572138c00d035e036c36b826520ca025e1da800d1f8e19d4334833b012e365c1668fc703ca06240d186bb0d7201c421284211ac6330c0e981f503da11a482e80411a8e3e6439e8793074e1c2438c80a7027a039464880d1195508fe2108cc303da07d618b8d4683db0a0c54a41e580ae016465e41af8312068c7e38075001e30bc6228c29184a0aa40e483170142315c2fd9065186502860388059001e0ad436b8c49035e11c405387050f961ce4050824303f207fc1438c3281430ad43a4400d801e00340508c2704ba3392050c0a1001a003c61e825d1b25028605083b7001a425400786b903ca31146c08d0b1ad209c41d5836915c22b6c11f81ed1bae183c3268adc83db010415f848f1e860eb431741e581420edc00690950cea19a435c81f507f209ec06e82e508fe097412b864d09660d948038fb5066a07b40f28d1b0ad634fa1b2d0950d761ae41b2846b03ca093479d456b851242f223dc14701f90d966c88d1b18d242f2172c1cf076e42541b38fb90d7235846ba8cff08f2033c1d582570c9a35cc31c88450b0909ee1fc800d01420edc0fa90950cc219c435c836506d209ec12b85c70ad60b9406a847a8ad711c423c8dde88f71aec35c8073011a401c23181bb077e019c08e83f085cb003484a80a1076e0fe41b283690d761adc35c846905ca20ac418842110510b96006909501420edc0fa82570cc2097433486af07f20d941b481cf06ce3ee423d82e5049a07b40f28d091b3511ee33886610d72171c35d8469102a0b942fd900086cb1ae43278d611aea33fc6b583ab0c760d9456e42e585ca107c68080c518c9107e06780c318e50eb606e86b700e60234253857685cb029c38087db0dee0b946808d2518e606b401b829100fd0b966348f9484f71aec35b86b9008601047cd8047208a11ac4998939084224b20fad095001e30dc16a81f48143003400783ad001a003c17283f90142003484a8fb904b6073c84a827b0562003c33086710d72315c61984790bf60da441a883116e61f7438187b3014e06bc15381e1083e18d43108c530b9e2fdc79d82011882171461685b71625107e007909518660da42fd8b212002096412683b503c90fe616a800c8143003400780a1075b096c61e40a1801a003c05082e584b63112050c00d0142096c36740a1801a425436b825b01410b562468f908143003c61983690da900360068cdf00b233b403880a119ce36ec67181a3076e336c0e480cf05aa0b9484c8cf700ee11e405387010fb61d2c86b860d20250b960678ce70756337c02c81a305ca109441283130de24052172c07105ca033c0e480591f250b56050800d19ce0edc66f8dbb19c6336c0678ced00e2072402c8cf31fe2029c38087db0eee1d2c1d582d521ae18d41d68cf70c7233d21d6c059090618bc31482bb0b9e430216accf319b6033c67681a30d761adc677859b0b0e2d442108f450c7a33d204ac1fb01a611c414e8059012a277438085cf0fb618a4319874b0c6a0aec86882d2813f011c79a400d801a02846d683b71a0a027c41c8d7b0ce219a435c864d0bc636e431c83ad16d5027e6c98d7b1a0a033c6a4829d00b2003c61e809f091e098c69581fb05aa18d450580b1016e18cc2e7823d0e6a1f6c3a582d3051242ba16ac48f0d6e0b52172c48f0d6e18d416ac62f016e160204fcd05038a01b46da847705aa11ec0078c3d090635ec0678059053a029c38287cb0e72359c04f82630b09027e14e80590c6a18a42e7809e85ab34146bd8db50a6a0edc35d86b71b5e166c2c383ad16a10a0e2b58385155507961b4880e831718345f7400d801a02846dd86750cd20edc20f80b1016e07946a78d811a1601641d580cf031637440f0833b19920c5c53f8369050635a20f2c41f016e02c4050800d03ca078414186750cd20cec1db8dbb03da0b9467e8cff1a3632e418b82d485cb0b340e7806d0756033c50184250872015c05387070f6e1d7c17285fb0e2e3502172c1cf1aba35d418b90c283db0fe484b90b083cb02841db800d001e0b9461b8d431a0207946c88d8b00b207b22b8c5fb1bd9107e05083b7001a36ec0e7806d001e1adc2b88c451a9e36046eb8d0b00b20eac067871d0316374430f86e10afa107c39687b70e0e1d44053861921ad187e6c08d0b019e01b435d86b718f606f450681ad0176252c4a4857d0c3e160c7c4418b801e31146858dd7039e01b435d86b7218a1b140538b5915c21c040c587db12961c9c7cd81bd03e203541d3471d9b02342c1d5800f188a375c1db86b9058635a4138836900e6035456d8ae1047e02f430784810c9e2b722b8c0a1001a15c480a82e48e2f0c5c1b28a7e8dc301dc05d8282883f160c06a804103ee0e9e0aa806685cb02841db800d0d6e107c37083a707560b946ae8c111aae14d442081ec874f1adc35c8d1b1a2a14d4362864d16de3462172c0d500820edc17281cf00da033c02c8dbb08f2029c38087db0e961c9c1db81ed07560e9c033815503ee435c2c186351e710e9e23c8059039e01b46ec863b074d0b9606780591b76073c0368ded218a14d405382e5104a)) (q (ReplayFast.packedGroup 6 0x1f143b945cb8f8a1d8a2e4c7c50f45151e3f185468b8f1f8c3d545c58ec21eea2c2c7610ef115f63c987b88ae31e4c399456b8f6e1cb2009c7dd0025159e3ee87308a8f1f1c32e40138da6004a0cbc0c900aa065a1c7c369039e0a941c743bb80b20eea2a2c0e900ae3eda2a1c0771ead150633f86b28a7f037479c443580f210d2048c07301210236039808c89d31a042e3430d8d0a0c32187c685061d10de03c8436887701e421d428180ee0a0213fc07704fd138e34184e289cf1adc2a044e58d6e150a270c6b70a8910e635b853e811701cc045408980e60222047c073011d109e34085c4884b1a042e644238d02172220fc6810b95106e34184e887f31a0c27243ad8d0613821d3c68309cd0c2e342830a86231a1418843098d0a0c221b3c67f0d61068603a81a0833f01d40cf41a580ea06921b1c6b70a8d004620d801085cb1a6c35642d5878e3d2a007c00f18990b460078c48859b003c6224287801e3102141c00f186d09ee0078c32847f003c61041f5801e314a0f8c2c120ad07963a08278835f181c361416b82d6062a0d3c1550315065e688805e831703ac0a741439fba1d0a01dc06d007501762b485671a9a0e4a01dc19704fa1d1c3904011801a19d433480111f8e0b42008c00d056600441d180b907361adc338866900ba00ec5f982e10c5e2fc42f181f5028500ee02e81a3001a0acc008803a80bb00340088a0719ca003400882b3074602e41cd86b70ce219a402e82e10c5e062a02ec00d056600ee1d181e3140e0172008c00d13c606bc00686690cea00ec19b81df03ca069c80a81a30566077c1cf82b30d6e19c433482e104c200442f1814303e214d45f9885903eb18545f541f19aae35bc6418d391bd60a8c14885d12021079633486750f7a0cda0d3c00d0cd219d401d833703be405435d86b9034e336c6798ce12132318436b846919de166c2c3844315d209cc4e641a7801a0acc334867500760cdc0ef839f03ca02d40d38cff0bf643940a141a78d7606f435b81a70a6a1fdc41681ad101631ba0d3cd6f034e320a0f2c00d035e036c334867500760cdc0ef82b3017a079467f85fb091a050a0f6c7610ed9079600682b30cd219d401d833703be0e7c18986b70ce2079417080110317178c0a188590c1e062a0f2c2b30eba14d46ab823f1906016436b80c3158906be01d818e834f06b43fa87f080770994189803b001a0acc1d7839f03c6003c35b8f3f16aa0dac582403b801a278c01d40a18fb61c6a01dc00d05660ebc1cf80b1215a40bc132800f185e30cc15185fb0142315a006c03b001a365a053cf9904e63f0204bc29d018a3e6414686da801b00ec6c9800d012e00ec0c78071031219d43348fc7066a068c1d982cd084a029c84a825706ce069c1b38d771a06074c02b80cf07563f5c7cb41a780e23f1c65c8cc105ca0eac16a40a7801a062433a86691f8e00ec19a81a3012e0ecc1668425031e01c403a81e503da36ec0d781f1034e02dc0e181f51aee09ec6818fa3019e0eac7cb80a714fe1c1413987cb19361c54138427b801a1aec35c905d047b11a42358203877e3cca0facfc7197233040679060834f3f1c0c481a3035e36ec0f681e5059a109413d80750d76198435b86750ce21ae479281a70046038c07681c10616035411a85c508b2019c0aa8cc303a604f47f18282812b01ac0628295006e01fa01dc00d012e00ec0078c4504ba353c1318d2f03f636b46dd8fc71992015c18b823b0e6a1f6c3a586750cd20cec6c0818903460edc68580cf075629fc167827320ca35a201dc28704ba098c7e381e500e206240f888811a9234146bd8db91a56071c14e80cf03f600ec3c280b7017207746da90b913ba173c2e88633107100ee0fd829d00e206240d1802501c603b4652803b012a277411e84230759025603885cf0ba220e42468f37012a36ba0f8c3b71f8e079433a866906760a1c0388189034636ec1668425084e108417281d3074e02dc05581f11a0233f467d831713ce434c39e87930e121b7405380c521d603940fa41f183a636ec7e381e5040641741b180cf0756029c7cb87010fb641948038727035207c2101c41f141a080c1d58c691f2d080e6398d251ac20a4401b8202874f3f1c0f28dbb05ca01d435b81a701c603b41d38cfd19f6324418b81fb007608ec1d6c01320d21cf21d3c6b700ea069c0768f250352074c6dd8fc703ca0d8c06783ab014e3e5c38087db20ca1c9c0f8c1f102ae32541448c9a86c707946a18c9f1a4a42dc0fd881304e10b967e38cb9198232ec0e480cf07563e5c1449065197d0a1e0078c3d186e0a7c1db9065050d0b5684a884305aa10e2143c0711f8e003c61b86d1184a30a402b81d307560a1c61180e502ae0b940ee8c4f08ee029c38087050fb61f2c393871503ee04f409f83130abe0b32172c00f1f8e309402b80710d6e3c940d481f10e5a1edc38380a708de11dc2c08c4e850f003c6198c3720ba3084146836313410a0e038882f014e36140678d0c84e303940ab813c812f003c04b825904b630ea11fc5711add07d601d801283db07d4661418f801e30ea04bc00f031e00348328096835f08fc16640978cc200347e386750cd20cec0d782650d5e19c413885e3076a036c04b8287074e0a0c0c08d971f8e06240d186bb0cc219cc0f684a705ca070422c84e70a4d) (q (ReplayFast.packedGroup 6 0x320e301842686bf0d7c35a4c7f86fe0cea0afce0d02be37ea63dc15d1d2d30be34e8f6c8e6b181439a4795985e1e5249fc105127d31de33b867b042531d60ec8c7382e20532637c54f038125964aa850112c931ae00d8021004e3c641fc4c69840e0ffa632c48d07fd318615e90a098bb02bc05686328a7b14f43754c5780ae07544ce4c53879e19f2121c2a3048509fe158827e989f06f43e280ed0dd5313624483cf086d31261a183b4988b1f3c3cf85b89883131c1f74c3d87b230ee2d185b8986f15542cd461f86823dca2fec3d70bea16e229bc5610a6e196432b85fd1f561b1a29bc5610c3e14da619c6890d4930be28585f307b2210a616c6c1185306f40dd804901191abe35787a4908f13a42138053108d309e17b8117061d14de2b08536984b18342d385fc984714844224c21809a0242608c2c50c811f0636e87c097ef148c1b34bf387a20fe25f8c61b1cfd207e0818b6a8ff7207c08387fa97df126431f44e580f201d42a784e4900b201405980b107460ed25f6c69b1ed92e0e2a98b8297d71ac42694be78c061b0a5c6c2e10ca520761178679171906b672d8e59035a38ba402c81d100a0d3c1b687fe970718145c14805903a20125f1c07300ea06e240ec36f069e0de440e4be187121b325c1c07900e6129c2344b738b4616ea5b7c679061d1a6634c8f6496d712ec27e84d48fb309cc2108ec91cea0c5c754471580e6007400a80750e2a06e218cc6c10379083618c820d0fb12d6613083b896ab12d42344b5180e601d42aa81bc965300740588152961f1b8c09e4211809a0232107c20f042219f2584c0e913992c1e03884770da92c1615481d718052c061a8811f06212b1676f84051dd12ae624683fc956f393401a8e6495572d8c54ac37513e11f863f087cc9527168c7954a8f9e521a9a2dec5a30b791f463e885fe9467190450bc6e50fa9283650b83731545282e31d85fb04f1281e01684430101281629a84289407177c12849e98e421bea4f3c077057202f24eec0e501d2388a4e6c057218d215634f867c82870a6c167814321111e2e0ec80f302a51b3e24288548733076c15c83988c3f1b3c3f5878b0c3e183c2fe86550d8d258e06b808c92bf0acc1d14781876a1e041dc4949a16a06ea4a1ca3306f226da426c55110991e063c0859e8f871f0c364493f897613dc26a49338a4a1ad2496c5550b31248e1ad86b491db046c18548b182360d54185488182460d4418548618aa21b0a42ec551075904de076819e826304dc00b813090b3183c3644857898a0eb242ac3c707fd21362cf859907721e041da47af8dba1eba1f9c6030ca50fae1f5801b07e5212e33886c2909303640464455809a1154423c3c107d91ab6356866b09d121162a584c509c5210e163879f0b72196426948418d021b0a41cc4c5074d20d61a8831090630b84326482f85c20ec2416c22f06210f0e33b84e9084e014c1e183ec90571a1436147958f2a1622414c5af0051209617083b890471f3c35448158d0206ba409c127074d203e2d785ad0051202e26284389013129c2cd47f782520c3a3fac11d09c51f8e11783088fbf0d641dc47dd82f206ea300c07100de18023e8c7d10f5d1f6e3e886a88fa7120425680bc8c03168c30047cb80e606f23e3c54d09c10e4e1b4839284e300d402b80c300fe09c47e886f680ff06cc03f47c58aaa07023dec0f9033d1eee1d581c9032d09e614481fd04f11ee60a787a98f523cca3dbc1df02991ece2ca86c28bbb191c25a45d98bb2177433e47b18aae1a0c36147ab8ab21b0a3d4c31f06561e8e1e583c90cf91e8603782a51f411e6e38b83ec871f322c1c747998abe07ca3c9c2f306111e461d783988e730a8c0ff806f00b2300c81e87388f1b116c36146498c921b0a3c3c0c1005a017a3c2c6050d8506461b481cf03211e0615981e3054d1da60f187688ef3036c0334777825e04dc07783088eeb03ac0a941f183be07c23b9c14d0edf00941fb476d83e6020481287288e83123c3a0476985823d1a3b3c48b07f91d9636b86fa8ec703ac0a64761a06a07ca3afc3bf0ebb122c1fb47538aae138a3a8c47f09611d261df83ec8e8f19fc3614745853a174431c8f5307211d0e36a8f8e8e830b04318473d8226089c014473984760c4c1cc47358aae1b0a399c48d0af51cc6342867f06c1011602280668e5b11740464279853640b413c43a185820e82391c02301ea0c2c11a47219ffa017a38ec0d908b2023238dc3bf07e10796037828903fa079238bc3c5078619f22a2c05f0dc6151238ac1330e1f15640de4709853a031401b829500d50ce60ae854486630cc43378338814f016405341e585360792035c06b1fd5025e03580968e0f01644ee470580b22182381c04300cd1c0614f90d68de32d0c7884271838e09c2370c1c710911076035841c80bf015402f419180da064211dc0590475020e035808284f301bc13c419380da064a03fc06b00fd10ae038842a832b01b40ca424380b2090a120c059048104fe02b813e8283015c0a0413d80ae04f2214c071085110b6038842c810301ac040427d80de09f2217c071085d1b763e987a08db71f7c3b746d78f961c3a36ac7db21911b4e3ed87668da31e6c3cc46cf8f361e32359c79b0f0d1ac63cd87808d5f1e6c3ba465d8f361d9230fc7c50f6118663e287a88b9b) (ReplayFast.packedGroup 6 0x290a466c5610ac623325a0c56116813d962d185fe9abb0de44e34795893a1e52556c5f31559277e1ba89de879b12241e6906e9ab735741b98d5a9abb357451e4a419a9e29024f9c37513e5136607f84d8955b142c6c748c3955a230c09d8b969e131e8c1ff4e5187aa3c2c78484431ca13c8679086a89eaf02e42584487890e2dfa7a9c22f0845285e50b8c329e9f11f45bf4f4b8c1e379a7a3c4f90a26233a7a2c4ff0a3222fa7a1c12504660c3a79fc3d5092e142c7b48cdc9e6b183c5db4f2d8cde3db234ac60f0d2a1b1a792c487086d17362d5842289a7180c64b44bd8c061092223c4bd0842142c1ea849709a6111c2e6877e9e47126c78fc60f0c7d3c4600c802707d9215634085ab10a935d611884248fa31f443534d0b9a1635d26efc49d1bbd3bce28b8ba89673183c3664a6d8a2e2ce2528ca5114da142c52c4a518a2e14445284b5580e601e405480b516a93b9e779850b0a2e3b9a27ecef30a16145c46484fd17393bce78885111de53c465ca8505174d3bce27c8bca9dcf13fc5ce4ee58d121a3c3458ac0998316bc114841e94bb169c30685fe911f1264660488d911a223c2848a5c9d93263c1ba8a42911b146c280888c9d87147428288ce9d5301d403981be9d2f1a3c3468a989b5f15646d783ac88db11b423542af855e0a021cec10b073a07ca5f3c68117cd39d61e084369cb7183c6454537884214da72cc0571fdd37c608e81c09bdb1a7c12685ab0bc52d062b18b409bd715a46454de7946627ea6efc6150bd618fa6ecc24f1baf178c6eac48d07ed37461bc8373137d373e34986c8879f0f3c2134dcd878210ea604c5f70bea30226e3c0490111353e1b98d4e9b7f18143a34dbb8c1619326bacd75148916ce34f85b30cf936e606b80889b6b15a42b08bca9b5f0e9c08e852e8b13125c2c44dad86f2270a6d5c11d1985368679486a49b370de447c4d978b5e08a42744d9389121942690c6031a413646301864a951f2a3c61d4d8f87b2362e61e8beb97d61e926c2c55b1ef5360651f8375131535ee1bc89f690470bac38888229aef0f6c4214d7586ea2642512ca251471291e523837306f2272a523c99306ea291a6b9cd671a7d35366a687a49adf158c3634d6b8bde141435487d50c32174a6b4c2e30ca520a621284e907ce20a26b3d09b0ca5358e85486528d671acc34984bb0ac613b26b0c69f066d35761bc89c09ab70dd44c44d5785c2193a6aac4a70c950e0e17183829aa717d461e4c5389f623f21e6c3cd18a5353e1bc89c49a9b1ac426c4d0d88fa34326a4c47d086d350e5fd84f717a135061e38485086d34fe24486329a7b19cc361446da0de11f423648138aae0f9440947db8d121f6a69cc343066134ce0ed839e9a170db46854a2586d62892697c36b144d34ae513836b1475349e3408f2c9a4b1a541c386c89937169c3458c9a9a430f3c1e084269a3b17dc35241a183b203cc0d04d1b8cb6135268cc5f10c812ee63e786aa97672ee430a8bb2976b183c30d8bb49a2b0dfc6524d1180a60fc2562cac51c193436244864e9a170dcc56f47758eea0612520d08714812ede3068bb68f5f183c4fc45bb8f5e16ea684c3d90b7924ae3e786a4921f24ac4874d058be630f265bc2bb0c99246e51783711235245e48b837b06da24d248bca2706e2245a489c91306e22882495c37306f60db44954a1b8d121a3c50d490f921e0ddc1b5890c921f243c1b88a1c989f15546274c4583c2054a39ec22d0e791ee60b987b88f43073c3d0472381d61c8a035c0c500d5025e02c80968bcf179c622476d81861db2348c691196d2c1602c8b0487270a941c94cf181ba1c0a665c68d19e1020e01b80828a6f183c29b407f806a01fa380c0cf0e012fde01a8cca86bb0d745fb4c6183be318263ac0f318e9280e15f8a028743078c1d0482d869e20b2396c0d90e591076060841c9a071adc0d280251e3e02e483781db001914f60ee853c8c3f046c30f4d0186fe0eda5e4c36d06f2200a5b5cb6b0dce2f2267fc6c10b352dae0828b6a99fb191416283b890370dbc40d4cfb8d363df267bc15d192133d63228a170d551dd60a88775030d090e0ff824291130db41b5888892830dac1b8894092bb25741b88afe99e73b9c77a85fb1d8933c627d84bb09e133be2a884e299db1a5c3468693182d301e2f985ed0bee301a3e0c7c10c8114f607d853c99d705c48184ce783f60aa411d4ce5898a139a315c5b3005118a631480bb0c55140e026808889fb13f42818509174d338e0238066988b1a2c2d08c450d4d326e64d86a699c3156c0e04cdf8aae0e9a66ec4bd09a5336e7ba86c68edb00d43b64cd78d0619fc2934cd586260e62668cef31dca17ec7614ccd83a632423b0c1c701921d82390c7210e55332e0d980c30101332636b871e8f0b154c3c2476d83661db23b2c03501861d92661c4270cee0e9a660ca170c7d32fe18b86e08ec305743b0805e997b1bb402f4083852a020a65dc603197316ac2134cb78c2a174a65ac65d082932be34686a8995707fc3834ca9854640622a2c02d0a8932963f089fa8e9b159c3a64ca1a07a0e42008c0110599327e3038f2c9937151c3e64c978b5613a264ac6851e59197632e87d699230aa46e34c8d88c21b0a3b2c1b30ec9322e34486c6961307345844c898a961b0a3b2c0810eca042a1a5c34b185d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2340e045c185b60b8c17081190c06109427483e9042216bc12883c306c2019c13543c38ab237c208cc603023232ec1e18681084e19c42e046ef9f4606022e0cfbf203915867d286ee8787180c08c8d7505c2109c2d6867119820f0c3408fbf16be15847928ffb040e00a4058857e8233046430185c10ca61c747ad885516fe1f1242ac1190c061704329871d0aaa1a045a0484782f205dc13645c18232180c34088550b820984129884700223efa44dc3851135215608c86030d0213a43388fbe9097180c343ccdd192d03667e886530156036480f411999ba04622b0ca471a1615841ba8984823304643018681109613a208cc60307861aec08c86871fa240740548c9710aa08c41df8fce8d0f1a1c66ec2310e911a1e17182110c06325c27485ad18ca37f208cc60319da153c35d86810232193480e860b192e08c47738687148d046608c87488d0f3d6c1f6802705fa1e6c34383d11a1633747b5411985c6084416d860319da153c00c8231008e325c128826b06c237f431980b9023133b61708fd1015a02ac1dc9029076d2d7e528837316bd309e1f48c2697cb131426486ea978b19e43358ef296ff014409944ab894612aa5bacdb5178a2f92595cb2b16e92d067df87c5037a407c35b810d202a02e451acb7f0019158651a836d15aa2b4c2b08b4097b733b45ed4ff384663fca5a6c4f916993ede1b5897c850714447db427b9d4239341488ec4847f0a0c13d823ea0470f847bcc4c7074d26167b587cd1e3a408c1c2836d1ef2261c2b08984a0470dcc4be5011a04616b42744d9380f2404221dcd21087641bc2518d92a04f0e1c1c28994a04713a421286791e860fb27e2c19d1f89407e361908503793d5e0558f56a03b3f4462e864ca0370dfc3664fc183b205323dac053084d046600b81191f8109ee4f187b5051a09ea80cc1d901e6052a80ac1db0dd5404e454836d112d402e0de81c100ea402c076904700a20034808c3c10051403e21d85ad0782107a738c37906da26aa72bc36f06da264a6fec55b0a9e180c27484250c9619342d68f5b01be12c41f680b900a23f026fccdfd1cba37e40ae8e569c03039409f4dfd9c0237f40b18e709c03055c0ac8e00a017009c01186b70dd623fc05c9007a0fa0032800c3a7083619b433d84c91e32148410087b7866e1edc1994f8f81563e3a7ffc4a710913fbe160863296572cac1c08aca953b3fbc4e44a9b9536158454e4f258a9e3c927feced71dda1b147784f25899a06747fd8f2509c13fee2a78f3f09ce10dc0ce82069ff3066c2734d0d9a1a2dfa7e8c6531fa21932106c689041a3daa570c36f06ea2b827f9cf311fae3fca7fbc69f1f9e19f2553c747154d3fd615885e29fe7044c1854ff1877e3f5a7f7c36f15bd3116622817c9d87145c7614fed866e3fae07b867c9fc702b4055839e9fbb3b4474f82891d813f6e27486790b5a16bc1878fd9822600a27ebc2f505ee00a2613c3e1184d3f3e17c8fce8e3b013438e4fd593da142c4ec4fd1890612c27e7c2fb00513e067df864d1f020032790c6891e4133763e787cd058e3c7454386c9146a2a441b68cdd15a5336e3448cda984f04a46134aa795be0e245534bc58ac62f12779c3331de60cda7e6c19d09c13bce0ef839e984f309c18782f5005128ee09483108d8f1b24363838914752a1e3648a870d8d34962ac8f190052045427148d791ae14447794a879a4a0e145448561150d3f2608d83109f8f0e141c38a8496bf29b459e850b16bd29b62888a6c91af2f0c2858c00919f3b5c76883ab1d2922ae1c088aa919b233446b8569119d3d162858f4491b323642af88d495232b3c1c48a968e8f0e1c1c28a9081e315543a340ef81de03c433e4fc18dd606e279fc54f08712d065698acd1e7e2b3a51dcb4115a928de24b8fc0946b28ec51c8a35146e158479f4fc5899a139a5edc68b17b53f061ea850b1e153efe2aa86c29f633ec427d8fb10a2a22ba7d8cb370a1222b27d6cfb10a263eb2445c51d11153ef628888bf8a3a22fa7ddc5050a3a21e27dccfb909f6145443c4fb993a2142443b4b998a2214145cc4fb78a0a2cda5c9c5110a0a2e4a7dac78b02fd3ec65ce850711913eb627c88d295472a8c45b813b169117f62d185fc95931a243478ac89f570efc1fd4fa984da01141334fa78bd23052277c69309dd3e8e131817e9f433b943524f9f869e2092764c13b1cf135767648d5c9f373e0c1844f998c1e28cc6194f958c1a174a53dca09043629ea7c9c35307693e4610d8a7c9b170f642f98d8a9f1f02bc2c044a987b217a46c5428b8bca183414544a18952128405e4f7b8ab2138a4cdcf7b13353e2e03d81c090fb147443e42dd85ba0ee263fc677098e375a315c5b10c5513be3c18f1d097e15a427786cb027231fa7c4c3dd074d3e163be84ee8fcf0a7c0698f968fb741d43ed87e69f07089c11680289efb0d644124f7b86f2284a7bac0d302851b4e36986f685170a2c3df879f0f5a2dcc1478f649ed3034c31d82a11f293ca61bc8a5890471a3c4114dd18d4a3ca45b945bb8f3e0b1c5b985bb09a933863c187cc810f021c6704d2b9ba234aa3cac50b0f2936fe80e8b728b17156c6df43a9a0ea0ea42c54f67869a3db2287c1ef0a1e162a2ddc0ff042a0c3a149c21506110a2e2d1864105160a4c2dd8f649d930dcc7644d5d9aba) (ReplayFast.packedGroup 6 0x1042e04849809621226fccd530a2236826f8c0510759379e30785fe9b27050c7b24d63891e34fa37fcd930dfe358a6dac737207a159c3a78f86884b181c2124db38ab20e9a6d5c33f0f25367e35f81ba9b2706cc6b14cd9855209025b6cb6d15b20e245504c63868609341334c5f8aae106a32dc65b09e106c60d88cd90366317a0d8c1b10356318a6bacd75036206ac7234d759c8606cc7434d639c8a06ac72046ff83623a122b8c5710dfd34fe160862e82bf057c0b3815d1cf11c86341886088fb00b4390444f889e11f2699c55104061d7c2cd4d27874a065a692c28d05360b3a690c72103ed33b606f84b299cb02ac05c84b288fb11f473a4cdd931e33061b689b2996b02ac0568c7b87460eda0a1c1fd0512050a0f2ce2d1c4e079471540db81b60ee24b3c1c720ee04f20f7c96710da07bc4a34c6981e63f024b4c043026505460a8814f0156252e00b806690e321c45b088b903d2252a438c87112d2079c46f487183de07ac43848318c0620c262ec05700b20c6a619c359105d3046091831097c70dec4c04bc586da268a5d1c6250bc52e0e1ab822f16bf3cb418443c586aa0f123edc5010fb52d367eb8029021e0c2a1e2c603045e365c79e84e9061a0f14028810f00511e3e0948f728adf15bc0c98fa50f1d2d061eb85b8895712ac42c4b3d888218fa2b6c56d00d11f9e23981d70fcd2c261cb83b0953b32d43524a9b845e215a255c37f09552a1e17084d30ca6193421284830c66317415f826704d20d646714985868a0ec242bc33d0f25215606984731f2d2106307901b076e0b146f347f580a6364a3f0c0e7038a064a3e5c54b19c9151675a83171dad030606085448bab08541344239847217523d0ce7b18f6383a38fc5590fe906161ac81848ddf1b9460846c785d2151a255c2c5076511b61a0830a8727073c1c9446782ae11b2041c0c5010501fe061807e8877152c42b434d8d3a0d3421d427580ae3f7a053c275014d119623386c108c911b60e38e0088d71cec379805f000a0e4222ac06d161110ee2928366879b01441f6433585ee0c2a192c60309d10b0e2908cee833314842cc41919ac6192a0c1c5110a2e2e8a0a3ce631c1a056473c41458fc230ca07ec0ad015e18ba06cc0b7017218ba058c603016208bc27486791e860c3c09490110ab61d1c7ed40b181b2156c058814507c603f20a2c603094e359c3258cbb1a7e118a07ec60301b2156c05884a71706167c1f38d9707be00a429686030ca60b8c6b3864b021a166c7a4848f033205144c28633192e16ac1298dd6816303641f3855b0c06365c05883e30426109c33b83a7022a00a4039807908d502c606c855b0c0602c465d84270b5a1b3c79b8462816303641ef80b10b560fea058c0b1028e03642ad86031b2e0f9c1ef80fd099a067416a84e0828f03644208b5f0c06365c142814709d203641f3884101620f7c07e80e30a6206a40c185cf0aee1c541b0839b1d1a3b047768ed703221c7c81e8ca91d6a094c12b843b1da23834771805501961e820c1c0d907be0fea0a3c0d910822d7c3018d9701b20f9c42080b107be03f407680fb01f203cc0cc801d0a62291c2bb81470e2a0d841cd8dd51ff9051e2bb86031b2e0a142748681028e0cd40c18fe31a660af416d905b1f520c9433e41838c06060c16143358c1631740228df9119a336c80942c38ca20b0c255418384be0cd20a3c3610d42367c33e40fd80522dfc5f140b181b2156c30180b107c636aa058c0d907ce180c6cb8183084e19dc33c85ad01fa1f2c0148207016215fc27240fd8c06060c21385ad0cf219dc6cb80d910820f9c2ad846d00e60214014810d1dce1bbc07e8147028a149c52385770736180c21385ad08da01cc2128cbb1b2e0a1422a8ee51ed61f3478e83cd08c6128c05e82db0586182c66d8a870d8e2a6a161cffd04aa0b0a1e6c603084e19ac33c8671084a1a0421d83cd04be3ff2377c10d0c06109407985270ddd1f2e2ad810d1f8a067407e84e1028a10c42bf47c7828e0cda0c1c0d9030619c43018d26830703642ad81830e8f01d43e5445596ea2a743a38f00837f0b6c3138650830703641f386031b2e0f7c014810d0ab6060c266819d0f8e11540df418381b20f9c3018d9707be00a427488410ab61a04293818310aa1c541fd47a188ee1e824c2c66d0cde03f20c1c10d08aa10ec0df826104be03cc0c148558ab60e6c00686c287cf180c1f38d749083156c301868105c23d843618653084e1164805471d8b561c5634f824d1bad170606a808c842716b41f0842682332d3459e40d98c061a0408c82130ab21c542e08cbb01b2194c7ff871c81b3046434086030426156406c45c18426180c42081190d0215642e086030ca612943408f811f7e348483e48418c06084c80e47158c060fa46ba45c19062036432984a51fde0eda109c6030426325c130825f031e04642ac884084270b8c30182e105b6170438a82110232156410986810e3b402c7df4715884a109c129825f1789084e2e08db302320f841ff83e907c20b6c1708603016a02e47e7839f04260f841f480b5040e34942978349028e0cd6198825309d219e43358334842716bc1148245042517062e08229046204642ac86030e3a109c33b85ad074e045408e871500511c762e0822904620b8c08c83e10ab21c7408a8c688e3b)) (q (ReplayFast.packedGroup 6 0x554033804708ab38cc169c4031c7901a609f8e37208637cc712858708e6088c81d8e2900b2070c1698e2103be07647188e23055201b4034856b0ace07da169c13f1c6e11cc05c845503b638c430b82d288ab410c6f9903b1c52115414e8ffc88ab388c09f8e3708e6410c6f98223017202ac22a84eb07ee38e4717801b1f01339e202902c92cf159c4b347c982aa0fdc00d80668acf0eac7fe42d3a07638a409f8e3704460b4c0e182a90f910b4e05c80711c6a0f1c1fb422381a2389209fc13f1c5a410c7fd8df2827f410c6f9903b1c5202e405582d3096a33942c18553044604fc2b38e311c5e098c0b78e271c420c5c673456783c638bc0bd8598827f055471280cf207638a414e81c3017202ac39d856b1fa207dc71c83ab1c5e38c40b781e31c4238ec275813e844702ac81d8e29053a38f48218df3016e027c03380451f0a006400d802b1c4e07ec82583910e6e159c1118289050238aa825c5cf1e6d0b4e8218df31cde18d4101903b1c52389c0fd82c504ce410c6f98e25019e0a7471e80ab1c660b4c2038e2b1c7205ec033801900363cdc2e78391207a1d3c38085431c61411e0648e2499ef33dc7125045819e389281dd043207540ce1509032a08738f405c840b205941062a883a6a07f11e458f503ba04a37ca81cc15d1c4940de716903584b238ba819c63905ad40be2058e32a05b3f9c719502b88fe40a62088e36a04f077c0a9442b88e20ef4215502584ba38ba169c1ff054638cc7138f85007e0a24169874d0445407e0a081f6865f071c0e48e21065e38c27f5c0f51fd5087e1d783a0828305540ae814b1c4104fe39b873b1fc2159c7a68141027e0c5c00189dd1c5e38c403a826303b6279c71380bd1c560acc10f8e2ca03b06a40cf4abf83920a7c36a47a98f522afc80dc1731c5d1ea60b887a89e2f0a741518e2d1e2e38aa3d4cb6d0f5238da55fcdf31c721ea42078e368f53316c62c8abf0f52061a809c7a31e6540461e38f328e2f316c62c86f900be389c0158201006600a438b8e32a00b38bc1938e209ffb38b47fdc2651c5d0b4e14482d29ff30c9c7174fed864238ba655c06f19553f7e7158cbd8732388a120c2410e0a3ecc0008cbc9fa305ec7174fc58ba23d9c03789e31c553d9e14e870703f207fc2a18e2a9cdf098c7174dff9c76072c7124b6d88e22c7e16a8e34958309547174abf82de38ba10fc1fd0512087c1b69088943b138c38f8136939327241b589b48dff2bdc1b78375143906b637f81ac951b2db458f838115812a2e55f8b6707022c624e5c9cb153e0e2456b49cb870e0e1454548b996da0e1c1c28a8c915722ac4cb89a10712272a455d027133e0e044db489f913622ac45c489b9136227a595ce951bfe05847374aa7954e2caa722c0c920092d3e1b589a4967f153c7fc4af786e60de41b689a0911322244508373110d1e660288134832707347a68fcb0ad604fc3cc819292a30134722486d90da254408289189137226c44e4ab395662bdc1c08b3e95ff2bfc55a8381169d1a7634e8f669f833e0c1864ea985c209ba3f9c1290fe51ffe126826c8fe7156475447f18fe60dec3f847f38ffe1fca7d8c4bb09f613523ffc37d0ffd3e8e19f8f728e1f01cc03a870e8fe30de43f84f9781a6050a7cacfb906ea3ec27c3c0b500420fda6e7cf1d1b9d39861ab8bec82b305647304b558c0e2d527c2ce270b6e38ca7c0c17b00cd3d8626e83f09053181c4144ef38d9e3cdc2344e87804e009417e4b978c0e109a46fcda1187522fe2fa8df8886310c42b9843890a7035c04547fb87b630ea20ed09108391c662028718819b03340658d828d5f113435785be82331fec08c8853020a144433f88d290a714445cb47fb823219fc34188bf17391c666e482db80a6391208cc7fb00c639143fd811910a613d435f82db04ca0974131816f1b92363468b8d591a76334c200829d03f6119c6ed87190a7e3ebc2cc83910b9e1d9a3fdc7fb11be214c73dc4091b91367e14e839091bf080c46f4a65a04a2fda46fc4f50d7e19fc341859f1dcd1fee4298c508d9b11641f542498d0219fc3428a73020e25ba08ccf7d1cea13d407f86bf0cfe1a1408c82490ff6299473d8d9f0b32167c0ee87d284933bcc743824906920b6e4298da284931a0c14188531f8e36da08cce8710a61a0c16d82491ec2182c779811905063f1c36641198cfe1a0c34288df02313d8635e864c9de719fc3418bdf1dc714445cf42498cbe199c12486e89d0f214c1cd8e858692368a73dc67f0d062e74083895a9ceb19fc3418ee69a871a1433f868314a21a047ea821b1a862eba723c0470e35391634086830e352f66340867f0d062ebc2f98bbe972f19fc3428513112d23664a9810512391fee07f86bf0cfe1a0c3428ea90ff62142429c0ff0cfe1a0c34288d914ca2e74083885312b5237e1b98a6490a719fc3408bd110a613d435f86630cbe1a0c77385e90be616642cf8d9f17b22f740ee87d30496189c2f148d98a221a0434185f5172d233646688d911bd390e34f833a9b7f36fc42c47d18b4e18342f587d0984b0d3c4174b3d8c1a2cf461247ab8d061eaa720c2df0771383e199833703be3fb40a64843908624aa700c5ed1f29322634186b7191112de346855f096d1b2e3498f850d9537f625d869320ea158c27b8f84873b03940e3839c8b83) (ReplayFast.packedGroup 6 0x50c6f9800b00d2050402f40f79c6238940a18df300da388c000809b1c42002c034815d203a1eea004c09b1c4238c40e9803b017e050c6f9800b062603dc71480fb00de01c40048e2b1c6a08240a58e330fea389c712815d027a1b8c37c414b8076050c6f9814b1c5a037c2028e36829703ec0368e2300120c4c04d8e21028637cc00580691c4a0eac80e907281f70c4c04d8e2103a600ec05f81431be6015436a8c030e4e3f940b7809b1c42074c01d81431be6002c0348e3701be389471683390756388c80e8e4481ef026c7108e3103a600ec05f814319ee37ca04dc00b00d2053480d800b00d2054c0a687a902aa0c4c01d80bf015e050c6f98c5b18b2026c71b80df1c4a061c716832706460cac18f8e291c623c2414e81c90b9e090204dce390286103c6f9403b8076026c2458dfe8137026c71b814319ce37ca01dc09b1c6e050c6f9803b080a38ca01dc3bf07ee00ec07b81e51c5241142428e3500e20fec2e7814b1ece38c204dc03b01ee0794714829d028637cc822806908fe03ec71e8f87017a0aec715809b1956173c20581d4813703ec23f80691f0e02f4160809a81f709d416a8e351c7e11fc03482230136279c71585fb03ca38a40ff803b01ee0a740058ca90e6e1cfc7f0870d0b8a09f43108635096610fc2168533031a03ea111c2d51c6a01c423f803b01ee0794714829d208a01a413a8cab0296088a13ac5cf2041052e01d80f703ca38a414e81431be6411402a800b00d21c1c382800506260c5c4f2814b1c41026e71881c91c4900ee13a8e2101ee050c6f98069207e38fc04d8e3b08e611dc71b8e351fa600ec712409ba07e38fc13a8e2102861d7c71982d3013638da13ac00b00d205343d481528497026c71d41e583ca08de0b78e3683cb079415b8e2b057e38fc07b9045028637cc71e86391582389c13c85fb1c6a113c81741e582de38dc034847f1f0e02f20b7c14307dd03de71680f71c7905060a08e2481ef03dc0f28f8700d217440b78e3e83cb079471f8f87028601a41258e29046e321c05e8e2b18ae0acc0378ca91c6240f40a18df3081638cc3af903f160a38ea0a5c1550295092e0a18df305623e1c03482c9205108de0a1902b1be507967c3806902df0ad411b41439ffa39bc0a18e3f1f0e092c71b80dd00d211fc05e8e27085e38f431c8299208a38942e881fb07221d1481e82890e9e38ac38082b91c61050e7c3824b1c6e0374034847f017a41141628e2500160afc15d82c11c5238ac71883ab1cde389c13381e50286029c18983171c4205bc0a5424b885e38f4005806904963884639840d1c71092e71281c7053a016471e863d208a159c5b6899d0dbe1c047188e2f1f8a098c71f83ff1c4d000e125832f062638b4822800b00d23fb471883ab04ea38bc1938329063a388438b8003161d09d67188e2b00ea388c1b487ef130a209a125c15d2009075679d8e32827f12cc2a984b481f71bac71140f983962c1a071c0df027d02966488e2881373e1c034809b056a0a9a04dce251be638b401d846f00d2026c71480a50fa6177c31840a588de01a42bf409b8076057404d80a3014a002c03486e1197e0c4c71883a1074a038c2c187d3203e1d042b585cf08d5038e237857e80770afc1608e29197e38c2005c03b1c42015c1718c5b18b2038c4ee85cf04ea002c71485df1c7e38f407c8e2300da073407d899d0dbe15f40ea8e31206a38b431c9033070e188a0eac9dd001638a412580e3062601a41d140fb93ba002c714824b003a01a466240f981f203ec2ed400b80763884012800b03aa1d7471d400b8076388407183171c620b8c4ee85cf04ea178418980691c5e002c3c88e2c8017002c246876e80170b8c822827513ba173c6558e2b0076388407183171c620c4c16b8f67001601b41d28cbc85af38fc012863b0c59002e8228f6705ae002c650874e8bc30acc15c8e2d1c564114655442fa04a38a213ac02508de0fda111ce3113ce38aa071c76f091638ec01d8e2108de075423f8e370446038c17184851c6a01c413a8155015e005c03383ef9be6104471e40f7a06a38a2079ce2502ba432a01dc03b01761dba01dc02507ee1784714842f0f9238ac0ff846f12ce38c402c80f31c4601b407b82e301c601a42458485091a38ec1b18e351c7e074429a85fb0e1600ec39c81ed07de20b41b68a6698af411c6f9442f8446315a1f7c46f004a005c217842d077a10fc1f78e3292cf009407a80f712ce316c62c85d918c9259e00e806912ce331605f8223017a315e23f8e3692cf259c4eec02507f5259e2e78e3f01e6388c0e785e11c520b8c01182811c5632ac01284750c5b3ccc71b45e19ff203dc07a802318b6316412885db8bb6178433e42e392ce0b8c71f82a1206d0b8e2468967053200740118069017a0a04715829b1c5a177c171862c92cf38a41518e2b05321f26011828085570aac71f806909063c5a249c1c71c49115623a84791c6e331471a400382ba071c071800313ba40740cb43ff9c4a123424985cf07fe0efc22a4493853a033c0fd83911f5e124c71d847318ae159e0388b1e89271d7c22a413f856a415a034c1c3207638a409f8e370446410c6f98e2500d238ec0f081e303ba38847188e2313ba0aa418b806d0ace09d424989668acf410c6f980b901561f22034d0431be604fc71b80ab00d2))) (q (q (ReplayFast.packedGroup 6 0x3684005484d8246220433d8db3126a0df44d5461185ea22022abc60707c6155c66144958c22125431f484b8ab2106a421c1031f6120ce7838efd0bf63b3a39ec0251f461cf46d548278be62c9a405cc09181617cc60c480986da26923f7c07d00011f4e02383bf0fa6019a3f0c607192d1f4e05783f68eb701b472c46e18d1a1b821c9cf19074d073e0e7839306d21d6c7d28194899b133426580288fa30d441d847c98c1e3c122ffc6a70f9e1eb423982890bfd1ef634587d08ac3185c2b0802e82b3056470347bb83b61ef23d4cfd5056f144415b479786e20df44d2479186de24223c0c37d10d112d64ff8a090bca27da0dcc4b5037117860dc81c10a9e4052017c02f0192058c02f44b598de17821a0c0df09690ade15b89d2867b0d0419e47458aa6129c329846901ae140a3a0c67b098e13247c187f68e7f19bc33c85e28a0711a428184628e7317a42d08b408937126c322408381063fa48044735890612d2391c025003604d238bc5f516a51c2e0b08eee8e0f3d6c3cc41018e0e2364081810114b11c1e464886f020e225a152c2a9054a3a9a382c9cb15151be648d836d06f624ea07ac0f5204d1bd60cf84e08de71bcc511837112291bce1bd836d12611b8e34684bf0abe1a9467084ec8dc31a3c3448ab48dbf1a0c39a46b38bee2a72321cb7517f104460888121005118c63498d6e818b0314692462d8c062a1a2d9c0230b6510ae220842a83cb198c0f2433981be0ce2311c1770e0518862ab8f8888631524218461783561f822bdc6a30af518562a5880a8bc307647ce45dd891a1adc7aa8d3f0019174e35b8f55001917462a8900088eb11d47b445c58d1a35aa2dfc521109916ce00b8f248afb005c391457b8d122f6a194c3291f5915d617c85b28acf0efc7bc4205809e0812299c12d0262014421d41e58cd619e433881e48a17049c08a862a89b30f6c286884287030e041774493995e1acc3eb42ef85de1a62242c5550f0111e6290871e88e728cc353446b8aaa167a22ac3d109b110be1268d38885b1b243cb8642881f15442cd43ff8a123b221f7c84b197506662a8819887cb154c40443af8b4217a42e9439f8aa6129c2cf4367931a0dbc51643418682305430d8c188683183c30a8c12867b305c60e860d18350ce624185dc865f07ec14a80c5006e36d2195cb9f0a2a2352194c5051f790c7e7a28f471182141c5ca431d8aae0eb218bc0511ec10bf67498e7302ba380a171c2bd04a10b5e1a982d3861219bc1b342bf8b8205f215dc36d13690ae61778710856f142c27f89d0855700142f1427d8a0232ba105c20b05f901d603a827d03c60b041d183431c810a9e1ec83d716f109f616081e3073d09e60e381f280eb078c3b48075037a2d442a7905284ef09dc47b836b11e909de1ba827684eb0df41b889b4833f067c0d281dd0871092e3d183f6825f0064011812e8483008c0138f1110520fc211bc86d046e040c0838892846f23140808a548447183c7b2421f88ee2812106c27314b908261aa85510246138c33d84c709923f020ffcf2d061507963d183fa83ab21c474a418d9f8e2a620b7cb751801058660381610bea17bc6024161980e058460641658aea2cfa0b0c5b5180e3e9a0afc00b0bea36820adc0270509054e0bb8cf082970d547e44147893618fa0a1c4c70e2904f65b7842281f70f9466f40f785e60d0408f830c81e70bcc42b833d10660eca070c5510b3d02fe012801b025902960a380a51caa05946fd40a582c2056c6fa40a3854632aa04ec15f1655026e82d839e80d30e24177813b0a12083201dc37f1e4100ae1b78a26801717d42df400980523c641ee8db2800b19e433583328007226c44f838707122282000c0011c5240d40018e2c8003000415582368007000414f8e31053638ac1508e3f053a38a47f68f26800300040a180030076038458f809b1c42050c23c84770009000e00180010146026c710803b017e02b40a18df300d2037c22a8e371c4a38fc239800902ba38ec7148e2f043e324471840038002028c04d8e21007602fc0a18df30626000c0798e28800700ec0a18df3001238dc06f8e25212a000a004c47308ea38ec71f85df0ecd00161258e3e8003026c71081431be640e404d8e21092600047148005007602fc0a18df300aa279401580330062002c719400580de42547154001813638840a18df32072026c710803b017e050c6f980a51c5a00241d280010de61bd42b586df1c4a0b3c0e3837d1c89000601d80bf028637cc02f80f700020012004c0090136388404e8493000903de04d84931c41001601d80bf015e050c6f980551806279481e80050c2e0e4204ec09b1c4200ec05f81431be601bc036809d1c56388c66a90ca814b002404d8e21007602fc0a18df31c4a071c8658e2f06260ebc052806f00da3f7a052c09b1c4200ec71281c7017e02bc0a18df300aa2794019902c8013026c710803b017e050c6f98e3103a638940ae80a5206e00ec05f81431be6015404d8e211c62074c07b86d50dda002405780fb1c6604f471483170e0a173c2bd413d8012026c7108e3103a6050c6f98055007602fc07b86d50dda03ec719813d005600c4005ce27040200ec054800b02830efc014413d8012026c7108e3103a6050c6f98055007602fc07b800b00d205044f240fb828637cc019803b017e) (ReplayFast.packedGroup 6 0x10cc03281a50076026c2878caf0f9a124c1958005049a1a7c0a4873f0bc60aac277867705aa129432586c1087228920a4c60b1e420e14090c5f51451026e126869f070500ee0d2843300ca001404d850f007613d427d812109d900ee2198065000a00ec15584a5091633fc325403b88660694032809b092600ec0a441a5886601941b984bf0a0a10cc0328373097e09f4002824d0d3e3dac3e6832b0676182c39f82ab09de12940d2871686773dac3e687831e3a12fc3448f211bd60dfc38b833b0a920b5421c432b8aba336c305848b055504861a4824d0d3e15cc7c381208557093434f89eb0e7e178c331824a83ab14444454009865613ec28488ca800b093434f86a3000a0aac2978ec303aa00241c1c2f3067e0e0a004cec30a1e00242c441d5892625b40ea42ab800a09341a4809b0926143c15585898bea29aa287c5f514bd13b62fa8a52892717d453a403b8c1600ea0eac33f03a90016126800506e63b0c13e8493001212fe2fa8b44892717d45ad40099ed61f343c18f1d0d121f6c318856306fe182c39f8008827317d45d840f78bea239a004ce43027213ca002c37304fa17d435186f1086605241bf8349049a1a7c2b980051f0e2d6c5a28b3b097e158c83a868302862d4c3f586b70da215d42c48b3301ee0474004427d8bea2d9a07bc94506fa2702002c433000a01961a18824800b14440328005067e17d4249406581ee01942fa827d116503de0328373000a0cfc07b449394ea29ac2498a5e800b0194126869f000a0bcc1c1c333066e3f8c0ef908b1f5100162fa800481ef14445238d2f1ed61f5c368836b1112143c5114065849a1a7c2198f87069215cc0a480f7072e0e5417087ff00ca018c05e862b174503de2fa80f682930d24126869f1f0e1ba4198873f091a052431380bd070601943ff40f781360d2412680f681370d24126869f0ae63e1c04d427d96b609f45a240f781ee0dcc002ca7514d6001452f40f796b62d140028b6681371a1417980f70dd20cdc3158149013512fe25f869f0d9615a433c84ec8243050c161885d024218ac1df87148efb09cc76044338bea10ca002c4bb0ac6140434f84ed0cf2001419b837f027237f2276c6890d3e178c30584ed0efa322a287c5630a1d229e1b688a69237045c01444338bee2c54219891a8d9715a425f8333066e0dfc09c86ca8f8f19dc2f1433b8d3e12e433d833b027213c22b9c2fb0f8d10ce35181610bee25b449244318ae610e42188c37086635224b6c69f0c3e1cf61798f870e7a0cfc12687b6924b24945384935872e0532155c69f0fb624d4305837f0555259e514836f131124fe1c28f20926f0df44f8409b81361e8c38a40f7845a03da49ac5630a02336a492c36d1629246e1b8896c922b0de452848f98c1220aa47bc359090916fe1ac85be873b055c1ce484985ee15543e2878510921704622859a91b31fcc3a048c582360d540c048c18c0a3252450c74109c512165a8848512591b7636e8ca4841f083c14242098a42082244fc2731ec9002e091800a9027156409485eb109633bc0298c408013204c004477984d61de413341438cee050a44dd0310f890c660ed8655186e117418c489783b606ea373c55908f2047429085990a7a06ea21ec2df087909f649f86e704f91e9e3d687a68ca31d44328488f86b214b232acce5186d136634282f304950f6e1ed84d90caa195c5f585b88ddf1f5437783b6910335dc49548718a2a35dc5dc486d87ba0c72426c1251fb120e668e85f7111d20d67f5814c8fef169c700479186a20ed23b8c6070dc7154c41546dd8aba24b215cc4bb05711a2e09487f70cf636ca2f5c1290fee19ec27145bd861e19ec677454b8a9620e2239c5eb08e5165e3cf8c3a8a8b04a442544738d16183423945238a8a39e225bc1291b660d7633d830a834b15242cd415f8aa2165a048c60d0c7d002e440883506ba0bdc7c188810cf6188443681a50a46002c0488359110219ec310886d1ee6057c1fcc68d0d1e26641be892482bf20d4440867b0c4221b40d284f5001608540af836f06e223e41eb890082bf0dbc1b8815f12010d7609183511ee620120d2c12306a220d41dc8261030d02461b887908017048c1a88f73100a16fc440866f06ba0bdc33d8123106a16f41d38db319be152c0d2822f045a02440058b1715de24f44da83d700fa35d4000400b824620d41178351110219ec2de8db3109a3dcc00585f50d5d002e10a867b0246337c1fc84f5074e152c117800b096e1b8c57244b7892e12da005cb0315ce125c2fa800a896f002c58184b715f5002e36e8a8515ca1a3c00546dd8d1a12dc0058ae68c23125c24e8aec8b7b048c41a805306a23dcc402888105ee18442de80290246220433d862107c221b4357c9ad06fa24da2dec123106a014c1e8884d06a23dcc40288810cde0d7410a82f70cf6184435789b5005218844368aef127a125c03e844d0ee21b742de8b228d5f048c41a83511ee6201444082f70cf61844357486d82460d447b98559057f06ec0e0878b057d1abe02983d1042a145c2fa80290c4221c424b886d0d5e15647c5487195021a3c0af486d8a2e057c347899506fa247a426c35102463dcc40288810cde0d7441a821505ee19ec3088a89161a213434783d100a600a41f08b0b02be26ac27a871f06fa24d2005c5f507ae)) (q (ReplayFast.packedGroup 6 0x20363dd81db026e0c2a3f0c12911411f1e1b78ad48f03395c4a1439387260dbc1b6897a8e8b1d5411682270e891cd66a08734856f0dd415b475586120c440928fd68e8b21347eb830a8e6b10e433687c68dff0c844b34627815a02ac05783a31ec517be2f7837506d626522f7ca7f06de265a2bfcaf70dfe3edc4bf457593760dbc56741ef86de2b32007c575001e17dc2f789fd06de07ba2bac5751f0e15fc3138603045e3f6c19286791e85189e2fa800f0bde18964f8836f162115fe007857f0aea08bc1928679101a09da2bfc5ef0bea24dc4b5403b87c600ea2bac00f0bde0fce1f383ee849f08ac78c4213848e3c6209ec5590252408c2f584e309923cc207bc3590425035e06b8c7a801f03dc0078734827308bc0a540f7827203dc1278f87027a0c36416880d057f0f8417a82aa849f17dc00783c4847f08bc60842138ab2047415f41398272003e07b830d049e003c3018213197600142ba86250736401c390400f849e003c18640e18f0221e2007c0f70c0632ec35180b10b56003c610857501c20b841f9809f0e4208fc1db450f86f2267a070cf8701c2066425687691865093e18684d3045e0c34351850f049d155e0ee857e8a1f0c3407b85ab001e32ec30185750c4e001417083f31eae31ea186c5571f3e17d418685f5064103de07b850f0e6b17dc38ec71d06d60dd44d9471d938e0dbc56e45af81b20e8a07bc5af01ee0d3c11785cd1f0e0c2418880511fe11bd612d83b88dd308bc3f045dd826200022d7c50f0bee0f122bac2030c9515262a486f48a1f03dc26986a3016208bc249c49306de0dc41b688f08927124c4be837b11e9124e1be837912190e4e5078379132903de07b81398bee17d44fa85f50bee0e4a07bc5f501ee11b2090c3550d0a22c408d814b0cea212207bc0f7000a15d461240f78bea356c2fa8f7d000a03dc4cd83210242143a07bcbd30272124c5b580f68243048403488908b130f545c3446d88da3dc22bacf9f0735155e2fa8f710bea11b61ba86e887eb27d41c9c36f16290c36186898886430db41bc89ac861b0dbc090430782f20ed20f7c5ef1639079e1ef8b96809f093407e85cc8097012c02781c081fb16ac1df8dd6813709bc1908268801f0f8c5cb4005861a026c00780050d4607bc0f385ab1bda050c38e860b07c20fd407e8f5f09b234fc06c84f50ee610bc2fb8a2f14fa24fc52141e78bee11b209ec22f027903f63408f870b5637b40a1871503ce3d7c21385dd01fa03642ba802500360fd436080bd07260ad418386230ffd00ee2ac86070aae109408a803a89b311e46d7409b8bee0c340078005013607bc52b409b800a07bc3518005001e0c3404d81550a2a11b434f85ab1bda177407e871505aa14b4246801b077e13645cb8a49011a12cc728409b8bee0014007830d0b120c3400780050d3e37b42ee848d09b2026c2fb8a56813700146f6800f01fa12347c380d9017a0ad469f85f7001e00146f6869f091a16ac38a83bf172e12cc00d808d0bba136416a830d0d462254524809b0a22149c728430d8bee0c32198c37913ad0c36007830c813737b434f824d091a16ac7c383490ae6099c19887ff045205c41df8b97084e12cc04d458983de11b62f78a7687df262c1b78a2a87cf0de41b689ae878b0c341c2c98f06de28ba186c379198108a6118822900510c0e179812308d9044678c8110846f1aa43e782c70eaa346c181413d9f0e108c09e85ad0b5e0aaa0f3c5ab0d3e3e1c27485cd0d720fa41f08dd90709064607e873482230444161400f846e0014007860303ce192c0c88551091e166a0c8c6030322180c109871c83cf0014301800f0d4602c425381e68077084c3408f87084e19dc338866b0075093e058890e846f0014301800f0d4602c411b874503cf079c032890e846f1a7c65d85ab049a0fbc1ef8dd68183027446680c083df08bc6d540c19ca6386c74080c11d21003e0028603049e0f140f38ec3001d079e6cb8f87067e0bcc1178f3d09d20c342d682ab0799003e351800501620f14007824f07ce180c2f781e703d7084c1fd41e78a6204c411b85891cba07bc0f381eb11b50f9e3018f8706860b8441886531eae120c16e43c5800a3df435180b1121e3e1c17983c4849f003c00286031b2e0f9c4ee8f87049d11ee7068e6302c63a52127c029101e0f7c641400f8d46001405886031f0e1a7c65d84d30b56014c435847b0a5e3b0c44582131bae093c12b800f0709222e002886b07dd11ee02985ab0d3e3e1c44582131bae3f3c127838500523c640888d0308f5222e029874890d7001465d85ab07be1c523a2c1a50c0a129c6b987448fd70dcc6c047db93860dbc56c45898b12251a38bc37706ea2402378c37712c91ba61b78ad68d97187c13b40058bde0012318cb1906d62d9a219c8a306e221aa002c5f5000a10cc555459186d60dd44d7458986f628fa284c5490d8513be00b808c88670194219419b8a9e066c61444ed9e9e0032070c52101c10c8e1918336897f010c1d343858d063c647fb427784ee0ddc1be837113410e0e1ba89aa86771af4329432385e60c8c0a680eb06150cae36085910c950aae095891a84fb0efc6ea42058afe077427041a58c0a35520a4cdf109c5026e360859e807708141d34005886601940d2803b0136143c0a48505000905262fa8a3c800b) (q (ReplayFast.packedGroup 6 0xfe40588aa482d7004c351800f0a5a05ac0f5c71f042d05ae00986a31d2e003c35287cf0a5a1f5437286190f3e05ac59b8b471aa62d1410e82ff045e07f45a581eb1d4907f6117883f0c060c9433c81fd0d190876351821786c23bba0b5c0131d2e003c35287cd0f061f5430c816b115a22d425d85a71936175c18a8cca82d7004c00786a30a5a054609d82171d0605ac0a88e6d1c3a058c74e4217842e05441ff41fd9e863f6a0f5c5a703d61ef43068473012207f42ff80d3059e1d34110421787fe062c23d41eb8b4e187411c401386aa0cd4772800f0d4a1f5430c8381098213c4009821715320fe40f58aa4842f0d5400784c109e20cd477286a50faa18641c0801306e628441fc8a1903d7180c0f540139dca003c35283370b4e1f5430c87cf0f3e003c5088819102e284c4bd85c516e60c6c10b821d0bae1874507823b0e6e004c26182f10e2113c61aa8381141913061aa8381066a28541b98aa0870309dc19a88d902523eac6d9435584ee0cd4772800f07020d542bf86a50f9e1e7c46c812909e636cc1e88c3b16c62d142d38d6b0c362d9a1c0c57f070213042d38277066a3b9400786a50f9e1e7c46c812909e636cc1e88c3b13be171430d863089830e0413b83351dca003c35284c10f9e1e7c00788d9025213cc6d983d118762a521c0c277066a3b9400786a50f9a1d5c52088d9025236cc1e8838109e213ce117862089e3179c4f943559dca003c35287cd0f061d5c45b8aa316922da41aa84f109e619646b586c516e10e065ea88e907022c6a358c37b06cd0ebe30683ae8d5f0dac57e40fb8cf603ea30fc52111ed048630f812087b714341ed4241803e09020f3c1e71051188636382338fe608ca09ec7f3027917ae2ac85ea8b6700942d9432d8d76402a0f3c5ad03cd03d619680f48adf131c310432f853a0cba0c9c0e9032507460e8856e848300641204697819e2afa2d2cbe514391156208871887f31a5c3fb43d39fe61d5219bc37306f2265a19ac14b0afd0c6e1e985a50b71093e3518361001e20220a5c00f0e3e0d3c01f800b02961a7c179824d153636ac7b9861f0666085407f833500d20e441bf882516e60c6c3d286b11f6225743448dbe8297052c38f803f00161a8c19b824f1dcd0cde0a5871f007e002c7be823f8d5e0c6a0a5c03f0e3e002c1a786a3047e22c408d814b049e149c0c3818104c203d43e8424f82361f7c3c88555129108fe01f871f1092201412785b10016003c1fc8069066a1a9432087cf07220b1c7a984551059002e1a7823f001500fe01f82f30d3e1c7c1a7828f849a0cdc7b980eb126a0cca01fc71f007e13d41a782a9051e1214761403f8e3e0d3c01f800f0d46202201fc03f0e3e1a8c09487f30ab21324271852f025220b43f9834f0fd63e7c426403f8e3e00fc3008391066a01a400786408c030d3c2d5822f1ea620b40288776866b1e5c497836f11f50aa60c58335029d0a3e147837d06de219c48f83ff12610a3e147837110ea269c1ff8994851f23cc47e83ff10c900fe38f828f100a00fa147c34f0d3e0bcc1268f7306660cdc08b8934807f01a400786e10d4a1f3c3cf803f042a08bc5b98390807f1c7c264834f0d0a0c24188867505d219bc33c82f50556083c01f839107c23d4a01fc6e100d21c7c1a785cf001e00fc6e840698e820df41b78938807f003c01f828f1d8900fe00786e10d4a1f3c3d687cd0e82237c2d18601007e1c44034899506e223ca034c06906e2200443a82a9134d01a647a88fd10ca01a4485474193620dc4482471f85721d0427a8277116219ec38f85110ae91d0615c800f04ee228409c861f029611b42f782150d1e3742320cdf90cae363a2bac57506ea2d3a15cc00f04ee228432082b909ea3e5439ec70f02521d047bd45bb8b4616ea346c94115a1190634f873c857309dc2f7868d0d4a1f3c3e682c70eae0ae423685ab045e3d4c1e886c7115e19041b78acf1eba2b42320c6411eba26f2457c37506d619047ae89a68d8f1fcc61342b98d1a1a943e687570f9e17bc13b88df1ba2168c1e882150d161b1c15c836f159e16ec56842b98c8226f415c89a08d8f09dc34688df07a2374410a868b0b461a943e687570f9e17bc1ba836b0c82269c2ddc4bb0d8e16ea450c8a1138a0dbc56d48a186ea0dac4d847bf8a3a1efa346c68d0d1e3a5c1b58a8491230f641eb8aa9117604ec5bb488b89fa3bba43bc329101314b477747eb8e8218843a247e187b20f5c57147bf8a0a22ba0f7c1ef13710e1e5598a91070e0dac54146af801e1abc4208b988d5f14147714699845a014418842a989860aa232dc7f30fc103ee17a82ab01f63f5a320c9bb134a27441c088768957183c3df87e5095619021aac13b0cb61a62127c3551fae093a264c34f0cf613242638f9a8b530dbc1bc8a2e8a8f151c4c1836f1441151e1bc880889831fac6d68d8087231abc1b78f7686370c6c49d836f120d0c6e1b8837d13650aa63ab813b0d320c6c0fd82a907221cdc00985a90982151a0cdc0ab0335093e5a680231f3508ce094868b1b6608cc127486b869e1212426c555069e0ee41da874505be009400d8609011a20ac47f81bc8097012c4b14775829e062c2648cee830b0d543c8877503be0612424c22d160120c652f83731689120e241862e901f000c76b47db91722a322c8c5910fb5) (ReplayFast.packedGroup 6 0x18a407f88c30be63cd477a41f78976362c1c8416d82da038207fc62901fe2edc73f419d9a0a1e742e3818512ae23f41068930830b040c0c2416d8976362c104887f11c205b4451419195e209cc4ea416d8f4e083208fc347023e05b44ac88d1020633ec5c18bd7179e17a40c2c3d91a9a30f20b6c347023e0d4c154816d030a249c09d8cfb12ee18a45f88970830b0d1c08f816d103e1dfc2e4835317063db43378309042a34241fa416d897633ec5c188eb0952238a08fcb9b1782231c1a982a9155e04ec67d80ff8c522ed473f407d832205b43c8835107720acc149818506fe0b1416180ff03ee067427c8bdf12b6183c11d8da7023e1dc44298b7d1c9e01f44f0419d978606743078da70ee107de1a883b90f22061416182b305263bc4307827512f103fe1bf82c503ee03fc27c8bd117be17cc682860f0f810b0e0c281fe8527358c241859c82db064416184f5030a1e441bf835107720b140b680ff0526256c4bc860f0d2610b424c86e9129d0a4e0c28274833b2e745e18b7b0c1e1a4c24c842c81ff0dfc16281f701fe256c4bc896f0976183c34986c90be60a4c3f240ff86fe08ec07f819d1b1613545e88c0f0ef6183c6e7419d8cae12ec5e88bdf0be60f640ce84aa83ef2ebc5ce8bc30be6183c34987c282db0d441dc8583067a18a46d38e9b05a61dc44168155023e05dc0b688531c2607dc73f42d382c23bd2163c27313b10b0e0c282c283ff28241b78b26830b0d441dc834d0a4a0b4c130818483230d440ff82c70586149c77382f1174e2f2c60084bb0c1e362c7788bfb03223ba43748b8085e30b0c2938ee7093a3ba425781911de2183c3748bc317be303c25d8aac858f0d442938ee702d50b0e4ba8371164d07fe1a886b50d3a07fa15bc341077107fe67d81fe83ef03240e38e4f08fa07da0ffc35103fe093e1fe80bb81761b620ffc30703fd05ae19e816a84770c444069017035908e67758e0b08163b72119c3530d69085e1f481270a95082647183f911c1004e00985ee83fb149c75a4013802622820cec79f058e16e432c84d682470bc41b583828027004c11d857f033a13d410b8123047204e40fe4123802608ec2bf819d042e048c0fe8013047615fc0ce82170466154c27a811b03761e2c4624123846613d4347800f0246082462f423389ea003c35182331dce08e609183e318bd08ce15b84f50d1e048c1878c5e842f08ec0ce80130afe13d410b8233047107f61bb837518a607f211cc37706ea141447e4217833a08ec15b8217033a13d42bf813d04ed085e0ce84f50afe1a3c11d800f0d4e1f3c009824f047208cc0fe879f06ee085a119c55502361f1411981ba849f0adc27a868f001e1a9c3e7812305861bc42d1824f1e550b0e27a868f001e0bfc16185ea842f13ec10b894c8473003c09185bd04720b0e10a8a92842f1fec4aa419d84ee15fc0098139047615fc0ce868f001e1a9c3e687cf0aea11b42dd8216833b15fc11d8013033a048c16185510a42106c1f1800f0d1e08261e88a8f04121c5a161c00f0d1e048c2a8852108360f4454782c30ce608e42a8841b0b7a0b3e2e1872084731c5c2908812846717047da419d802608ec2bf82cf04ee048c347800f0d4e1f5437287cf0db61a8c3f98239046604f431085590fba0f441f083e31e6202c40ce81c106d601ec18d844b06ea10844d442cf859e09da18ac51106290c9635180b086372ba457689a30c223c5218ac505149d0c3e1e88a8f05ff141428b8bc6815302a405982e685d3183c5f742938b461e7c3888b7305d20a4a11dc23b04ed093e127821505d20c3a127c5a30f3e1c4461d84b917e508265a882088477004c127868f001e1a9c3e787890f3e08ec00982ff062a0a0c320846c862b003c009823b0d1e1a9c3e7879f0f1215d417fc55508f204742908c23097207040dd884b03120f4461d8b530a7614e4599855d08b2167211dc013049e08ea178c7c7137d093e09c857e84771a3c11d800f14da1a943e687cf0afe11b42ba85bb15a20dbc4de423b968608ea07dc0fb061508ee34786a3049e08ec17880b116622d7441c860f16c10bc61f182331a5508ee11d8b5a849f15643418013001e1a8c16780b1049e0f8c3038d3d09b10b3e11d846c849f1a3c35287d70da21f5437287cf0db606a40aa82cf107a2cbc41d8b35092a12743ac863f0c8a16342b2824e859f156408e868f0d46125c0e0807b089a11241e8842109b208cc2a58a3909722d5c41185f91071093e30987f884771a3c0078dd1151e08541e8868b0afd004e167823b049e004c1bb82b8859f1efc00942b98a0a21a2127c6a3002613d4127873d0651093e444823b8a3a004a11cc4b70fe60f841e942218c1e3e643d78e5b0fce18fa10ecb1311022baa0f7c499089905ae3148ef082a307bc1b583751345051e3068146802717bc0b580130d5e2d22009c01302d61a8c2968151116e0dac4524151801e05420b5c5ef02d6088410e82b91e361f5430c836b06ea085c38e83f9135d0886110816b1e361f3c16386a3043a08e40f583d101620ddc1ba8f5d11f908e6110868f117e11b2110c0130ae90876009824e842f0dd41b589a683fb0ddc1ba88fa83d7180c79e416b9d2e004c00786a30d4a1f3c3cf82c70a5a05ac54b889d1532210c6a98921153e07ac54c8e970d4a1f5430c86a31542))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee2938ee70aee03ec780413f827e05645d740db9df23b3406d813f032205661ea83d9171104fe1eb83d916f504f609e813e82971adc284413d8bee17d4471412fa0421d9c2cd412b8afa053a055c0b701560b9a092c01104ed045e72083b5077215547df895f03b6078c0de8c2d08ba166a089c57701f63bb207fce111d32057473e40fb96ea05bc321855f17bd03d64fb836f162d03ce0ac8e7681e316245d640e197560f545c2409593ee17cc504407d904e2c5a034c59f0b32037c324804b890212ca01fcfb913b2144c441401180220d3c01f8b59062100461a7803f0022046c0928e4100cd00fe04a834700223e7c03e8095007e01a41a9804b0a520ed41dc82b31eda19a41d180f103c60c62025c7f302da12da01fc011012a0d4c01f80e107721554188804b0f89038604a83470022049404a803f06a60ed41dc82b30aaa258c83381bc807f004404a806906a601f4294803f096d025603e8011069e02542aa83b9076a01a429681290f1e252204ac527001614ba03ec2331f3e0044070807d0ab60d3c242809507be2d541e9409581c20254029801100fa0d3c38d87f3025203ea04ac01100fa156c7cf834f090a0c44089809516aa079a04ac0e1069e1a6400885eb0e3501f6070801100fa04f41a786990e9101f603e865b07d500de01b8295012a15c411240e1802221ac008854500d20ca40708f9f069e11fc15b40e182be038420184051c39038670c840b1e1d01f62ac855b07d501a608d80f480230d3c03e800b002239040ce403f9eda1ad433784dd0615004603e80ff0aa2004442b83090622201433a82f5025620ac070803f07ba0afc7548608807f0044135807d01fe004418485510cea20ac188812b0cf200fc13782e1084608fa01fc07d01fe0044184867b10ba147c2a8867510560bd41428857100a002c15486850b260ee41da864905621eec17185cd051e1f2c01f860901b2114403440119f3e01f407f8d3300fa03fc008885d01e6201426440f390ba19b426386770ce610ec2a8822b060a045c095800b0d0a383c0798201072e081c2c08598802301f407f8551045604ac117812f029609b416a8185002220aa097c07d025e03fc2a8822b09b6147c2c983b51eb208bc81080ff07720ed4159807d00160aa42a8822b022e00fc24182d50a9201a6034813f03f61e8209fc8ef0be62392034ccf300d104be03e80ff025e04fc117855105aa1194304882b03ea0a1c20182d08297094c1dc413f80fa002c1dc825304ea4082097d017077103fe03e80ff10ae0c2418882f5100a04ac07083bf01fe0c2433a807d025e1b7c42b88050cf604fc1d686c1171a3d5c23f82dc827f01f4005814b0a5d04be03e80ff06120bd4188812b10ae20140708675025e0afc26f83dd11f104be07f822d05ae01f4005813b061219ec18e84af158903fe7cf807d001604bc11680ff045e05847d5813e847f0b540c2412f80fa002c01f812e845b01f400580ff0a5d04fe09d813e81c33f5c070422b86ba0e9a09dcec3027504be1d2812f00d1089e5c08b91177e28dc5ff415f9e1a3c2c2088e1482970d4c5af407d9f3e01f207ac35101ea0ed206dcbbb07aa2e3a03ec06900fa1a8c06d83290a5a003c1a78eee827f3c3470e840520423c3a087c7e90965036e03e8351021e057c184879305ea052c06d87d105c6099a06dc35102be0c443c980db02ee003c35182d91dde3b9c3c8813f0745057e1a88b58821f0d4403e810f06121e4c17a814b04de09ac16c8250821f08bc03e8351001e043c11f8eee821f089c116807d001e07d41a886a30a4e1e4407a8f59060a043c0af83eb04561b8c2a984570b36358c679415f86a21a8c3c880f5021e0ee416c8e410296003c342815f04950a3e3d984a10c11092e0fa86a10495057e1a88791001e0e5c314815f1fa633ca03ec3a500f904fe05d81e30b3a04fc2cc427585e61a7c199839705e61a7c191424b8f46081c125424f91520dbc441422b8fea0f0411583f084770b042d740f5861603d40be42398bda17cc31242099c2e38142fd8e1e825f01f407f834f025d06163048db908c9057e11c815f0822100c704415f9c221014770412f825e15440058e41033a063c415815f030a0b548108f3308fe009c26385b1075a3d4c2c983b9076a185416c8d3f050233cc66881fb83ee17cc5e88be90ad2303a0fbcbdd17ea15a460e418588ae12cc30480b50619057e2a8800b1c8206740c7882b05aa057c0c284650c1220747a9415f877e0fdc05a848b02be13740b6882d0c110676022806702560c420c2c55100e613241d3812b1c8202220b6c4dd01f70f7407d412f801604bc09dc13b0a3213fc469413b91ba141c5e5412f869e002c2978eef025e383429f8ee908061f4c76f412f8822102c77482031dbd047e0fd832f1b3d040e22b87b081ff3e4c67d8347049d0386155830a80fb01f407084f504660ca2070c34f020603fc296816b0c020384179869f051d03861548e7901c217cc5e888e502762af2070c0e1023e2e7409d8ab081c30384464411f825e04ec08f412f9252061455e411f92b606145e8410381fe14b41a78bbf11de25d40818e63025e282459382850ef903fe07f811e81c3038425d8d8b086503fe1a98347055233ec5c1862901fe05b40fb819d0be617b45e6419d9dea06743068bcc81ff) (ReplayFast.packedGroup 6 0x12e235804b1259061e1a2811d078617040c34191a02a05962778c4e80d70d9c1b68b24809f00dc027806a828f05941b3406b8d46054405880370006003c0a383430d4602c42bd806a828b1554614406b876a0dfc3c086a5028a27e43ea855d0dca30dc2488cfd00d616a480641478f02285c0a3412982520d9a027c69f009d012e06f804a82a3000c2494147828e0f120a5cf8d006d04e6340814a806f00dc097c003072501ae1b3836d164100de0a8803700261a3c001800f0d4e1f54372862d00d60f141b683791ce204e44d489a30a6e1e02035c0130c5a000c007838503361e0201bc15100d6004c40283a50d1e06a4001800f0b6a1adc2a785b317ce064410b83c50d4e1f3c3ea86db0dca051c2e683d107c212bc01481f9048e00dc1b683791ce218444d1851719ea113475187091d7900de015812f093a07bc24d80371d450646035854f0d6e2f9c0a8868f0006003c0c885cd078a1a9c3ea86e5028f06741b683791ce20f9c4d88147134506761b3802b025e051c1f7419b86ce00ac791812e8323003c001815100d6153c00986b717ce16cc35184af1dce149c7878ea51dde0d645bf8e6d078a0c0424e802a831b000c2bf412182420a0a0a8c15109ea01ac00988f7012213d447b816f86f23eea048c00301220dbc7dd416d86f226c20b2c3790271056600183c4815b13140cd8db3015a1f120a8c013074a003c34786a50f9a1d5c78e87d50dca054400183c501ae0bac62e836d06f22f243c082211361035e1b388410f0102b610880ad01ad0546192806a82730db44d8412f93020dbc50f412994ae210452d402b8056261a048c505144501ae13b862d00d60244094837b06f2144447d412980d6024400185111225024613b862d00d609dc001812901221fc42df851d057102463f8837d0b7e3eea035c0030df2000c03585cd07a21b8404884990d6501ae13b83a50006003c7d087d50dca18643e787ad1dca0244035812f02720de447e890307f2241209cc367167a2462097c37d06f60d9c59e898a812302446cd891081230df45f1406b8d4a1f5437285cb0f9e1b6c41c849908321914226802d05420a5c035837b06ce02444c5412b922a1ea2094c517122d04861b98314823710743c340db801e087457940778aa2408a008c87d0a36140443c400380220d5c61780028023036c0088076802b005413440db8236048406d41238a56222a08dc12301b6001408d86a310ed03062bb80c0824b129c293412182360482091c0db00221b2a090c78f0249046e008833f002503ee3478880800700440018357002601da07ac60b0ca103ce0b280bc81e311fc67640e1898e3cca06dc011002502ce271866d18fd01de03b89c8814b2ae4810864a813b13e44a9401f808a09842568652802b011c04f8d6900cd000e09280150d0a000c090801f0f0a19a433a8f6d061604a4296839e80fb139426684e6803f00540928555025e01f41178015024a000c090812b214e00441cd80131cc22a9c00f8129113603cc127407d80220e6c09280150aaa1a14001801302420c2451d867b0cea19bc3c28be71eda083c553801f87d614b419480da8007005400181250aaa04ba001c12500063e1c3a24003824a000c185812906121f8c476812b00220e6c73086850792174c194852d0bb2176c291801e80ef0dbc1ba8ade800700441cd80151cc204942aa867b05ee000c09c811b1f922d443a281bb0f1605f40c082570e7e056c0c883bf0026036455386eb1e7e164c76c880b00fa02541398ec708063b2a001c015024a155400187470e89000e17b814f002a3984092855500220274188822f0ace0ca42968003014a098403b409d80360bdc0a782f50cf23984092801102520c141df8f53065214b43bc8003140601dc0ac809c80ef0e6c467880f07363bbc76b8aa70e0a05bc2f883ff1549000e1cd8003027a3c0a00fc39b00262a9c5618ac70f922b2a00ec2a701e100560928011002a1d143a380130ab6153c387801f10c6216c427885f088e214200ac125002a0efc01382850022004c1cd84b703d6007c55380f51dce149c77c801d1d99007e35a8f6d003e14a200ec3d901c1005600a801d016600441cd80771db503865dd82c715e902ce0088013154e2e0c00e87050fb622ac38e828b1141007600e86e9024a0044009839b1cc22a9c1df84b71dce149c0ff80f50be63c0a00fc66f11d9007600e83cb077e3d4c09284b7002206441e48027002a007c1cd82850166038411c83f481c312bc2f985e917160a9c5fe84971ded02ce77d8f07106603841ec8bb302d9007e008801e803b0efc09284b700220e6c25780131cc23b9c293801c803f007c2a783870e0a007c21c871d024615743ca40778e3a22843068590803f22ac570836f06ea1c7409188a102a214dc569401d954e089c77f401580220e6c0928191001a00542ad87470e8a0efc25b88c10022004c1e4839b0c52398407d4015824a0644008839b031a1d1400f8077002a00745948a030e8e153c00980b31cc2218c42d884f102220dc3ec8820831b06342468e6107f9063609283bf096e0f240c880110736004c07dcaa7031a03ea0c8c079078e1d120c6c54f1e7e1384247855681671d1410380b30c65061615a82e682df2bfc0c683891f8e2b420b6cbc1176e2ef20afc4170cba1a920acc25b0e7d)) (q (ReplayFast.packedGroup 6 0x71c690408788de0ff2011c347068614bc09d808701820e5c032870b0b9e1a7c1268023014640c40878d6105f617844b485590165028e1a18e95018a3ad470683b901920abc21e8ec108de028a062c1c7038a39e46348e8c81830d0c0934087868e04ec2978343010e40c47258129072a3a5406085cf0d3e09340118eb506860e9418982811d82090c81e874f018a3b441308e9f1dde0a4400280f4818314bc09d80c082530d0c09d852f024f049c417870a810f0d1c09d852f0686021c060c8250e15021e1a1869f0046049c04385431d81021e09383970686093475a8e0d06260eec7d986ed1d2a00bc73180870ec604dc096853300920302093c343049a3ad434f80230b9e0e941898ed7085e0ec466c8c69055e1cec746838f1d8104760338ce3097d04462a8852102223c641f083ac80c7018c441408f8696024a031c8bd0262040404787ef10dd0186126869f05c207ac03187ff1f52008c030823481fb1a7c65d824d01f9045e6f6848d022e0b6431741179bda123469f83b2822b0efc11440858d3e0212083c9d9020e2422087c763037103ee05f83fa81eb27b444181e91211036e1dc83b51c820b641cb80f501b503ce33b867b1c1d02ce0a1869f0046093405980f3075a0504043c2fb01d6021a079c017029219ec3db4093812626441b78a3081270de415d406385c2000c34f824d03d61ffc2b98063012502ee16a823c812708d431580270e29021e1268d60810b358407587b680d70f641eb8b2c809f02dc05c86328047008c17c82450f6d00460098007800617d4003400990f60ed2003c06b0d060544004855b0b6a001c027801107a20f7403a846b09ea0c5c37087c503761a9423081890f9e3efc2cb81a280eb115c22c832d1f7d0046035800702a21a0c00486e7002201d4042856f010d0216042806b000e1b840a880090d720b54043815b1d0e066c003806b02a21a0c00486e7022e004427a84db0d4a1f3c3cf814716e630ec10a85db0bb2024c05d806704ca32d205dc26904120b142028cf4812733740fc8f90810f0fdc799848b186d0216035800702a21a0c00486e7002201d4042856f07f501d67df807503e90216004806b010a066c1fd40858d4601ac34186b903ca1a8426d867d1d0e0fea03ac08500cd00460938086800f001c8388075000e051c3c081f919ba183c37740078d460544004806b023a024c37080110d4a1f3c3cf8007028e181461d8f2f07a236ba049c55b0376225c5f2852f0ea5001e35186e1023a004435287cf0f3e024c03581510e1e051c6e88c3b042a0f44087850b024e045411d89e30d0602ec003821301e5001e0038fc31b4903ce105867c817736bc63b8f18812702ec03580091fde03cc36f82e1012503ce1bf811d0dc2004435280fb0dc2004407986a4823b0544004855b00d604740dd88970dc22f942d283a709ea0f4446f8146821f19b46d740f39dca1f5430c8147075e1f343ab87cf19ba0de40798a1903ce298a07dc7cd0eae0f9c4498a1514c20bbc51540f38f5a0de41b38887112a0834449407593f61aac353868f040101ae03a8147078a01ac1bf8b390f0101ae035812b00ea0f140a386ab0dde02b63078780810b03746c2407582a2002403586050ab61a8c7be812b0a6237946f186c280d701ac1d2807506f20db44d881fb136d01d60358a1b06ce22fc094406b82a20024027c3e5094e18145a882e11aae0edc3b4808500e900263c0800913f61f542e5802b0306013c1bc8bc4809f27ec3ea85cb009e0dbc4c04009801216d43048151015a1eac644806b090e00340f18f6f029501ae61b806b09d902b60a880090d46043c2ae80ad05be0b640a280fb0a7a03cc06d40ad8fbe0edc68a80ac821f24b4035888f076903ee0ee865481eb131407940db828a059437540ad81f60732035c0bb186e195408740098f020024402862705c201ac07a839280d727ec3ea85cb0f9e1e7c0278379136217f44d1404f944e060c50f4009815a00240a882e1076e2d447be8627028a076c0a583a3033a0af4370804f0d4a1f3c2ea806a815b054417083b706fe00245a88f7d0b6a32942ae8627017605140ed814b074602b430a819d057a049c21b8269004e08d2035c79f16e601aa004cf7d05c20024402862702fe1a8c27e839301b603d607a8be081b71a242da80db0fc22a3a004c5b507d605447be82e10aaa2d441db81ef0012189c05d81452032076c0a580bd05820af40c381bf0e6a164c78688911d05061e772818683df054417083b706fe3df4351852d0db905fe0bf81ee830f061c004892a8403145c55d41fb93f61f3c3cf8b730b461f5437287ad136625f43078f4b1bce08647ba863e83f327ec3e7879f06f20d9c2d18b73070a1a2430785fe802300441bc888c83df29bc52d83db149907ae1708c6283cf0bbc51741cd9132296c4388a4c81f70de407d419d80ce338c021854a805739c4015407d8a9e01f20cdc4c710d906460e6875a830f1e7c0c88379030d0646526873914f1061e5008739139d03ce5a88555086203ca0bfc37902fd060e28b849707ae10520bfc9ef139e0f6c4ed40fb910a267c4e789db0a2a03ea095c6a30255052e0c88144806f00dc0c6404f8a0a147446a404b8e0e05fa01bc04f09ea052c0a886a30162012c01b800f0306061c76141838d462e940c1884111ad) (ReplayFast.packedGroup 6 0x1b5c08584cf00fe10fc3b6858309ee3ad42938bed204101fe73981c70032397c01682031d5e11143b68583018901ce00c8e5f0366030c01680af0df61cac5fb8279087e160c3a840618032397c07281b3006a00b423387131e9a0bb403f810880a300b42c1859303e6072c75b40299d6602bc01483bf00a2011c03383f107da0b546ea875d0c0e154c0d280611d76140c75c8d971266003c75b80ff0c6e07da028c0811d6500a67598eaf0052014408b81c301723abc2c18eb30032397c01680af05aa0fdc758801b00e211c422080671d2605c4068876d1ce6392402b9049035209e43a187290e5e1c342c2842b093e184c31a80d91d7501460148eaf1d663a4c08b801905aa01447398c7502e20212028ceaf1d663ac4220847100e203442c180191cbe00b40578057038e1db47248073209206a413c87430e521cbc14c870d0b0a02f4215849f091a184c75d403982e21dca014ceaf1d66100475a40198032014401480390b3a122c3b74051803200947994043880e3ae200cc0511d5e00e475a8019005210042048eb31c06010c00181350aa203841d6405180723ad41018049824e3aca01cc029009200e4757805109ba0efc38d83cd0aa6181c05d40818102380a024c0af1b8e006600c80290aaa167c0608eaf023600660608eaf016e006472481b71d1201240d48029015e054c75a806702d239cc04680e90b0635146a3845308ba3ac47a08eb70a6a13ac23b81d08183080c06040eb8e5a1eca060c0290aaa02bc0608e0301de167a060ceb30103104475c401980520064757806d0032080c757406d8ebe30da00cc01901863a4a00cc0191d6a00e60578623016d00661e880290aaa35146a384f5007239cc2048e0300da05a43ba8019075900e601c81a901821bf4040843f088a350475840c1835200a42c1802d0ad609e4749406d81d6010c0b4806c817f04747574029815e03043118e0300523abc05f84051d6502fe0148eaf017e03060608eb51dce0d7c18f40ef82ee338a014c051018235146a3871b005204347d585ab01de1a6c77381fc821b000c3cc40299f0e0efc0578029021a1c0c7018eb907ee11fc2088eb280530304028871b077e00a408a824081830304759812302533ad4093c40d1d71048e26e8eaf0182046e75980af0c46045e2028e028207192475540c18182031605787508183351c06081030189037614a811a818b35146a3831d0cda19ec80940c189ba3abc05fc153016f0474701402d805a3a4a03ec45f191901762018eb8805b0554057802d1c060174739815700f901760aa8c6900b901f63818e5e80bb00b47018155015e017403e4085815e01f64a590a51d6e397c0578ce31d5e00f474481ab2062392406180c505aa3ac202ec02d1c0605540578702805b055402d816305fa397c075802d029e05340428364805b016c0b38eb501ba3adc0b18e5f05fa03240aa805d1c9201f417980eb01823abc016840505aa3acc7998c691d6202fc74481a9018901f602d81631cbe069c17e406d800604ca02ec05b01ba058c72f82fd019201540aa81170316076474481df1d5a02dc02480731d6e072c075831305f20bcc7e7812d035201f41408ea7054a0da402e8af90a6a0f1c758405d86d201b402e836900da06540e78fcb0ad9045e33c866f1a8a351c0aa883505f9037674981171c0502be06e8eb3015e3ae42018fe71d5d04762058eb881bb037406f826c822f055417e81632156397a089ccb319621b0a087c343022d041e0018a5281ff13347e6802881f728d436140f581921d0a079c681083e1ae433e40ed954e004438240db8912313421a8c83004f009c00d823480ff1bf41bc807e818b0ef4222821f0da60202060c4dd16fd02ce6bd8a728147041c4c8408f801e3d2a043cd49089e0f3a03cc1c1037a03b44b44065802201940c6406180e601e4234405998ca3cdc325402385aa40847d58462802f0d0c0118017068e016404380610a5a121424940878c0618b4170801f04d901861a1808f002e01642a8811700c208c440a80db059e03ec2e840618aa21a040304059811e00141a1834700b101be720811c8047005c011825704b60d1c1a1909500de14b41948eef1fba001415d899080df0d1c05180928047008c00b8347068601bc2968329026212140588087000a048a043c343049a0d1c0b5406f802e0d1c3408343011e001402c806f193e036a037c343002e09340478005212a008c0518253010e01ba051c03700ef0f8c212406f9c223b141898b091da61d8c09b80cb053639f474780ff032101860d7803680b314bc09d8eee8047005c1a3834300b214b41948e6300460d1c194852d049a0d0c08080b102d5016600b8059049a01dc1fd4059868e0d0c297813b108a044c011c0051ddd006633680f2802f31241a18019004601841268397072a0d1c7c6843d002e3584333848b00b20b242ce40598a5a0a3c207401798920e5c0a68017003209341a1857d0ef10066624839700460d1c1a1831300b240c47c682e105be09840b080671d32393400c80170086150c0a68e6504f609c473e405981460e5c1a1831307720b8421e816108de3ae41358e111d32016485380c91d8a01bc1dd82a3207a300c0e381c51cfa31a474740a386861bd41a18c610b060ee41d282e104a6058474c8e111cfa03fc75080c90062))) (q (q (ReplayFast.packedGroup 6 0xc0c28286e70de5013e28280030242012c02486f309ea23da026c0030255012e0018517005501260b78090808f000c1c2404586ce003c5b9401f800600b41b6801e8087000c00f403f8ac613dc1d440358be218fa014c37b0059007e016837910e9003630181390c06003401a801f05ca147c014401f8c060292006c035008600340238c37008a00d40018603008e192c025803f001a30dc021859b0aa20404098801f0091012e301900f1b9a036a024ce6b1cce10446fb40478162010c0238035008b000c02280490d6210841bd8a4a80930dec53440478c0600d40438043000600fc02481010652011a024c01f0c0600d404382cd0d022182023c1310a5a39a2022c97312c210844a74043803e1a04301800f03ea3efc0a8403f807e00d430185210086109c0228748808716ac0f2403f8c06010c022801b007d01163da84e88087180c0218427006a00342cc85510e91010e30185ad007f16ac02c401f801a00d43018681003e00fc27484bd0ce219e4335804703321e6a01fc60304c2194c2568d97007e00d42e0801f04c624cc3268d0d04ae02c43ef8043008a06040d08019035a012400780131d8a3b4c7268ab70626025a024c1a11f0e25cc4b0894f03e210847458ebf1daa0da449e40458c06000c00f82631266003402185990aa202c401a87230e0e32ec02c40438c0609843298263094a095c00f80350d0216540b887b3200603ea00fc00d006a180c00f84e9097a16b4023809f081e0fb2006c04d0c06010c00680b10d6a1ab4172825f0091003601a84870c06010c02680450019010e02180b50b01003630180350d02078c027800d0c9a0cac03440459f1e00d43018d9700a20134001848709a632ec17280fd00263e1c02181e303c2003402587210e0e0604022832908f6018a025c23100060d841318111009501460268003124602c4249404d8b26163c01a86030c96123c34082cb03c603ea024c04f0c99010e7c78f511e9100d61f284a70c0636446b3848f006a18ca01fc281055e32da01ec1010bb900e68188078806b16ac7f38426805b21cc1b7888680531a1c65c402186f200fa00cce93004200d47248eb30032015c02a8e731c0640c40b88128803300a40108eb30b0e034416a8eb108ee072c03880191cbe00b401c81b50e8500e601c8eaf04fa3aec1508eab004200d472480391d5e01346a28d4700fa258a01cc02100ba3aca010c0430042080c757802903960b5475880191cbe00b401e805100923924061844517ee020437d86f70abe3f9407c846700aa39cc701847f03b200e2028c2d51d62080c75780191cbe00a423b80511c9201260578d451a8e0122028c3bd088a2fdc369842880933ccc00d872d0f1a1cb43a88fbf011500f601e82d51d62080c75783bd0052006472f8e890a6a185c39281ed07aa087a01ec0191cbe080c757803d00520b54758802d00923a2407381ab0a6a014408540498086080c757802903960b5475880191cbe00b46a28d470092160c0408e4900c20324701804101d5018601680191cbe0b5475880290396080c75780490b060204724804300c239cc6758066810311143b64067808616542c1802105aa3ac4014847703961574038802d1c06015407a81a9034210e42658f3280c3010c02485950b06006472f82031d5e00f416a839d03523ccc01283c9033d01260578f3904063abc16a8eb10032397c0168d451a8e01240ec8f571ce603940428e4908b60184067810280c3006472f80e500ae10fc01082d51d62080c75783bd005211dc0e58071005a273484e870d08523ccc2af85690ade2ea2024c2031d5e018405b804920923922024c0430042080c75782d51d6200a423b81cb00e2006472f80c303661114024808080c3080c00c806700c22f946d940678042006472f82031d5e00f416a8eb1005211dc0e58071005a380c06490f080c3010c1018eaf05aa3ac4016806709461704724844500c205c445d4067808602bc6a384b10b16149a021c20300863aba028ccc90c2d00861018eaf0052157416a8eb10032397c0578299017e380c23f8f3307fa00841e480bd00a23ad405c8c6b0a8213440ec8e8906c614d45c98ba080a302fc70180af1e66006c033829908fe008405e82d51d6235146a3817100a23a2403081db1c923ab414f82ad1d563aec075833880a302fc7018029015e3ccc00d806702e239cc04c82d51d62080c75783bd0032397c01681ab0a6a064c30b876b0142087c393843f00a2031205fc203017d02e600c8e5f1d6a134416a8eb1005a39cc0c080e52062021472440299d6e00a43af8eae805300a4021c0431d69021622287648103299484e402980523ada039c7010d2e1d2a01ac0191cbe06cc01a4029815e0064040875f09160fdc1e48073208200a2039c76717da01ca03fc2050aed01ce03f848b07ee0f2400d80af003202043af85270a5e152c6d98579011605f40398e4880ff1d9c24583f7015e0064040856f005201fa040c48b0b2612c41fb87670aee15342b3807f97da149a024c02d00ae01543f68e7302e2380a01ac03500923ad201aceb3018e006472f8035005a01cc70182d51d6227a4503407380e63a4c0578ce302e239cc0e38eb30032397c016875f1d6e0b542c38eb108861db2039ceb300ba3aba030c0191cbe06cc01a802d1ce603940e3806100e6) (ReplayFast.packedGroup 6 0x335c053404b803e012c24586bf0cca0b542c9807e80971a0434183eb0095007e00f80610066012e05780a88067080c02f40259cea34d200fc6830d02007c33f805f004604941f5401f80be016c04080610046007c2058cd71a2e160c20580330036198435e864d004a334c3b081a902a1007e33f8683024a19fc3418527003e11dc6a08dbc803f341c03d8cc702ba1294256801b1afa015431a80851b963e1c0258da9058202f40ed8ce9202236f429a8561194e05e400f408580361af46dd408180b601840408ccf010a01ec6f0408580c2104c6f440819bd2006c6c486810d06102c6e28951077e0fac6898c811a2210fc0ae8080810713e408c408181ba34da02dc06100be008c33f868300b63b9c011805f00c2016c33f868300fb149c6ce405b8d021a0c25383eb00b63652030c6bf0cfe1a0c030805f0d06008c33f8527094e1a041f58c3f027e13d4248807d0dc2003c0af407d800a002c32e841680c3312c2cc8ee680bf008c028c01b0675008e028801b04d21a04341805f004630fc1df8d108047008c02f8c470806314202fc02300c2017c6e080991bb5017e03086810d060fac01180511aa2017c35f86bd077e25446888ef318fa34c42e7811e80c31154028801b04d1014e341868107d61afc35e805280bf008c00d8d83186a10446c640578d0219fc3418249175d014e4a880ba80a3008c02886810cfe014c0b08dda80a7014402b8053212a021400d8d8d1a760a246b8405380be015c00d805300a201f4789809b064e104400d802300aa36346db8cd303a601840408dee80fb015c00d802300a60334028807d1b1a34ec6b880810d9e37bc5058dd280fb1a0433f800f0969017e02b801b04dd00be340867f0d0a00bc5b2405788aa014e02982551871014e628800f0cfe1a0400d8c350046311c31e8c0d0d0a29ec615405180a6014401180570bbe376c6f7805f1a7609546d1405f8c760a843408683080a37241f58951087e020c642405780a23142029c05100363632028c01b00a230d401184111b05014601180510c7218f42ef8ddc80a3015c01186810d0602642088dc10e36177c1f5895100a6377421f8c7d00a234c202bc0230d021a0c623863d013230fc1f589510e36177c21f8c1f00a6315461580518542020a027c4070816312a011c0230d0219fc342800f016617cc0ff40318d0219fc0b0824d001e006c340867f212a0254076839b1a5235e41448d648053006c02b8c7118ce0a24636402380be008c014801b04de00c400d804f0fbe0e6a018c349009d008e628807d00be008c014801b04de09a4126801b1b1a36dc01886bf0d7a345c02881c9075605540bc8197036a044a03ec0291a7501ee33f868302e614b2035c683009a350a02fcc511bc6017623f8fe7015d008e02e86bf0d7a008a02ecdb7003636341db8d1707561a0c2ba86811e7637241ea806b166500be10d8a4480530b6c03d802f00fa314405780a908fe198c32f82551afe00cc330867f0d061a140128cd300ba14c42c18d1702ba00a43b0405d803636346ac829d019601540aa834906b2333402f8d171b6e1bb40e383a100ba37a423b82d51ba501f603d80870d021a140138dd4805f01ec34086610cfe30fc6e480af010e370c017802506b201f466340878d02198c32f867f02c209542f1402f8d02198433f8dc9015e370c12a8025198e00bc03ec13d02ba341a017c01b1afa352c14e80af1b86015406581550692211c6668ca71a0e36a401783a10dda371416a80f91b7901ee03d82db1b2901ee61c805b8816368a00dc6810d0a016c03d8dd5010e006c013826a803719fc341801b010e01f402d848d1fce30fc2038c4b0a5a026432380df06b20612043c09f04ca366402d8265091a3f9c045807c80f7006c03d407d8036025a03dc25b04b230e202dc05b0d0219fc35e807b04ca02940b08da280f701ec00d800f18a101ee02d86bf0d7a008c03d405b8cc6197c02d85e280f7006c340867f0d0601ea02dc6bd00361afc340867f0d06096c1298c5518a230ac007805b017601ee1f5813f187d016e007801b05aa310c340867f12a209fc61f8c310b6e17ec605401b8d7a0b5435f805b017625442318f3300f61a0434280270035016e340868307d6016c04380f100fa104404c8dc0810f1a0434183eb015619fc34282e10122342a03ec07d1bb5006e799801b2042080c06f867f0d0602840558155015e02a429385930112102c6428de9010e345a044c6830cfe02bc05485270b2602ac0aa80df18f2341c6e2808781123ffc0e581a91a4e021a057c4131cf502ae33f8683065214b4054cdc3014f102c6f140a1806600c4696409f84b6198c32f847f20423dfc2f140998816100c623409798a209946d140918026003c742408b88063652043c0ab0152198c32f80df01c63fd417340858d0219fc0b040819bb63144399807d880a372203cc0d3014d01ce003807180061bfa034c5e50b42002c3ea86190d21012e025807280cf012c110406380962152030c04b08e9017602586d480b3041411b405780ae0a4414a8d5e80af347c1468d2280a30edc398402582e6375401287b9009f1a0c33f852c80170014005404b8096000c3fe836d1005012e1bc80031035002e00586aa8093000c3c0400b8a0a013c025804900a2187c00586f280a3013c02580490026)) (q (ReplayFast.packedGroup 5 0x227c6c940018022000c351800100420752000c0110002085400e8003002617dc00f83848027004400082150006004c2a380250d121a3c287402586da0164021401f95920cc402c88a680270074001801301ae0e12008c1510026004407b8003001e004c00f802506ce00b428e87811f321ebc1628d00804b007c001800f002204bc347836d0d4e0de43ea86e50f02268c17489b0803f00740ac401180760042000c011006e01dc0088151001e00740018001009a1aac3ea86e5003e0f442e680238f0200ac1e28ddf07e5007e02686ab0faa172c01583c5093a1052000c001006e181c7df86730cd219c433a80f300ea01b200ec0110d4602c40a84011802201cc236401b93f61f3478e87d50dca1a2442c808f1e3e1a541c6838b00c500560018a748003006c00f80150002198c32f801d2041005600d8001003e198c32f8015003b09742f1401b80360ee4000801b0d7a193400f86810cc6197c33f8da302c2178c12b8030802b014c000801b0d7a193c35f86810cfe1a0c0b086cf1bde36346ed8dc908c618ec00e400180460004131801e8003007c011801502ea05ec025801b0d0219fc3418001004a27dc4ec83d90052020c6f18dc3012a009c19d40298d7e324c6568ca700d6009c2cf4025803e008c00a81750d7e000482481bb06b20d24025801b004a324c64e8c8f005e0a241d58c990732328a012c01f004600540ba86bf000241240dd83590692010406a808d02f6012c33f86830d0a0094017802901063ca2014c01b1b0e013c14483991ad9009669a80251a7604641cf84f917b1000600f8023002a05d40bd804b0d7e19fc34181c1006600a4000803919f2319c69a81b3013a046201cc01f004600540ba86bf0382012c02b817b006619fc341868504360d241ac8a59123a29140d883990106013a000c01b1926327414a8000806719fc341868513b2028c65684f913c100560258023003e006c35f86810cfe1a0c35e868504c640c401c8101006600f46498c9d052a09740288113002a0252028c6bd00361afc340867f0226324c64e8ca7000216dc14a89f6809f006c6d88d870756343a025c1510d06008c00f801b0d7e1a1401c87df0692004a019c01f0d061a140ba8130804f1a0434186cc8047368c011867f0d06014c6ca840700f9008e00f86810d06008c6cc8da30806391c6ca40238cfe008c3408da302c2006c34285df04ce009c79940238d0219fc3418051094e368c1f58d95001e04fa00fc01f0066008c02e80508067007c27a8033187e013c628401f803e0154625401f803e012c02a875f1b85015600f80230036335c2c9833a8097017c011804b094e) (q (ReplayFast.packedGroup 4 0x600386a300021ea4006400186f20002006c00d06260004175868f00060de41b683730d521f343ab8c5d001e1e04009801b003a0f12006c00f025e002c000836d000e000c009837306f2012400a87cd1e3a1f543728019092600ac40083250a1a019c1e2400780921a2400c800d0002000c00789fb0faa1f343728f1d06f20dcc00f8d5d1a9e201c003401f86da0de4007800d136621044d8401980020014190400182a2000c3c080030002151a00ac0030a8d00060008003070a0d9c2888f6b0f9a3c743448003011e2164162837f076e15fa000c005000200340384001802a3df4412834300010056001802b000a0c940838015147a14347b587cd0fae3c74368803f1061004e0b68366800f396c42c808f1e3e0a7c0eb8062800b0194009800500063372002c013000a00944d84005831a004c003800500161f5437280210c7e0064307801e804300641b68020804b0db400c4021831a001c009800b0f9e1eb43cf8005074a26dc4d88b7304463e5c047401f86da26da00cc18d000e0d0c0018013132601a44c5824d003225f41b3800700161f5437287cf0f5a001418983a51e3e088c03c808e80270de4009801f000602b41b3401f86f2011a009c379008e0634001800700161f543728d19006a034c3e783790f5a1e7c1d28367008a) (ReplayFast.packedGroup 2 0x1857f00020d6c0008347001200045f683648003000c049818d000a01c4003800102a2002c3ea86e50d4602c4087800300450006003800100060034290800f002e2d440a8400f800215441a1867300de063a006c007068612140a840078022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32204 : (runProg 6 (evenMask 217) (s32204,get4 s32204 0) p32204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h86 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s32204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4197 u86 86) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5306 u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1829 36),(R Z5852 u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6789 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R (R Z4780 u86 86) u117 117),Z269,Z269⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5420 u93 93),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u71 Z2012 71),Z6090,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7287,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,(R Z4931 u86 86),Z452,Z452⟩,⟨(R u30 Z1305 30),(R Z5559 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2248,(R Z6308 u80 80),Z2248,Z2248⟩,⟨Z3382,Z7791,Z3382,Z3382⟩⟩,⟨⟨(R Z595 u80 80),(R Z5197 u86 86),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1554,Z5736,Z1554,Z1554⟩,⟨(R (R Z2453 u107 107) u127 127),Z6512,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),(R Z5330 u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨Z2848,Z6884,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),(R Z4813 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z5438,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z6132 u28 28),Z2058,Z2058⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7529 u28 28) u116 116),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z481,Z4953,Z481,Z481⟩,⟨Z1372,(R (R Z5581 u93 93) u117 117),Z1372,Z1372⟩,⟨Z2281,Z6356,Z2281,Z2281⟩,Z3446⟩,⟨⟨Z647,(R (R Z5222 u86 86) u93 93),Z647,Z647⟩,⟨(R Z1604 u127 127),Z5766,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),(R Z6560 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z5348 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6922 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5502 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),Z6192,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3207 126),(R Z7648 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z518,(R Z4982 u107 107),Z518,Z518⟩,⟨Z1423,(R Z5617 u107 107),Z1423,Z1423⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,Z3517⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5241 u86 86),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R Z5787 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6610,Z2596,Z2596⟩,Z3828⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4709 u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),(R Z5385 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1969,Z6040,Z1969,Z1969⟩,⟨(R u121 Z2950 121),(R Z7128 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4889,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1226 84),(R (R Z5520 u93 93) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2183,Z6248,Z2183,Z2183⟩,⟨Z3331,(R (R Z7746 u28 28) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z555,Z5034,Z555,Z555⟩,⟨Z1443,(R Z5637 u127 127),Z1443,Z1443⟩,⟨Z2404,Z6452,Z2404,Z2404⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R (R Z5283 u86 86) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5819 u117 117),Z1746,Z1746⟩,⟨(R u99 Z2659 99),Z6690,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4221 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5310 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),(R Z5857 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z6840 u28 28),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩⟩,⟨⟨(R Z294 u86 86),Z4786,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1077,(R Z5424 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z6100,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z7322 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z461,(R Z4935 u86 86),Z461,Z461⟩,⟨(R Z1336 u94 94),(R (R Z5565 u93 93) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,(R Z6320 u80 80),Z2252,Z2252⟩,⟨Z3388,Z7804,Z3388,Z3388⟩⟩,⟨⟨Z599,(R Z5202 u86 86),Z599,Z599⟩,⟨Z1566,Z5741,Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z6522,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4377 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z894 84),(R Z5334 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,(R Z5972 u80 80),Z1893,Z1893⟩,⟨(R (R Z2872 u117 117) u127 127),Z6888,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4824 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5454,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z6148,Z2071,Z2071⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7572,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z485,Z4964,Z485,Z485⟩,⟨Z1376,(R (R Z5585 u93 93) u127 127),Z1376,Z1376⟩,⟨(R (R Z2290 u100 100) u107 107),Z6366,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3470⟩,⟨⟨Z652,(R (R Z5227 u86 86) u93 93),Z652,Z652⟩,⟨(R u30 Z1609 30),(R Z5773 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2524 57),Z6570,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4467 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),Z5370,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6012,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2920,(R Z6961 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z339 7),Z4866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,(R Z5507 u127 127),Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z6212,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7654,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z525,(R Z4987 u117 117),Z525,Z525⟩,⟨(R u84 Z1428 84),(R (R Z5621 u107 107) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2377 126),Z6416,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨(R u7 Z713 7),(R Z5245 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5799 u107 107),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2610 u116 116),(R Z6622 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨Z194,(R Z4742 u107 107),Z194,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),Z5395,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1974,Z6048,Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z7159,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4894 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5535 u93 93),Z1235,Z1235⟩,⟨Z2188,Z6262,Z2188,Z2188⟩,⟨Z3339,(R Z7759 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z574,(R Z5041 u127 127),Z574,Z574⟩,⟨Z1461,(R Z5643 u117 117),Z1461,Z1461⟩,⟨Z2413,Z6472,Z2413,Z2413⟩,Z3663⟩,⟨⟨Z771,(R (R Z5291 u86 86) u127 127),Z771,Z771⟩,⟨Z1758,Z5826,Z1758,Z1758⟩,⟨(R u36 Z2669 36),(R Z6702 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4248 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5318 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1837 36),(R Z5863 u117 117),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2828,(R (R Z6846 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R Z298 u86 86),Z4793,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1082,(R Z5429 u93 93),Z1082,Z1082⟩,⟨Z2030,(R Z6112 u80 80),Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7392,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z470,Z4941,Z470,Z470⟩,⟨(R Z1340 u94 94),(R Z5572 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2256 36),(R Z6336 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3422⟩,⟨⟨Z620,(R Z5206 u86 86),Z620,Z620⟩,⟨Z1577,Z5750,Z1577,Z1577⟩,⟨Z2482,Z6532,Z2482,Z2482⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4405 u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R Z5338 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R Z2876 u127 127),Z6892,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5471,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z6162 u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z3120 u128 128),(R Z7591 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z489,(R (R Z4970 u93 93) u107 107),Z489,Z489⟩,⟨Z1388,Z5601,Z1388,Z1388⟩,⟨(R Z2294 u100 100),Z6382,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3489⟩,⟨⟨Z657,(R (R (R Z5231 u86 86) u93 93) u117 117),Z657,Z657⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5778 u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z6586,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4584,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u67 67),Z5375,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1953,(R Z6022 u116 116),Z1953,Z1953⟩,⟨(R (R Z2929 u116 116) u128 128),Z7012,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4873 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1204 u20 20),(R (R Z5512 u93 93) u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨Z3318,(R Z7693 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z5016,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,⟨Z1432,Z5625,Z1432,Z1432⟩,⟨(R u126 Z2386 126),Z6430,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R (R Z5268 u86 86) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z5805 u107 107),Z1712,Z1712⟩,⟨Z2620,Z6664,Z2620,Z2620⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4750 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z5405,Z1027,Z1027⟩,⟨(R u7 Z1981 7),Z6058,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z7198 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4921 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),(R Z5545 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2213 u35 35),Z6280,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z581,Z5048,Z581,Z581⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5649 u117 117) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2425,(R Z6486 u116 116),Z2425,Z2425⟩,Z3674⟩,⟨⟨Z779,(R Z5298 u86 86),Z779,Z779⟩,⟨(R Z1762 u100 100),(R Z5832 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2677,(R Z6712 u116 116),Z2677,Z2677⟩,(R Z4056 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4255,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z5324,Z873,Z873⟩,⟨(R u36 Z1844 36),(R Z5869 u117 117),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2833,Z6874,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z305 7),(R Z4798 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R Z5434 u107 107),Z1129,Z1129⟩,⟨(R u36 Z2042 36),Z6122,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3034 57),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z477,Z4947,Z477,Z477⟩,⟨(R Z1364 u28 28),(R (R Z5576 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2260 36),(R (R Z6344 u80 80) u116 116),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3428⟩,⟨⟨Z626,(R (R Z5213 u86 86) u107 107),Z626,Z626⟩,⟨(R Z1600 u93 93),(R (R Z5757 u107 107) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6550 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4420 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5344,Z935,Z935⟩,⟨(R Z1921 u117 117),(R Z5990 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2885,Z6897,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z331 71),(R Z4837 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5487 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z6176 u80 80),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,(R (R Z4975 u93 93) u117 117),Z493,Z493⟩,⟨Z1392,Z5610,Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6392,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5236 u86 86),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5783 u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6596 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z5380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R Z7058 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4882 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),(R Z5516 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6234 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R (R Z7739 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z548,(R Z5026 u107 107),Z548,Z548⟩,⟨(R u84 Z1437 84),(R Z5631 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2393 126),(R Z6442 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3579⟩,⟨⟨(R u71 Z742 71),(R Z5275 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1726 36),(R Z5809 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u99 Z2651 99),Z6680,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4775 u86 86) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5411 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7253 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4926 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5551 u93 93) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),(R Z6294 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3373,Z7772,Z3373,Z3373⟩⟩,⟨⟨Z588,(R Z5056 u127 127),Z588,Z588⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5714,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2449 u107 107),Z6498,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3696⟩,⟨⟨Z811,(R (R Z5302 u86 86) u127 127),Z811,Z811⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z5837 u127 127),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2731,Z6744,Z2731,Z2731⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4199 u86 86) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5307 u86 86) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1830 36),(R Z5853 u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2809 126),(R Z6808 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,(R Z4782 u86 86),Z270,Z270⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z5421 u93 93),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z6092,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7288 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,(R Z4932 u86 86),Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5560 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2249,(R (R Z6312 u28 28) u80 80),Z2249,Z2249⟩,⟨Z3384,(R Z7792 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z596,(R Z5198 u86 86),Z596,Z596⟩,⟨Z1555,Z5738,Z1555,Z1555⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4369 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z5331 u93 93) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1883,Z5960,Z1883,Z1883⟩,⟨Z2850,Z6885,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z315 7),(R Z4820 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5439 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z6134,Z2059,Z2059⟩,⟨Z3071,(R Z7559 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z482,Z4955,Z482,Z482⟩,⟨Z1373,(R (R Z5582 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2284,Z6358,Z2284,Z2284⟩,Z3447⟩,⟨⟨(R Z649 u93 93),(R (R Z5224 u86 86) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5770 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4453 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5349,Z943,Z943⟩,⟨Z1928,Z6006,Z1928,Z1928⟩,⟨(R (R Z2902 u54 54) u64 64),Z6924,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,(R Z5504 u117 117),Z1177,Z1177⟩,⟨(R u57 Z2099 57),(R Z6196 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7649 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z519,Z4983,Z519,Z519⟩,⟨(R u84 Z1425 84),(R Z5618 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,Z3519⟩,⟨⟨Z705,(R Z5242 u86 86),Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z5788 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z6614,Z2605,Z2605⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4716 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1010 84),(R Z5387 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1971,(R Z6042 u80 80),Z1971,Z1971⟩,⟨(R u121 Z2951 121),(R Z7133 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,Z4891,Z387,Z387⟩,⟨(R u84 Z1227 84),(R Z5532 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,⟨Z3333,(R Z7755 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z557,(R Z5035 u127 127),Z557,Z557⟩,⟨(R u30 Z1449 30),Z5638,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2407,(R Z6456 u28 28),Z2407,Z2407⟩,Z3656⟩,⟨⟨(R u71 Z751 71),(R Z5286 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5820,Z1755,Z1755⟩,⟨(R Z2661 u116 116),(R Z6694 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4224 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5311 u86 86) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1834 36),(R Z5858 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z295,Z4789,Z295,Z295⟩,⟨(R u30 Z1078 30),(R Z5425 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6104,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),(R Z7356 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z462,(R (R Z4936 u86 86) u127 127),Z462,Z462⟩,⟨(R Z1337 u94 94),(R Z5566 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u36 Z2253 36),(R Z6328 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z7808,Z3390,Z3390⟩⟩,⟨⟨Z609,(R Z5203 u86 86),Z609,Z609⟩,⟨Z1571,Z5744,Z1571,Z1571⟩,⟨(R (R Z2477 u46 46) u64 64),Z6524,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R Z4389 u93 93),Z35,Z35⟩,⟨Z899,(R Z5335 u93 93),Z899,Z899⟩,⟨Z1894,Z5974,Z1894,Z1894⟩,⟨(R (R Z2873 u117 117) u127 127),Z6889,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4825 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5463 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z6152,Z2072,Z2072⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7578 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z486,(R Z4966 u93 93),Z486,Z486⟩,⟨Z1377,(R (R Z5586 u93 93) u127 127),Z1377,Z1377⟩,⟨(R Z2291 u107 107),Z6368,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3471⟩,⟨⟨Z653,(R (R Z5228 u86 86) u93 93),Z653,Z653⟩,⟨Z1614,(R Z5775 u117 117),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6572,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),Z5371,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6014,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z6997 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4867 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R Z5508 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z6216,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7655,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4990 u127 127),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u84 Z1429 84),(R Z5622 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2380 126),Z6418,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R (R Z5246 u86 86) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5800 u107 107),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2611,Z6626,Z2611,Z2611⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4745,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5397,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1975,Z6052,Z1975,Z1975⟩,⟨(R u121 Z2955 121),(R Z7161 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4895,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R Z5538 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6264,Z2196,Z2196⟩,⟨Z3341,(R (R Z7761 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z575,Z5042,Z575,Z575⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5644,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2415,Z6476,Z2415,Z2415⟩,Z3666⟩,⟨⟨Z774,(R Z5292 u86 86),Z774,Z774⟩,⟨(R Z1759 u100 100),(R Z5828 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2671,(R Z6704 u116 116),Z2671,Z2671⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4249 u86 86) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5321,Z859,Z859⟩,⟨(R u36 Z1838 36),(R Z5864 u117 117),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2829,(R Z6847 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z302 7),Z4794,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u30 Z1087 30),(R (R Z5430 u93 93) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2035 36),Z6114,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z3030 57),(R (R Z7413 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z472,Z4942,Z472,Z472⟩,⟨Z1341,(R (R Z5573 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u36 Z2257 36),(R Z6338 u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3424⟩,⟨⟨Z621,(R (R Z5207 u86 86) u127 127),Z621,Z621⟩,⟨Z1579,(R Z5753 u107 107),Z1579,Z1579⟩,⟨Z2485,(R Z6536 u28 28),Z2485,Z2485⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4407 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,(R (R Z5339 u93 93) u127 127),Z910,Z910⟩,⟨Z1908,Z5984,Z1908,Z1908⟩,⟨(R (R Z2877 u117 117) u127 127),Z6893,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4832,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5472 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),(R Z6164 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3121 u116 116),(R Z7592 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z490,(R Z4971 u93 93),Z490,Z490⟩,⟨Z1389,Z5602,Z1389,Z1389⟩,⟨Z2295,Z6384,Z2295,Z2295⟩,Z3495⟩,⟨⟨Z663,(R (R Z5232 u86 86) u93 93),Z663,Z663⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5779 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6588,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4616 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z5376,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1954,(R Z6024 u116 116),Z1954,Z1954⟩,⟨(R (R Z2930 u116 116) u128 128),Z7031,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4874 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R Z5513 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6226 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R (R Z7695 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5019,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1433,Z5626,Z1433,Z1433⟩,⟨(R u126 Z2388 126),Z6432,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z5270 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1715 36),(R (R Z5806 u107 107) u127 127),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2634 u35 35),(R Z6666 u116 116),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4768 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,Z5406,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z6060,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4922 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R (R Z5547 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2214 u35 35),Z6284,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3355,(R Z7767 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z582,(R Z5052 u117 117),Z582,Z582⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5651 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2429,(R Z6488 u116 116),Z2429,Z2429⟩,Z3675⟩,⟨⟨Z780,(R (R Z5299 u86 86) u117 117),Z780,Z780⟩,⟨(R Z1764 u100 100),(R (R Z5834 u117 117) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u36 Z2678 36),Z6713,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4259 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5326 u127 127),Z882,Z882⟩,⟨Z1871,(R (R Z5871 u117 117) u127 127),Z1871,Z1871⟩,⟨Z2836,Z6878,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R Z4799 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5435,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6124,Z2044,Z2044⟩,⟨(R u121 Z3046 121),(R (R Z7452 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z478,Z4949,Z478,Z478⟩,⟨(R Z1365 u28 28),(R (R Z5577 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,(R Z6348 u80 80),Z2261,Z2261⟩,Z3441⟩,⟨⟨Z629,(R Z5216 u86 86),Z629,Z629⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5758 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6552 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4425,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z5345,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u117 117),(R Z5992 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2888,Z6898,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z332 71),Z4849,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5493 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6180,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z7596 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z503,(R Z4976 u93 93),Z503,Z503⟩,⟨Z1393,Z5611,Z1393,Z1393⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6394 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5237 u86 86),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1659,(R Z5784 u117 117),Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z6600,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5381 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1965,Z6032,Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4884,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),(R (R Z5517 u93 93) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2166,(R Z6236 u80 80),Z2166,Z2166⟩,⟨Z3324,(R Z7740 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z550,(R Z5027 u107 107),Z550,Z550⟩,⟨(R u84 Z1438 84),Z5632,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2394 126),(R Z6444 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3608⟩,⟨⟨(R u71 Z745 71),(R (R Z5276 u86 86) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R (R Z5810 u107 107) u127 127),Z1729,Z1729⟩,⟨(R u99 Z2655 99),(R Z6682 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4776 u86 86),Z247,Z247⟩,⟨Z1047,Z5415,Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6080,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4927 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R (R Z5553 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z6296 u80 80),Z2245,Z2245⟩,⟨Z3375,(R Z7774 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z592,(R Z5193 u86 86),Z592,Z592⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5715,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6500,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R (R Z5303 u86 86) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),Z5841,(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4200 u86 86) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z5308 u86 86) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1831 36),Z5854,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),(R Z6827 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R (R Z4783 u86 86) u127 127),Z288,Z288⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z5422 u93 93) u107 107),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6094 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,(R (R Z4933 u86 86) u117 117),Z456,Z456⟩,⟨Z1322,(R (R Z5562 u93 93) u117 117),Z1322,Z1322⟩,⟨(R u36 Z2250 36),(R Z6316 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,Z7793,Z3385,Z3385⟩⟩,⟨⟨(R Z597 u80 80),(R Z5200 u86 86),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1557,(R Z5739 u117 117),Z1557,Z1557⟩,⟨Z2461,Z6516,Z2461,Z2461⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4371 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,(R Z5332 u93 93),Z889,Z889⟩,⟨Z1885,Z5964,Z1885,Z1885⟩,⟨Z2857,(R Z6886 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4822 u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5440,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z6136,Z2064,Z2064⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7562 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z483,(R Z4957 u107 107),Z483,Z483⟩,⟨Z1374,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1374,Z1374⟩,⟨Z2287,Z6360,Z2287,Z2287⟩,Z3449⟩,⟨⟨(R Z650 u93 93),(R (R Z5225 u86 86) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨(R u57 Z2515 57),(R (R Z6564 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4457,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),Z5350,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1931,Z6008,Z1931,Z1931⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6936 u28 28) u80 80),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5505 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6200,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,(R (R Z7650 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z520,Z4985,Z520,Z520⟩,⟨Z1426,(R Z5619 u107 107),Z1426,Z1426⟩,⟨Z2346,(R Z6410 u28 28),Z2346,Z2346⟩,Z3521⟩,⟨⟨(R u7 Z707 7),(R (R Z5243 u86 86) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5794 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6618,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4734 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),(R Z5388 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1972,(R Z6044 u80 80),Z1972,Z1972⟩,⟨(R u121 Z2952 121),(R (R Z7135 u28 28) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4892,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1228,(R (R Z5533 u93 93) u107 107),Z1228,Z1228⟩,⟨Z2186,(R Z6256 u28 28),Z2186,Z2186⟩,⟨Z3335,(R Z7756 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z561,Z5036,Z561,Z561⟩,⟨(R u30 Z1450 30),Z5641,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2408,Z6458,Z2408,Z2408⟩,Z3658⟩,⟨⟨(R Z754 u80 80),(R (R Z5288 u86 86) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨Z2667,(R Z6696 u116 116),Z2667,Z2667⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4232 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z5312 u86 86) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1835 36),Z5860,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2826,(R Z6844 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R Z296 u86 86),(R Z4790 u107 107),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1079,(R Z5426 u93 93),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6108,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),(R Z7358 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z467,(R Z4938 u93 93),Z467,Z467⟩,⟨Z1338,(R Z5570 u93 93),Z1338,Z1338⟩,⟨Z2254,(R Z6332 u80 80),Z2254,Z2254⟩,⟨Z3413,(R Z7813 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z615,(R (R Z5204 u86 86) u117 117),Z615,Z615⟩,⟨Z1572,Z5745,Z1572,Z1572⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6526 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R (R Z5336 u93 93) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,Z5976,Z1895,Z1895⟩,⟨(R Z2874 u117 117),Z6890,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4828,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5467,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z6154,Z2076,Z2076⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7588 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z487,(R Z4968 u93 93),Z487,Z487⟩,⟨Z1379,Z5598,Z1379,Z1379⟩,⟨(R (R Z2292 u100 100) u107 107),Z6370,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3472⟩,⟨⟨Z654,(R (R Z5229 u86 86) u93 93),Z654,Z654⟩,⟨(R u30 Z1620 30),Z5776,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4528,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z5372 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6016,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4868 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,(R Z5510 u93 93),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7656,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z5003 u107 107),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z1430,(R Z5623 u107 107),Z1430,Z1430⟩,⟨(R u126 Z2382 126),Z6420,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z5261 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R Z5802 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),Z6628,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4746,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5401,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1976,Z6054,Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R Z7168 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4898 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5539 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u35 35),Z6272,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3351,(R Z7763 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z576,Z5044,Z576,Z576⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5646 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2418,Z6478,Z2418,Z2418⟩,Z3670⟩,⟨⟨Z775,(R Z5296 u86 86),Z775,Z775⟩,⟨(R Z1760 u100 100),Z5829,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u36 Z2672 36),Z6708,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4252 u86 86) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5322,Z864,Z864⟩,⟨(R u36 (R Z1839 u35 35) 36),Z5866,(R u36 (R Z1839 u35 35) 36),(R u36 (R Z1839 u35 35) 36)⟩,⟨Z2830,Z6859,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z303 7),Z4796,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1088,Z5432,Z1088,Z1088⟩,⟨(R u36 Z2036 36),Z6116,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3031 57),(R (R Z7449 u28 28) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z473,(R Z4943 u107 107),Z473,Z473⟩,⟨Z1355,(R Z5574 u93 93),Z1355,Z1355⟩,⟨Z2258,(R Z6340 u80 80),Z2258,Z2258⟩,Z3425⟩,⟨⟨Z623,(R (R Z5208 u86 86) u93 93),Z623,Z623⟩,⟨Z1584,(R Z5754 u107 107),Z1584,Z1584⟩,⟨Z2491,(R Z6538 u28 28),Z2491,Z2491⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4408 u93 93) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u86 86),Z5341,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1919,Z5986,Z1919,Z1919⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),Z4833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R Z5480 u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),Z6168,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7593 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z491,(R Z4972 u93 93),Z491,Z491⟩,⟨Z1390,Z5605,Z1390,Z1390⟩,⟨Z2310,Z6386,Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u30 Z664 30),(R (R Z5233 u86 86) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5780,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2560,Z6592,Z2560,Z2560⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4624,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),Z5377,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1957,Z6026,Z1957,Z1957⟩,⟨(R u57 Z2939 57),(R Z7043 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4875 u107 107) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,(R Z5514 u93 93),Z1206,Z1206⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6228 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,(R Z7735 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z546,(R Z5023 u107 107),Z546,Z546⟩,⟨(R u84 Z1434 84),(R Z5628 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2390 126),Z6436,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3564⟩,⟨⟨(R u7 Z723 7),(R Z5271 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1723 36),(R (R Z5807 u107 107) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2635,(R Z6668 u116 116),Z2635,Z2635⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4770 u86 86) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5407 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1987 7),(R Z6064 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z7232,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4923 u86 86) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5549 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,(R Z6288 u116 116),Z2242,Z2242⟩,⟨Z3357,(R (R Z7768 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z586,Z5054,Z586,Z586⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5652 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2431,Z6492,Z2431,Z2431⟩,Z3677⟩,⟨⟨Z782,(R Z5300 u86 86),Z782,Z782⟩,⟨(R u99 Z1803 99),Z5835,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u36 Z2680 36),(R Z6738 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4260 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,(R Z5327 u93 93),Z883,Z883⟩,⟨Z1874,(R Z5872 u127 127),Z1874,Z1874⟩,⟨Z2838,(R Z6879 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z308 7),Z4800,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z5436,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2047 36),Z6126,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3048 121),(R (R Z7484 u80 80) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z479,Z4950,Z479,Z479⟩,⟨Z1369,(R Z5578 u93 93),Z1369,Z1369⟩,⟨(R u36 Z2262 36),Z6352,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3443⟩,⟨⟨Z632,(R (R Z5218 u86 86) u117 117),Z632,Z632⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5759 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6554 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4427,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5346,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1923 u117 117),Z5996,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2897,(R Z6899 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4857,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1172 71),Z5497,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7625 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z514,(R Z4977 u93 93),Z514,Z514⟩,⟨Z1421,Z5615,Z1421,Z1421⟩,⟨Z2334,(R Z6396 u116 116),Z2334,Z2334⟩,Z3505⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5238 u86 86) u107 107),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5785 u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6606,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3826⟩⟩,⟨⟨⟨Z152,(R Z4648 u127 127),Z152,Z152⟩,⟨(R u84 Z1004 84),(R Z5383 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1966,Z6036,Z1966,Z1966⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7078 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4887,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1217,(R Z5518 u93 93),Z1217,Z1217⟩,⟨Z2177,Z6240,Z2177,Z2177⟩,⟨Z3325,(R Z7743 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z551,(R (R Z5028 u107 107) u127 127),Z551,Z551⟩,⟨Z1439,Z5635,Z1439,Z1439⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,Z3609⟩,⟨⟨(R u71 Z746 71),(R (R Z5278 u86 86) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5814 u107 107),Z1743,Z1743⟩,⟨(R u99 Z2656 99),Z6686,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3868⟩⟩,⟨⟨⟨Z267,(R Z4777 u86 86),Z267,Z267⟩,⟨Z1049,(R Z5416 u127 127),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6082,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2964 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z436,(R (R Z4928 u86 86) u107 107),Z436,Z436⟩,⟨(R Z1282 u93 93),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,(R Z6300 u80 80),Z2246,Z2246⟩,⟨Z3376,(R Z7785 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5194 u86 86) u93 93),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5723 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2451 u127 127),Z6502,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R Z5304 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),Z5844,(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6760,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4191 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4201 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5309 u86 86) u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1832 36),Z5855,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2815 126),(R Z6839 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4785 u93 93),Z291,Z291⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5423 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),(R Z6096 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,(R Z7299 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4934 u86 86),Z459,Z459⟩,⟨Z1328,(R Z5563 u93 93),Z1328,Z1328⟩,⟨(R u36 Z2251 36),(R Z6318 u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3386,(R Z7796 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z598 u80 80),(R Z5201 u86 86),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1560,Z5740,Z1560,Z1560⟩,⟨Z2463,Z6518,Z2463,Z2463⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4372 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z5333 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1888,Z5968,Z1888,Z1888⟩,⟨Z2858,Z6887,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),(R Z4823 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z6138,Z2070,Z2070⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z484,Z4963,Z484,Z484⟩,⟨Z1375,(R Z5584 u93 93),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6364 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3469⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5226 u86 86) u93 93) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u30 Z1608 30),Z5772,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2518 57),(R Z6568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4465 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R Z5351 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6010,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2914,(R Z6938 u80 80),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),Z4865,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,Z5506,Z1184,Z1184⟩,⟨(R u121 Z2117 121),Z6202,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7652,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4986,Z522,Z522⟩,⟨Z1427,(R Z5620 u107 107),Z1427,Z1427⟩,⟨Z2347,(R Z6412 u28 28),Z2347,Z2347⟩,Z3522⟩,⟨⟨(R u7 Z710 7),(R Z5244 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5796 u107 107),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2608 u116 116),Z6620,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4737 u93 93),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5393 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1973,Z6046,Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4893 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u86 86),(R Z5534 u93 93),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,⟨Z3337,(R (R Z7757 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z564,Z5037,Z564,Z564⟩,⟨(R u30 Z1455 30),(R Z5642 u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2412,Z6460,Z2412,Z2412⟩,Z3661⟩,⟨⟨Z770,(R Z5290 u86 86),Z770,Z770⟩,⟨Z1757,(R Z5822 u127 127),Z1757,Z1757⟩,⟨Z2668,Z6700,Z2668,Z2668⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4240 u86 86) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5313 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1836 36),(R Z5862 u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2827,(R Z6845 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R Z297 u86 86),Z4792,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u30 Z1081 30),(R (R Z5427 u93 93) u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2023 71),(R Z6110 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z469,Z4939,Z469,Z469⟩,⟨(R Z1339 u94 94),(R (R Z5571 u93 93) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,(R Z6334 u80 80),Z2255,Z2255⟩,⟨Z3415,(R Z7844 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z618,(R Z5205 u86 86),Z618,Z618⟩,⟨Z1574,(R Z5748 u117 117),Z1574,Z1574⟩,⟨Z2481,(R Z6528 u116 116),Z2481,Z2481⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4396 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R Z5337 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5980,Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6891 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4829 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5470,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),Z6160,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7589 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z488,(R Z4969 u93 93),Z488,Z488⟩,⟨Z1384,(R Z5599 u107 107),Z1384,Z1384⟩,⟨(R (R Z2293 u100 100) u107 107),Z6380,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3475⟩,⟨⟨(R u30 Z655 30),(R (R Z5230 u86 86) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6584,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4548,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5373 u107 107),Z958,Z958⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨(R Z2928 u128 128),(R Z7000 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4869 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),(R Z5511 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6222,Z2136,Z2136⟩,⟨Z3317,(R Z7658 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5010,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,⟨(R u84 Z1431 84),(R (R Z5624 u107 107) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2384 126),Z6428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z5267 u86 86) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5804 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6656,Z2613,Z2613⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5402 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1977,Z6056,Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4901,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5540 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6276,Z2212,Z2212⟩,⟨Z3352,(R (R Z7764 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z580,Z5045,Z580,Z580⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5647 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2423,Z6484,Z2423,Z2423⟩,Z3672⟩,⟨⟨Z777,(R (R Z5297 u86 86) u127 127),Z777,Z777⟩,⟨(R Z1761 u100 100),(R Z5831 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2674 36),(R Z6710 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4253,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,(R Z5323 u117 117),Z871,Z871⟩,⟨(R u36 (R Z1843 u35 35) 36),(R Z5868 u127 127),(R u36 (R Z1843 u35 35) 36),(R u36 (R Z1843 u35 35) 36)⟩,⟨Z2831,(R Z6872 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z304 7),Z4797,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1090 30),Z5433,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2041 36),Z6120,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4945,Z476,Z476⟩,⟨Z1358,(R Z5575 u93 93),Z1358,Z1358⟩,⟨(R u36 Z2259 36),(R (R Z6342 u80 80) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3427⟩,⟨⟨Z625,(R Z5209 u86 86),Z625,Z625⟩,⟨Z1585,(R Z5755 u107 107),Z1585,Z1585⟩,⟨(R Z2501 u128 128),(R Z6548 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4416 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5342,Z917,Z917⟩,⟨(R Z1920 u117 117),Z5988,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2884,Z6896,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z330 71),(R Z4834 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5481,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),Z6172,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7594 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z492,(R Z4973 u93 93),Z492,Z492⟩,⟨Z1391,(R Z5608 u107 107),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6390,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨Z683,(R (R (R Z5234 u86 86) u93 93) u127 127),Z683,Z683⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5782 u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,(R Z6594 u116 116),Z2576,Z2576⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4633 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z5379,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1962,Z6028,Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z7049,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4876,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z5515 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6232,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R Z7737 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z5024 u107 107),Z547,Z547⟩,⟨(R u84 Z1435 84),Z5629,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),Z6440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R Z5274 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1724 36),(R Z5808 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2637 u35 35),Z6672,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4774 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z5409,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7248 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4924 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5550 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6292,Z2243,Z2243⟩,⟨Z3372,Z7771,Z3372,Z3372⟩⟩,⟨⟨Z587,(R Z5055 u127 127),Z587,Z587⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5708 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6496 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3689⟩,⟨⟨Z783,(R Z5301 u86 86),Z783,Z783⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R Z5836 u127 127),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,⟨(R u36 Z2683 36),Z6742,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5329 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,Z5954,Z1876,Z1876⟩,⟨Z2839,(R Z6883 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z313 7),(R Z4812 u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),Z5437,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z6128,Z2054,Z2054⟩,⟨(R u121 Z3059 121),(R Z7527 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z480,(R Z4952 u93 93),Z480,Z480⟩,⟨Z1370,(R (R Z5580 u93 93) u127 127),Z1370,Z1370⟩,⟨Z2280,Z6354,Z2280,Z2280⟩,Z3445⟩,⟨⟨(R Z646 u93 93),(R (R Z5221 u86 86) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5760 u107 107) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6556 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4436 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),Z5347,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R (R Z2899 u54 54) u64 64),Z6900,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z334,(R Z4859 u107 107),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5498 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7646 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z515,(R (R Z4978 u93 93) u127 127),Z515,Z515⟩,⟨(R u84 Z1422 84),(R Z5616 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,Z3506⟩,⟨⟨(R Z703 u94 94),(R Z5240 u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5786,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6608,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3827⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4668,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R Z5384 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1968,Z6038,Z1968,Z1968⟩,⟨(R u121 Z2949 121),(R Z7097 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4888 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R Z5519 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2180,Z6244,Z2180,Z2180⟩,⟨Z3326,(R Z7744 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z553,(R Z5032 u117 117),Z553,Z553⟩,⟨(R u84 Z1440 84),Z5636,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2402,Z6450,Z2402,Z2402⟩,Z3610⟩,⟨⟨(R u71 Z748 71),(R (R Z5279 u86 86) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R Z5816 u107 107) u127 127),Z1744,Z1744⟩,⟨(R u99 Z2658 99),Z6688,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3875⟩⟩,⟨⟨⟨Z268,(R Z4778 u86 86),Z268,Z268⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5418 u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6084,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R Z4929 u86 86),Z440,Z440⟩,⟨Z1288,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1288,Z1288⟩,⟨(R u36 Z2247 36),(R Z6304 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3378,Z7787,Z3378,Z3378⟩⟩,⟨⟨(R Z594 u80 80),(R Z5195 u86 86),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1553,(R Z5731 u127 127),Z1553,Z1553⟩,⟨(R (R Z2452 u107 107) u127 127),Z6504,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3712⟩,⟨⟨(R u1 Z823 1),(R Z5305 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z5850,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6783 u28 28) u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4192 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32204 ok32204)
