import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36660 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391845) (lf 855785093665898508) (lf 155653)) (node (lf 11208532131) (lf 918820090991296540) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387742274) (lf 125351036977210) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16712016101) (lf 1103496267310956556) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401540) (lf 1008905281637974068) (lf 828759098526138390) (lf 918828891648401540)) (node (lf 1044931881714614408) (lf 8264952087519248678956) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 132505178579089) (lf 1008922871206674496) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 138001058627616) (lf 974899) (lf 974899))) (node (node (lf 7822122132367603810436) (lf 8412417942723020161048) (lf 8191210142822503530532) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 8412535051706494795828) (lf 12282405043) (lf 12282405043)) (node (lf 1117015867253227672) (lf 9150666036628746534988) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153058959936815324) (lf 1130514568956166192) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 119857237680274) (lf 8855392002071987912728) (lf 8560172060188781084734) (lf 119857237680274)) (node (lf 11658630516849915559964) (lf 1080962875072053300) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 6778806339) (lf 9150612004428334268512) (lf 6778806339) (lf 6778806339)) (node (lf 3326245) (lf 828744803935240200) (lf 3326245) (lf 3326245)))) (node (node (node (lf 873787397950718084) (lf 3408241) (lf 6125039689778361270292) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 85769021030428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981897982156300482) (lf 963886874261880890) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 1103503964429336596) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 126452897726522) (lf 1071939182068809750) (lf 11879587985)) (node (lf 3020251173) (lf 1035922479140782124) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 1026940568519524416) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 1130500274499485732) (lf 2056371) (lf 2056371))) (node (node (lf 118208171532435) (lf 810731500105793560) (lf 8781505954281794551846) (lf 118208171532435)) (node (lf 9002839869819446395028) (lf 98964502691892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853149) (lf 8855464092651374805076) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 134705074077790) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1008889887871205400) (lf 1044957166320730182) (lf 121506840682645)) (node (lf 4362592289) (lf 1008906378532094006) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 1080989263351119972) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 8191075019440519381000) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 855785094202769428) (lf 11074117765)) (node (lf 125905692565637) (lf 8412679153700431380508) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849485) (lf 1035947767908483130) (lf 121509793849485) (lf 121509793849485)) (node (lf 16108085454) (lf 134700241305622) (lf 16108085454) (lf 16108085454))) (node (node (lf 14161207443) (lf 963886877550231636) (lf 7231862355198526914592) (lf 14161207443)) (node (lf 1062946280693907596) (lf 7896161321232462676012) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295802005) (lf 125352782102592) (lf 14295802005) (lf 14295802005)) (node (lf 8523800631) (lf 1130507971215212582) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261025489527668744) (lf 8855256894083166552088) (lf 8781505956480817807402) (lf 1261025489527668744)) (node (lf 105015642841239) (lf 8855355988668131672116) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 8855419057754612645974) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244301) (lf 1130534361105285182) (lf 3244301) (lf 3244301))) (node (node (lf 14966579351) (lf 774704902110019612) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1130491476527284232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 936849886690279432) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10268844169) (lf 1116976279532273688) (lf 8191075027137100775446) (lf 10268844169)) (node (lf 12416589991) (lf 1035913683316555804) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 1117019159478976570) (lf 16040714443) (lf 16040714443)) (node (lf 141303419363537) (lf 134700509741082) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 83418980732527781374738436) (lf 1035951068658057312) (lf 999900283084193824) (lf 83418980732527781374738436)) (node (lf 7583834161) (lf 9150611975841031946284) (lf 7583834161) (lf 7583834161)) (node (lf 16577650839) (lf 8855401037858544992332) (lf 16577650839) (lf 16577650839)) (node (lf 17249018103) (lf 134702523826218) (lf 17249018103) (lf 17249018103))) (node (node (lf 12416393353) (lf 1026904284635594776) (lf 1071964475802632260) (lf 12416393353)) (node (lf 1116994424628740248) (lf 8486484157588052852788) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15101321437) (lf 1117010363385987158) (lf 15101321437) (lf 15101321437)) (node (lf 3162395) (lf 1103512765488545886) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 810733701947621404) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 1026920777712959542) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642341) (lf 1103496267042521096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391835) (lf 7010429357724455305228) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 1044936278015803404) (lf 548899)) (node (lf 11476983971) (lf 1008892084880883740) (lf 11476983971) (lf 11476983971)) (node (lf 1908945) (lf 136347495432250) (lf 1908945) (lf 1908945)) (node (lf 1974505) (lf 1103464382010146836) (lf 1974505) (lf 1974505))) (node (node (lf 1695889) (lf 100064618299446) (lf 882806692101259286) (lf 1695889)) (node (lf 1400875) (lf 810742499382820908) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 1080980466318344256) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1666396739890462770) (lf 134700912394272) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7822230220957885309060) (lf 9150287705672744402968) (lf 828759099599880230) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 8265105231896812109908) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563509310) (lf 1103509463866605616) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 18143888236557) (lf 8265105198911463276568) (lf 1044939574134489150) (lf 18143888236557)) (node (lf 69823350956091) (lf 963870381587251254) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 123153758896224) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 7674521149379438624776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 720657308937617428) (lf 2483101701)) (node (lf 15369281699) (lf 7896125283639350624284) (lf 15369281699) (lf 15369281699)) (node (lf 119860593516738) (lf 116555346772026) (lf 119860593516738) (lf 119860593516738)) (node (lf 69826572574827) (lf 1103469879702585366) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 116557292929088) (lf 8781695096670051434518) (lf 1543675923)) (node (lf 26941055082509) (lf 94566456180780) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1117012562409111616) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1103489671851704356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 8264952076524132401176) (lf 1044926379994955814) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 981883680853590068) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 9150621005030519259220) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 134706147819630) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 9150611964845915668504) (lf 8781695136252470034526) (lf 990879889489084564)) (node (lf 1597507) (lf 1080963973643763766) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 9150666050922397696102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162439) (lf 828753600028393480) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 7231979442191768993812) (lf 13221798021)) (node (lf 6912532515) (lf 963856090620674076) (lf 6912532515) (lf 6912532515)) (node (lf 130306155323533) (lf 1026943867054456890) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 1130525562327777302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1080980467862077524) (lf 7231871362397781671968) (lf 1220629)) (node (lf 401447) (lf 8043744281021662281772) (lf 401447) (lf 401447)) (node (lf 52232641470487) (lf 126452293746752) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130791) (lf 137999849930790) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1008889885857628184) (lf 1044936280431722544) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 8486457135990288580660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099679) (lf 8486511197877514797142) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 134704133701702) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 774704904928591900) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412128261) (lf 8486466144289054965814) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526567) (lf 1130494775062216712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 7674701293364533772296) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1206988891270258692) (lf 85770967187484) (lf 828752501456273430) (lf 1206988891270258692)) (node (lf 15637880999) (lf 1080949679992946716) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192781) (lf 8456585274) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 1130525562596212762) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626131) (lf 1117018060974129252) (lf 7674701306558673305632) (lf 99516339626131)) (node (lf 16174686381) (lf 9150620983040286703660) (lf 16174686381) (lf 16174686381)) (node (lf 1843415) (lf 9150593979034708475980) (lf 1843415) (lf 1843415)) (node (lf 16712016057) (lf 1130514568553513002) (lf 16712016057) (lf 16712016057))) (node (node (lf 50031738724379) (lf 1116976278525181976) (lf 130854232637510) (lf 50031738724379)) (node (lf 34638576050203) (lf 8486511179185817124916) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 8486511200076538052698) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326235) (lf 6124949611188743929864) (lf 3326235) (lf 3326235))) (node (node (lf 1008894837821505680) (lf 819740897981153308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295801989) (lf 8855473083357955145782) (lf 14295801989) (lf 14295801989)) (node (lf 132506789404901) (lf 1103464381473275916) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162463) (lf 8191020978444014092300) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 5903633724897170210836) (lf 1335429)) (node (lf 15235113123) (lf 1116978477548388380) (lf 15235113123) (lf 15235113123)) (node (lf 127557309071496) (lf 981896874993221690) (lf 127557309071496) (lf 127557309071496)) (node (lf 1630363545429098570) (lf 1130494775867523092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 113260302041222) (lf 1008906381149601846) (lf 1044936278686892054) (lf 113260302041222)) (node (lf 11544125602) (lf 819749697295401004) (lf 11544125602) (lf 11544125602)) (node (lf 5704933443) (lf 1008923970718318656) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 1130525562998865952) (lf 2007251) (lf 2007251))) (node (node (lf 1252030384833749010) (lf 774702703086764056) (lf 909828290939273254) (lf 1252030384833749010)) (node (lf 3557187605) (lf 963869282075623476) (lf 3557187605) (lf 3557187605)) (node (lf 122610245001371) (lf 8855401042256591503444) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248952545) (lf 138001461477438) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830101) (lf 8265123213309972791320) (lf 8560226103384309628990) (lf 2214830101)) (node (lf 69823216705591) (lf 1035927976698921014) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 1035953265735155812) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 5903651732698609958920) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 828753600833699860) (lf 4630618117)) (node (lf 12148121765) (lf 9150503880653881835548) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 981902372551442490) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751535) (lf 1103475377260806166) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570224147) (lf 125353386082368) (lf 855785094605422618) (lf 5570224147)) (node (lf 130304007577771) (lf 1008900880973955116) (lf 130304007577771) (lf 130304007577771)) (node (lf 186922681647172) (lf 123152416636992) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007221) (lf 1103509463061299236) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 8855247886883911794712) (lf 8781559997477323096102) (lf 1253401)) (node (lf 11437512784544503578662) (lf 98963160563764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 116556689129556) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 138001460543550) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 1035911485635477528) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 7896125297933001785398) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 131949851967594) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 7674593206973476683784) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 3506559) (lf 8560145015501272629268) (lf 1368199)) (node (lf 12282290339) (lf 1008892085552283676) (lf 12282290339) (lf 12282290339)) (node (lf 8707800064226900869260) (lf 123153758814266) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 1130493676758532122) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 29139004497941) (lf 1035945571099918422) (lf 8191102054232423186464) (lf 29139004497941)) (node (lf 516139) (lf 963864885371519020) (lf 516139) (lf 516139)) (node (lf 12618104422856248672326) (lf 1117024657037197376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 1130517866820010022) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 1080947480969297944) (lf 104465953243198) (lf 10268893321)) (node (lf 12416639157) (lf 954862085505450036) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 1008923972731666518) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 134706147213382) (lf 3227927) (lf 3227927))) (node (node (lf 1297071879269613592) (lf 810733698726395932) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 11953940561512599404548) (lf 963870384271835190) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1071984270166999206) (lf 1130500272620437512) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490133) (lf 5534689831825006821388) (lf 3490133) (lf 3490133)))) (node (node (node (lf 95118293082253) (lf 94567060209708) (lf 828753600967917590) (lf 95118293082253)) (node (lf 12416491657) (lf 1080949680932519964) (lf 12416491657) (lf 12416491657)) (node (lf 14027448525) (lf 963882476215304256) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464107210014928) (lf 1103472079396962336) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 99516339658901) (lf 1117024658043895920) (lf 7010510435711887654948) (lf 99516339658901)) (node (lf 1466419) (lf 1116987274044571692) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 9150611993433217990732) (lf 1843413) (lf 1843413)) (node (lf 2056429) (lf 1130534359763107882) (lf 2056429) (lf 2056429))) (node (node (lf 1270064576834273307) (lf 8412634115505134338072) (lf 1044949475108126800) (lf 1270064576834273307)) (node (lf 483373) (lf 8486529193584326639668) (lf 483373) (lf 483373)) (node (lf 17248821457) (lf 8855464095949909688410) (lf 17248821457) (lf 17248821457)) (node (lf 3277089) (lf 666607516339306504) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 7896026204447548293148) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1116992771199942710) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175145191) (lf 1103472078054785036) (lf 16175145191) (lf 16175145191)) (node (lf 3318163) (lf 828744804203675660) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 7010438369321756573716) (lf 1597575)) (node (lf 55528894341157) (lf 963856087936139292) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246156249423938) (lf 112157300195386) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16175177933) (lf 138001058529300) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 9060220986) (lf 8191237156723686408214) (lf 14026940557)) (node (lf 1417261) (lf 954857684640153644) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1080981565829988416) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 1130494776941264932) (lf 2023635) (lf 2023635))) (node (node (lf 87421443301523) (lf 774702705905336344) (lf 1071957877524906022) (lf 87421443301523)) (node (lf 99517816152213) (lf 1035926877187293236) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224362949183415074970) (lf 8486511196778003169364) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 134703731900490) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 8486511163792654336024) (lf 8781695118660283990078) (lf 86322065875085)) (node (lf 1564854) (lf 918834384642506806) (lf 1564854) (lf 1564854)) (node (lf 57731139018789) (lf 1080989262411546724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 7010483398720960593928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 8191102047635353419796) (lf 10000343173)) (node (lf 15369412773) (lf 8855392004271011168284) (lf 15369412773) (lf 15369412773)) (node (lf 130306155323595) (lf 1080981565829988410) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523735143) (lf 134702523662358) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 136348502523968) (lf 1044919782925189146) (lf 12013707411)) (node (lf 130304007577741) (lf 1080958476085624876) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922681532436) (lf 1035953265466703936) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147479) (lf 1130500274633703462) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 819738699360550936) (lf 855785095679164458) (lf 18143619751945)) (node (lf 93696104730988573316399126) (lf 7822338320538517733428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1576312652513886294) (lf 8265123247394833252438) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3293449) (lf 1103503967247908926) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 1116976278928293912) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 918834387998048310) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 1103463281693196296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244363) (lf 828759097586614280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 17716813828) (lf 83571943931928) (lf 828750302432985110) (lf 17716813828)) (node (lf 11879637157) (lf 8486529180390187106332) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 1117018059967332410) (lf 14027448523) (lf 14027448523)) (node (lf 132507192107217) (lf 134702523695130) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46732801155093) (lf 1008926172358901850) (lf 855785095008075808) (lf 46732801155093)) (node (lf 909375) (lf 9150566939844758159404) (lf 909375) (lf 909375)) (node (lf 103367511432038389123694614) (lf 8486457149184428113996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206716307161192) (lf 1103512761730449446) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416393365) (lf 954846689523925016) (lf 1044939579503476798) (lf 12416393365)) (node (lf 16711622839) (lf 8486466143189543338036) (lf 16711622839) (lf 16711622839)) (node (lf 53332689952801) (lf 1026938371241181270) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408153) (lf 1130534361910591562) (lf 3408153) (lf 3408153))) (node (node (lf 88521357631641) (lf 7896017197248293535772) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295802051) (lf 1008906379203444790) (lf 14295802051) (lf 14295802051)) (node (lf 1908841) (lf 1130507969201946632) (lf 1908841) (lf 1908841)) (node (lf 3424599) (lf 6124985642184786214924) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112711552835717) (lf 98965106671668) (lf 8191102048734865047574) (lf 112711552835717)) (node (lf 15637815433) (lf 810742495222071340) (lf 15637815433) (lf 15637815433)) (node (lf 15101206733) (lf 112157300195392) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464106941382832) (lf 1130496975696117792) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117108525670533) (lf 702645108646051864) (lf 1071957877390688292) (lf 117108525670533)) (node (lf 3959873587) (lf 7822239241346715402292) (lf 3959873587) (lf 3959873587)) (node (lf 16711852185) (lf 1035940072937799756) (lf 16711852185) (lf 16711852185)) (node (lf 2105565) (lf 1103489672657010736) (lf 2105565) (lf 2105565))) (node (node (lf 120407194820755) (lf 8265096191712208519192) (lf 1071984267011932264) (lf 120407194820755)) (node (lf 532509) (lf 8855473082258443518004) (lf 532509) (lf 532509)) (node (lf 9445746397716005126304) (lf 1080983765792981082) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195173) (lf 8781316786604770230280) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 819740901202378780) (lf 2886000675) (lf 2886000675)) (node (lf 179226167271490) (lf 116553870213178) (lf 179226167271490) (lf 179226167271490)) (node (lf 1908967) (lf 1130500272888872972) (lf 1908967) (lf 1908967)) (node (lf 3440993) (lf 828752500785184780) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 882806691430170636) (lf 286725)) (node (lf 11476967587) (lf 954848888547131420) (lf 11476967587) (lf 11476967587)) (node (lf 1712325) (lf 126450682822714) (lf 1712325) (lf 1712325)) (node (lf 1908965) (lf 1130525561656688652) (lf 1908965) (lf 1908965))) (node (node (lf 918828892453707908) (lf 1035926879402246196) (lf 792716002487304214) (lf 918828892453707908)) (node (lf 1044936279761125512) (lf 8486313016404165951532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16175079633) (lf 1026937269984591936) (lf 16175079633) (lf 16175079633)) (node (lf 811091) (lf 1103486373048336416) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309074) (lf 8486204919017992585240) (lf 8560145024297365651492) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 8486322028001467220020) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 1080976069211586636) (lf 1794139) (lf 1794139)) (node (lf 69826438225983) (lf 1103496269726875696) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119857371898002) (lf 9150539907251877609496) (lf 8781532989073698357310) (lf 119857371898002)) (node (lf 1564735) (lf 100059853570102) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 1026943868799320160) (lf 6778806307) (lf 6778806307)) (node (lf 3260711) (lf 7010438362724686807048) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3457393) (lf 828750302298767380) (lf 1089541)) (node (lf 10773348927599370608644) (lf 1080949679992602652) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 113263389532354) (lf 1008922871206674490) (lf 113263389532354) (lf 113263389532354)) (node (lf 1080994217999302828) (lf 1103509461987557396) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14027071633) (lf 136348502523962) (lf 8191264178321450680342) (lf 14027071633)) (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 1035947767908483136) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 134702523777060) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 7527082313574408159256) (lf 909818389160575014) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 918833285130879028) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 9150611997831264501844) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 138003608961118) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 8486529178191163850776) (lf 1071978764487606342) (lf 121506840682637)) (node (lf 35738356162593) (lf 1026920777310011446) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727093284) (lf 1117018060370149476) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3195205) (lf 8560009900915381501960) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 936849887495585812) (lf 13221601413)) (node (lf 125906229436549) (lf 8486466129995403804700) (lf 125906229436549) (lf 125906229436549)) (node (lf 130305886871693) (lf 119853881704506) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436235982) (lf 1130514567211335702) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 738678304516898848) (lf 12013756563)) (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 126450951569472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 1103489671985922086) (lf 7986798679) (lf 7986798679))) (node (node (lf 88520954929301) (lf 819738703521300504) (lf 855785096081817648) (lf 88520954929301)) (node (lf 135802505322647) (lf 918833288486420532) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 9150566962934502342742) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260685) (lf 1103503967650562116) (lf 3260685) (lf 3260685))) (node (node (lf 14966841503) (lf 7895981168451274506268) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 9150539923744552026166) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777123) (lf 1103472077786349576) (lf 131407277777123) (lf 131407277777123)) (node (lf 3244369) (lf 999900281473581064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187977) (lf 83571944439832) (lf 8560009908611962896406) (lf 1187977)) (node (lf 11879637129) (lf 8855473069064303984668) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 126452293746746) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363505) (lf 137999044624410) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840616371454885892) (lf 1080987064931844192) (lf 1044936279357980704) (lf 83418980840616371454885892)) (node (lf 62126769446957) (lf 1026915281496997932) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951382) (lf 9150548943038434689100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130745) (lf 138001058709546) (lf 16712130745) (lf 16712130745))) (node (node (lf 6789122479188201341064) (lf 1035911484024553496) (lf 114361557975110) (lf 6789122479188201341064)) (node (lf 4228341803) (lf 8855419039062914973748) (lf 4228341803) (lf 4228341803)) (node (lf 15101321425) (lf 1080981566769725526) (lf 15101321425) (lf 15101321425)) (node (lf 3195163) (lf 1130534363252768862) (lf 3195163) (lf 3195163))) (node (node (lf 725166411895472272) (lf 8855247889082935050268) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15369609413) (lf 8855464076158700388406) (lf 15369609413) (lf 15369609413)) (node (lf 1621361843598311524) (lf 1103503963624030216) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440987) (lf 666609715362562060) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1161964990027153412) (lf 3408231) (lf 7231979437793722482700) (lf 1161964990027153412)) (node (lf 12013854883) (lf 1026906483658801180) (lf 12013854883) (lf 12013854883)) (node (lf 1712265) (lf 8456241210) (lf 1712265) (lf 1712265)) (node (lf 2040041) (lf 1103469879568367636) (lf 2040041) (lf 2040041))) (node (node (lf 1302663) (lf 100064618348598) (lf 101165136658454) (lf 1302663)) (node (lf 58827831877675) (lf 819749694074175532) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 1117009263874179136) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1103492970118201376) (lf 2023669) (lf 2023669))) (node (node (lf 1237015) (lf 702645113209454616) (lf 855785095410728998) (lf 1237015)) (node (lf 819754100241744018) (lf 98960341942324) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275482) (lf 8412679184486756958292) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 14093884494345342271550) (lf 1103512762401538096) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2214830107) (lf 8412679151501408124952) (lf 1071961172301365310) (lf 2214830107)) (node (lf 4362592311) (lf 981884780365168694) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 9150666047623862812768) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8191029983444245594120) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 7674566191972782178324) (lf 4630585349)) (node (lf 99517413499043) (lf 8412634117704157593628) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1080980466318344250) (lf 1679437) (lf 1679437)) (node (lf 7584211051) (lf 1103472078725873686) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812111379) (lf 117656804573248) (lf 828753601236353050) (lf 1812111379)) (node (lf 3288702989) (lf 918828887084367916) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 119855223881792) (lf 14698569875) (lf 14698569875)) (node (lf 2040053) (lf 134701180829732) (lf 2040053) (lf 2040053))) (node (node (lf 7896026202252887867526) (lf 8412526029114077249560) (lf 1071947978161831974) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 1008905279020466228) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 1035944470984310868) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 138004682702958) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 1026904286380720152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 1116992771199598646) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1080990362862747750) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 7231871349203642138632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 855765297758978068) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 8486484144393913319452) (lf 56628540137507) (lf 56628540137507)) (node (lf 130305886822541) (lf 1035951066443415610) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 1103509462121775126) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29138736029715) (lf 1117009264881107028) (lf 747685503771656224) (lf 29138736029715)) (node (lf 516145) (lf 8265105209906579554348) (lf 516145) (lf 516145)) (node (lf 47834326425623) (lf 131948912394304) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1103492970520854566) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954929289) (lf 1026904284635545624) (lf 8781505959779352690736) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 954862084163272756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973774) (lf 1008923971389489238) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 134705073340486) (lf 3277077) (lf 3277077))) (node (node (lf 53328528777241) (lf 8855211860285916020764) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530505150469) (lf 963870382929657910) (lf 55530505150469) (lf 55530505150469)) (node (lf 135805726941351) (lf 1103475376321282056) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 8191210127429340741640) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1207006483456303108) (lf 963856091224653852) (lf 738672806958759958) (lf 1207006483456303108)) (node (lf 12416589989) (lf 1116978477548781596) (lf 12416589989) (lf 12416589989)) (node (lf 184724396580940) (lf 1117024657037197370) (lf 184724396580940) (lf 184724396580940)) (node (lf 141303419314385) (lf 1103509462390210586) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108525670547) (lf 1117019160485757030) (lf 8560145022098342395936) (lf 117108525670547)) (node (lf 132503030833297) (lf 1035922480751755308) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950551) (lf 1008918475173527628) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 1130517867088445482) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 50031738707987) (lf 83571339952152) (lf 936859785516154954) (lf 50031738707987)) (node (lf 11584834533905444192282) (lf 8855446060660679245876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305041) (lf 8855446081551400173658) (lf 15101305041) (lf 15101305041)) (node (lf 3178785) (lf 6124985639985762959368) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821472912) (lf 819740898383806492) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543813) (lf 9150620988537844842550) (lf 15369543813) (lf 15369543813)) (node (lf 136904835916005) (lf 1130485979237498892) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211615) (lf 8559955859918876213260) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 6124994653782087483412) (lf 1597573)) (node (lf 8338730055520019054755) (lf 85770363158556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1008918473160097850) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 1130496974890811412) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 1071957876451164182) (lf 9731940489)) (node (lf 1409195) (lf 819749698637578284) (lf 1409195) (lf 1409195)) (node (lf 6107619411) (lf 1026938369496236096) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1103509462792863776) (lf 2007219) (lf 2007219))) (node (node (lf 1252047977019793426) (lf 7822194189957278826520) (lf 936849888703545382) (lf 1252047977019793426)) (node (lf 3557072917) (lf 981883680853540916) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675210) (lf 9150548947436481200212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303889133792) (lf 134703329247300) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 2214830093) (lf 9150566928849641881624) (lf 8781587032269226901566) (lf 2214830093)) (node (lf 8523341883) (lf 100062672142390) (lf 8523341883) (lf 8523341883)) (node (lf 1035953273856082082) (lf 8855473108646722584676) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522871) (lf 6051252706886319079432) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 7010510426915794632724) (lf 4630683653)) (node (lf 11611185285) (lf 8412670146501176623132) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1008923970718318650) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 1130496975025029142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3422773267) (lf 126452897726528) (lf 936849887898239002) (lf 3422773267)) (node (lf 95119232770189) (lf 1026915279751872556) (lf 95119232770189) (lf 95119232770189)) (node (lf 186922681647124) (lf 1080987063388209216) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023543) (lf 1130534359360454692) (lf 2023543) (lf 2023543))) (node (node (lf 18143619768341) (lf 9150395792063801491480) (lf 8191291208715307974694) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 1080962874132135988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 9150666041026793046100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 1080947480969691160) (lf 10805829783) (lf 10805829783)) (node (lf 6644359235) (lf 8043699250522946633782) (lf 6644359235) (lf 6644359235)) (node (lf 57731273482311) (lf 136347898544234) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342663) (lf 8191102041038283653128) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 810731504870522904) (lf 8781587009179482718228) (lf 1122313)) (node (lf 15503515811) (lf 8855446047466539712540) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 1035953265466703930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138928) (lf 1130494776270176282) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46731190542357) (lf 1080981567373705302) (lf 8560036935707285307424) (lf 46731190542357)) (node (lf 909355) (lf 9150548925446248644652) (lf 909355) (lf 909355)) (node (lf 12618104422856248672278) (lf 131949851967552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1103503965637296166) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 1116976278525132824) (lf 909831590682116158) (lf 12416393367)) (node (lf 101717107974297) (lf 8043744285419708792884) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008928926440472734) (lf 8486529212276024311894) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277079) (lf 1103496271471706186) (lf 3277079) (lf 3277079))) (node (node (lf 1297089471455658008) (lf 810733699129049116) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 11953940565910645915652) (lf 9150566945342316298294) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108013067185963174) (lf 134702523547656) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539285) (lf 5682263784414951669772) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112710479126669) (lf 954857688062918700) (lf 7231871356900223533078) (lf 112710479126669)) (node (lf 15637880997) (lf 1116978477951549468) (lf 15637880997) (lf 15637880997)) (node (lf 132505178595533) (lf 1008918473160097856) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 1103473178908606496) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516071190661) (lf 136348502573176) (lf 828759099465662500) (lf 99516071190661)) (node (lf 3691421747) (lf 819754092120686644) (lf 3691421747) (lf 3691421747)) (node (lf 16711950549) (lf 1035940071595622476) (lf 16711950549) (lf 16711950549)) (node (lf 2056413) (lf 134702523875376) (lf 2056413) (lf 2056413))) (node (node (lf 87421711769747) (lf 8486421091800106762264) (lf 1071971072872398928) (lf 87421711769747)) (node (lf 483357) (lf 8855464075059188760628) (lf 483357) (lf 483357)) (node (lf 15101206689) (lf 1026940570264436826) (lf 15101206689) (lf 15101206689)) (node (lf 3326241) (lf 7674512142180183867400) (lf 3326241) (lf 3326241))) (node (node (lf 2885984291) (lf 8264961085922410414108) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 100064014712886) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175145191) (lf 1130494775330652172) (lf 16175145191) (lf 16175145191)) (node (lf 3342687) (lf 675616914617319436) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335443) (lf 3457387) (lf 7674521155976508391444) (lf 1335443)) (node (lf 10773132750418740527108) (lf 1008892084880932892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416455883) (lf 1080976068271767610) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 1103486372243030036) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 116557292929082) (lf 936831191234428950) (lf 10805715081)) (node (lf 26941055131685) (lf 963864884029112364) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 1117010363385823296) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 1103475378200330276) (lf 2023603) (lf 2023603))) (node (node (lf 100615582834835) (lf 9150359763266782461976) (lf 7231979452087373643814) (lf 100615582834835)) (node (lf 101716973625493) (lf 98963160514612) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 9150593983432754987092) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 138002266783818) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1008889886529028120) (lf 1044946171204288582) (lf 121506572230805)) (node (lf 1564830) (lf 954863182198341686) (lf 1564830) (lf 1564830)) (node (lf 1603338648727339076) (lf 1117018059967381604) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506497) (lf 7231844327605877866504) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 7674611227969055965204) (lf 11074084997)) (node (lf 15369281669) (lf 9150539909450900865052) (lf 15369281669) (lf 15369281669)) (node (lf 114912724082829) (lf 1117010363385823290) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192058063) (lf 138001058545686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161191059) (lf 9060728896) (lf 6125057710773940551712) (lf 14161191059)) (node (lf 130303739076749) (lf 1116987273641459756) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916693) (lf 125351439925312) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 134702523793446) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527685140) (lf 7527091320773662916632) (lf 1044936280029069354) (lf 1261025489527685140)) (node (lf 105015777091751) (lf 7896125296833490157620) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576329145255452762) (lf 8412697199984778100822) (lf 1576329145255452762) (lf 1576329145255452762)) (node (lf 3326217) (lf 1130525565012131902) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8412670160794827784246) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 1103464381204840456) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 855785093397463048) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145137145552900) (lf 954846692946640920) (lf 7231844335302459260950) (lf 145137145552900)) (node (lf 12416508069) (lf 1026906484061798428) (lf 12416508069) (lf 12416508069)) (node (lf 14966989007) (lf 125352782102586) (lf 14966989007) (lf 14966989007)) (node (lf 132507192107185) (lf 138001058578458) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 1035947770123173978) (lf 882806692772347936) (lf 46732801187861)) (node (lf 11142328850567661961254) (lf 8486511174787770613804) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14430134423) (lf 8043744298613848326220) (lf 14430134423) (lf 14430134423)) (node (lf 206716307161192) (lf 1130534359494672422) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715631349897) (lf 963853888912883736) (lf 1071961177267748926) (lf 101715631349897)) (node (lf 12416622745) (lf 8855401024664405458996) (lf 12416622745) (lf 12416622745)) (node (lf 193520556818512) (lf 8855473100950141190230) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 1130525566220091472) (lf 3424537) (lf 3424537))) (node (node (lf 123705863954589) (lf 8264952078723155656732) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543875) (lf 9150593966940080570422) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 1103489669972656136) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490135) (lf 6272559594774731063308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 112711552966797) (lf 98965106720820) (lf 8560036930209727168534) (lf 112711552966797)) (node (lf 15637880969) (lf 7822230229749414133804) (lf 15637880969) (lf 15637880969)) (node (lf 16174948557) (lf 1080976068271767616) (lf 16174948557) (lf 16174948557)) (node (lf 9445818463007429755056) (lf 1103478676466827296) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117110136348821) (lf 702645109048705048) (lf 7231979450987862016036) (lf 117110136348821)) (node (lf 3691405347) (lf 7896026217641687826484) (lf 3691405347) (lf 3691405347)) (node (lf 2040033) (lf 1080976068272013388) (lf 2040033) (lf 2040033)) (node (lf 2007277) (lf 134701986136112) (lf 2007277) (lf 2007277))) (node (node (lf 86871888846994) (lf 8412670144302153367576) (lf 882809985267433534) (lf 86871888846994)) (node (lf 434221) (lf 9150620987438333214772) (lf 434221) (lf 434221)) (node (lf 1859683) (lf 1117012562812010586) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 5903633718300100444168) (lf 3227941) (lf 3227941))) (node (node (lf 3422871587) (lf 8855256896282189807644) (lf 3422871587) (lf 3422871587)) (node (lf 179227241013314) (lf 117653516058682) (lf 179227241013314) (lf 179227241013314)) (node (lf 136905372803301) (lf 134702523580428) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490145) (lf 828753600296828940) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 909828289194442764) (lf 548869)) (node (lf 12013838499) (lf 963856087936090140) (lf 12013838499) (lf 12013838499)) (node (lf 1908933) (lf 7114063930) (lf 1908933) (lf 1908933)) (node (lf 16712081641) (lf 1103509461450686476) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187975) (lf 1116991672695062580) (lf 7674638250666331865110) (lf 1187975)) (node (lf 1044936280432230536) (lf 8855247897879028072492) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15101206673) (lf 1035944469373550656) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 1130507970812559392) (lf 811059) (lf 811059))) (node (node (lf 7822230218758660702340) (lf 702645111867277336) (lf 8781505953182282924068) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 819754095341912116) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 1117004866230616140) (lf 52232909905947) (lf 52232909905947)) (node (lf 1720444884563640414) (lf 1103503966308384816) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286173) (lf 954846692342661144) (lf 936853181466984510) (lf 1286173)) (node (lf 35738356244535) (lf 918834384642457654) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 9150621011627589025888) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7231799291609604079624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7010483405318030360596) (lf 872488965)) (node (lf 11611185315) (lf 1116978477548437532) (lf 11611185315) (lf 11611185315)) (node (lf 119860593524939) (lf 1026937269984591930) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 1130531059751780372) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 9060728890) (lf 8191291199919214952470) (lf 14027202705)) (node (lf 3020251149) (lf 1080958476085575724) (lf 3020251149) (lf 3020251149)) (node (lf 14430134467) (lf 119853881704512) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1103486373316771876) (lf 1859763) (lf 1859763))) (node (node (lf 118209782210711) (lf 7822230218754297856024) (lf 936839987327451174) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 954862082686713908) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101305037) (lf 1035944469642133588) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 134705745166440) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 1026904285038542872) (lf 8781695125257353756746) (lf 121506572181645)) (node (lf 4362477601) (lf 1035927976698970166) (lf 4362477601) (lf 4362477601)) (node (lf 128108474179749) (lf 1117019159479009382) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 828752500516749320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 999900282278887444) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 963856089278496796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 1080983764853276730) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 1130517865746268182) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 1026937272333533268) (lf 8560027928508030550048) (lf 14161240211)) (node (lf 1062946280693858444) (lf 954857686116761644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1080990361923141696) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 1130511269750145062) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 83567179153432) (lf 882806693846089776) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 8265096207105371308084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162911) (lf 981902374967394390) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 1103509465208782916) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843104918) (lf 8412490002516081475612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 954863185017077814) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726957799) (lf 1130493675550572552) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260753) (lf 1044936277747367944) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253513) (lf 819740903148535836) (lf 8781370837496880168982) (lf 1253513)) (node (lf 15637815463) (lf 9150620974244193681436) (lf 15637815463) (lf 15637815463)) (node (lf 1071978771065200842) (lf 131948912394298) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507191877809) (lf 1130514567479771162) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86321931657363) (lf 1117015861950873696) (lf 1071957877122252832) (lf 86321931657363)) (node (lf 1369155863667154988) (lf 1035922479409578028) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1761493) (lf 8265123241897275113548) (lf 1761493) (lf 1761493)) (node (lf 17249018089) (lf 1130507971483648042) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 83569997774872) (lf 122058139484230) (lf 1269787)) (node (lf 4228341787) (lf 981883683269722164) (lf 4228341787) (lf 4228341787)) (node (lf 17248821471) (lf 1117010363788755030) (lf 17248821471) (lf 17248821471)) (node (lf 3244315) (lf 1103512766159634536) (lf 3244315) (lf 3244315))) (node (node (lf 8264866511433774596240) (lf 9150395794262824747036) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13758931077) (lf 1026920779055136822) (lf 13758931077) (lf 13758931077)) (node (lf 1621361844068098150) (lf 1130525561388253192) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473755) (lf 7453151215494289850380) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 8191210129628363997196) (lf 1106053)) (node (lf 15235080355) (lf 85769020981276) (lf 15235080355) (lf 15235080355)) (node (lf 15638077577) (lf 954875276826345530) (lf 15638077577) (lf 15638077577)) (node (lf 61030076801067) (lf 1103472078591655956) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695879) (lf 954863185621057590) (lf 936849887629803542) (lf 1695879)) (node (lf 7181131819) (lf 819749694476828716) (lf 7181131819) (lf 7181131819)) (node (lf 5839167571) (lf 116556688949312) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1130514567882424352) (lf 2056437) (lf 2056437))) (node (node (lf 47830433718291) (lf 6641602569237720039448) (lf 882806693175001126) (lf 47830433718291)) (node (lf 1482805) (lf 918833285130829876) (lf 1482805) (lf 1482805)) (node (lf 122610379350171) (lf 8486466160781729382484) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018097) (lf 1130534360165761072) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944730714125) (lf 9150548914451132366872) (lf 8191264200311683235902) (lf 15944730714125)) (node (lf 69823350956087) (lf 1008906378532044854) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 1080987064327864416) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 8559964864919107715080) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 8191075026037589147668) (lf 1409392645)) (node (lf 125905692565667) (lf 8486421093999130017820) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 1117009263874179130) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 1103473178237517846) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422724115) (lf 119855827861568) (lf 747682205236772890) (lf 3422724115)) (node (lf 97318390292645) (lf 954857684640202796) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1026943867054456896) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 1103496268921569316) (lf 2007269) (lf 2007269))) (node (node (lf 7896026205551489900678) (lf 8486313005409049673752) (lf 8191264187117543702566) (lf 7896026205551489900678)) (node (lf 65425170161687) (lf 1026919677798383668) (lf 65425170161687) (lf 65425170161687)) (node (lf 14832738461) (lf 1080980466318524500) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1103489673596534846) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 1035911484293300248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 100064014368822) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 1117019159881777254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 747672309632122888) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 3441023) (lf 7674701299961603538964) (lf 1122439)) (node (lf 6912663591) (lf 8412724189696705167388) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898132676) (lf 123152416636986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 1130534358420930582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074131) (lf 116557293273172) (lf 7453232291282698944544) (lf 46730922074131)) (node (lf 909361) (lf 8412679162496524402732) (lf 909361) (lf 909361)) (node (lf 52232641372183) (lf 136347495776320) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 1130514568285077542) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715631349911) (lf 1035911484024504344) (lf 1044931877553094704) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 8855392017465150701620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265145767599913156766) (lf 8855446079352376918102) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162391) (lf 138003608223814) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 9150359765465805717532) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 8855401025763917086774) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365787996386) (lf 1130496974085505032) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424597) (lf 8560145008904202862600) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1207006484530044932) (lf 1008892087498440732) (lf 7674584207470803320854) (lf 1207006484530044932)) (node (lf 11879620745) (lf 85770363551772) (lf 11879620745) (lf 11879620745)) (node (lf 184725470322764) (lf 136347898544186) (lf 184725470322764) (lf 184725470322764)) (node (lf 132506789224625) (lf 1130531060154433562) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136283283) (lf 126452897923174) (lf 8781505950983259668512) (lf 117110136283283)) (node (lf 16174686353) (lf 94566456573996) (lf 16174686353) (lf 16174686353)) (node (lf 2040023) (lf 8486529206778466173004) (lf 2040023) (lf 2040023)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 1270046982634954770) (lf 7822338305145354944536) (lf 1044946176573243466) (lf 1270046982634954770)) (node (lf 532539) (lf 9150593965840568942644) (lf 532539) (lf 532539)) (node (lf 15101304993) (lf 9150593986731289870426) (lf 15101304993) (lf 15101304993)) (node (lf 3211553) (lf 828743704423596040) (lf 3211553) (lf 3211553))) (node (node (lf 1008894837687255184) (lf 7527091322972686172188) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125908377247941) (lf 1035927978309894198) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257893) (lf 1130488178260787212) (lf 15638257893) (lf 15638257893)) (node (lf 3244383) (lf 8781316788803793485836) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 6493929535256949604372) (lf 1204359)) (node (lf 1351717) (lf 918820090991345692) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1026932871938015290) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 1103478675661520916) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715085) (lf 1116992772206690358) (lf 7674701301061115166742) (lf 10805715085)) (node (lf 11544125602) (lf 94562295431212) (lf 11544125602) (lf 11544125602)) (node (lf 5839151171) (lf 1035945568885194816) (lf 5839151171) (lf 5839151171)) (node (lf 2056439) (lf 1130534359092019232) (lf 2056439) (lf 2056439))) (node (node (lf 1252047979033067543) (lf 8412490000317058220056) (lf 999900283486847014) (lf 1252047979033067543)) (node (lf 1387137825643986964) (lf 1008905279020417076) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029675162) (lf 8265123246295321624660) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 16443179078) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 981868290106933272) (lf 8560289153779092930622) (lf 88521223397525)) (node (lf 8523341879) (lf 1080963973643714614) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9150621013826612281444) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 6125039683181291503624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 747678906701889556) (lf 4630814725)) (node (lf 15369347237) (lf 8486457122796149047324) (lf 15369347237) (lf 15369347237)) (node (lf 1495239061920104460) (lf 1026938369496236090) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960551) (lf 1103478675795738646) (lf 7449960551) (lf 7449960551))) (node (node (lf 10134659219) (lf 9060565056) (lf 1044936278955327514) (lf 10134659219)) (node (lf 130303739125901) (lf 1035922479140831276) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531270608053633044) (lf 1117015860944044096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 1130496976098770982) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 810731504266543128) (lf 8560289140584953397286) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 1116991671687970868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701911) (lf 1080980467258097748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 1103496270666399806) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 1116976278525526040) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 918834386655871030) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 1117024657439916144) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162443) (lf 8560036922513145774088) (lf 3162443) (lf 3162443)))) (node (node (node (lf 145137145552900) (lf 819738704125280280) (lf 828747003898052630) (lf 145137145552900)) (node (lf 15503646887) (lf 9150593952646429409308) (lf 15503646887) (lf 15503646887)) (node (lf 8707854107422429315212) (lf 125351439925306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792661942320) (lf 1130496975293464602) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29138736029701) (lf 1117010364392734806) (lf 828755800662294560) (lf 29138736029701)) (node (lf 516135) (lf 8265123224305089069100) (lf 516135) (lf 516135)) (node (lf 12618104419007622332438) (lf 136347898544192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1117028512710705334) (lf 1130525563401519142) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805780629) (lf 83571339903000) (lf 936853188446388286) (lf 10805780629)) (node (lf 136901614297269) (lf 8265105214304626065460) (lf 136901614297269) (lf 136901614297269)) (node (lf 1004422578034032798) (lf 8855464093750886432854) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293463) (lf 1130525565817438282) (lf 3293463) (lf 3293463))) (node (node (lf 1297089473536073756) (lf 7527082315773431414812) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 11953940565911115702276) (lf 981884782781349942) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1108016365787996326) (lf 138001058430984) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3359063) (lf 5903624713299868942348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 95118293049477) (lf 1008900883591462956) (lf 747680006213517334) (lf 95118293049477)) (node (lf 12416589961) (lf 6715425585324827770924) (lf 12416589961) (lf 12416589961)) (node (lf 15101206735) (lf 1026932871938015296) (lf 15101206735) (lf 15101206735)) (node (lf 8892402629997261095088) (lf 1130494776672829472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117110136316053) (lf 6641530511643681980440) (lf 855785095276511268) (lf 117110136316053)) (node (lf 3959857203) (lf 819754092523339828) (lf 3959857203) (lf 3959857203)) (node (lf 2040021) (lf 8855473095452583051340) (lf 2040021) (lf 2040021)) (node (lf 2105589) (lf 1103486374122078256) (lf 2105589) (lf 2105589))) (node (node (lf 120407194837147) (lf 918817893981454360) (lf 1044957171689521246) (lf 120407194837147)) (node (lf 532533) (lf 9150611980239078457396) (lf 532533) (lf 532533)) (node (lf 17248821409) (lf 8855473103149164445786) (lf 17248821409) (lf 17248821409)) (node (lf 3522851) (lf 8191020976244990836744) (lf 3522851) (lf 3522851))) (node (node (lf 3422855203) (lf 8412535038512355262492) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172895966150788) (lf 1116992771602710582) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 1103475376589717516) (lf 16712016103) (lf 16712016103)) (node (lf 3375457) (lf 7674521151578461880332) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 8191029990041315360788) (lf 1597587)) (node (lf 10773348927599370608674) (lf 1026906483658850332) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 120410282221763) (lf 1117004865827602490) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1130507970007253012) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 117656804573242) (lf 999881586957139990) (lf 11879456905)) (node (lf 3288703019) (lf 1008900880973905964) (lf 3288703019) (lf 3288703019)) (node (lf 14698586323) (lf 117656200593472) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 1130496975964553252) (lf 2056419) (lf 2056419))) (node (node (lf 100615985504407) (lf 6715425574329711493144) (lf 7674701309857208188966) (lf 100615985504407)) (node (lf 1098979476296319140) (lf 1080962874132086836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 1008922873220038740) (lf 14832853205) (lf 14832853205)) (node (lf 3252619) (lf 134704134553680) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 8855446045267516456984) (lf 1071967769371164742) (lf 121506572230797)) (node (lf 12819284126) (lf 963870381587300406) (lf 12819284126) (lf 12819284126)) (node (lf 1603338648727339044) (lf 125352782151780) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522881) (lf 720650711867850760) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 828759098391920660) (lf 13221568645)) (node (lf 99517413499013) (lf 954848891365916700) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 117656200593466) (lf 130305886871749) (lf 130305886871749)) (node (lf 16108085478) (lf 1103486372377247766) (lf 16108085478) (lf 16108085478))) (node (node (lf 10403111059) (lf 1035940073541779532) (lf 828752502127362080) (lf 10403111059)) (node (lf 792728653582860428) (lf 94566456229932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 1080989262411497536) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 138001058676774) (lf 8523800679) (lf 8523800679))) (node (node (lf 1261021641035644936) (lf 7822239225953552613400) (lf 7231979454286396899370) (lf 1261021641035644936)) (node (lf 105015777091735) (lf 8265060178308352278580) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576329145255452758) (lf 8486484176279750525014) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178765) (lf 1103509464806129726) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130485978969063432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 882806691161735176) (lf 3391821) (lf 3391821)))) (node (node (node (lf 17716936713) (lf 963853892201398296) (lf 720658408449245206) (lf 17716936713)) (node (lf 11208532105) (lf 8855464061865049227292) (lf 11208532105) (lf 11208532105)) (node (lf 16040730831) (lf 126450951569466) (lf 16040730831) (lf 16040730831)) (node (lf 132507192074449) (lf 1103486372645683226) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801122309) (lf 1117012563415990362) (lf 101165807747104) (lf 46732801122309)) (node (lf 1450033) (lf 1008900882987483180) (lf 1450033) (lf 1450033)) (node (lf 16577716439) (lf 8486466156383682871372) (lf 16577716439) (lf 16577716439)) (node (lf 25233924214) (lf 1103478677137915946) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805780617) (lf 981868287690801176) (lf 909834889216999492) (lf 10805780617)) (node (lf 16711622837) (lf 963869284760207412) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818464) (lf 9150621006130030886998) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490073) (lf 1103509466014089296) (lf 3490073) (lf 3490073))) (node (node (lf 88521223381137) (lf 8412526031313100505116) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311491) (lf 1008906380545622070) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 134699301781512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539287) (lf 6493920523659648335884) (lf 3539287) (lf 3539287)))) (node (node (node (lf 774704907479523460) (lf 954862086109429812) (lf 8781397859094644441110) (lf 774704907479523460)) (node (lf 828759099600830600) (lf 7896017206044386557996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027432081) (lf 112158642372672) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 1130500274231050272) (lf 974947) (lf 974947))) (node (node (lf 117110136283269) (lf 7895909108658213191704) (lf 855774093852000292) (lf 117110136283269)) (node (lf 3691405331) (lf 8043600170231632674868) (lf 3691405331) (lf 3691405331)) (node (lf 1843353) (lf 1117004865827848268) (lf 1843353) (lf 1843353)) (node (lf 2007261) (lf 138000521019440) (lf 2007261) (lf 2007261))) (node (node (lf 981871590655615122) (lf 8486457120597125791768) (lf 7674728344649111994430) (lf 981871590655615122)) (node (lf 434205) (lf 1035926878798266420) (lf 434205) (lf 434205)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3260709) (lf 6051207670890045292552) (lf 3260709) (lf 3260709))) (node (node (lf 6644097059) (lf 819740902544556060) (lf 6644097059) (lf 6644097059)) (node (lf 1468229559387742274) (lf 119852807749690) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175145189) (lf 1130507969470382092) (lf 16175145189) (lf 16175145189)) (node (lf 3514795) (lf 747674508655378444) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548883) (lf 3506533) (lf 936849886958714892) (lf 548883)) (node (lf 15235063971) (lf 981870486714007580) (lf 15235063971) (lf 15235063971)) (node (lf 1613961) (lf 131948912050234) (lf 1613961) (lf 1613961)) (node (lf 16712081641) (lf 1130534357749841932) (lf 16712081641) (lf 16712081641))) (node (node (lf 1302673) (lf 98965107228724) (lf 855785094336987158) (lf 1302673)) (node (lf 1044936280432214152) (lf 9150395803058917769260) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16174948497) (lf 116555346772032) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 1103489671583268896) (lf 679987) (lf 679987))) (node (node (lf 7822230220957683957892) (lf 8855139800492854706200) (lf 828755801064947750) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 8855256909476329340980) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 8043744303011894837332) (lf 52232909840411) (lf 52232909840411)) (node (lf 1720444884563640382) (lf 1130525564072607792) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888236565) (lf 8043744270026546003992) (lf 999903577189695550) (lf 18143888236565)) (node (lf 4362592315) (lf 954863182198292534) (lf 4362592315) (lf 4362592315)) (node (lf 6913024035) (lf 1035951068054077536) (lf 6913024035) (lf 6913024035)) (node (lf 3408175) (lf 675614715594063880) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 7231844334202947633172) (lf 1409359877)) (node (lf 12148056227) (lf 85770363207708) (lf 12148056227) (lf 12148056227)) (node (lf 119860459299010) (lf 1035944469373550650) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856929895) (lf 1130488178931875862) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 112159246352448) (lf 8560226081394077073430) (lf 1204243)) (node (lf 3288703013) (lf 1116987273641410604) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 1080983764853276736) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 7896017195049270280216) (lf 999890383050162214) (lf 6715326495144419672198)) (node (lf 1499191) (lf 963869282075672628) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 8855473099850629562452) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 138004280049768) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 8855464059666025971736) (lf 8560289163674697580624) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 100062672191542) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074085041039229124) (lf 126452293779558) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3342661) (lf 6494001586253917896712) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 1044936278552674324) (lf 13221666949)) (node (lf 1368103) (lf 8855401011470265925660) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 119855223881786) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974385) (lf 1103503964563554326) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1035944471588290644) (lf 828753601639006240) (lf 7748434236364146507923)) (node (lf 401451) (lf 9150539918246993887276) (lf 401451) (lf 401451)) (node (lf 52232641470535) (lf 1117019159478976576) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986667575) (lf 134701315047462) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 954846689523875864) (lf 936849889374634032) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8412670159695316156468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099727) (lf 8412724221582542372950) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 138002265882694) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 8486276978811053899804) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8412679167994082541622) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 1103473177297993736) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 1071957875511640072) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1155085) (lf 85770967138332) (lf 6125057705276382412822) (lf 1155085)) (node (lf 12416508041) (lf 1035913684658733084) (lf 12416508041) (lf 12416508041)) (node (lf 1712209) (lf 136347495776314) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1130517866014703642) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190675) (lf 123154363039840) (lf 7231979448788838760480) (lf 99516071190675)) (node (lf 11879686289) (lf 8855473077860397006892) (lf 11879686289) (lf 11879686289)) (node (lf 14430150809) (lf 981896877409255500) (lf 14430150809) (lf 14430150809)) (node (lf 17249018041) (lf 138000118366250) (lf 17249018041) (lf 17249018041))) (node (node (lf 50029725442067) (lf 1080947480969347096) (lf 127555697705030) (lf 50029725442067)) (node (lf 3959775259) (lf 8412724202890844700724) (lf 3959775259) (lf 3959775259)) (node (lf 15101321377) (lf 8412724223781565628506) (lf 15101321377) (lf 15101321377)) (node (lf 3277083) (lf 5460866824533992112136) (lf 3277083) (lf 3277083))) (node (node (lf 1008894837821505688) (lf 810733703289798684) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369674949) (lf 1035927976967716918) (lf 15369674949) (lf 15369674949)) (node (lf 1621361844068098148) (lf 1103509461182251016) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490139) (lf 7674512144379207122956) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 8781505939988143390732) (lf 1204357)) (node (lf 12013887651) (lf 1080949679992553500) (lf 12013887651) (lf 12013887651)) (node (lf 1908873) (lf 963882476215304250) (lf 1908873) (lf 1908873)) (node (lf 61030076604459) (lf 1103473178103300116) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695903) (lf 963870384875814966) (lf 999900282413105174) (lf 1695903)) (node (lf 11544125602) (lf 7822239236948668891180) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 981902372551442496) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 1103503965234642976) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 774702702684110872) (lf 101166210400294) (lf 47832447000599)) (node (lf 3557187621) (lf 954862082686664756) (lf 3557187621) (lf 3557187621)) (node (lf 122610245066955) (lf 963886875604074580) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018081) (lf 134702926594110) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 963853891597418520) (lf 8191291221909447508030) (lf 18143888187405)) (node (lf 4228341815) (lf 1026920777309962294) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 1117015861346893920) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 8781325793804024987656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3539315) (lf 8560009907512451268628) (lf 2483134469)) (node (lf 125906229436579) (lf 8855355975473992138780) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921869) (lf 116556688949306) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 1130494776001740822) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 123154362794048) (lf 8191102050933888303130) (lf 1812127763)) (node (lf 97318390292621) (lf 963864884029161516) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 1035951066443415616) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 1130525563267301412) (lf 2007253) (lf 2007253))) (node (node (lf 7896026205551422750854) (lf 810731502924365848) (lf 8560199068592405823526) (lf 7896026205551422750854)) (node (lf 11437260579116744491030) (lf 1035926877187342388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1117009263874359380) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 134702925660222) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 8855473066865280729112) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5570601027) (lf 7822338321638029361206) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041038983332) (lf 1117024657037197418) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 3473791) (lf 8191210134026410508308) (lf 1237127)) (node (lf 1324114369164140578) (lf 8486511165991677591580) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8117504253868195217548) (lf 1080987063388209210) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 1130491477735243802) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46732801122323) (lf 1008923973335646294) (lf 7674593220167616217120) (lf 46732801122323)) (node (lf 352295) (lf 8486466138791496826924) (lf 352295) (lf 352295)) (node (lf 65426780905495) (lf 8456585280) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 1103496269055787046) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 83569997725720) (lf 882809992917844030) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708973726) (lf 9150593984532266614870) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211543) (lf 134705744511046) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293657) (lf 6715425576528734748700) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868503918561476612) (lf 9150548930943806783542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266394278) (lf 1103478674856214536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 8781505937789120135176) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1207006484530167821) (lf 1116978478555529244) (lf 8560027923010472411158) (lf 1207006484530167821)) (node (lf 15637815461) (lf 9150666010240467468316) (lf 15637815461) (lf 15637815461)) (node (lf 184725470445649) (lf 954875276826345536) (lf 184725470445649) (lf 184725470445649)) (node (lf 141303419117745) (lf 1130534358689366042) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 86321931657349) (lf 136348502524010) (lf 828753601907441700) (lf 86321931657349)) (node (lf 131953275011216) (lf 9150666019036560490540) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761433) (lf 8855464088253328293964) (lf 1761433) (lf 1761433)) (node (lf 2105595) (lf 1103509463463952426) (lf 2105595) (lf 2105595))) (node (node (lf 1270064574820999186) (lf 7896125281440327368728) (lf 999913478834339920) (lf 1270064574820999186)) (node (lf 483381) (lf 1008905281033994292) (lf 483381) (lf 483381)) (node (lf 123709890896033) (lf 1008926171754922074) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 7010429355525432049672) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1080963973644107830) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 1103469879031496716) (lf 15638257893) (lf 15638257893)) (node (lf 3277151) (lf 6051207673089068548108) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 828744804740546580) (lf 1335431)) (node (lf 55528894275619) (lf 954848888547180572) (lf 55528894275619) (lf 55528894275619)) (node (lf 1486237360156401730) (lf 1035940071326974010) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16175177957) (lf 134702523645972) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 100064618856502) (lf 8560145016600784257046) (lf 11879456909)) (node (lf 1400994) (lf 918828887084318764) (lf 1400994) (lf 1400994)) (node (lf 5839151123) (lf 117654858416192) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 1103473179177041956) (lf 2023651) (lf 2023651))) (node (node (lf 1252047979033059346) (lf 8486276976612030644248) (lf 1044936279760633894) (lf 1252047979033059346)) (node (lf 101716973740181) (lf 1026919677798334516) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029609626) (lf 9150566961834990714964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 16845832262) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 8412724187497681911832) (lf 8781650082664010203198) (lf 88521223397517)) (node (lf 12819284126) (lf 1116992771199549494) (lf 12819284126) (lf 12819284126)) (node (lf 55531981545509) (lf 1035953267077333092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277117) (lf 828750301493461000) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 7674593213570546450452) (lf 9463472261)) (node (lf 12148056197) (lf 954848890023739420) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 117654858416186) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735147) (lf 1130500273559961622) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403094675) (lf 131950455947328) (lf 7674701303260138422298) (lf 10403094675)) (node (lf 97318390243469) (lf 94565114052652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 123153758814272) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 1103478676869480486) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 819738698957897752) (lf 8781650069469870669862) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 98964502741044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 1117009264277127252) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 1130517868430622782) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 9150666008041444212760) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 1130480481410842632) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 8781397851398063046664) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145137145552900) (lf 83571943882776) (lf 6125039690877872898070) (lf 145137145552900)) (node (lf 1035927981061849222) (lf 1008892086894460956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 1080989262411497530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792259289136) (lf 1130500273828397082) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 46730922074117) (lf 117656804900950) (lf 7010528447911373914144) (lf 46730922074117)) (node (lf 909351) (lf 8486484153190006341676) (lf 909351) (lf 909351)) (node (lf 12618104422856248573974) (lf 7896161338824648720460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1103509463195516966) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 918817891968090136) (lf 999903583229689918) (lf 10268876937)) (node (lf 12416639129) (lf 8412679166894570913844) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 9150611998930776129622) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 1103509465611436106) (lf 3326231) (lf 3326231))) (node (node (lf 1297089473536073752) (lf 7822230220953321111580) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 13758931139) (lf 8412724203990356328502) (lf 13758931139) (lf 13758931139)) (node (lf 1108016365720846502) (lf 1103486371437723656) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408215) (lf 6051198665889813790732) (lf 3408215) (lf 3408215)))) (node (node (node (lf 112710479093893) (lf 1116987274648551468) (lf 7674593214670058078230) (lf 112710479093893)) (node (lf 15637881009) (lf 810742494819418156) (lf 15637881009) (lf 15637881009)) (node (lf 16174948559) (lf 1035940071326974016) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 1103475377931894816) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516339626117) (lf 6715317487938654404632) (lf 936849888569327652) (lf 99516339626117)) (node (lf 3557187619) (lf 7527091336166825705524) (lf 3557187619) (lf 3557187619)) (node (lf 1745049) (lf 9150621000632472748108) (lf 1745049) (lf 1745049)) (node (lf 2105581) (lf 1130507971886301232) (lf 2105581) (lf 2105581))) (node (node (lf 120407060603027) (lf 9150503878454858579992) (lf 1071978769453793374) (lf 120407060603027)) (node (lf 532525) (lf 1026919679543509044) (lf 532525) (lf 532525)) (node (lf 141302345375905) (lf 1035947769519194202) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178789) (lf 8559955857719852957704) (lf 3178789) (lf 3178789))) (node (node (lf 6644080675) (lf 8486322014807327686684) (lf 6644080675) (lf 6644080675)) (node (lf 56630687883331) (lf 112155286831162) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016103) (lf 1103478675124649996) (lf 16712016103) (lf 16712016103)) (node (lf 3408225) (lf 8559964867118130970636) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 8559964871516177481748) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1035913683047809052) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439491) (lf 112158642372666) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 134700107087892) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 123154362794042) (lf 1044917583901933590) (lf 14026940553)) (node (lf 26941055131661) (lf 1026915279751823404) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1008926169741606976) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 1103478676735262756) (lf 2056403) (lf 2056403))) (node (node (lf 100615985488019) (lf 810731499703140376) (lf 8560145025396877279270) (lf 100615985488019)) (node (lf 1098979476296319124) (lf 1116991671687921716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 8486529211176512684116) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 138002669437008) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 9150593950447406153752) (lf 999913472794427462) (lf 88521223348365)) (node (lf 12819284126) (lf 981884780365217846) (lf 12819284126) (lf 12819284126)) (node (lf 13134550210374361710628) (lf 9150666049822886068324) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3547567) (lf 7674566185375712411656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 7674638249566820237332) (lf 10000375941)) (node (lf 125906229502117) (lf 8265105201110486532124) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 1008926169741606970) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235982) (lf 1130507970141470742) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 7010501426313609642016) (lf 12013723795)) (node (lf 1062946280693907620) (lf 9150503889449974857772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14832803989) (lf 1117018059967332416) (lf 14832803989) (lf 14832803989)) (node (lf 8523800663) (lf 1103486373450989606) (lf 8523800663) (lf 8523800663))) (node (node (lf 1261025489527685128) (lf 8264961083723387158552) (lf 7674701312056231444522) (lf 1261025489527685128)) (node (lf 101717107859607) (lf 8486421107193269551156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576329145188302934) (lf 981902373625217110) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3195149) (lf 1130531062570352702) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 774704901707366428) (lf 12819095703) (lf 12819095703)) (node (lf 1017928978064244931) (lf 954863183674900534) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798918) (lf 1130488177992351752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 101164197134344) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122437) (lf 1008889888475185176) (lf 7674566193072293806102) (lf 1122437)) (node (lf 15637733541) (lf 9150611967044938924060) (lf 15637733541) (lf 15637733541)) (node (lf 14966972619) (lf 1080990361923141690) (lf 14966972619) (lf 14966972619)) (node (lf 132507192074417) (lf 1130507970409906202) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83417800140907063963435012) (lf 1026943869403299936) (lf 936849888300892192) (lf 83417800140907063963435012)) (node (lf 4362477613) (lf 8486529189186280128556) (lf 4362477613) (lf 4362477613)) (node (lf 14967038103) (lf 963882477557563468) (lf 14967038103) (lf 14967038103)) (node (lf 25233924200) (lf 1130500274902138922) (lf 25233924200) (lf 25233924200))) (node (node (lf 12416458905) (lf 1008889885857677336) (lf 936856486981271620) (lf 12416458905)) (node (lf 16711622809) (lf 8265123228703135580212) (lf 16711622809) (lf 16711622809)) (node (lf 193520556703776) (lf 1035945570495938646) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522841) (lf 1103509466953613406) (lf 3522841) (lf 3522841))) (node (node (lf 123705863938201) (lf 8486313007608072929308) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 8486529194683838267446) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 1130514566271811592) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 918820095555379332) (lf 963869285364187188) (lf 765694404723032086) (lf 918820095555379332)) (node (lf 1044936280432230564) (lf 8043591158634331406380) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 132506252353741) (lf 963886874261880896) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 134702523744288) (lf 974931) (lf 974931))) (node (node (lf 6641530511650192507012) (lf 8264843990133075312664) (lf 7674701308757696561188) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 8264961099116549947444) (lf 3959840803) (lf 3959840803)) (node (lf 2039961) (lf 112158642618444) (lf 2039961) (lf 2039961)) (node (lf 1941725) (lf 1103492971191943216) (lf 1941725) (lf 1941725))) (node (node (lf 119857371906203) (lf 954846691000483864) (lf 8191237178713918963774) (lf 119857371906203)) (node (lf 368669) (lf 9150666023434607001652) (lf 368669) (lf 368669)) (node (lf 7181475939) (lf 8855464099248444571744) (lf 7181475939) (lf 7181475939)) (node (lf 3309861) (lf 6124994647185017716744) (lf 3309861) (lf 3309861))) (node (node (lf 87650737709102135901454371) (lf 85766202408988) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 179227241136199) (lf 123151745286202) (lf 179227241136199) (lf 179227241136199)) (node (lf 16175145189) (lf 1130514566540247052) (lf 16175145189) (lf 16175145189)) (node (lf 3375461) (lf 8191102043237306908684) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p36660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5c77249b3a46226cc93486a10d2a1bc41a783491ec6096c15f8aec93671a8434a86f115da4a741a783491ec626ca94ed2bb256e31a2576caed154549a695d8c049cdb1e2472b8e4f0596397a727c789255e395c93482c91ca526ce12d82be8f134ad43c492af256a1e241cc92b50f12490c727868d0d421a7434a86f1073606fc7138e5b06964a24135827504ee0d646df8e6d0b5204dc4d28919136a0ba42f089b29cb74a747b187171b630b4c72a47899cb61a34350869d0d2a1bc49588e5f25720ba495d8789071236c4959834704b2099412a8e6d0b52369c2ed8d9ca5671a3434e86f104d609dc1ac8e6d0b5236cc2f08d9c8f13396c9588e5f25724aec17486a10d2a1e2412a834704ee4acc73647898c7a1e2473752b9a562397c72d8aed95da0e2455b52b19cb61a8434a9231256209841a792b925774aec1c28391199d4aee5f98389174d4ae695882771cb63cfc1b692b38d3a1a3413586f104ee16a41308695156e32ec1748ccb0bb6174c66152b1a4621a8434a83491cb64ac45d38ccf07223c42958c6a10d2a0d2472d8f1107120e145f94e5b8d421a546348aa305d2319460292b11cb648c495c834925654ae66328c690d1a1a8434e86950de209841358277069e16a45c98c55071a3cfc2ed85d318b9396e634868d0d3a1bc472f838d1726396c135827706b239b42d48c670bc23152958c39b0376396c9218e4f251209d491792b1129d4ad61b892b4a56f0e345c952b586ee3012959cb93071a3c42958ce27026e36fa957c1bb07354ab635f85350e114aae01580589eb306c47ac52a98bba471a918c1b924614a9637692a4a54f1bb401280271bfa3874952c0b70332060292bc09524ad211e424884724391d1e3a388430e65474e8e98dbea4ef49dc1a552978d3a1a5494b52a388ba0242950c2c705923ad294fc4630aa149a616e9269253b0e6412a8792a5370b1c6e69299826e017293dc09324f54a5e3228641252b17cc2e95293809e06fc19e8126a52304dc02a528f8ede4a364188734a517029c057928aa4d31c5c1669268a51748ac729478999861e243168ccea5130d5c1cc5287830a05ba942c02700a94a0e421873ea503182433952378b3a1a2491b87fea4ff010403e527d8086020293dc03700f9496692c8058a4f320c43d65277837e0e6a93ac2b3052549ce3c287f10f6149c61d883faa4df067c0f1526d8d421a541a58398a4d70ec4200c4cd080149a638b925324cf0b5c75c526580360a5a931c0a30ae607aa930c56703d5497e02a80010221497622c8090a4b720c43a8478999a6332c3198cc48e471c8c3c45259800a0fea92bc19f10454956420874ca4a73d8c38b82d3249d49462668116a49f3c347714767903a1d9a7b1c209052d1c5e7b187169e5716c42004f0d86760e6238bcedb249e3c347958717055e0b3c778524f85923b6a914c32707313d8e91483989eb3065c92347179e56493c37887171de20b0c16782591db5381e42187628e2f381c795924f24863a5414c86ed055a0a5c759801b003e00bc9158e6f031201a439e87170ec20e6c04781c3037e10a47b18e4d1eb202bc283816ea49f1bc4926c2c124920b12925c087073549261018296a48b21043d44f2ba48a3caa923c6ed02fd49161498ef107320cec1678edaa48706d41cd524183a605bc2988112a45706ec915523f816a049a38ec71d0e6a017291ec05524771d344208730a473210c3a352379092209a91ac7230f0948ce4258817908a205a918c6ed245948be19e8398a45b02f40c14823807e01f21cfc087073d1ca63948822a37b46f436c522b8dda060a8e0c6b5238148a619d8f2aa44f11e433847938c8a1cb6047839a841b1cb43c9420b841608343545225848e0cc2911c4b324431f4436e872b8e5620f2397c72f108d487e0e5855ca43b1ad4384478b908a1e2a90dc6b124351cbe39788330db9486e180831ea433070c1cd5215a42a2a7a90bc6ab0e1a181c375521586da2aca909d2030ab9484635a86dca41f0814010520d839e1572905c7cd0965482636087088f1b21243c652078c0a19c2902c55b24071f2c42287f6a403043c199482b90561a223e6c8390f991d76395875ca3ff1f243efc8490fbd1c9e3938791066547f634487e3107220aa8fdc7c90fab21243ea51f98d52164e00d801d0b2547de1088290a3eb1b1c08784d2903f211c424881ea3e7156c8f8c83710721fe28f7c6c1071a0cc28f6c48d096133c667891ed0bb6178467b51ed9a02177467a4cf199e233bc2ef8ceca3d7305460e85e1183547a63d791e7903a1d4a103c08d0041081610282070d51479604d81b323c7052c0f151e18ce2477e2318090a3bb06dc2a651db813606cc0a581e48fd321043f451d9828602d408051d78a4a115a0f6c085011607a20f3c1ed010e079a8eac6210e0115de23587a910821efa2b7c5770ade1c028e9cddf0a0e37928e8c6b1047216ba2a7c1b703c5152e2a7808f0a95473e22c8420a39b090c1178020a39714b438051c984120a3a8e3c6db0b3a471641a8801908a20028e1c5250e01121623a84850121470636d91bf8e0e46f641991bb9092211a8dcc6b90db946de35d86dca36b46d41b68379141d46d65118373180d46ce1bc837f1571272e5118377139546c624f84a1004146be1048256a35b14c48d5c4930a11) (ReplayFast.packedGroup 6 0x42c08a808f0dda1a8434a869f1ca639d492181b7069e3b0476a83930e9a141c76684291d92138c00f84cd052e3ad41b48b89071a30f23a6c6ed25ca0e141c68c468727060473a81b71daa042c9218ec10d421a541a781151ca6023c37683931d6a0a5c00f84291d9a141c39ac6ed173e32ac1c88bfc8727060473a81b71daa042c9218ec1022a394c37686950d3e0da46058bfd0a6e138c5fd418b8a0e32aa0c0c18b038606041c98ed5251604dc085926d00ba1cc439a884110621d343b7811303ae1bb42988535251226521c9d2290725062e0c08137022a062c3aa82c90eda397c77b80af258a4ad43a68185031221046fe873100ae28dc0148ea68edb0b543aac1c7021604540e28ec10eda37cc97382d11d69062e0e3810b022a07143aa8e531d82062c08a8e53026e0e3c3a8476d822a394c0c08137031207443a8877106d2207475a874305260a6401280688ea302bc3a8816c8eab1db41958aed021638420c0c10b03020c9c1cc875506561db45768e119bf200940148dfd1d4e28dc16492d89bf3045472f80af026e023c37680570e62210438a800b075210a479983b11e612bb60f781f915d91db609b81850eda074c3b788310e6a4a623b6c1c7022a0c9c1cc832b1cbe02bc08581c5026e1bb42ab854b098a044c3a688410e624a623a8c6ed0eca1d8c41888430ea21db408981d30f0b13142ab854a8eab06041938399026e071c08a86f31d820e141c68ebd12aa1d540ac81a88eab04547298a13030e05647084181826e04540c083931ca64b143a688410e621d5474c8783805201523aac08700aa008c0128df3146e01f475c82b325410e4e08a82c90726395c3aa8e51259a0b3c72a4755826e045404781f10eaa0b5c3f88e6f0f0a3a821c9c2c9072604dc962874d10821cc43c18df91d3b009402a4783826e4b143a9881d0f061d344208731011e0b3c02a82d7000600a474e8ea1849e16c43224e9d9de24b34759418183021bcc0e3811503560e4e09b8393258a1d3442087310ea620743c18137011e015416482cf05ae000c0148ea1049e4b442d886451de10e4e08a82c9059e395c9688e5483031bcc0e381150356061409b808f0dda394c05792c50e9a1d4442088310e621d940b6816f03023b34212843f1e563b120c0c5071daa070c1c38ec0822b1bb43508695246206ec0de81b1022a4b6c74e8393069e3b0476a8e7525224b7c75a8293052e0a6400d8181030a4a941d192e51d724b8c968881d1be61d0c03452a5826e4a440e892b50ee24b3c40e8e110e864a940348df287274ba47b192db036206f40dd923125d63b947b18e79011e1bcc34a86ef0d3e0b641658ef11dbe190433285791dd6138c7738559099a35441c98c32a5d706ec97592ed85a20b1c77b52eba5d24b6c0b28789036206f40dd9231011e1bcc34a86ef0d3e0b44169828d1d0a3d0432086650af23cdc2718f310ab2133461952e99ec606f40dd92e11e753a7608a81bd03763a7476a8f3b1ec64b861688eec9d3b4b6c08a81b103761bb474e8ec11cea04dc94892df1d6a0a4c14b8299003606040c292e110861cfc0348df325cf4b441658eb8a5c31db41c581d0a5bf04540dd82d11d814a4601280271be64a947084f2b8056015a74ed2db036206ec79587a910821cc474e802925be4a4474252df9d3a00a479587a910821cc47b192db03620b449488e78a5370b647784e9d83764a6c12d92df1d394a6e7b181bb1dc64a6c96fc2d11d4d4a6e0dd92db1ec63b8c79587a910821cc40d8805304b20b44742929b1ded49ae1d483fa9d3b3d8c771825b1d393cae96d81bb064e49ac7958f63011e1bb41688ee91dce4b7c2144f2b811e022c3768f3308523cc400f83a9099a3cac12b52df875213341fc526b9ec605943c481bb24d6183c16c8ee4a4d73d8c96d81bb011e4b7c3228f630b6249ac79882d11dcd4b7e7a082d11de14b6e08a81bb246238bc71f8f6305a238ca92fc55908dd04560dd923125be0b5408a47558e721d5492f4bd58cbe174a08ad2db246206ec3508695048e0d3c0d881bd0dda4a9c7428f3b026e015439887350e6e2104418881d0e9a1dbc9718111022a2f54053853525c14b963768bd507122e2a971c7710ea61bb409b8111022a029c29892e1830206140e952dba5b606ec91892df85aa38fa96ec0270272015296dc1b103761bb419592a71d0a04dc02a873310861cfc16482cf1dee3b9414992d1052e0a646fe801b00d206140c052d99dee0cac71b4ea19d42492476f52cd84064b3296bc04f0382137c09447a590621e9296ac0b525254b4e3cc87b2a5a30abc1494747804e061c02b874701bd4b3e05580a91ca648c471752cd855a0a52965d28f03a14b260348057258f4a343a052c5815e0442961c4930a62142a960c5311b054afe1ba8b1b86da2c6a95ec6f125770a5c16152b986de4ade1ba8c048f2b21143ca52b583a2044492d876ea4ff1f1c5a5c7990e8928de04b82b724fd24be51b892f1696034c4f04a37a56a034406c8a36a56b25fc06d8904a567199432052b1891e488a395c72b0fa139b68f8855c9c9f1ad436d47e1908a1f8241bc839106d26ce72f92311c7d1f6e3ed87fd10a11f2e42287ca8f134ad43c48e4f1cda26cc77b82c71dca3d8c1648ec0a53b10a479952698dde1bc404886410c8a02642f9867a95db)) (q (ReplayFast.packedGroup 6 0x5ae168816a8f0b190432285c70cf51d4637683f90f0a11aa0b5c48102d61bb422f8429003e0a5c376811508be15442ab8429075210942158ee71c221ea442087bf08d63bac3a88e3682d70b640b54e11822a1bb42aa84c507f105ae240816b1de23d8c708416b822a1bb423185510aae3a847b186411dce191c74687a910821efc23782cb02d53a867218e9985960b5475c4e8d8dda04542318555098a18dc726c3b107f1390e231876c88fb11f404844818902393472182d30e2d39e61cd8f309c9b04547218e4d1ec6310a726c481022a0e6c5cf47178e2e3d02724c2d71d69390e2408e99090238461c18b9e9bff00940364a678c4e299a6d8c2d71d991d4623086ed085200647218640890312043a88f3b17ab04541cd47518902392497044818a0e04543a8848108ba19046fc86ed1bfd120608a86f30dda1bc42408bd50ea23a82240c4810ea2141c37986950dde1a7c2308f471e6636c427183931c9a13342998c33248615e2621c39b1dc91d4628381150dda1d4422e8641188637fe21480191c85310e08a845d0c8219946218dff0122014494b4c43852e005c6214bd5884a10a400c8bd48ea30b4428386ed0c6e1d442308019085137fe7808ee90de2028c04c8e8d1bfe0b0414f8e109c871bb4721842498871bc414982970122080c6214bd581220ed475384568903120408a8e7907363cea240ceb308ba0454376864117aa1094214848100320242759c6f117aa1bb423084250de610a41da8457003204540488ea7812e49a25eacbd51d43141c08a8df987363cca5eac5070dda0da45ea80170032023414b8df89cf30da47768e499ec60b5476a4db19b623cca721c481012136c69178f1a988702641624bd586d22f52620c0a325452f563a8846708ba1d8c165816b0c811d8e22e869d0d2a3d8c32086450cba174a3a8c507022a1bcc37686f10c6e11842128429003e0ed422b82cb01220a5c04b8ede8c6f3ba47b1818185aa3b320b5cedf0cca3baa08ac11517aa05ac0c043939c92141c721416b84c23c5a0b3c8310e35045608a81811ec61d8c0b38db11cdd059e0b381c31d65059e376863702d6059c6218c471d8a1d8c08a869d0d2a071438b86330c52310462285f10b99059e31b816b1d8a3a840b38e7903860e4c3a88e3e9cf318dc7628763022a06047b181c50e2e0b4c73c80af1c65059e31b8ec50ec6059c75981c31cf118de0da8eb282d73b147508763022a06047b1816b1d4e1bb434a869f09c6071431b871682d73b14750876303023d8c0b58e791d4f070c7534e7983023d8c08a808f0dda071438b82d31cf238cc77684cd0a0e396c7748753085220741d487af07f13b16750876303023d8c0df8ea68c6f0b4c7198eed099a34fc31b8d449d673a843b181811ec63a9e77282d31e813a863b181811d333d8c71b4e95808601f2740c1350225396e09b81129c9b1a7c297869509c61bb46238c3d0a0e13347214e3785a24a6a3a8c1370ea11d8e3b18bd5011e190433286470c8a16c408a81811ec61bb471b8e4d1cb63a041ff83fb099a0ea41d884291c8606cc7464e81811e1bb43d7881d0ea60b4473c8e551dd606cc2368e33085602bc2668425022e3ba41ca838f0a0e311a72dc1811ec61d8c72d81b725c1396e72681811ec61d8c1688e789c9b023c0c08f63022a19142d887631c6e190432386ed1cb6393423785571d021ebc40e875305a2395477681c10a9638cc26281371d2302bc0894e818dda0ffc1fd84c50762152c74a4e4d8ec62f5404786410cca06047b18e4c9cb7023c0c08f630c8a16c43b18e3717aa1904332864724be39361688eea9c6f1bb43e188310f5a0fec1d483b105a237e62148ee88ec7060408a87631cb6397a3b1cbd5011e190433286470c8a16c43768df91c6e39347428f37036638fc05784cd07fe1ea43d587af1082210c40e87bf0ec61d4c236846f022610ac2ab8131084a3ccc283928703cd39360c08f0d036a3a0271bc3931e7606d47484df997aa023c32086650c8e19142d886ed1c6e14bc0e18e4d1e6e04dc0578df907f61ea43d78841103a1efc3a9846f0f0a044a6fcc005001237e271bc1811c6e3cec7868f229c6f2f5404786410cca191c32285b11d4206fc74c80af1c6d3a8604786ed1e6e156423787c310621eb41fd83a907624a7274cc1c7030204540e28f0d1c7539f694687c29c6f04dc7504bd5830204540478bd51cae3a6477b81b5037e070c9298e7d1c6e3c1c3228137015e16c477e8ea1899a044c8f483fe9d3306047b18bd505a23b7a74ac08f0dda3d54214926b1e99394609b92c49c9b3cec0e08e3e9c230e8c1b48a9497ab06047b18bd525da32ae1658ee497ab060478681811ec60b1c7714181811e2f543208181037e384416a82c9059e3b946558ef69c23023c5ea8641030206fc76082d105963ad475c8cab85d20a4a5eac181037e2e7e5cf82d705b23b025cfcedb05aa3d020c5c7030746062a576c73100b106060c08e2f15da0b5c7264aed8302023c5768e331c5e0a4c32082c905d238da576c181059e38ba3b6c6410c8a1a7434a8bd4872706dc0e18e8483031db41c9818115d920a642288290d112bb604782c9059e0b5c77b8ee515da3d020c0c3930302023c92182c9059e0b5c73e8e791d2a2bb614982e90c811db616a83928eab00a402c43938302) (q (ReplayFast.packedGroup 6 0x1e5e40e87ee8ee320743b8471990861c623c3c8430f451de642187788d1320bc3444775905a1a22392c8270d110e063cb838085b71e1c16d41ff8eea07fa005c72500151c86390800a8e3f1c7c005471b8e36002a38cc71900151c5638a800a8b531ab42d443218d620c82191c6b10645095e02882568a2b1bb428a45178dda145a28cc6ed0a31144e3768512824f013c093412d809e04b2097c04f025d04ae027812a8253013c09445a78d5a169a2d7c6ad0b5d16ae35685aa8b5b1ab42d644c38d5e130a18fc6b1063d0c963588324863b1ac418e46eb8d561baa31bc4130c6d051e0a392d49b7f01448d74115822a37926dec1151bbd36de08a8dd099b704546e44cab822a3762608c76f03a101569658054977306cc0278143247d2ece055818702d92ec631082be973f18842264ac98aa2154c25185188c6f005c95780170c6e0e623ddc535159118de00b86a10d2a18dc93b47898f321eea39ac47b089918de31b80170736070c9218735259a4b44149829904ea04546df8dc123a637146db80af005e0624034816f0e7a1d8642087608e6b09d408a8dc9059e373231bc017245e045413a8dbc802f1cd478880170c6e005c74c4735802e1cd23a9c2a9005e01a239ac73504ce3a646554735822a37641658dd0822302a40998110802f045400b826104c63752379c01d07e9060608a8dd4802f04546f9801702ca48c43508695069e1e2470982750ea64b4420586f30de2114c39a8f1b082a38ec0c0832b1d7906060c08b988f6706cc0484017802e18dc00b81150f66005c7b18263022a0b446e647b384c6376200bc7b3002e32aa3d9c0171d311d2e0ad9260830306041c48bb88e7f193c237465f86e227fa1c9c57303c906063768b93171610545c24017802e023c32f4017802e2e7a0b3c45b0121005e3a9829725a2045437986a10d2a1bc434f8df908a6005c23181671cd2398c72f8e651b7e394c7338ded1c6610bc1a78e2709c60cac2668bb082cf1d4c00b84630de21bcc9688df908a60a5c14481150dda1a5434f81671bb23ccc79b873f1e763cc4719842f0a0e38fc27184cd19b5005e14b80170f6619020b3c753052e384c71981811c861a54350834f25a237e414b81ef05260a649668393015e1d2c7ad8f4d1d5e380c1d8802f085e01b400581670e810e4e37886f308a61bb41c98e451bd610bc6088ce707222eca719c01b002e1a8434a8275068e05440934e13822a0b546e44df39be63762708c9e9071a27fa6f9c2751e2136c627481ea9887027404847538ea60b441678ec08ea73a34772474b8a0e1cd20b4c81d0e95045608a839b02d21d4c62186371d81310e3a98169188518de7b1863699cb384402c49b3874607423b6c6090cf505a63a981150dda05a40c1801b052e18de976863682d305a41658e568ea71d4c3b6871705a61db467247a985ce02423b6c7530eda1bb408a818300360a5c71b476d82d20b64737475382d2045437986ed0ea6397c9238183002a02dc73a81691366397c3768115030602dc70e8135254e11842318f331e763cc41d88e488ea71d4c320876d022a0bb43d447538ea60b446f9475388c21d4c1688db08ea739e47b18463011a04543768e552462060c00d80a7016e3a842d892710f5e0b4440e8eed1c66384c3a984cd1d013a86350869504ae09841a44e559cf23d8c0b482d11ca939e608a86ed1cf2060c00d829705a23a3616a8eb49cf305a416a8e529ceb024404b80a1035d39262668e2f80ae38461fc8dfda48a1cc26fcc45d256533960b481150dda397c6728ee49be705a408a86ed1cc633947734db182d204543768e651dd23396932818297ab06140f1474d86ae0d1a39ac74d0e69236e2fc85d2901720a440547858dde1bc43c24169822a0e6c0b492ed17aa3d8c46d4bd5822a0e6c0b48bd519573b04621c2c91ded2f560b48e9891b705a431bccab1dbd05a65ea863702d20b44788416982d23d8c771863784c205a608a839b0c6e310c79b80a502d2045467292b31e621c5c76086ed0d3a1a542de85d711b60242672c63718863cdc22e8b9e9887197c5cf863708ba0b547684b4b8f561ede42187b68c6f197c31b8463173d1ece149875185d6024231bc6371e6218dc3a847ad808601fa3a8c2d51d9118de31b865f8eda2e7a31bc6371d822e7c0b484611e660ec43a892710b6216e431e865f1e7d1d463d588430f6e105c21782cf0e7f37f49688ee48c6f2e7c04681150e7e18dc26282d105aa3b5475a84cd052e38bc00d814f025118de23082d105aa18dc75a83b125a20a4c1fc8df305321ecc2178b4b1bfd1cfe230846702d21bcc37686ef0de215e416882d50c6e3b5475a8e7525a215642298df3085e3392240c057000a0fe20b4c16909021bb408a855509d215420b5c6ed085105a608a816b1cf204540b5848108b605a41cd8f3682d305ac24084630e2e0b4c240846302d605a47b192531dc905a6240846302d205ac38b82cd24cd05a60b581691ec6493c772416982d61204231871708be116c08a869d0d2a175c0b48df90e7e1eb49688e488e7f1bcc3788067085e114c60c8c1f0c66305a0b4c16b090204540b487510e7e1eb49688c428f5b05ac24084630e2e0b5c6f9475182d61204231871708be36c239fc025076210bc03587410e7e20c442187ad0f821d423d4c0510121) (ReplayFast.packedGroup 6 0xfd233ac6750dee19e2084c1990211151e28f841b0a8d4dbe4fd83791751475635891d4a6db13a49b3536b88c20ef421153699dbe4d629b3c6b919320db461c536588261842519d36526ce240406c8a32a6cf034406d897aa6cb24ac4ee80d3168d4d8e41a88010b354d8635b86d8a6bf1b4c354535d8d0a0c529adc57f0b354d662938578a6af0d4c90d47e58a661f94341867f0c2248cc38247e58a661f949a753558d0612bc2d053538dfe06ac0d4803f01014cf62c4933ca6a30c140768322a69f14cc284534d8c4e1614308534b8c4201ec160534987b60fac01046f3801e1bca9a3c2dd0ca54d1611882bca68708c419253418f921f54269533f81a61ffa99ec5ed0b4d4cee36486eaa673043c84753378eea4cd63e884b0a6671f443ba53318c2e1c02997c52d08a54cb63128706a38f1aec8e3532b87224702994c57f0b394c9e3528322a64b123c25952018d8e4802991c4150c294c8637f81aa8b87170c354531f8fe6166a98ad31521611c9e35d931e86671c9c426420d841a0cca98fc333263b1b74106c20d107d4c6e3e884b2a6331f4441e91b6a62f009402b92c71bfd4c56800818921b119f633e868309a14c4e10782110d514c462a9808709114c3e2b38552a61b0294244530b83e21c52984c1f104354c1e0798324a60b00fc981c097055e0202980c6bd0e0d4bfe05092a0887b149421e8700a5fb028497dc1b701214be60da8396a5ef32e41bb8adea5eb33441bb8aee908f211c41952f3a38a1b6a978caf106ee335256ccad919514bbe1bb8c8aa5db15fc2d052eb836a36c2562cc8706ee2b1256cc37715b14ba632992e78e5220ea972c8350f9612ca582cb0525c70dd45d352e18afa16145f052df86ea2472340c3b11c5d0cde75383fe865f0cbc3408336a5b70094217806aa5b3141c20b52d5808a0412968c7670e8601aa967c0af02d94ad62ab846aa5674b1c0344fd3815202bc7e944498892020430d8488a54f020430f83f4a54b1c6439952a1836a024294ec04900414a6e36886a8a53316d41fd5291837202f409747e783760e5a3f2c7e710a21f9440486290c2219f4382528f8572025c040528b851618a48a052898a5a01ec0d752878ffe14d4939c7c924df46ec382526d86ea2c82673c46919cd49ae935836d06e60dc411889c0a4d749ac4ff8377046226fa935c37906fe08c454a4a0394060de45fc52698afa16723ffc48d09651fc62e087f10ffd499e2be87248f9b12343e65257891a14d490984b2a46f15f491b52538a6a4ab4927c55d248f1fec42847cda55a12cc3e6884ca47f03c418f523b84620c7291ac0f106b60c7a917c375180548a635a92b0a417128c28a4109816e05ea081c109001e040a8f2c6290e0d474e1f185a6a35f026424447bd8f7a20627adc70d0e013d5630b867a9e9b02640404f478f9620042cd868309613d062468f3f8f9612c279dc49d09853cde11f83229e6717f42d34f318da6138a791c6d306913c6e38887009e2f0bcc1c683329e231ac43804f0d8f9614d4783c7f70ab53c062478efda4161f8a77bc8350db93bc63fb87f90f9620dc259867f0db93bb611883229dd7073c2af4ee981f2130a773c58d0b160082772c4b3096203241e081af08ae071c233855e9dc712742894edf83c2076c0484edb81f60c8a76ac23906393b4610182909d9b20dc40c443588d210d2764c8370db93b162bf86149d8302540484eb98a3e1462405c80b0b813ad694187aa9d670ec4757c3fb1d4f37f402c4167836e028c0b34ea1831e01a274cc527035d3a3601583fb1d0337f402b4e79806e01fa73ac6651cdf117431f45478a8e128c2894e69837202f40bd4e678c421152732c0c302f5398e26f812e9cbf02dc0d8819502f505fe0bd817f018a144a72bc0a124dd37563a4877b0e3637540714e55836607aa2b7d257033e00fc15c82b703ce37b4357856e9ca706d40f54e498cca0bba722c1b503c538fe292844c8e431dfc390482f905e47926e8cdd1049d38ee180831c9c6f15a40f54e33804a10cc713c0571c274b1c0354e038e761f1c2374df9836605340f147b3809e1eca337c02500ae1ccc94182a500d119a633786690e010da61b4816c9be7070c8ef4ded8202042405c831c9bd70eac1fc4de5837e013c9514ddf88c6190a6ecc34306821aa26eac3c50441374693983fe9b9b4a3c0e9466b886601aa333c66b0cce1c02223c099034a111c03f4dc9803609126e2c0e9044e00820b4c1690e3d370610282449397169414248498d621aac1b04845a5a60fea421c3ab07f521060df8839816a049a418c4830cf520be0f58527035920b623d867a9057006c05f831f0489209e9468056904b086c1be8068903b0ee41db86a89037015c91d92c4902b1fec2ad434d869a04a2409d2350e7201621a6c6d3068d0d161a2869b0699203694680588e8f02ac3a34803a366272a3fec83910551f6641c87d88f2320e43c8475b90721d6a3dec83910051ed642287bc8e3720c438d477b90621dea3a4c8310e911c5642087148f3f21043da41ff8f3e07fa3cec79f0f391d7e3cf875e8ff71ff43fd47e78ffa1f9a3e8c7fd0fa12026412881a900b209440647f3904a2012392c8490e491fc642488088f331e6440a47ef8f321fca3e3c7990f8d1e9e3cc87a68f471fc4409477f8fe21dfa1c0c81d0701)))) (q (q (ReplayFast.packedGroup 6 0x20ae05a882a8fe3176c3f853638bba4d8a943c6bf250d4c4622d9310a7e31ae49f85417814239529d8c02f27611f9631487e488930264224530980524c22987c1b7261d3a860168ea090631c44418482d8c3220b23a3c1390e8d4f860de93e0a82b06f49e654138aea4e329e1c02d27854e662969398828706cc0a154118bb649a2a07c38d241137e60e1839c99b702846fc4637809a18dc02882c919b54d5e0789356888f00fc223540d8c121042a05c4690ab51cae39591b8a8131ae4910937ca80f119c02983c108215016368834b28071a942e954018d4e0d2a9ffc4610c7d4ff623193fb838615429fcc36f06da24829fbc045020d280e501836d06e6285a9fac36d06e62862524ca4906e630f28b6c5e10bbe314a307d16d22f2183c89d53f3878e4bb29f8c48d09a94fbe36186b90d7e36b29f6c097056e0bba67bcd29078e33da964c025259139e60498e78a7d7127428a53e98d5220749f3c591004146f635a91bd0e094f961d6842d082d4f8e01a859907a14f8622f85110aa14a4e05e92929b6f149c3888db6a7bf080412b47f18afa49a431687f09bab00cc6ea53dda4f20fe29b1c6b70afa4d8c36d53db8a5a06ba3bdc7410ef6087a9ecc52909854f5e348868b09c54f560cb807ea7a7123c25853d18e5e1c129e7c19103a54f36288817ca79722ac9e4c37910d51e6e1ab88908ae31fec3cd456b8ae215ac38053c7899a044a9e2d28300d1209e413876ea787063c03541f983f21c629e0c6d3069d4efe2d393bd8d46130a9ddc05127731b3c2e953b7809a005400686b10d5e36e40ac8104a76b04dc9d9cdcd00ad4ec6154806ca75f20ec36f53ad809e1a8c34b84e2a75718b41c693009b7b022c1ce4db78c361c0231bc04d1b6e0234028804d003205ac31b8dbc83fb0dbc45141fb83fa07ec39253a98db21c9441953a78b1216a240dc6b12395175609b881a8ba3175434b85d0a71b022c042938ca74b422409b90da8ccf199c3348284a74704d481453a1a6c61b7a9cfc6b50e094e66310807b08ad4e4e24e854ca71b057c0f55135811a006489a53418762105a99cc51d0e01484e3fd855ca26b18642114f8ba54a015a08ac60b09da13d408a485b86b24e5a08ac85b26724d040878f8b026a04dc0458085026207ac08a8467009a0054006841107824e3490991351119484e246921309694e360988015001a44d444853419f164ce442d8135026e0454233804d119e13d420888c10782157490184b890b73e2c0458085267204c40f5811508ce01349c99399027213d4208885b07824e34363848d268212d29ccc08d0116013c9cc4eaf8012000c75753938116021499c813103d6023402793932733154c8305393811602149c94f8b81160234027804d2732154c7c553998116021499c813103d601440269399064e043c9c6939d9f2a0cac1ce8f98a733022c0429339026207ac046804d2732154c7d053998116021499c9393826207ac00a800d272613d489ad135020a0d6480b5339a6724e5c045839d011a13b427f88590aa6218c42a838d22ad4e3e0e38162a6730d7c9c751a98c2e169a8d3c3d10f0e1cca8d1c57d0b35468628f8f10a02f013c02690169d6b3ad4035519f8c3e1c0289bc0d9097144d63668355270d3a361d58e8ca14b0e0c1a750a38f0e0f3a80bcf89202e3db4027804d213b04cc7c05017809e3e240268f969f133e2409b8139202d3e26811813520b13dce7c481331ee53dd609b90e08873013c0268f8b1eea3e8208ad39902620234045808509da13d42a98115213a07ac21c509d811602342a98131002a0034851810506aa4272851c04f009a428c7c58f7582663dd2851c04f234e04e480e509d811602342a991370262013c00a800d073a4e4c84e91a70272468c80e509d809e01347c5832b1f9510e6027804d1f42469c8304115822a4e64045808d09da154c89b939f00a201349cb939d0872467c8d08665050942667e1908f026a411221cc08b011a154c0278438822b4e64045808d09da154c9cf804f226a04549cb939d0873224c99c88d0822b022c04684ed0aa64e649cf913509ea013408a81310d5602140278015001a1b9c8d48f8b213a42942018489213200ac0f5906102723acc80e90a3020210e48e551a9811602342768553273213d48d3808b011a154c0988085009a005400681eb1f4204cc8d18f74a34f04c40458085002a003409a813703d640b48d1c35d020944de098808b010a0144027804d1f6641e409b81eb21a144d604680510b62190c8d09135224e16d489b51a1a34e46842db91a2a34f16e42de91a8a33f01448d3919f0b7244ca9cfc6e9081245ba9ccc4ff273149be93787f4a73b023402886c90dd617543868640a73720543845399a71e4e5c42a885f10c621641c69209102b2054428539781160144027939587360d129c7c35d271d4e4e44881cf11154e461ba88a8a7034e048fa538f90b20dd4429501b826e04e480d538d919e073c455538b8a421c0242dc85b1186073c45451fb89a647ec2585389809e01348458fbf026e43729c3c051009e0c041a5538580a24e0e2c485d2a7031f543fa537f891a4df48fd91f4a6fb03643ff44818e6e1ebc240537b8a4206ba406c46b101a1f0a9bcc0890c894dde21f9375876a10829b9c4a526e30ef43544143828604a233cc0470982) (ReplayFast.packedGroup 6 0xddc56e559d81920c8aa7bc7f7109653daacdc37710ed566622f8424ab2f08e42d5559588b21092aa8c6292aa1564e1bb8874ab2303dc1218322ab1f101c14154f78d7e14d4a7b558d8a6a51baac5d57b008606b28fac4930a6247d2ac4c25b0ba5561e1718652ab0b0fac2d5558388be108aaa4c1652a9105a617e82fb02d2037aac0c2530ba555fe36885d2a99f185ca67557d8c2e16ba910c6bb24424f4a8f9d1f30db955ee0d481ad012a0202abcc03d05014a6e3568589253555de2ff9511847616ba1eec3dd0b592a1ea888a86aaeb322c1ba8b4ea3a7180c8e9557385e61aec198557188be154a9bfc53526fd55be2ef93a8aadb1ad435d86b717d955ae11c8322aad316143138612aacf1aec35c8afaaacb0ddc53a4a7d94fa0ddc59355638c8217325a9cb5316ca14c45ae4b538a6a14cc5a94a85950a0ddc5995561836a06a2aafc0890a99557635d86b91739556e0f581aaa97706a40d6809503d51156a5d84549e67185c7995559876a108aaabc4150fc93c1e2988f072359555629a8c8eaaa714dc9cf5551a5d2393aa42c61d2909553e12e85d0aa9b0dec1ba8ab0a97b124ca5e554b8bee1baaaa4c1c70351551e29a921e8fc71f8c3ec91f4aa8b0ed42135543824e138a535ca6b06f23332aa0c6191eb554fe1ba8cb89a7714cc69d553d871a4ab2a9dcbd319520e346bd55398da216443544a5f997e0de452f4d4f8a6e14cc6a755378c4a17441318674aa6b49ec22b55338a6e351aa98ce6d0db954be2c682290b5154b635a86b719f154ae36786a8aa53118433a54f186fa2872919c63329e248cc98052f3a5e64d6aa92d4f12466549299ad335100d549e24794f9891a350a4ddc9bb29d30dd41be94f8937753a44dd4a83965e0ddc541551f85424fcaa7bc70529ee156aa88c3752a3d2a1ea888a8695032a0459555258c661af4382552385e620a477b5521878e3d1aa8fc37b15752a061bb8a8094ff2ca41bb8a7e95132a241ba837b15792a265448377166d54761ba8cb4aa370dd4656551986ea32daa8bc0d312695456345868f0b99544e3128674aa230ddc59a550f8f461ec2a6cd4d9100d543629a8704a55315f435b92a8aa170bcc3628724aa130bb433d55078da20d2aa82c5892a071b44a7054fd8e1a53f2a80c7d30ebe0502a7fc2ed01215376a6e8b36a40f11ec90354fd8d9a181ca7dc3590dd553e61bd89c0a9ef119c3128670937726ec1bb89d2a6e30eec9b845e98bd2533ca7ac5d104b219d2a79c5ff0ce153c62c286330c214cb62ec932d0ce153be2418670a9d30de4a7454ed88c20242a75c37906fa53a61bf8a78a9cf010403f54e585ba0afaa71c5dd26c1538612a85d2a9bf004c03f54c385d2530aa6ec633165d536e04c807ea9b31f4425c54d7850e535673c82c4a9a73bc42af54d186ea287aa67c5890bd216a24eac9d506f22c8a33bc45908c219daa66c4590845532e174867aa9930f1c8f654c78d9e1732a62c4610c89530e11a82bea5734ae458d54c1839a07244cb54bf81d60082a5ec5370a1152ee214845908ad52e60e781cd120150d6a1a8a1c920b07344824d3b8a6a34ea1f7c52907de3ba2a5bc2b3055e09f2783c7e11e0d51561b79454a96b00740098104a96701eca58cee50dbd52be1b68b18a8a72c541b68b2a8beb17d42e84b0f961e0dbca2954ad86ea0dbc5ff54ab86ea0dbc5fe4b1396260db459454a986ea3222a53c375197d52961ba8cd0a9470bcc18a54a187c64e62a4fc6b5293152762528020a9370dd4641549981b24ac2a4bc2e9058952562339398a9271b041c68706a92307640484ee58a5a20d441e87cb0ff63b92a47c3c127314ea62c286b7275112de25b948d8fa2201aa45c211040616a2a44c9df06f22cbaa43c5df26c152161f1933ca9070f042d354818c5a177c8e0547f837202f40be547d8d0e12ca8ffd1ad23fe1ffaa3dc5e10ca551e6a389422a8ef1184320546d906a1b7aa23c3c1096d4d3ea3694469e033c049a7546f8d7a18b4382541da8de34b24f0d41d13c10ab614282ad050551d636485cca8e7332c3168cc2a8e30df41ba8a22a8df18b4692546d86fa0dd4513546b8c5218cc6934d078a6614d4683546981b60364485546786fa289a9a7c48f269d519625386a8a8c7123c9a791ff0961352629b8d48a8c3129c0918f30a8bf036c06c88faa8bb0df44f5545b86f2276aa27c48d289d3d6e3558f5aa8b31c442bc5223891a488aa2bd221097151561ba8c0896372c6c598545386ea2fe2587cb0f06da2c92a28c55f23e347c436f4d2b8c4e34aa423c8470db9206691087fe8ffb1ff440c8614a89f036c911544d8bde16a2911c6b92445512e1f284568e5f1ad439792aca8930de4599484f9012213c383544793ce0de459b544587e209042d6544388f617f41f18410a88318b4980543f83620242a1ec37d06ea286aa1dc5ff0b5123fe06c80db11fd50e611a85ae8f7b1ef42ce5437906a1b62a0dd41f283550d60e58960a867410c8118559208950c62038162a85f2cb41bc89dca85b275c1be8375142d275e4eb8379164927864f08379166150ae2fc85d0a85317fc2d75427839e23d2a12c4090ba1508e58e837313c55086304882ca83f0dd41be836f13fd50761ba837d1441506ea0c89d186f20db44e8541993a60dcc5854e638382398a6e2c2371b89)) (q (ReplayFast.packedGroup 6 0x5b0602684cd026e3dc2972d2e50db15afe17c838506615af6ae5821505120afab5dc07f05895ae64678f3307820f9c8f688c2ad6f3d0441a56b5871a22bab59c051009e1b44abf86a5069d5ac636893868beb01442fa53bd8c3e4ef42d656af80a217c42e8862527a2239ab40c3e726794c4e98982968fe31af43f856238266044aafcc5212d01399e03d8e66a88b17e4afc47358a521cd272dc621288927461ba89d088a31484b11422d8c3e08b20a1c0b50285113e22886ff089d38be09b848123ce396c00380011c5d5ab601d920ead570ba4118828697272e9c1b68b92ad53169ca979348ad4f0c1418f49f986f227e2b52c9f906f22e9ab51c1cd0ab95a863228670ad3f0224320569d811e1902b4dc12306955a661a4825b069d55de08d834a87e3185c1f8957680e701cc229569781260202b4ac58b07be169ab49c1a72522058ab48c261069d5a3e1a282590b525a363528697069159c67038732acd7172c3544937871224dab29c3f32ca508b62c6822d0b51522ea458296ac4306c40c14d6d835e06ac05b92d49a9f011c0824d079a9e341c6b653eface2335284ec4a5077d3e5e9f796209f13090cb354a7786da29da7b6cf891f2e42747b6568b8cee005ab44c1b5249607aaa1dc61728755a1e9bc8674aa5311cca94535f8dda4d7ab42c38d07122a2a9afd65726bd5a0e22d8552ad0303a40bb81acacff0e14584562382ee588a9afc4a326bd59f61c191c0acf706e4094567986da2aa2335c0310cd559de0dc80bd024d350e0dd818299c7350c6718d60aceb0ed401041138152044a915c01f00361bb40c1922b011e05ae0b58016ace70d2c1a395ab837e04a2a32c6ad29f21ab4a3295aa8aab021c2aa56618a6e326aab8d5710a312bc6b308af0ace331b41c28bf4acdf14cc5fe5583a6ae0c041a654f986024d7a1a6c34d0689345e29084ab02ee345cac185189a2f1484b138515084605dc1034d139a2653e468b566d82ea145233bc6770849083635a820d2421302e1b88377181559ae8e6965b2cd5594636896570d5158feb1f9650acd703a418f566998160a2c6674e639cc6058ab33c49d2c4d59961a5966381821aa2b30cdb3051631b2a32c6d328c9597e2d486a50b161634191965d81d20082b2dc303060a0082b29c3df2ca5595e1839656acb3138426d86a8acaf0c2401056558c8a19d23c9c793002d46fe35a91bea7a31ad49e8565381f65372b15d62b2975594660483911755341e29a8d429323341c4c8564f98160dbc59b54dda6a20c8c181802096635374598564d98ce18cc630564ba2e61c0c8aa564981f60c929fec6d3094e0c243544b8b8e0e2e2c3824f1b8a4e3c6a9e0d3fd0aa2152c0e093c09717524c1c48b8d0a662e2ab23c1d90389591603d932eac8703c4192563d8d4e0d1a68ac389071a2e224cad4932c7a1c1a4aac38512a9264668485371a29261e4c389910a6e26224c7c9950a62263ab20cbf907222e6ab1fc38d2c7b0e245cb563b82ea1462b1cc1251e6158de6548533196958d63c8884cac5f1b34b175633817202ec35456018d6a580292bc0d924ad58c6044808f03d558be1848346ac5b06dc2a9549183ba5242b15c1b70351399e2968e66ac531be40d456278a42144ab12c3892881588e2558514ac431adc6af561f95ea0e44585561d8c4e3322b0dcba712ca043c64b56198bba17845bc46158512104c30a5617842a09f2b0ac2510695584e216880cac2315fc30850a58d7e4292671c41519c55756ab686d89a83123c2468d40a65b1ad441a884b265a1b62ae2d5d52b89583e1ba8b80ac1b57ec18e560b891e1234647560987824d8ab03c6230e015816577821916fd580e35f87db0e09580635f86c1179d155604485549a27123c2498d12854f176c31382a6aa271824a8955ff8d9e1aa49f3c58f27cd1cd630c83e10e6956062c89580a14b1f548dd84930a6e134c384810b214957f635f810f281e1f6e3ed84d2a4d3177493448478d6a211a9d7d3af0b3957ee1138237004157e636882552bef163c2e955f58c4a1742af9c3c729b24fcaaf8c375160157be5708377197d5746ae88322abdb49fc235548d878e4fcca4693d2abd71e7c39e53af8fe64eba8e3c52d0332113a410c57f238d0a9e15388211002205c99482a18542572aa91c6bb2a4557a617684870ce9471636c91c52651579e1bb8acaabaf20043e593292bae12caaf2c7d51065578e3048280abc32e9caefc377152157761bb8a8eabb7104c76255d98d8e0bcc3ba554d8f961ffaa5ec41529792a06aa68a80a49f493c3844dc9808a3722aa0c52d2a81575e06487bd842a0c8a153c57f0ca60a7415387bd2b9557561ba8a84ab8b5714599526f8d7e18a4937855caba714cc29a8d40aba303243ff55cf99820dd45bb47bb8a661eeaae6c6bf0d822bea4c3c5330a6a261aaaac5332aa9213e42795cb8afe184aae4c3751979571e1ba95c586f62ae2ae1c0110036041223ec45f0a9911c6238847cab83032425c52c38a6215723f1c4930a621f8c96155bf8cf609b420855bd835206acaddc03f020956e6361848d266d56de2668336ab6b02242a955b388d22ceaad8c4691dd546fe8df86dcab5f325c1bb8ad0ab5b0ddc45755ab894a4732ad4c4630a99569e060812aa7034e042ad55a5814607acad1c08f091156863019596ab3f) (q (ReplayFast.packedGroup 6 0x412b6bc09b03d55b56b6a81cf039a23f2b6ac95b0396286252bca57196e25ac0e58a2694af5b5452b81c913415b560e781cd121551362c4944cada7186c15f56d1816a04aab65c1bf02595b263e5937cad8f03d4192472b8e5647b2b62c35d04720c7434d86a50dd61bdc2d456b986b65ae2b61d65b0042039c18f56bd871a46fab5cc617047254bc8e885a906420ee402380e700415ade07d921aad6b2aac1b68a96aa03540425c56af88be10823f5c53902de381c3f5532b8c5a177c995567d98920e445eb5617885a1942ad6c57f0fe62024b5e859cab3b11ec30c875126964e6403d83e5058a080c01051a18dda4682ac9c0492ce946be21d91aea7e35adc90853eb8a0e42aa9d7c5bd0b6e459a9c6c1b1014649729c2c1a30e014c7601380ab030e4b9e0b7967100ad49a621693e2a47b026422c843b00fe004c210509f8a3a4faa830c2dd2c2d40b61899410a03f18947c2501d8222009c91e4f8580a250aa7bec7a507a110e602784391efa40b409b901c9efb04d409c906086671afc19992ac9eeb0dbc0b648e786da228a472c37511091b2e06788b9022a1b2c45d88c38a6a22aa43cc879118621ea43cc37506da21e2471c0a9092e134a470c24d0b81237e455838d111d23668478f751f85233e1ba88c386de2262443c8bb06ea221a457c6d70a01227e41e9486908b21140054891811a18fa440c8290f1e0cd243ac8630a6a21722fac88f0a6a225a0fec1fd1109033eb6280cf119e217c44885f511ca2204470887511c6177c35b86db115e20cc8dd93ab11cd217e369885e90eb033c467887511221b4c42f96c490eb227c30480cf119e014402684ef10ea0a0410a8327110223842fa88e5236e0d8441a8239100249a446f489f8c120144026828510eb0ba4ad688749103033c46786cf0bea2394028804d0bf217449dd93850c4a15ec9d688df0a5e5abc47185e1275e1b7c10a883b05021ca49a343b3a5ce1b6a067c0cf11c25b0c440886d1122239cb5a83b290db1b4442fc351270d0ece02880cf11c217e42e886250bea23948df88e6819f5b1444f80cf10da2244087885f076617d44728051009a0d6c14182150472445c8b388df0b764eba44fc0cf10da2244087885f076617d44728051009a177446f889f110208e41ad8282913f033c4368891021e217c2fa88e50bba237c44f84c50bbe238c35c82f30dba20d441987cb2d7215ec392489f891a13dc461486dad960ecc0428051009a0a1414188af10da0bbc118938c90db22bc028804d07660a1417495928f37014402784d78d4a1a5c1a543b387662244b62808b00a2013c1a893948767033c087885f2d8e0ecc067810f10be17d447286b900a2013413e82dd0bb217d44728051009a1b6c41a883b0c12180c400872911c6237ca08947b26c6195c01a84f711860f1c4068fa90b7a3efa1d9c5d90bea239435c82150db620d430486031002238ca0888de819f033c2ec85f511ca1ae402886dd106646ec1d988e10ba2189426b88912d660e0c3cd44d780a2033c2ec83b311c2174431285f511ca1ae436e886d10650ece2fa84c50766140447286b90dba20cc3ea88350f96033c98e804f009a17742ef85b70b72237c47190a109aa135ca2196b90916124c297936b11b2147428943b3819e176498e85f511ca1ae436e88330faa13dc46193f10b7223841d9889100a21744312886da376239ca4988ae8f371c1c47343b380a2013c1ab9404819f4c742fa88e50d72013c36c8835107620cc40087290faa21b427b88c3091a4fc444f8f7d019e1e6c84840cf913e13dc46185f511ca1b6441d8729106a2004419804f1efa42441ad815903f6220480f9523004e033c1d992a49efb18242fc860311c6238446f85bb0b7a50442cd865100525b2244fc5f511ca013c0268f811f1a0d5c1ad8273080a180c44888811efa3e1446f85972a4521b62fa88e50d721b6441e875d106a200498e84c5009e013442f85012cfa227c470824b213e16ec1fb96d105e20bcc17e8881115e21b47c0813d1f1a09ccace486d809e2bb49528027005604ec2cf81c911be21b430180fb203d5b4644f88e1213e0fdc98e85bb2cfa092c2fa84c50a02217c47286b90db220f43ae88350f162004414848b092e124c46c851d2da2013c57692a5004e00ac18a859f1102237c301823920dd2bb6014930b15d95b46027804d027a3e3406496cf880a130a44fd67d0bea239402885f90ba21894473932b113d59f602788912cfa23842fc96cb21215b361788724a13f17d447286b90db220cc3ea883b100a013c84f908b09aa09dc20486090d06420c84d88e30c9a16fab3ec8910bea239498e88e72cfa5b2e1a896c4acfb0144027908b068a16f4b3e531d80a2013c98e9070ad930f1c406531da63a5b1e1ad96c5915e4e361ba8880a63b013c02680511efe17d4262885f0a0241c498e8139271a415a98ec051009e217c045808520265b0c44080fb115e07ac43681c920ad4a96952805890b70bcc98e83348beb01440278015001a17d442d84ff09ea217c46196c506ba220408280d920255b1642d8051009e17d4838485b90b65b1444845f58bea216c44845f58bea5b1627688cf021e13fc42f45f58c16014402696c311020d74141823100a201341428085009e424484585b911c21b242fa86eb0cc60bbab61c375115d) (ReplayFast.packedGroup 6 0x4c40818f6c8ed324dc4aa838d072225123a1c42f0a0e05bc3b487670f121d0c20b800500d53d9e37c81ae9027010cb3a400180023f64bd88fd3073514f62b391dc8003000416a924b1fc114362ac853c8003204c00082c91fb10826286817c800300047f3805110263f4c048845d059a3fb2000c05110265e8c7b38fd32f1e02447ea8fe3059a3fb4104846308c2095c7f48fe5064e5e6426697a71c9a00047534fd59fd63f8c2d897a31ece204c3278fd3059a3fb423184611fd23f94938927925a61f0c39d873f24be01742ab8fd5026207aa409cfdd10265e7a701ce0300b13f463bf873890275eb440985b91fc5204ebd18f67259a013c0288fd11fb23f8cbd0881311260cac7f08fdf04d63f5c01480590e624914bdb4813a59a5e8c7b380511fb20c9c7ed824f849e00a440957a19fbe4b3402885d9280609ac1918878a59b5eb4bd097a31ece3f4c04884611fc63f9475980291fb73f5c12c8fd9059e4b347ed4c4388c2310a104c209058e3f6abcfd79f1fd55ee60a78128a547029495151dd88be4772bdbd7b31bf23fa2bdac73700b95eb6bd68fd8af5f10a4211851f0a295e9e08b91e91c9959ae2e4966aaf27053c9314fd39fc63f4c7ec97931fa206fcbd357939fa63f64bc984cd1fd2070cbd357939fa63f641648fdd2f5e3f547179792af5f3f4c7ec81b52f4f0b547f05793af263d9a7e9cfd31faa06d4bd84fd3af4e3f4c09b8fd11fbe09847ee81bf2f5d3f4ebd897b524aa3f8c0df81bb03863f447e993c71fd15ed6398805d2f4d5ece26683feaf4f5e9c7b357b1af5a3f74bd7c2cb1fc15eb61308fdeaf5706fc09757a981421ecabd1d7a32f4f099c7ef57a58c9e5dc2bd1cfd91fbe09d41648fdcaf430b5c7f6579f84ee3f7aa87d50f0bc949a61d69268acc702fcb314c43809a310abcec18502f55e6e22e85630aa54a7640e929caf333f7c19f8fd0af2f0704094579580523acabc9c2751fbd143e22f850eaf2310ac211578f84d23f7a2e1c5c50b855e3630c9352a4db593c1b6926caf170dbc5fc578986da32e255dcabb06da2a9abc3c61b05d25ce28cdd77b06e20ddc5854beda336318c1c28bec97cb2f94660838518b55e16bc28ba307223002bc2c38d07122e3ab42d19b071a0e245c84a9395262a3454a839115792a4eb428a93070a2aa24aac93712aa25aab1fc92106fa23ea4a1d3df050d24de49b8942a7df58fc9f7578397425e061c88bfeaeff38ac1518de8aefb0db454c49859dfa2612b36c5212cd95dee1ba837b06de2a52bbcc52d08994fe69fc894506ea247a9d2d3a51f795dde1d592989b2b33dc6ca577580920fd2bb9c03f020d5cae02186ad0d5e0ed4b955771885a11b2920d1e70ece1dc4920576faede16dc2dc8f50aedf3b642da8ec6aa2f05646e9527fa4fe11b2a34c00707f1277e4818a3501b2277a49bc93712713bf6a34951713cd14262478efd0a115db61c4838d17195dae0db81ea978b2f146178385191930f661e8bd1070a3272badd75b05095da612a8284aecf11a42af5765891e034c259576386a2486abb0c239299d5d7e1748244aebb1bdc161575b84620bbabacc2e90ce5472e31091caaeaf009475357558d361a942e65753a1b204dc8435751826a4102ba7c2670ba5500e34d94028a37146c28c574d8312074aba5c6d12e930954ba3c5d30d4a0d1aba2c60b29f55d0e30e85a6ae8308c4b21573f8c363d6ab74c01d09523ae4b748512ae7b0b0cb9dc09700fd5ce611882bea65b2004996527b855e49eab9bc99f08d225dab9ac24704f924f648e893d01b623dab99c68f0d1653823b6c6f50df61db2b98d61916e2177c5b951dd8a224772127c1f1049d5cbe40085a2aa3b1824174882c96db54745b6551baa362d9ab96d2450f415cae21f83f4888b11143d657299c9a10bc75a572796aa0dd46485725885e20324c7c609131d478604786f50df6116c8f04d298d5a1aac3578d229477177c4d349e5947603644f24d239a4634cc2ed8d28aa131ab435795092e47177c2f08d1eaa131ab435789a19a421774693498f8dea1bec2439508930f261c4c789a0ae431b441a7571fa22e42441959158ac2f189cb0b934cae3b1234aeb54e585125392b8dc2dd2b59143e1dd850f08515c664a4836d12bd50de7a39436ae2f17e4a634083807e020ab8ac61f047e4e9ab89c2352e23187c2d4570f81360792b86c46325f953ee36694faa9e7185ca79570b84fe0a040328360ae132ad4661828b18055c1e35693850896187c93e570589e20fd20eac55903a95c0e2f08a58a6731abc37693388fb714cc9cf47098d7e1f6c3845701891a1afc95685350fb55bfe1bb8068ad2f00dcb4b56fd80823d32b7dc16b076a005ab7cc6290c255bde2318640adeb18742d756f38a56130ab1ec3511c7538fe23f8e3ea34f45442dc910aa34b1a64b1e519d8d9e5604afb8020a33733246018391174944c601583ad0862469c02c512fa26244bc8cd85bd234944c68ce91230b6a44c28cec5b90b6e46721d9c3b30cad1dee01782a90ef64ec2b78c0af02dd5bbe22f851126e95bb6281845f26e95bae09b8054add306f40bd56e7838204b2b71c7a70e8943f6b7185b921fa16648bd56e5949e240c0e78a1eadc743c42cc911aadc3026c72a56df8b1217ac2d456dda9765b6e0d981a8acf702f4b3d56d98072))))) (q (q (q (ReplayFast.packedGroup 6 0x2592a1bc3c7286d47c68f8921eaf9f1adc36e5451874a5142be6c48d1dc95f2e170862f0ca55f26234855f074a195abe3c2dd08ce195aa5fc535273546a61c297c287df18741f6969523521a8c2c696f307de52fab51d2472d455f160878fdea9a7034ca6953318d5a4cc29d3c10f2f8939b673691b898231b249d3825b2705238e24686b90dba54c441a88330f961f543ff91ed09a6238c019813301be1d2460857c587220be419957c385f248027f5c6031fd54ba697486daaf830f8ca1cc60328715efe30189be903f1c1c40f8654a5cb034c972519f8d5a467a44fc7d1113d1f7626a813f0ebe1f726d7c0d3244536966d28da90c6636ba6d2c6290c5a3692bdecdad1b6a189c6d95753aea63eea7e3d0e5212604dc7e3434d869a049a0bfc17f0a2d5eee2a4966caf6f120c28057b1888e3c42bd6c6f906ba1bac34d831eaf4f0f8c79957a386ae0d4408157a1814207aabcfc10f06695e6630b85a8af1f431c83881371f515e361aa8e3a8dcb1b943805781842a4aa2a32c30128c95d6617c8828adc700c41e796e300d5599e2099666ae2b137cb3d420b84aa172cb35820b06155c3ea528b7ead5319e4208567d88c61912b22c6630cb61c0298ec1392639590e26f96e6abf31a941848307269246a2af3c0d101b2285a4e0c70d2eb126fe1f196f48cbf197c4e0836d137d197e1bb865e954f0dfc1b98aa6ab3f004400d8100ab3b03dc07493e6ab0b0c6c96a49df93be561406980db125956164be80d1169155ce22b851f0852113aab5c045008206b2753cea71c99527605d949caa333b9c11f85acaa2302dc0be54db807e536aa76c095292f00fc03f53778d62596c0b586a8a6bb34545ce532788c24dda6c7cd071b1d4bee2a1966ca5a301942fc8286a59b00c40c492d102dd492e30d978ca44b0d6cb2152138d7e5434b01928710a204cc90952099dce16aa8eec4690ca1475e400878b26ba16728e1c6190e22470a7f6c61b0466525a7f5d6a92a5e3b9c9a495109fd3596c1914fe7a64e16aa7f2c3c70b353f8e2c485ed2b090c86180835301e60c827f0c25528553f7e36f813b0eba20f27eec58f0b993f6e174861b10613c5e33f84b29def08c4b1e4eed8c420b12503c37906da281a6bcc01d002603fa6b5cd6b01a603644f14d6b947203445a64d6980a253b26b1c45f25f534f623c91d69a73423482181351f81347661c836f16b534262988d6295bb34f429a8d6895ab35acae98d78958706c4b87447d837a11f24bcc1bd0305252634c86a70691216e18280e91e6d16b630f85ac8c1b0d6cb55420d8c1a347456e86cf041a30cc17c839110b603ec684485b8d661a64b798405242246fc41986250f1a48942e8420d8c1a347456e86b30d3225e45618949021e46e441a880110b60f041f38c491a7216843428ad5041934e610a86990d662b7468e860d12f22b0c4a4810f2372216c419878d0d3634e4776832316293bb678b8bfe90b75bcc07d8b1505e6216c16a820c9a7313043064ac389ee18324bccd1d15ba1b3c1c88fd912f22b0c42385371fb60dbc5af4ac38722261c42349799a3a2b741c888470c1a14bc84f816515ba34741c882f90d66484441a88330f2a1e341b582cf066118364bc8eed1fae1834611837115860dbcb8a8b448c1b2b7468e9211106646ec3068ef72411183656e8d1d0a5e18341c88ad5871a2ffa306cad50a421a6428a816515ba34e490888330f1a1a6c68e8eed237e189430685d1048e55cc1978b15021e48d44a4460da37e484441a8795091a1acc17c882906d60db43068cb09faf31241b68cac95ab34e44bc8add0da22b546b385372cfa211a56acadd242220cc8dd8d391a3a24dc56a8537243a3bdea07978095ab2b541b88c3e9ddb25e42f78c4906da25e42f68cac9a731b3c64889791a8e24dcaf34d0986de2d524bcc6b31dee347456e86b312f20be41c89211237e20cc3c682d7066125e63678add1a3a25e46848d1d0d9e1a6c619848d189a15fca919235162934263678add1a3a3f5c4bc88170f96342461994c9153a12342908add242220cc3ea8d1d019e1acc34c8c13129201ec0879409189a134c58a852f2bf2144cb36841308361074b08959d0c52313a684c6cf0d661a6c6848acb131234e4a4c92b11dda2d52684cadd0d9e484468e869b1a1214dc4c38ad528122d7c3e587ff1ddb03247764d09891a20cc3ea86b309a6043c4a449799a12308c7ec89791fb60dbc5a24fdb8d3648d27ecc39105f2043c1064fd786e20ddc5ff4b8d95fe0dbc5c64d89870646fa6b7c3c127e1354620196f29a3b1b445d0836d17192b76a8c8b6f15ba1b3c6a886b30d361b7441a87cb2ad6032407d87ff1a392b763688bdd0d9e35446c18fd71a3a2b745b7848d1b1233ae2bf952295bb1b445ee91b71b063f5c68e8d6f0d9e3544359869b106a200456e8d8d0bc233ac9948d8899d717842468215064603249724add902e1b3c6a88d1d091a3f646c1852107820f1c675861908f611349cc8d8908262b74762828b18a13f663e584b11a393f5e3678d51237220d440086990d3654645b780fb06460854b7983c125da36226b7cd6f2a322dba6b7cfd7106a1f2c6b78cb70d360c8c118959e9adf35bc06480fb264a34727ebc6cf237235427eac1c30aa53f4e11e80fd064525563109644926f187c11a944c8f13) (ReplayFast.packedGroup 6 0x601c36e883d0ff6223c43284cd243d196e08793c88beb16f48df45f181f65bcc353831e86ab0e34ba94115a72e0d4c045808500a2013c026839d09f613b406781150bea13fc43a81eb039e5e3cba9832b20b10d4e2f888b706a6196c45988690bb2182c30188b9116215f4a7183550d9521a643c85f106a60214028804d2eb622a2365c051009a20d441d88010e52167483086528cc7119c1d9465b8be20d4c0428051009a17e4454828505de08c443c45f190d222cc2f888a9042a21a445985f1115201442e888b511761b2c1a9804d10e20a1443682390cca196c331888b116210442bf83c1113216841c8932c90e321ec43488b30be201441a9804d050a0ba41bd887091530d4c028804d0505229e30d8f1090d31824453835300a20134141828505d221a40288db490d321c443486ca914f1b2c1a98051009e01344538383068a222c3048283050a0ba443888a910d31774458823910d122a61c188a8914f229c31286cb238222ea453c3530d96014402685d90bba0a0c14288b105d208e445348a980a2013cb8f46cb91721c341a9860509f61b2c375435386a622ea453c87110d30dec43d46518c4e194242cc35b10f11e561ae887886ab189c45a4353809e0d4c1aa80cf0f2a22ac27688b910b214bc29988ad0946138c79886cf111622cc995889890b30d4c1aa8795115613b442c4795819e14d408a88c311710d561aa84e911550d561a984fb11721ad436e883323761e541a984fb11721ad436e8833237621a44598355203e1c1a1aac3830bf25acc1aa888a90d3191c0468051009e16c431694810c8621a426682d520f921a602882d52255216645c86b50dba20cc8dd8795a8de1c143128f8511650dae2be85db0b350d4e45b835306d613ec45c86b509d222ac27d88b90dba20d43e58483009a13f42788859115212343ca887b01b2511ca0647958a4e1c4431b86b123864cc445394c911610dae1a988b7009e033c43488b90d6a230c45586dd106a1e54a69852f0a6622b429084a324163cc444c816510f2222c17c8371072221c41b582892f0d534e43488b9108e0b649e848c3819e14d49e882d90e5d21a606784ed118604521a9c8b710d20d4c45584ed117213a4067980908ce13bc27288591152072ca69580989da22e435a804d09de139436e8859115220d406987cb09720f04a064353916e0d4c27d8483009a22e4278940d1ade22a21a9c3531116033c29a811511721cbc1aac39111310d4e1aa883d0ff620d43e5886910f20d4c42c933f115213c4aa380ce86ab21e41aa92111171601e35c86bb111d4efe30e83ed0a524efac02c6270c221942c01c01d002a5d8c6e2963cb00310bc6ff57ff9ec60af2a99c6fb0dea19c25afcf63057d2d4e5a9953316bd5ff60c181a6ae5b10cc01883ab10865cb41e857fb8e9e1e1c1e84bd18d722f42bfcd1b109855fde1c88c06afeb1bb435484ab895612a401057ed8d465fb2b1ac6211a790ce6b1a8338a78b4f143d557f38c9a11ba78bc7cb1e2d275635b86271d9a0b1c974499b93aa0dd44cd5751aea23eeabf8c0592dc2009c00057bd88c2108a509c029101927f60dd8e64930727f44c18a12aa672dbc29b8b54a6f754cc6c14611885a1842766d4871d9a55a26dad179275e445a553cd6b120e036c49849cd954e28441b889cc95df36b46da85db1b452b865748aef0bb62b825a7cb4f034d36968f48e90969f4dec9164b4b9b4a5ef2292cdeb00563a0223fd34116963932229c7110a4a11fc33d8453012e2d3a120c61f0bfa09041169348a9b31a9c24f84a12bf63b6a74ac3c729b23f92708c69b0d4a173a5a7c4531d2a113222ac07b0c4211520a6c14d03cd28f61d58ce4843f1c543bb821e848309042d349859dfa261451e80d116a1289e35286a30246031a120cee7048216ba4fec9831c21279611282330041260e4fe8a27072227aa499c93313ca034c0688b4e9267260c48480db12655fbe1c6838915e559feb3f8b20afdb031c9f357eb9856177c6135069a12241a42cc908893fb0e241c289fcafd32d9c4ee81cd16595a8eb51940eafcf073c0e48a08afcb32f41b68c56afc7099c1a757e185aa2946168910693370df450a4905920a32c452881c9133526764ce8967039a241aa14c23528515f7e2ff82352af95e161c4884697cb5e145f257dd98025f6e1bc8a0aafaf1a6c34997d6af5702fcbd557d98d365f5e35086a726252f4635d86b517a15f06b0086c717e935ee6838d7a9383181c4e0579b83865e6aa86c6bf2a195cce2fc9732add31074b744e37836e38da68bc01b1a2d5ee631097c0a34318848d04fdd8d9e3f728cdc299233539260528e48af2706ccbc9574183665ee2a84c35b2e8138fe30c8e3e9a53542469456e1804a0162afbc14b2dc146be36795f6a26b11648d74891a26a2242af4c6092bd13e5e36b8f96a40f18649034ee38a3a3b8aa76c19f29d948b60dc922cad8b1804b6257d58ba618f2222c09908895ab602696acaccb0c24b3257d38c364aea9e0c4632781345e0078d169057003c41554f98d6253e27cbc6b51f2d530e30f94c2aa730c1ca9c52078e1a481a4a1c94305094f5604a87aca41f02549ea447d8a2211f2104c045241d066e0de80b703360822a00c699280117a623b86170c7617a2be8c0f901d64f9a482c9050396073c5104905920a)) (q (ReplayFast.packedGroup 6 0x936028804f009a04e4099824d1efd1e563ca81148feb1e5447547d3822a1e543e981c703fa196c08a835300a2013400a800d10c2073c06784e911aa1fd409b810f112a0d4408296c11ed63dc421c85bd0b723de47bb86091bbd1fd646583530fa6196c43081cf019e13a446a848d0d86014402787f508ce102424188f10ffe1f3c3e487290faa135440c85bd0b6a41ea40cc3a50ca91fd646583530fa6196c43081cf019e13a446a848d0d860aec29381c70fea1f248dd87d509a614bca2c88f111e6589445147f589d21ffc46a47d38cb61f4c06784e909f6218446588d50fea225408788688feb1f4c067811509f61fd41a947d386a6155c40c865b0fa60452429c37726111f4e43c835d0a010aee1a982bb06da219a3afc6a7098507f608a875f03fa1e5447741fd822a1e543af81150bf207f402885d12806196c31b808d11d21f4c94d83612ec219020fec85310ae21643af85f909f601442e8862503fa212c1a9886d112a524c479485990a601443af85f92806196c02688010f96216406784fb09e2218446a88cb091a532445f847908220f0497684b5042a032406c832311092166429855710af01443af85f928060d4c1bc83770cb621e408a835d0a0221dc437885584623b6a429c75f06a6206627688e68ebf17e43af83530cb601442e8862510324eec9d6852f27a2218c27284e9119a033c0e7855d2a623bc435d80c9110e5d8c44b481980a2174431288d7237e0e0cb5988de8ebf01442fc85d10c4a0d4c40c83832d661d7cb5e838911111d7e3af8352903301442fc85d10c4a0d4c8dc883f0f3a20cc3c688350f96196c045804f009a46fc4318819073a225c0878f83065e0b241d381cf0272033c3ff84f11199206608a835110f11fd61a888e48fe71adc31392e88fa71a8c34c805111b51e6e1748051009a578a2cfc6830b3d1b2e03d8eec8cb7216408a41e98f9e176c0f445718ae20e9a1d0d31909710aee1bc8352822b045415d835587420d4a08ac11506a613dc1b6889a83db133473641e98afa4c7a08ac353022a239c15d8353074207a427e80ce83d30d4c46782bb009e01340f481ed038e073432d84ef02c60d5406492228cb7013c028834507061e6ca00863710a653e442e872f10c507b60f4879b009e0144a008557119e12b415d81150c6e07b442994f90a0107b60f4855709de21e49ab93870d6654c40f690dd009e416426693ca83d30d4c0f4865b09de21c232dc65b0aae0d4c15d808b010a014402781eb10aa416486391b70656137626e883e8cb707a41a988cf0576071c0e6835509de0e861b6885686ab013c026885d10fe21ac078816283d3155c2568115009e013426291b9091a20d43e584b3019207a40e381630a0107a624691b9106a1f2c25991ed0066032441e87fb098a155c46784ad057604540458085009e01341d0855f06aa3cac39985012472058c0f481851c66037c05480ab1fe2065c82a45f5855e0bba1d0d8072a610d56027804d1f0213347df42bb90f20d4c0458051009e013432d86cb2f1e4e2415d83a1119a17d4446839d06a917d6028804f068a5ac41c185f5118d0e86365804d009e0e8446c82bb27120144bc7835301161f4cba98847073a5ac447685bd2cfa3f1a3e9c051009e0e0c1a2875f2f0a0e3444443a186a61b2c027804d272e36f4ba983a10ebf225c1c288a487430aec027804d0d960e8480b9397300e1b7441a87cb019236f4ba987ff11bd0e8629783a100a2013ca008f3087430134365804f00a25e3c045839d05aa5d4a15dc6cb202e0324027804d00a25e3c32d8131022a0d4c31b808b11960aec0678501039e41641d0852f275a1d7ca7c8895073a0cacba9475f80a2013c2459401096622543e9832b09bb1e7416483a68743013c02688d9241a13743fa938723762254a0788f28577045436584e911aa206410a865b1196405c06483530ffe1f3c3e987f30ebe0aec1d0823911d10e8638888f1282223ac1d096b11b790aee08a865b11961b2c80b80c909d223543ff87cf0fe604c400a800d0202149c40c82150d6218dc38082bb11e2470c99888bf11de4fcc47442bb822a196c46586cb202e032427488d50ffe1f4c3af87c9237604c400a800d0202149c40c8353057606ac1d0838310ea2254b5888eb288223ca43ac3270fcd0e8680b80c9009e0134028978f068a5d4c44a832b074204ea40cc6cb022a0d4c045804f009a38ec44a839711460e14ba942bb8576566a365c131022a022c04281eb10321b2c27488d48d97045432d88191196022c042813103c61b2c06481eb0a4e0d4c028804f10ea043c44a83452d620e0c47588f310f61f443ff487b8c6e2144a20837711e221dc38888a690eb071c434c13b2a9a1d6240cc6cb0192071c1a9881910d21aec36e883d0eba04ec087887186da2272434c08b010a04c46d848198116021409881eb09d21b2c064865b272e2062432c215118e21cc954823f11892066c03888f10322232365c08b010a04c40f58353243613a4365836d11111b2e1a9808b072e01343659751021e0e3461e46cb809e0db4843838d1149196e098808b010a196c27881ea8cb704541a9808d0116013c02690172712139427880fb019e073c82c865b11aa13342a988d88cb7013c06781cf20b201349c48051011a196c36583451faa236426693c88d97) (q (ReplayFast.packedGroup 6 0x1440268f952196035c36b8115002a10142608d4f21a61404ac2830d098a42ec0148755066e339439985dd00121de41104019809e035c0fe865b0116014427480190812498c2b18483015a04dc865824921a102b6028804d1f5a3ed47d984cd11a2177c4694019809e0aec29384f109d2155c06b81fd00a2013405681c7026604dc7d680190a5e1334a2c88d11182234c44f813e80330134028804f015a04dc32d8115002a13c40998f6b001a04147d893b70576149c2ab80d70c6e023400c8fb30aca1c040668faf2f22014402681fd0c6e0aec2938fb30aca1c047d788911f6e3eb42ab846b0f8649e412688bd108610f47d5424d80a201347d681150b6a3ed413b82cd1f4d0336028804d1f5a033423587c30f8249e43db92711c9a4d0435b810f25620d44446424b8bbe1fca066c08500a2013400c800d085610b42178fab254e3da2056c04f057613c42ab80d70cb604541a98051002a0334124824b026a02b486790212b0a42ec014880d00b210ac398873b248a1f1c237824d219a49c435b85df05c218bc97440ad8aae061404680510032159c8999039032a067c8578fff015e0094b70880d0e6210ac2178761015a44b2197c5030841092e028804d1f2a159c7d94249809e13c4274855706a6035c0fe8115099a234446086b70dba20d441987cb0f1a04fc06c887f06a2223cb5f889c827f4c9429c87ed24f237ac1fc8491096903362ab8185011a01440268019224a3eb486581350ace40d48938195033e42b47fe80af004a5b843a1880d0e62448c2158761015b1084281816e809f0144027804d015a3dfc08a8353027e196c00a81cf019e13c409c90132b0a419c01480590e761f1c398924501ae033435b86dd10761ca441a87cb0492092c83b424989e2014402790750812100c241907b20e6177c6f587ff119104fe06b8353019a1adc36e883d0eba20ec3948051009e01340568f7f0cb6022c0429057027607ac93180270aae0f0c83b40cd80a2013c02680ad1efe41d40fe865b01160214124813f20ae20d441e81eb0ace1f2c3ae84e909e241e409d88d1118e131c01380cd1d5e4a941d584b0849307f4028804f009a02b47bf835301ae196c08a8015001a073c09c80cf202613a42789585020a2344463906706a246e435c848d0052224c41992b100b21e343ea8731065e134c3f4838d0a7504fe0fe80d70cb6022c042804f002a00348dc91b711a2224c27284e910be231c0f581051106036480840ad815a07f41a9836d114102b60fe808d009e01340568f870b7a16e47c78f8d0c12190a056c353015a073c09c80cf09e2035c1a986b70dba20ec39482bb030a196c0278015001a04fc12480590e661cec94187790f8e17d42dd875900023fcc08285bd0b720c347fb93090812561c2378ff48eb3016439992832dfd16ee06b83530d6e1b7441d872905760614027906b1fde16f42dc80690b76561c23745f5822a13c412480590e664a0c15d81850cb60d4c02780152b0a0004135806905be4052124c65b022a013c00a8029004a0004ac28fee827f0aec067852709e2035c1a986b70dba20ec39488350f9607f409f85b9049200ac1ba83772f9612e443988c910fa21943cd4249819e0aec293813f0b720164399873b0ef21f1c06784f1022a035c1a986b70dba20ec394865b009e0054164824906ea0ddcbe5821b08de16ecac2826b202916ee836840920dd04fe31b8085009e390416482cf05ae420c83f90a12c8a17d2056c0d706a61adc36e883d0eba20ec394865b01160214027813b027e009c056905d03d6498c2ab909b0787016439d87c7049711bc2ef97ca815b045406b83530d6e1b7441e875d027604fc01382bb030a196c31b808b010a013c0268019001a16f42dd85b9015a092c0f592632826155c1e190a708220164406873308564a0c1fa970706ee01a47fb43c38116196c08a80d70d6e1b7441e875d027e04ec01385bd0b7216ec056824b24c6013c1e18277059242121e1c08b0cb6021406b83530d6e1b7441e875d027e04ec01385bd0b7216ec056824b03d6155c41d872900b21cec3e397cb08dd093604680190845092e06b86d703fa196c046804f20ca418c204840520be416c02c83ab0e7633943e384c50a02155c23781658c8e190a056c0270192035c36e88330576061432d808b010a013c25684f110f207ac1869063080a5bcc02c848b0e661c9491c80ad01c5035e15d81fd0cb604541a9808b010a014402787f50f2a218406b84f109ca21e429580fb019e07ac46a83512976073c44a8165021e1f8c82b905d11ba16e424e96cf20c5035e32d811503fa1fd43ca886101160214028804d0fa6232c06c80d7019a22141a88895049a0f0c0f5824b026a4e72125c051009e013482b8f7b20ba092c2dc90630c061014474905b078a4a921e1c11503fa1fd43ca865b10c21f4c46580d7019a03644428351112a1b14028804f009a13a446a848d021e0f0c83a8f7f07ee4a942c382fb11010f0e08a81fd0fea1e5432d886111961f4c06c888506a2225427488d5021e12342ab80d7019a0934362808b009e092c3ac905d0fba135493187d721361f2c40692a5078647b23acc11503fa1fd43ca865b10c2232c3e980d9110a0d4444a824b021e123406b80cd049a1b141fb85bb0e321ccc02c8351112a04fc3ac97591145) (ReplayFast.packedGroup 6 0x13f44b048e989ba23a41ba892a91d313f4190c3212fc91376368935706021764bb1980306a258f412a84dd068e0d2c8d795aa8b231abc376849d2a725bcc1f483e107b2345c01043218642239c2ef97631dee58f426e944515be0dc48b642078bb209548d786d12e66540c7f0869d0d4a1644b7b864108ba5184103805f050621b420848e7919223961ba836d162d237e075800491bb235c60048c99192300246bc3711565235631291be91a70dfc56f48d186f20df459648c5997647946604321918a29745058a4d14b6177c52c94450da2095450e88d106020d4477b834b138a0a4c190828b03ce24040e790d491a30dbc4ee48c986de2cb2190c5d900ca0c8446448cf84aa1b441809277068d233605a834a9193232408d802091975994b3948c984a2089c1414321846e0c82463ccb906da45b2462c3732fb9230ebee836f285d230643d952a917f129443a48bd83965d9a45dd48f1e8d0e8629683a091732234b7948b7860a149c0ef8e991b6e470cb7e96971cc6516245ac28b109d0cce0878332916718a412447fd80524ed224fc28b0ff908f608790908457130c02784a1093e08f411580209163421c7dd91572082454401395b6915b06cc09648ab8112023c0f148a98a0e11fa453c8a7115210bc2169002915345742199004914f401c8b5843122bd22961639106827f04fc0d648a3af8e4e62450d67b2db9227e043927c913b59dcb6e489b81f65d8a44cc1bb2ac1225eacf8322800b0014bfc4895800a477a449c005287d224600297f489570014255488f800a5fb2104c0050411223600294d8911700144f247a9800a1ea2120c0050481222600297d087df00141f74887800a53fa442c0052411220e00295f8910300147f4487f800a546243ec0051ac521ee002949c90f300149b44877800a4f9a43ac0052bfd21ce002959c90e300149bb486f800a4972409c005102521b6002929c90d70014ac94869800a4a8a433c00525412196002965090c700147734861800a478242fc005233921760028c4090b30014b5c4857800a5b0a429c0052e1920de0028fea90330014a4847f9800a597a3fac0052ce91fce002935e8fc700147c447dd800a51923e9c0052cb51e6e00296528f2b0014a6e475f800a595a238c00508e11d6600295fa8ea300149f4465b800a4d2231bc00525f917d600292fe8b7700143a8454d800a3b0228bc0051dbd059e002816689bb00146e244d3800a37ca248c005239902460028090890b00142424021800a0082239c005236110f620a96108873145c25494cc879f085499443c3867a5b2a1d0c00500f64a249cc8e67271a06b21aac28905ba4d2a1a9c5e103f90aee1e094950abd0936310807b05850926394971b0ca5088630d89c083fb5484a3641fb800a58320f6c02b1f1504feb1081ae822b001407b965c81c7001403d86cb05d614b494481ad287e11cc4aa841b2fa6006cb1040d78e2253ba067c0b502510336b318128815b00ac51e408d87560f3a045c44b27b502162469758809f1d7c191404d81f63b6c35396f28033479c24040158a3a3cea006c6272b0d0016002865b06a9001600284e9001a013c00284f1022a043c00a93910099005606b81fd000a13a400a88350f96013c00c81330ffd0136446835110f9006600c82d503fa0014274835301ae006426e80158dba46e435b88d0800b0064027835301ae07f432d808b010a033c0f581cf000a119c00a84e5009a03242af87f91de220dcbe788c6809b01342af87f9106e1b7c90885b911d900560028353019e073c045865b010a07ac02780d70dae0aec0468501019a3544006804d093a04fa002c353019e073c045865b010a07ac02780d70dae0aec00280cd002a013602693a31f39005606b80cf06a6073c002800d03da013a006c87106a500160068353019e073c045865b010a07ac00c804f01ae0aec0c281fd009a131427280051f3a3e6c2028fa30b72231c1ff87ab2a02381c05480d91106217c4499221065605bc7cc92af1f2100161a980cf039e022c32d808503d6013c09a88cf015a1ddc3bc92450e661394262865b022a005402c800500520fe48149585218502b6027813509ca13141a980cf039e022c32d808503d6006405680e30012000c67240e38032033c045865b010a07ac1a981cf001a13940278135015a045400a80e304425614813840503f616e4817422183f643042dc8405218907ee27284c501ae07f46e883a1118d038e00c885306a502b632d811506a60054814958510a6430a006c353019e073c045865b010a07ac00c804f01ae1b5c15d8115009a005400680ad1f3a04d495590290e6603343bc84e52b0a0414861830d10a502b61a980d7022a01341e084110bb21b7c41e87fb0eba20cc06781cf0116196c04281eb0032013c36b82bb030a02b40a080c9015200cc1108deb0f561ebc3bc91e701c612bc90680d924a21aec13981fb06ee086c7c940e3a4720d4c1ba80e284430234045804d098a13342808fa127265bca056c3ab0782022c32d808503d6013c06b86d70576023401580ad0a020334b79849d19ca04fe2a684cd087102b601583ab00a313146724019809e035c36b82bb0cb60d4c045808500a2013400c80cf03d6073c8658f95026a408405690c900560eac67284c5019b140407d8878815b022c32d808503d6)))) (q (q (ReplayFast.packedGroup 6 0xf8c30b847b0bb252144df83f128725e9c2c584571ef60fbc41b8f7f110614047bc8f7728c1115e30b844f2ae6115c23086f929e53dfe03294429ef701f451b96869ef31404bd3858b0d2e1a7435186ad02465ab4a2141cdadca07240e6899890b3176418088588fbb539c16044918922162c3ee4f778da64864b4c4f6b8a62361a2c9c5932c65114e46986191ed6114a7b8c8d30c3253142294f3b9ee23cec5974f7186ea2a0a55acab506e2300a7b5c62526c93da677b865e9e830de451a4f3b86de300a4e2c37906ee2712788c37912013bc61b98a1c9ddb32b41bc8a4c9dd30db461a4ee786e2300246bc37914811f361b68c5a8e1314d424687090f9a493c064810b271d19f69ab865e8b6720a43ec85b30cf903be07788d69dbf316c1b68cc091af235c1ba836d162e3bdc1bb8a9e91af30041b78b2d1dee235a625cc4b06da32ba74cd6b70cbd03be74c85dd01de0dd4a578ef71d830db41bb8aa09d3317740778c0306de2cbc77b8371156939b61ba8b589cc70de45214df386fe2ad2631ccc906da318a6e2d4970589245e4a68371122d359e9bd8d669b6b128cbdd4b67968a2d9c9f98b3c9b63021cada4d8986f2281264fc537193d358e35188891aa1352e23b8487012131067a0884a987f1e1433a4c33878247b2540c5130dfa1aa23ddca8923362a043dd93d096df26449cf465f8cbe0de41bf837315291f6e65687db19412b2e1bb8a9c8f0b1e14b3580fd8df61bd433d40ed81fa03b252dc553147f06f428c4989a11a04dc7e048d38e22186491348cf8d6a14cc8f945918dfe1be433942078412130a024c0492af103be10380ef1fc2189446785910a9314bc9e8926c8a8b15142a493c08b231764a8186a304aa1374a30963910be0244443805f090e234c14040ef8bb2081c0778fdb119e26ec10385d904aa03bc4678fdb09ba2a242c884830e22486443c45918bb2095426e84fd09061c4443c85170a5e4f443128e1101ae57a4b90967b2495137631d85d081df37cc07784dd119e2cac12a85d91b6a2c9a26ec0ef1be62cdc1a88d6281df37cc0778b6f0b222d544c48d4b09ba0d4477b81e7147e0a4c5658c3303920a2c86a45919be616445b78a5b119e516a52dca5b09ba2d9c5a28fe10c4a30fa5b7ca5b1be616440778b6f1882233c1bc89d898833f846d886251b112dbe6e2859081df51142ec82070da2095407745919be62dbc2c888cf16b92dbe4678b6e8b2337cc7318a5b237220f43fd8591269e233e1a888ce8b23511436884dd16a224d43578c41039e4b0c5b286ed093a164444486a89cc751142ec82070da209541ab88e500ca5da414182e90eb22a226f9c37514b636f46f98c931922325c63f921106fa20d450c88171fc218949e896110a5e599caaa4df39b7a0dd452d8dc5195a32c46409211106a20cc40b943d288a09543688fe11882189485293d12c22327c29796669b8b176412a8db49b7b0c349364db5a42220cc8dd95f52a1930fe9088833237620d440b91bf27a2554c1c4852f189a30fcb0884131dc536c612a9211106646eca228c211fc231043129721237e4f443ed967b071214bc84f8c3098430db46104d63919e2cda52dc6d7095a081c280944504aa1b442ec80ef86ae0194472976905061d6452d80ef05d226ea077c6d124860e6c08e834b02c603bc3af4cf186de2fea52dc3570da21764ba4432183860242103c207064217842ee8cc50bc217741ba96191dee0ddc57348ef87b20082103ca5b11de0c841038b478bc22d1ca11420786a2081a5a3c5e128e127061be8a2291df0c842ee85e111de2704b0c8ef715ce2d1c1bf8a62968f1b5c4778321138258641a883010bc217746ad91b9106a1f2c5a3936d2ec65adc18e980303f6032407b8d27044e4ac424694c91aea12d467884ab083a0f0423c91c71d71270619085e111de241e2ee8db491df0c842f088ef120e27046d88b5a93832d1c2788dbd120e23bc19085e11b62358a483c37d11df0c842f08907148e32642f084dd11dd241e5a383210bc236f44e0890713c63bdc40149078bc2241ca0484f11471270619085e109ba37144e08b329b8b2d1c6e283209ba30dd44b34dc589e217841ba8967281232226dec4fd168f0c842f085dd168e37141be8dbc9b8b0c842ee85e1168e356c5318cc5064217842ee91b9106a1f2c1ba96192ec6032407d87ff1a4d36f6b0c8ef706fe2b9a6dac37519892d1e5a383210bc20df4a248db19dee46ca6b1cb4d1b5e24c2672c53511c5310629586a70ebe0fa47744b47968e0c842f09211106646ec7f08625188232cca868c98988346fc9e88389189e14d461c4b47864217845388a5b8642178426e88f094b352a45a648f191e227961ba89c186da2c72478cc0706de2cca477c37516b5234e0248410918f583c6694321918e13a419040ed81da0082463c8d3197a231c1bc8a5c91a7177c47788c714b20df45b88ef711a523be463832109fa23bc47888f391a22872478c8c7064213f44778375285d23be12a86d106020d441a3834b037e04a405a921a91cb0c24abb48c791ca231c6aa91b9106a1f2cae48b732ec60d44b5b80c90ffe3482463c5df118d23b6a4d8b4691cb0c8447288ed09e2320a476c32111ca13c4475c36d184923a61ba896091cb23a426e88e5165a502464948e589ba2392474c32111d2) (ReplayFast.packedGroup 6 0x20b440d863b073221e4b7d8e4304c65032397c72f299e08e453b472f953a1b5c32f80ef0bb21cbc54586bb0dba20cc3c68835102e1f2c4008a771aea189454f8e11246a1402708c6bb05e2384412391ef0662304e46e8c4f18262a4a672c31d064a03dc3e94a9f8bb21b3cac08a9f0ba2096c6724d75951646fcb5e8a9317ca0e44b208c31180a547cae54ce58bb2308e7ee9755022a0c8a609c391186253245fd4c0b822a1f4c18f4a9f8bb23f74baa8115063d2a76605967915791ef66098c2318924fcc626472f8cbe03bca428a7715161aec36e88351002205c672837706da2a4c54e8aa3153e2aa439787bd1535339632f80ef15161aec36e8835102e2004a428ce515262ac45598ab7157a1cbc3de8aae99cb197c0778a8b0d761b7441a881710020c34a42818518160dc446e8c4f17fe30143de8ce517f51ef62ec86cf2b0235d41e083d707ca4bb43e981150f7935d623d86192ef2104420995372c212a2e6ba837706da2a2a6bacb8306e22a326b7c3d7281929debbd919b14ee29e2627caad06e22fe2618c37117ed225e1818896982f0f1c63e4bc9951a08645d14b798d9e4e0a24fc2f9093d2dae30b8b6384721fe4bcc86a52b212d6635c86bb1791081e1f68206967f31dc1b68c16888b186c22247dd8fba0afa575c63b012108be1178472886b019c20a843495cb08e491247dba37e4e7c3ed838d1a762f5a56dc39917ca1b5c0f3836121b2507cbf44ad79ae614c46ac4ab997460db45c74aa595720db41bb8aa495732ae41b88c06959f32cc1b68c4e95432eb4542c37516112a0e25581791d7129fe2468cea916f0d6c358923501e2489435088b694f71ac4118835b2f0e5f6418e4a0fa42a0ddc7734991abe22e8a441c36d1659173e43b85ce8fe702d4bcb47bb81120bba2c6d4d505010b9e5aa87ff168901861738061050d109e06083488083010402281ae87130a1c19d828082470fb4ba140ef81de0e2421383e70e12115c4c887f301de0e241f384570246109c3848a8488af08e422b4427871203bc21385df07ce1c244c887ba840f14ac2ec861d277e5bd40758206884f048c1c480ef07ce1c24ae34389871203bc2c685df084e3cfc4c88b48884f03bc79f858d0bbe0e2421380ef1862220a2c6c389024603bc2c68f3f169916360778f3f01de048c213838917022d6c2c68a8491072d645be8a830b1b35bc38443898b1a0e242ef8427024603bc4418a0f2fd6177c1b68c84941f3e5c36e88350f960dec89b937d07822b3c384c61f287116361c4842706ea177c07785d913223e5c4b183571d9221343dd861f046a20dc0bb811b2d1e330c1c191e519910e2609180ef0bb21c24441838906f60dbc1ba858d19890e2609188831a6a34b4a3591bf19120e24615488381de24dcbbd470982460dd444187091911220e09184fd12cd1c261ba8123084e4d9c0778cd30bb2571c30f971306ea20dc4b3835700ca046cb468cb319320e0c38448598af6520a213c4e9084d163635b86dd106a1f2c06c9137062a0f0410a85af0c3e2a92213c0ef024626442138239046a163454287f38bbe2a0a2c6c0ef084e08d409189912b8e177c3dd4427824603bc27789910c7a109c2c685df0fe658f42ec89bf0b162c6c5b48b3f16fa18a4234955716c22a0c30f85af106e345c201810313be414a3f9c0ef132217642c685df09de0dd43dd861f0b5e0f044b18c85226e1f4441e921119911eee1bd836f15411636b1e812301de17644df84270b161fcc30f85af106e0f042c68b4d16d62e0442c8b630f76518a42ccd1728f1163607787f30c3e20dc2ec85af0782048c4df84270b1613bc4c8836f06ea0df442c858d0d6e1b7441a87cb19124f4c65348599a2e283a3f9c1232b89109e07785d9137e264435697130b560fac1ed963d0fe6109c2ef885906f62da458d8b3f16c2555c5be4859ad6a2b6c5758ad72aae2b92213c0ef0d5a17642d486f10b560fac1ed93fd0cb609444df87f3084e58f4091971309de264431e858d225e571c3ddcb41163610545b1458d96f2349c6d58d75293e26ba18ac6dd106a1f2c3c5947d0629154696a8d4f0b55129e05d8d4e88af1764076c5ab1fce162c2c680ec824717640918fdb01de3cfc07786170bb2048c418848301ae220c22b86ad0e225a8423087931e3626ea22bc2ed0c2e20dc36894cf0bd2095413584570121081e2ec96950d5a169c351869d0d2e081a22bc11f06950f8e25893d3140e582a091c0ef0c2e1764a978837001e048c1f3847308ae03acb79412381de185c2ec952f02460ba411a8297057d05de0328357050d048e36b81770a021b5c07783e30c2e20dc22b85d90f7605dc4418351094e048c00e800f1a2e2164201946114f6032406381730aa24a7c044963129e602047b34a7ba3365dec9368a7f245229ea42cc1230da655f4b4c8271281a11dc9fd94608f7717644418617106e048c79184a707364864b1c417788ae03bc30b88370bb2220c032835710b2046c072816309de07646a5924312925a3c063867502ee18943dd445798621b5c07783e30c2e17647bb8445a8520ba411a82c5088a115a7bbc0ef13763cfe11c963c962b2c541c48b2a986303bc4c8c5d92a09233e2ad88cf16a614d41b78c3088af1eb404b968687e31b7441a87cb097250b21f7d21127a220d479f899087c7)) (q (ReplayFast.packedGroup 6 0x4640248fdb2a1205e4bc38f63052e006c42f88ae8c1b34ec6b345918c360ba411882c52f0e1ac47b197d90ba20c8c3b186612f610fbe8aa915322ae42c43a1900082331374024861b01de1b5c2ec82e902ea0464038924c82eb0ba430d8937046a048208cc4dd0bb20ba408c86750c4a05d4105c3e304162df42ee8b7682eb137417485d9023219d4312861b0cf61be402481791fb603bc36b863b0122277411283ef02ea12ac28c966d08460ed40db801d281a0194ade43ef842a03bc2c88b1b07de1ad490891bf27a220cc58a91bb0a662e2c594459181de085493686b524220dbc9e88835106620048dd87bd171659ba1f7cb6516a22d0ca468b768233046410583ef0bba10a6a578b2e87df220c58b420b84161774173c36f245d082e1b7837518010486b858dbf057d046623b8049023202446da80ef09ba0e6423b8425002e176436b861b05d201244ee821502321b3c11281791fb60a5c16083ef0c4a198410584290241082e233852f04164f4417344298bb21a3cac4842882431c049c2819d038a0484010830b117d10a677983f185963c3a1f7c0ef0d9e119c2ec94c70d4621dc09084e30a5e082c35a82e78d762a82105c6dd23e620d440087bd06de2d9c58d411988ee024407784dd17a2176436b861b05d201244ee82151fb6119c08c8521087205d429781b70352032436e883510021f2c8f987bd06de0b9a08cc40b09ba01242ec86d701de186c17489dd044a0a5c1608477084a10a43308fdb17a21b7441e87fb0732005c2a5846702f2082c142836107de1c040ce9647023221dc2e9820d119e49b21f7c5d907cb1a2c34785d28417137402485d90dae03bc30d82e913ba089414b82c108ee10a42338fdb04b6140431280ef0732109400b854b10320fc4b23811907ca1bf40d2820b091616445f2926d17a21b7441e87fb106646ec5b788cf17160fbc1e38c728b2342c48a98fbb22ae43648208507263910a623b85d91fb60ba42c8954f284a152c07783990dae096c280881907ca0fc60dc819902c50f960d481492c8d05e603a8fec8093012426e85d905d6186c031941b04622fb2024c04901de05e426e861b0bb211dc174951d2a5219d437c844d0c760f5c1f283f105d21764bc38231110236fc13f835b2b3e0a5a1f8c4770bb2137417486750c7618942228428809313742ec817908ee186c07786d705d23f6c22288d10cf619d433780650df2189431d846308c2095c306956d281a5c2c27783c100920fd41db82150dba144c1f8934f106a20cc1f78801237650b49aa87da82f3176426e844502f11636174861b0b1a5e1a222c9372f7211120bcc4dd02f22a74bc38231112e0a5a54ec17911a211ec26e82e90bb219d43128fdb269e040c07786d706c2079c8df93d113061da4297837d162a0de4a1980d32c8127765af970a8b1b36fc118858c91a31374174861b11a21ac4bc382312fb2371419148d18bb2137436b82e90c3603bc1b094d7042a4d3c35a9211106a2004a16899b13c24fcc51988d1062a27723eec375169105e626e817905d2186c33782970fb910a69a783e3953a46fa0bcc4ef0122019454185d909ba186c174951d08f619d431286f901de2f443068fdb02f21b7441a88330f9646ec214844d07824d3c1f18b6e950711ec6b7417989ba547417485d908f619d45ac80790c3601945f682250c4a1be430696e90956222c54181792f5e14bc9e8934e97db2d7c1404b5985d2186c926466f80220894b5d40e7848208fc33780e706452cfeb428bec96232c9c56ec36d16212ad67608ab4922f0db464149158d6e2d6246ac5d911a9137626e865f0c2e17645b18a7691ab08e43fc484795ba14cc6a4466f8d4a0c0c182865b1e65137626e88d5108e13c4337484789ba211c46acedf0bba318a423c65f0cde120c38884dd0bb22a7446a9211237e211c41a883f0c4a14bc3e5879d0cea4d6416e81c709d20e9c62788dd0bba2cfca648c9491ab2a742ec88d511a519be33780ef09ba55b41cc8a9d122e245490891bf106620f43c687fb1c86119c62588dd25ee16dc31996bf18a9312e26e85dd1896157c0e78ab49c87283c2ec91bf0c4a19d416e9211107e1e7442384dd0bba312c72181c7074e2ad2721c2931d9215647214ec985260b7486b83a72e11390e89f90e9039e5c2248bc0ef1515245648b85dd12960dc448a466f8cbe03bc53b9225046e13744fb85d900ca0d6c3978c0b01023b4454e8399030a04c47dd91390cde40026f9c35b00ca03c42779692981711ec1eb8410953b03bc5f285dd2d0927de9bc95e8938f27dc4e38377143d27de1bc8df28eb32e941bc89f689bb13742788a9d01de137432f8a7701f613945e886dd106646ec60585d9111a3544b7983e907b21e54a7a87590c4a345c8df93d117162a4caaa8e1186e22ffa6bac0fb0be20c7c609c3e907b21f4a605c65f09ba0f8453b88b981f622e255ed669157920b631d85168e5f339411b8227181510e66a58175087259b22f4cdb509461144aa144dd8cbe1cbc29387110906176426e86ad0c2e17a4a678f5501ae21e412c8e430e011376077865f0e5e29dc41684e917a2120c38885d915161b7441a883310021f2c40b91bb153a35d460986250a5e19d443c84dd04c23842609d21d281e304a708c63b2eaa53d418e482d89061c442ec861911a6) (q (ReplayFast.packedGroup 6 0x215427b88c11e7608b4b8997b90e1215ec2c583c10cb6345c4678375174a321465186bb05e6123c99b48cf96922c0c9108b60918324dc53b485581de115c36b83610276176453b8803846a08b449b87090fb7095cac74457827601242ec874310aa115cac887db1549115e42a813b047217643a183230192115c02488d510061aec38483c128ae28e41bc8c8890ab04ec2ec87430bbe2154ac887db156a176409d874304720c8c42a80e92b22221432d88630fb622f61298293042521562ef813b047217643a18323019226fc3d3845701de21544e3870907821d6435d88bd09d210e48dc88350f9647b47a08c84917f0de448148bd8bbe1b7441a883d0f961fec25c8d1912fa336445e8a3490ab24dc32f413b80922154478813b09e213a4077804910aa5f9409d936d154a08c445f88cf175122fe024885501de04ec9b6836d172a31946158c39236e15fc246883510521f2c17895d090ab215445f813b1182542427485e101de2ae42f080ef0d761b74419878d11863154600888318b523062f08a0e827704ec077804911822ea41b68b9491ab0124077936e918303bc2f08ab9027704ec46088d500922a94a8488f091ab01248da48c190aa04ec2f088bf2a12283a45fc5e10cdf2304bee413b827622fc33785dd0092317c2ee88d186da3312337c049117e04ec62b836d0cdd22fe09d916d0bbe1784bc4413b809204ec478813b10ab178447343d980a60a0a146d69d2dee550a09dc0490276215455283d90d765f94567828d117e233e6038ccb193232248db857f091a5d6441a48bf8dae46dc1b68835107a30ac4a88c390f961fec0e791ed2992157c1e0949523d50a36118804901de17643678a9f2b02189414b824d117e301c66591b7106a205c14695ca917f46dc1b68835107a30ac4a88c1b0f961fec90683c70a5e4f4c2f48c4487b303ec44696f307d20f643ca82311549215609d86bb01de178450782310a521b74419878d10aa22fc35d86dd107a1fec419878d106a1f2c4618c01184a252c61a81cf23da157cbb383c108ce4e6460a48c386da0be44b08c9317ca480245fc8bf1a8d21562f086bb0dae03bc09d8a0f0dba20f43fd883b0e5220d43da80490bb21b3c54f958110aa18941188297049a10d41b6894b2b6247aa21ac231049a32ec63a84692816195429782dd0bd24d1421a8ca090ab17847eb452990aa01349a8830307d223ba09dc049027646d435d85e111823bb436e8835107a1f2c3ae87fb141617842ec837919062584a1a80d30abe0504a0384b88277012427288c30a520f848da86bb0bc23bb436e883d0eba233c4808a1d1482043c0e7813b1389233e35d85e10dba20f43ae837906fe258464994351566043c09dc13b019208aa461c0490d761b7441e87fb236a17844618a2b06f231d2461c5e11dda5d9ca5c943491830db477848bf932e32b48d48c4891631e34087920105aa0cd240cc8191be5220e31496bc90af1d0c11c944d06461bc411d85890d5a2de412988c08fb708b442d865b10fd1ef642b801b03f51e9e11c874306b60c72121cda10bba36aa117c0fb009a5bcc121822e8f0b18ccb5e47639666502464c47438d4a0c0c182865b2b2d115e1f384568cdf32f42ee8cc48b9735542ee8d5a8b9317242ef9702847708ec7f1430b8b96177c26e830b0c7724dc4dd45cb8092508c02494708b93298c2ee8a5c8b23032400a400b80161e9c1e9458d81de2f8c2ee8be889633504258454986f227d2185c04906151376a44837d29a110e67318c9487c73744498430b968e230a105cb5706ea324a08cc45d0c81012626e804904160464106c52b01f608ac1f483d904621e5208cc5d901de1374024820d04160ba42c6847b02321cd2105c4dd06160ba42ec86d701de083433a81750c4a082a185c4dd05d20834024861b01de1b5c2ec812109ee0d8420593df0509083602484dd0c365a0407785d905d23f6c106847b09ca14a41f087350cea13dc5e89399082618940f3830b0462013c064839917da014c36e8835107a205c3ae83e3237e295c0a090e7217e16644d543e397ca260c3b49611027a05040e4961a8617083423d84dd05d2176402487350c360f8433a862508264e6407784e517a213dc7ed96810dba20d440b8adb2c222782106c4dd05d20124357861b0bb22d6410682312f0e2fb4bec88551cf1083626e820d05d2176433a8b590c76189430d867b0df21bbc7ed80492d0216c407786d713ba0854119822508e613dc1b084e517a20f8c038809106161e14142840708e60e64b7996d1033e06642a481c486171b5c27b836107320c2c05c80bf018658ac00283c1080e1b74458883517ca200497692b887c713dc27283990b621abc2ec94e71cf20f8c0f380871b620a1409685c90b9658cc7b6876911610f8e27b80ff00420f64002420d89ba17642c885d909ba3f6c36b846705d20124357861b01de0f8c29584e502f2358c4ee8bd1044a11cc6a880eb11160c2c1ec83bf2b2a10e4448852f23e608321f1c0ef09ba121c2ec86d707c6539c5ac43e385d2186c4ee41198cea54a432240498232012426e807b16b1046626e85d90e8619bc08c80490c3603bc17481792f0e19d446a82890c4a55b436e8835102e0f8c76f85dd2b96369a3a1c66f0232137407785d905d208c4bc38dbf08160a02337c4dd0bb2) (ReplayFast.packedGroup 6 0xa1c38dc40b0ce902c603c86d706c201242fc84f10dbe20d440083530a560614446837506de0dec45988e72122586c2bf935b2652548c01a8313042e0ebc05890470e3e1c6c3b38741259e42d40cc80692011223603c86d706c201242fc84f10dbe20f43fd883b0e5220d440b880106a614ac58d8a7711ce15fc9ad93290782085430a88b321222234593810f1241223644683e312465f24494488d821e22345ad48b3ada22272446cb3b2b622d52410c36d123d1f9e1bd8a8c8c2b093430a8e668c7724645488ad123522a8a1a9c0790dae1f9c2fc850106a63f6c4dd435380f21f9c36b8361020601242fc9047125e18ec36f883510021b5c1b08103208e28cc99483130dbe20ec36b83610206411c4dd9423285a0d4c4cd862111663bf2403ca1d1202073c52647e780f201242fc86d706c213c40f390e300921df436f883306ea0df4aae8a1913d623ec3dac2f311611df63be89d31242072c595477d86f2509c4ed45ef93a6278c44189e687032ddc5808b7311062cb21b3cb4116462bdc4418b4286c7011c6f642a1ada25a9c09540f3a7ea3624502407980f20124079865f156e2b949ab9225141e2a2c10a882081e701e41ad86b1126e08c4a848a7b268648ecb638a030cde46d407986a70d4a0d4c4ba8621061617e403284fd07ae5f6420883bf226a0b0a03cc07900920e0455b843505760a841a88f3f2c7a486c507821501924ca48e288070cfe4c6a150c07907022adc22b80490bf20d9c367958115161aec36c8835102e0614262830d238a4bcc10a877d0bde205c15083628efb08543679581098a0c342d88377141217be3128c22886b226c07d888d15165bcc35d83c125e6283c11c879a870301e432f4367917a283a15dcc4f06ee5df203cc0790bde3bdc49b84570d9e0aec1b38cad174646dc41a883b107a1ed439487fb0bf228e4ac08625052e2a6421a8cbc86cf0aec4a28079030a3bdc118829908ae1b3c262830d009217e451c95810c4a2a84500946d06c716c4400881726b64ca4b0895cb006a0eb40f9821b0eee1df4922838107fa0d9c1b190b90fce4622500c049140207f450a42bb80f217bc118893708ae1b3c024836d0dbe20f43fd82bb1892252c0e785f92b022a8454c8c152ece315a15dc0490dbe20f43fd8835102e20044a280790bde0a6422b84c5061a16c415d935b265217e451c8625141128e636785f92b0208c46114a09806a572cb0881f3075a086c3bb924507fa0b3c1639167225209848a640798462251444b8079153246d24a2c4e508ad23e64a2837906da23e203cca03118624dc337804906a625d4310807914721b7c41d82490c4a50aa2f7c4e908af012422b85ee92bb27ac1bf8a8c8b232abc1bf8a1888af3bdc118893708ae1b5c2c8850091df15fc56d42bb86da01246268a01129e07f47a381cf057630622c8c52900922f4436c88330faa20d4400866f11864d6c1e088cf140a28244a289ff23ea23bc2c8895c93ff2e0c1b989ea928b23ec1b9894491df1b6441997c5039623bc4ff4a0994360dcc5ff4a05a7ea2fea467c37906da28244f48a0511f247d4bf38a070b225f1222bc04908ae17be32f8ab70bde1b44180825506a2486c1a3834b01d256aa2f7c65f15162f4436c883510661f2c3c6804d141e17bc2c482392b2e0f043cd8085119e0dc45fc91ed17f5233e46791ed155d02161bb836d119e47b454d404d97a21b64419878d106a2a2c32f92f3238a15fc1e08215009a2c54042837117f22b6c5fd4085919e2abc0428a94962b197c5e892f30782471410a804d0afe1b64419878d106a2a2c1bb836d119e2a6c56dc48d2d9a575a55bcaad156e0dc46024aad86ee0db455149c9955a0dfc50b47cd8f9a2adc1bf8a208f9b0ddc1bc89c888af1f3422b4a9f86da2e22524c975286e280a50acc7906da3062500cc2906da321a4baca0117ee0dcc50a48c3941a2156602837314411f362f98fda88af292477b8231126e13c422b8079049a1b2c5508a3904ee004400f888108f22a7a22bcbd100921b6441991bb0f9a115c42a88c3286e306c1b68c7a918730ac1b68c8890ab2154a1b8adb06da2e144418c1e90ab215464688c5173521561b68c2f11062e1a3e6c04917a21b64419878d12ea1f34a1b8c5511862f8222bc4572fc91f366988855177d115e5f2845723ca1f324baccff12ea337c60c8fd91769292677b8bd1126e01243378b1709e2280c2fc8fdb236a1b6458a88351076188403c88b314722924a01971c962b50dc58a4b17941a25946678c05192e3f645d34a0d86f20db45064b1594022b6e63e88c5173128061bc836d1401198e16e8662959f0efc34c85d29557094c10945d78d9e1a942eb40798c4208c49a1923b06062a846f6807925752a8614b824c953f0a5cacf8955153b51dc2e84a99852e5e1a52ec04707e9145e28b81a8947308c47b18261176128d652b90ea917b17bc2c4959707b608e43a18323117a0452515cc311555282e5e289ddac820e341b68b86879f0f3c912485590aa25fa4e2c237008e0c924aec6bb191e2ff44ae88ef85f222c246ac3b70821233e5568a99158246a448948c58d761b6441a88170afe554416396f890ab30a468783912f851ef62fc974f0821115e5f288c486170d6c3e987bc82771c4c99c40498092115c4788457061604ec07785d90bbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c027820d00f20d4c1508c7f12b62c9c06c88c106f6082c25c91d7155e15fca9083c1042a185463842a1809e08341a985f900f223041508959124229fc4b042a18dae01241b085010a4e043c8488241825a4a44b6896da841b557402486d91076201424a8241041a557402486d9106a1f2c02782a1047216442a48c848c1f60148f64591aaba233a2a4c7432ba10a8602486d9106a0a846428cb9091a15fcbac8c028543161415085239d9a0b1c12542a180921b6441a8c89091a5d646034241841a557402486d91076201402786d706c20a8423f9091048212564588c948483043c120447f825604b494896e700360074060808f052e5ebc31f860e85431b6441d8805106a205c301840f054231fc64a895b164e326464995210b0a189c9a6949908fe16fa150c6d9107620144198241054212548e2857f042a1ed4313824b0b820b74b9a44959906502459642a18ec63222120c9591242259c24682f32ade258a106d55d00921b6441a804f0c120834497848304820a8411c861723a250ec1e0869d092a16443e591ed139112563588f1a85431824106892f09060904388955d00921b6441a8817009e0a842918585092a31fc649952125e631c41e094210c3238fc22988d304c2206c2309296892b013caae8241092a148e02486d9106a205c6428cb92a424bcc1e08944892b557402486d9106a013c2c2849519061234bac8c00892b012402642a18e22205c79382a12122148c0878c7f192a324ca908585092a31c2291c711102e25644b189612a4216144ab84958c32206c22942418e22013c36b8361009212541208a04892b2484222c37b122109060879091025a5b9cb68808f208e21e4af38522841b013c45740ed8c12111442d8240816317fcabe404f81da013c24a820d13f2013c1068be101622f9c24a92bf2c1222e2106c495009e08342a4820d092a02c402487d489430de41b689e8886b0de41bb89bc841b1284024820d086912862508495009e22ce1ba8379139d128624a804f132229dc02780b1122a012436c8835102e2004994857f26b608541e0861509420dd458144a1809202c448a86d9106a20049ad857f06ea013c058891500921b6441d8729106a205c2508af70c1260145834495809e02c448a80490db220d44008939174a2e9c5ce8ba325c24d6c24a88b309e22e82459c3c1117227ac02491f10a6a2eb224ac6d9106a20045d19329042a4d6c41d8729102e1b5c57a8bc928ba0f045d28615173260145d481218c360ba43048120809f013c24a83e7045e1c2453b45239636248453c8b0b021e0a2c84889db2275125602780b10092148c24a88b3086a148c24a80490162013c53b88b3922a1b6441a880110761b5c106836111661b64419883b100a22c43dacb2f0f6a258a459cc951926275464c84978c121c7a24ac52309e2013c058891500921b644198cbb19862adc2be8c972c3614ac3c680490dae0834459836116364244179950b081e4aa419a8497092a2bb47c04523809e148c4818a77009210d2482c3c11171240e291804f0162245410680490db220ec40288b106da0dd458c48e186ea2b72291caad009e083495f404f809e03b630183e70e1229dc11c80ec809f02c448a8049009e148c467c6d91076201445847cd86f20ddc4e145238f9a013c058891500921b6441d88051162148a45fc37d14311f5648a86d910661f5441a880126b60f0427888ce9163161431a88e08a472784058891500921b6441987d504624d440958523141a2594b0d84f103ce241465890632f8a47d420280c9002a3292291ca4506f2325a027c0b109ba013c4e344d58db220f43ae88330faa043c26a813d07564a92027c0b1122a012436c8833046210e40278a1f12c6148c064832305e222c2291d7c5039613c4657404f809202c448a86d9106a20cc3c68a0908721f544f1804f0a3a148c1bc8902809f08c4400935b0782013c06484f1039a5f1445f4a0994c20de46614a05955e0dec5934a01959a00346aa422f847208ba1aacecd06aa092a4f3c3751259278e4d18d532352314a4edc12b00360a424a2cc771c7e5c24aed4903949e290c48191f5149522de51181cf14a521fe9a8887f0b5a1a947e94807900e5304a1a8cac8f4f180c3d347438c061d0a3cdd357116d12f635c97c0845f1e6c11744a7897a129a497c6091fb5218604488609253028c71b4919803a345a480c3412f5523ee0aa81a1097e040a45ec0af248122362f58c108fc71f8c67244c986ea321c4b296c9192d02c603c88c100f20d4c2fc80b1094201244468a770dae0d842fc84f10a5622cc84889910bf213c436f883d0ff620d440b8801106620ec2bf935b26521c7c1e082150c2a0dd4187955d17422ea45ce8b990e4a1324a05488d80f20d4c2fc80b125c6128636b8361009213c436f883d0ff62c6cab38af515f6247457f81cf25862bf424e84a12de60f041f392f31601128687186df107a1d740c280c9033e06547ef8141201242d408696e12ce205ba058c079118201e453b84a1009201e436b83610dbe20ec41a88010bf202c438f88e68943012403c86d706c20d4c2fc84f10a561284b0d88b32121128602480790dae0d841a986df106a20041ba85f916362c441cc91590ed22f94087935b21220f04b68812b09425bca38fc2e90c364ca4ad682150c4a) (ReplayFast.packedGroup 6 0x12d41944353809e003410684570092245436c88330f1a01341a988350f9630cc38443cda75634c2194c37914890136027800d041a115c02489150db220cc3c6804d06a60ca402489150db220cc3c683770c750ca602486d9065220d21a9c97f0992321a026c04f001a083422b8049122a1b641e6804d06da30da026c04f001a083422b8049122a1b641e6860f106a123402689ad134a15f4bac894e809b013c006820d08ae08c402489150db20f34307835310661e348dd88350f9646a499f810f0dae14040268a6114d24eac536404d80921c84310807b049a34f46df804d0c7a101483d82d721511c860248c552a423062307c049122a1b64419878d12fe132668791a918510f3641a8915190e0ca66618c97197615f4246975918090836024800d0dbe20d458d804f09910136932812a801b083402683cd086a0f343a1800d041a01241948457122a1b6441d804d0c1e188439083790eb227ec2e089f48c1f245436c883b0e5220d440b87cb06f21d644f889fb13da161430743cd809a0f3454547218c061c821e6c3290e860034106804908ae245436c8835102e013411884b5079a09342c8828917c655a45ef43cd922a0c341e686d9106620d41b68762879b245436c883b0e52201441a83cd178d1d8e4778b8e8e87013c026835315151c8611c89be801b08341948457009a013c006837913dd00365de85850092245436c883b0e5220d440b87211782003454784b506aa2eec5d7980525e51c86aee83538dae24bc2804329809a0834194837515f50ca6026820d06520d4c390891d289e23da390cdaf06ea273a1a9c20d009a4b7c36b8361009a08341a982fd0ca30dd4ab243538652123435c8049041a01341a98a770dbe20d440b87cb0c4201eca58859116022f5c06c94472c6916468e2857f25e610e610a83c10c290d4e36f88352be254841ba8af686530834026804f06ea2be217ec603100502161ba8926809b0bf410691b710761ca441a88171002013c024832908ae02141a9804d08721f348db88350f961c243a183c12b823cda21cc457061a46dc41d8729100a20d435d80490b22194421c8379148e00344e146518c420de45238a431482170631382488b2301241e688d6809b0124027820d236e20d4400881710761ca417e832908ae02141a9804d096a15261bb836d153512d611c860308a7187c25a404d861a46dc41d87290092114c0268d551aa60d54500404da36e20d440b86bb009247142bf92f3042a0f0430a804c88a746dc41d8729100a20d435d8049079a35544418d58879b205c8e2857f25e654841e68ce119ba00347668627269a07cc2df8e4d0717086c3bf87b086a734446868585001a3b341258ac105120b741188bb12e72335c30f980526b6342a042c32905fa08340278c21010a0d4c076865e86a70ca4027820d05fa308404291b7106a012436b835311ae182440b857f0a0224bc229435386f22904a908a28810b182410691b710661e3441a87cb009e0d4c0768495078202121a9c04f041a0bf47748609236e20d440b86bb00921b5c97983c106a6186423d852d089a104cb08862511a614021a9c049236e20d4a90836d181d0ca617e88e104190bf610691b710761ca441a88171002013c024832908ae0d4c1c5847f091a46dc41a87cb05fa135611c854885fb46dc41a86bb05fa268c2bf975912990bf618691b7106a1aec024858527525d6417e82fb129646dc41d87290d7601248e292f3078a0f3426a8951001a243a26ac2990e42086a23fc97d130216140068ecd0496244c14482dd04622ec4b9c896d0c3e60149ad897a871746dc41a87cb009218241c584d508fe46dc41a88330d7623bc78844d58c1246dc41988350d76012426a88ef16d6268a26ac48d0c1201249d482f10f6a012424686bb236e20d42c29759106623bc4a544b58e861d8a1c5c36d128d0d4e106838b065201242e084d504720d4c17882fd05f60c8c06484b489ab012410684570b2246dc419878d13c512d6246810f236e20f43ae88350f961aec25a813d005613521a9d1b710661e341a945c180921f522c8c6bb0b2246da23fcc3309290e2e10691b710661e348d4832908ae013c02487d5184d0d4e1c592008653083436b83610fba12343fc8353065223048db88350d760dd4495857f2eb2247a194d1b71076201402488210ca2180c23f909113ce1aec2c2862727520ca42e04651809220848db883b0e520de4458865108ce21e2458c92d19d6268a43cd1b710761ca441a88170b0a00349a695230826243449588f512aa54844914821935e24c417993a886a71b5c1b0820d009e0124087882106a617e484885010a4e0902410d1b706ea20cc3c691a900921f5458c47f98dae0d84106804f0c12140449787f906ea20823fcc049021e4244b6589db22b20b4489d47dd8dae0d84106804f00921f741a985f90a02149c1209091021e1fe23eec20d009e01243ee47f986ea24923eec7dd0fab46dc41d88050d7622c224ac61723a10836aae80490db220d43e5804f041a2e6c49c8b9d092a01e49be8af4892b08345d284950a462ea224ac049041a2e740278b9b091a2e949d482f11272557436c88350f964cfc4f58609092a16445d187b58472185c3b1d5910ff1164641988ef106912561068af505430dbc5c1420daaba012436c8835102e)) (q (ReplayFast.packedGroup 6 0x92440b87290c4260145cc4315886a257217ec6df106a20ec400880506f21d644fa89fb0d6e16141b5838b28210a761268079009a013c02480ed053a1b7c1bc838113e90a7603c80ed00922e945d1838126c10936026804f041b22cca2e8af4809f013454582fd009e01341068079009208c425a824d06da2e3c5c38b91172a07f41aa8b84849b2ea45d286b71d9a0a74144824c85fb0134545804d041a01e402480ed2ada0ff455c429d97362e8ca1b8b98841b0134106822f8ca21f9c57a420d8092013410686df106a1b5c1b0804f05fa205c40080492be215fc9ad93290782085430a837515f23f9457b420d801a01340248af512720834274804917521b7c41d8729106a205c3e58ba109ca2e6c06c84b91e2e0c5425983df0782085434186151731083636b820d17461b5c1b086df106a20ec4008496809b01342298a0d08a6013455683af096a0ebc1188079045e114c026829d00921aec36c8833237620d41e68457286e0fcc365836d05ba31941d984671175115e6cc8d91275636721f9ccfb19e64eac67f43cd9a5a0f34692422f88a601341d78079045e0db41f943af875e114e0268855009a2adc14e804d19961aec2298457096a32ea22bc079198608c402486d9106a20041b583c11172321ca1b8c790d96198c9cc4453809a1b5c1b08b1b08a60bf465d4453809a259402486bb0db220d43c5800d009e321c06c9499286e528c6528c79042a36d42a387a90d950f7e23491dd059a195a14ec04d156e0a7402688c2853b0a7417480490d76013436b820d07be01e411886cb06da0fcc6148c55286e30621f9c8b9078231549b18c5c87bf0a741d7c04d257d0a7602688c3009a0a7403c92b8853b013436b820d19760ba402486bb0db220d44008cc30afa0a7411886cb18f254842cd8905190d0a7636b978102410136026829d0cbd01361d7804d08a61aec14e861f0c065c4c8e886a507823cdc064945714050ebe0268453047221fc1f983df09821e521b3caa71ad6260214ec04d053a114c25a8079075d0a761b3804d08a601e425a8aa5156a3b341258abd053a4cac54a445394ee1b5c1b082fd00990d9e02686170bfe2d8c36b804d14ee08362ff8235126e114c090404d809a0834507432985f22c2a106c04d041a0034262804914ee0c3403c857f0d762ad455286d9238a4bcc153883b100a0e2a106c20d009a197a106c04d041a01e419488dd06ee2b7c3c28ae286530ca4026820d00f21aec02486d9286e20d4400881726b60f041b383af86da0ddc55a878515510d9e515861908f65de420996111d8a2af4319970886a728ac1b68377152d083653b804d86a60134106836d2fb508361b3820d00f20d4c026800d09d20ebc1b68c5706aa314a1d7c367041a01e41a9804d00920ebc6768cef08ae0b1c76643afa36e20f43fd83af074a0db462b97671891115e676824b19dd0ebe35d836d18ae0ecc12584691af90d9e106823100f20d4c02697871b7e0a2417491b7106646ec41a88170c120a041b386250e350d9ea4986130b0a365a106c353009a012410686d706c20ba4304914906ea2ddc16696bc86a701348db883b100a003414c83290d761314024857f286e4714979837906ea0d9c03c83af0702115c310835288af28b41c58a2e875f0d9c1ba86bb25e64714a1b857f236e20d440b8299098a16441fe83af19f2220c67a43afa36e20ec40286bb0f0a340c1c5c0350c4e3b342df81f3071637aa1b3c375236e20d41bc880110761b5c1b08367092e17ba1b3c6d706c20dd435d9437236e20d440b88011076164424b8366809b013447380791972012435d86d9106646ec660863317ca4c02026c3290d7601240268079075e0ff425686bb0db220ec5248621236a2314b0e8248875f013403c8329009208c435d83af07fb0e0436c43af8afe1aec36c9437106a200440b935b0782185463d89d518ed013619486bb00921b5c1b086d9106a20049ad804d075e12b408185f9208e517c257892125ca274a1d7c049075d013602486bb0db220d44009329042a0ca436b83af02421aec36c883b286e13744cd86210b8201321d7c6bb0db220d44009329042a4d6c1e08817286e15fc30a8b2306de2fda194c04f0576013c5018049065201e402783af11d6012403c91b70d760e0441a88170b22003427483fc87030e0441d43fd86da1aec979857f236e20f43fd883b0e5220d440b880108fe0ff4615980518190ff66938cd92b6234621d7c2310d76320c642857f0db220d441d8801102e1ca49ad83c10c2a31bc1c0980519110e0611882e92f0e186c30495ad1b7e189438d828086a70d4c4418a6704910d4e538878514c50ca653b8049001a013c19488ed0d761b6441e87fb106a205c400935b06ea2494a16857f0d7616442748b39168a073cbb3855f14b2119c30882e92a250ca635d86d9106a205c40086d706c2320c592857f26b64ca41be83c1042a285c30a8c6f09d21aec36c883510024d6c59282f30afe20a41d79329042a00d410b883d0ff620ec2628c81065216c42fc91670e3e0ff464487ab0f5e2314a0587190f2e126429f43298dae32144ea8121191108361ba8380809f1394006404d93822cca006c04d001a2e4a026c00d065256bc194820d009a012422b8915001a1b6441a87cb009e13545624329841a01340068353192e) (q (ReplayFast.packedGroup 6 0x34af0862100f613dcbe68bbe81eb0134073804f17de2f645d3800d009203d45e584e7177e07f414e8be081eb11a402486b9075d013e073804d009e2ed40068f7f01ce01340278bb508f618645ec800d01ea139c5df804917c205a40788bf31c9e20d440095e100f64e640718ee5078208542cf404f809a039c024800d01ea139c5df81fd17c2013c0b4c04d01ce2c1207ac0e7009a2f2c02680e7001a03d427b8bbe81eb1ae402680e700921b6441a87cb23da0f0407a847b2732578207ac04d01ce2e9c95f804d01ce01245da81fd17c2013c00640ed81da01fcbe940e7801a13f40b480e7009a003407a8a8b047e03c418a40f582d2039c026800d00922a2c07a820d17420de4a8489f2841b083418a8621296619fc1948ab8841b2e6c1bc950913dd05a60b483b301cd05a6073804d00921b7c41a88171002264453b857f26b64ca41e082150c2a0832027c04f1515039e026831502d20fcc0734169809a2e34024804d14ee039c1c586df10761ca436b8b9907be05a45d44315894227fa073c395009a01241ee80e706290f761ee837913da27d40fe89ee87bb2e645d181fd1735039e07a80e6872b0134545800d2a12039e073804d07170dd41b68af281cf0134006804917322e8c0fe84f7173501360268ab7009a039c461429d86ea2b9458d40e7801a5424073804d257d039e00684ef01cd04864008f4702421672073c04d192e039c1248cb081cf01340738ccb0d76012436c883b0e520f7c63c862100f65f341c58c8681cf003427e804d001a0e542738c870c361aec0248cb10db220d440080e718f201ec14e8ee519761a0c2478ca51b6a151c2dd86cb042a1672073c6bb009a1b5c024800d072a139c64394371976039c0b44395809a003464b84fd009a01246588ccf0d761b6441991bb072a4ab21e6c0f1047d0f160328a82847f08fc3108323078a1a941ee43c5847e0c8c44086a51cb50ca636d8835102e200417e41218782048217ec57f25e610e499440f385fa0db4565404f81e20ca2026c04d09de0032026c00d009e0e2c02687a7009219bc35d86db106620d450188ef01e50136027800d15ca0034026804f0716542435d80490db620cc41a82bb141e23bc2a44175ac220b4c76241698bfa05d2027c00d09fa05a402783b3af7229da0b4ca77009e0ecc1c586bb009a012436d88350f961c241e08375078a47b45aa8b3b02d22d6a1e2cb45167205a45a643b3809e17f436b817514ed05a623483ae809f09241c5804d00920034098804f076650bc35d857f25e6471401a86bb0db620d43e5883306f250b40b489d8809f239c1c586bb009a012436d8835001a04c40c283751622471410a92f3006a0f0440b857f106646ec3e58a770c2a013ca9e8b5102d312341e287ff02d21c921d9c37500990ebea2883b2809b0134124c4fd001903d600680f506b64d0a026c04d04921e9c006404d84920134006804901e613dc33786bb0db620d441988ef14050926026800d009210d412483af079a52141fe8b330a462cba1fec2f3285a13741be845727510f3635d86db107a1fec41a87cb133626eca16861f079a274c5958b2716661ffc0c89766879b180c1fe43af801a013421a824907ce1c244dd42498d76012436d88350f9620ec27b83af14ee114c59683cd166618843158248886b0134006804908fe17f427b86bb0db220d430b83fd164e2c9439583c12fbe26ea1fec6bb05e610d41fe88be88ff013435d804907161b6441a83af2832114e22994f0875f1f2c479857f075e0bcc1be8829285a115e2468a1888a720041899328886b0df450b43fd8f9612348f688591051048610a8120809b003427e804c85fb3844558404d809a0e2c17e83f395ca0032194c23f10b63cdc35283030cb616b217ec04914ee0ca417e8cf1164d0bf630f86bb0db220d43e591ed091a0f0499e83f3091a2cbc17e93a887e7187c99e82f306de4ea460143cf8c3e20da026c38b009a012435d86d9106a32046488cad091a15fcbac8bfe809b1aec1c5804d00921b644198835079e29dc50782bb11de2fec1b88aae879f1b6441a88170b2201ec3108c8319261234a5843af964a1ffc593404d80920e2c0c2800d009a0c341d78c831926238c29a8cc0875f1aec36c883510020f3a026c04911ce1aec36c88350f962004994804d06260dbc1d78bf8879b013459643af8db220d43e594370ffe31c21c5c4f700190e06b1f837906ea23d21aac37516890ca6bc58b2485fb0bcc19442ebab32005a14ec47b294107260e488b6849b517caf38958849703e4075886281db186c17597d7057d013e5a29437167901365938b2329922c92006c04d001a2e9c4fc804d001a03b45d3804f00f22f9c12584b52bbd092e35b8bef00921b7c41d8729106a20045f0941106d608541e088b9177e50dc5da95df0243228c36540ed809a00345d386d70496577c11a893701da0482125c04d001a2e9c5f095df009a00345d389f905d201340068049009e01e41188be70d961adc5da943726c624145df404f809a2c14006c04d001a013c18a400d8092013414e824d00f208c4006861f05fa013c3ac837913f63b34a72824a85fb2e945d494870c4e3b3441d82890e524d1c15f400d809a0a741268079009e0034024830d0532131417e8ba3174a2ea42bf86b7290e189c97988351076) (ReplayFast.packedGroup 6 0x59241df8501080e1014b55828c8673076403083390c1235d428084a50716101c1df84950d4a0ee618e85e9063d0e2e0308d750a0212941cc81d9002e0ce4304843d003a007c1ca823908ee0ee4006937927de10e42f4831f0d360e2c271976b2ea5198e06484e688731ac4b2c8319087111dea0684770c8910f619c8013003a0e640ec801700c21ac42c785f3001a4fbc6ba8501094a427443a88570782101c1c581210b7e10f418c9751210e10e621c8127113e2d3a21ec6250d620c9414380c92c8a12e429087cf156e0d4c56c880908790ce619c863c891f190c3dd8942867300740308d750a021294367828c83b3018419c95090e5e0ed4009846100ca123c9ff8609281a3d3472484871be60a140ec8d68891f0194a8485f908223d3440c433986720184397801f052e5e1c247923a8673018439783b50be20ce418e8657863e08e42f4c0c9042a139e50782bb156e57cc1a94391872230f226ac013003e224421243398d36018439783b50be2004c19c93e109ce135420584091e9a24a472482870632069a273c4610a02154c90b969c89ab0ce49f080610e5e0ed4247940d00c65a5cacc85211b6a556a247c46126d618f434d85f92ac50ce634d80610e5e0ed42f8846126d60ce428092170c1618f434d956287234d741c88d1517f50ce634d806108c217a421240e78d820ce407343f39a6a34ac698430b89ce1352073c7070e0a54ecb1b853329262f6a030c0e709fe0182161c3f3050d018603084fd01cd086e630836d198d05fe8008fbb21ea45448a9802f1d6503b6b9e82be80c3197c0738a7b01ce123c32f8061061648ec18186a50d421a9c118871323aa0f5c3108297058611041df406181ce197c118923b06060a641cc848f02620c3402680ed27de01940308b4b0c7a44147e7802900b61ccc3bc821b261207cc8908dbf2281018607383990cbe08c4026923b0606123c07693ef00ca13bc2fc92d100c20a0cbeb973b05861bfc2e3969d2dee35a40bf84a114d61aec4ba84152319183e48b8c248b7f0134af745bb934234ca2b6d52d19ee1b145db448f846e4c1a1cac25705050ca661d837115a504869778ac681cf23e4073832909f6197c118812126860e5401f963500be0ebc91d86a7073201349f784e92da25d4c45585730ace15b472f8515084216fa22bd1430592442a227c82b0255090e1218aee862b26d44a989b712364a2c4dc429d8bb626da073d26b01cd08362ff894281cf0ca4192831d112e04841ca86a5007e017c32f8fed01ce0a0c12b860f2b420a1c16e85012e2e10443128467041a4fbc2dd829d103e1b0418a420d8732083432b844f03ce470451a420d83ce260c5f2820d089f17848da40e78c160ca41ca805f03ce039c47c83992ea603d602693ee81cf23e4358831d0d361a9c1928329072a00fc090865f0d42115c16e810b0c1610247f687130d4a56842fc85d907320bc40648663089e468434180f501ce280c3378975078e11a48be444f86520c94064831d0d4a0484ad083950cbe00fc7f685d90bf2182c358869b0d4e1a8441c845705ba198c04786432c86042c204839905e2079c33f844f08261a0c2dd85490d82297c50186bb091e4c9478087c924ce361235dca0719511a0e39383148caf0e640f386568cff01345a580f5232e43b42ac91928cc71c4c4c18be527de2cfc505956d2baa50dc41a883b0f961ca4bb28663234225d2331c66328f60dcc3168c468cc70de46534657900e4362194d26b063a0c9427884f509ca12fcb68865f06521824328c2e92f0e3d8c13f432983ce0e64350871323aa01349f783290cae5d4c8ac8e790ca23d8c13182bc8ca301342cf863d0ca1195e4db899f131a26e4b9b84bd297d0ca62079753065119461e686511b5a361429a8d5c8ca336b46c28beb14ca5a8c663463b809a273221cc1b3087118ae9f78b4b22b5184e4b4836d12a5183e91d83030462013c14b975c871701341c545ff810e0bba2f7c1cd12c5171e2fc97548487090c2ef85e11b2d17069608d7289bb137411f45bf914e30741b98a308b7729cc1b98c6c8b3f1a9434d88da8b3736cc6828d372be6368a07acd8b1a3633a46c080f51b0916462038405050915265fa8bc317a63c045ed454780c60a1229fd5710a29148e43d86cf051a3f72073cd011b3e36a40738d3288e30f5c238841089bb137427385db1a762b5a273c8471aee14c46af44dd89aa176c6b344d5908e361a264c6cf0ba25bdc27144a19a0e363c6bd85311ac912661b88ae8892f1174986447f8d361a9c2714457a6260af2229d751210d10e65dc96a7024d10d6376968a87fb1b3c8d7887710e10fce2e3827c87bb1a641df43cd879a16dc2dc9168879b443c2da911887673f4498443af803a004c08043959bda0c921c5c95306e2246a000c027004a0002124c4cd22d108fe11f824886c71a941df432992120dcc4a9428b85162b1a14eca6f06e631aa124cd4d1b1a14dc56a423faba6342456a420da1c6064c8044169a2d244642dc917882430d8c19240f58bb6039e2be8e94809f1b241ae954a809b039c02696a5001b09240268a8b009e039c02680f5176a00341e68168809f01340738bd9001a08345e584e7177e03d45da804f17de2f8454580490c421b7ca59883510761a0c3948120841b01340738bd900921ae436c80f5176a)))) (q (q (ReplayFast.packedGroup 6 0x182424186b10d4236dc074852702c6516407885410a8602444438063050d058e0ed81e115d6171a078c52728b215544bc93528027004c00180610732003431e84fb0c55013e84390b1015e0fba009c0610e5e004c91d8061063a17e407880170006013c91f8ed5089e00349f78ed107321ac40b1825d08ad07661b88377181105fe4da8953135226e445a891a82c7149c655828501e60c54ba981db0aea11c4b0340f3acd6046446a40f184b2039e2e8969f05dd004e001801700c2149c00980f103be06a4948806502c5004e030872f01ce4d0c00985f9060a1a9c00180610a4e5d54b4e96f728ee589c028818307ae55ea073c5f92eaa51dc02880610006013c18c8305002e04ac203800d27de0e642d886132ea6067c0bf404f8e1e013a00bc4e9000701843978003054e005c1188650802f000c15380f300c2005c6ba830b01cd03ce1ed849481cf018400b82a70006007c14a833901ce0034af480f307ae49f40ec83992282403c1528aba81e7018400b8003054e00346ba95ef07320ce400f829501ce03cc23d8c0b0cea09b4131823f077e43f424c828a81e70e64af781d923064504079822281cf35d47ee85c701cd0ce60308017000600346ba93ef2d8a0c2e90392170d360ee2153c609000507660ec8ab48517593463641d9956e18cc9784121ac624c3a001c0170006018400f820d024207641cc801d22b5088e697828b185908761f9946b283907660308003001a4fbcb62801f041a04840ec420d84622a820eccbe5167e2a4c55282a7156d0486001801700c2163c2fc83d7043a0e2c09040f3878e0d4a00ecaa5156e189c55a4003803e03cc111830b06c6007400f82230cb603cc03080170616076427683b71aea000c27f8407072a083410a83390cc60c7a19cc69b06321bacbd6958b0672060c7b385131b6249f20ecc01d003e196c006839927de2d2c8cc81d906c708c43ed41d9a5ea0764af7430b803a007c111865b00c235d400b85c724760ee2111c0610006014418e923b1aea195a10ec58f07ba1732079c061001a005c1cc860b0bf218aa028c6a706c5000e030800d0752007c00b8399061a0ef41da85f100a25b141c5860b09da0eec20580f3053248ec118934305e203241858257047e0ff48ad83c5089a08740018222889b1ddc3c092450f324a642f3864923090ff61df83c50b320b5c88d43bfa3061664882423fa3320b5c88f40f3876a005c1de80510716182c1dd96972d8a188c00e84ed00c601842f880130d62102c11f86ed0a42107c07986e126e20efc18c81af112655ea1dfc39900a25b1400f829500c20ed42f88017077a0e2c30584ed0d6200741dd840b047e1bb431180f30dc24dc417883bf2d2e283c1fe918322f6402c8be9181227a43ec32485b505462b9a1fec01f07320ff412b827e87fb098c8ac8599220a0f1616b90f0877f2f945058b3f072215f424686c30eea1f44a6483528777104422c930d128503ce376938a80a301841da85f1077a104c006801f002e0e6435893ef2b4201440908b4b01e6460c8cc82311b2a090c88292330b32366a090c3b50be20ef40904051876a0ef403080172b4200349f785f108260ea400f83990d6217e45a5918b230603cc1189509220a00d4207850100a23f3a079c00d27de2d2c38b871307320a5497a862322821c04578852101e62adc3f28ad886172f945058b3f072215f424686c326661ffa11fc54b07325a5c1dd80c9077e08fc26e9187231e45fc8cb900d0b6a19242198cf4847f152c8cc9195061618bc11f43bf97ca282c59f857d077e176c55243bf9d2a0d4a1ddd7ad027d0e2e2fb9474865333441b68c6a83b3176c55a41218b8e5c5c073d23f0a01005e1cc806103b2039c00b81210c32206c33083292ef10486030872f00c2076407381210c7a17dc364804f0dee0f5c31e852d089a1cbc22e858f2ac50486073863d024201840ec832987ae1cba090c06102420efc91f412180c217c4397858f213a1402073c1d900c251dc07395410d2a485a073c0610e5e0764a3b83c500c20764397800d076a17c420e801f052e51dcbc383bb002600742308413073211ec304940d0a02039c064832504ba0ff432240e78c4a2b643228549235e091c12e831d05e204840738509021614bc23f40e7a7de0e640738af12271076603083292d8a076490b869b24760c7418f8215019203ec27341d9865213fc19496c50732076400b80611aea182c1c589c507ea1bcc1db84a5046212e4203848e897308c435886c90ea20c64320969f2d3a5bdcb18927d2c4e5ff2252c3290c1613b4b6280611aea07641cc838b0de604ac4e283f5076e007c1e08625064a03242038395050e16c416e86412dee58c4b1384a52ea6261c7e5918d230e5e5488044a58ed2282c1c888d9097208fc3e787c90f961ca48dd87f70caa12941c285590979129635f84a4897b0e441c2855f0aba14c4673823e894b4a1c5c58c9f0e090e166288cb7070a2f721c5c60b077e0c7418f823701d212941c586992faa097408c8410894b21dc31e44778112190a19cd6312c424c3cb13432980c20ce491f86a52a1207640068ae50d4e0bc427b84ef0b7e048419484bd091a0e2c1e093370afe2ada21ec5b91b2910e62c78ace877f1a9c352838b877e1cba19cc1d900c21cbc00e8339247608c4353869b0d4a) (ReplayFast.packedGroup 6 0x3da400140d786a2004a045d01b1ee501e603c8ef7009901e603c8f3f009901e603c804d01161b4c07981150602035c358865f2ec603a418e81fb0c32182423d83d72ef256fc37793728117013406b8e9901e6045430c860908f604fc388808b1ee25a8440d84610f2504fe09f88ae822b013406b8e99009a045410a86632ec504fe33e804c827b4abc90c8514822b58f402640f380f2013418080d7063a0854077946d10022a9450794111569039e5f185df17bd035e1a8804c8117182406b401380060d74026800d011608e4009943b0d3a039a045c01301e624bc001835d011503ce009800306ba01349f781d9001a5e1c1448f6301e60db45cb8c5918da1b044278625051617cc2e840f38026000c1ae804d001a5e1c7b18289046207641ad861327de32fc5d58cd5181232d436082f906e6213c1998a250c4a18cc64d8179198e175c2f986cf064603a42e74051870a5db4bc14013809a004c001835d27de014431e8b4b0e2e022c073c2390c0626fc358861f096a1c24b8983eb0d461a5c98980ec80a3004c001835d009a24dc006401380060d74026832900060d7402693ef0732004c5a5863d061a022c14c8231220a0144121811480a3004c026800306ba2d2c1cc93ef0c7a022c118910505320c3407380f300a2176c08ad19904d209ec8908fcf00520ecc02c4051809a0142079c04d06da3162073c35d199a331c65f86bd0bb6213c8cc8277058e452a045c04d001901461b68c60802f234462f401380060d74026813d00060d7400b85f90116004c118852901e604fc0b1804d27de580402886a705e21a6c352859f2eaa558c12386252d3a5a7c6b4847508c61c1c3de9627109621341e087cb102e1e440ec96110662338c8f68bc280a3005c001835d2c0217e40458013046214a4079813f02c6149c02693ef0646032407b887300a207640738aab022a12ac97d817f083e1ea415e807101210146b00804d27de0ca40b181d923ca18a442587cb102e584467187ff00a10766666836d18cd05feb1385190a8206643d4934482c7013462c836d197d04fe2fc820d08f225541298a9c81e7000c1ae808b002608c41ad8529002e1402073c2891ec657d4427408b80060d740268222802f004c11885f90d9e5604045832301ce005a045c6cf0bf2000c1ad8162802f004c11884e50bf2000c1ad83af002e09841338f632ffe2ec401f83f529b6104200bc0030d9e0d6c2e985d10d465a7441c84c880270134001835d06b61ac42df801704e20e649f78295195605fc045801301e613c445c852b0e260f84b0340f386ba0d6c13896011956085402685f90d62140415280f30c4a1c1c425884d10021e4420883c10b424bb43428bf124023582079c25b2855022e0bf800306ba01349f7801704e20e64655825b046e0c6c2fc835b09ca46bc2e8969d2d3e13a438981eb0116104422e8489103611249ed408b87ea022c40d401780060d7402685f906b60e649f7817f002e094c1308267051a03cc191813f047e140209fc323060a1a9c65586b10a4e0a94baa84112d3a5a7c6b496f72c4e04fc021927d08e21f4a079c04d27de0e6465581850d620c5c07d81152da2140407985570a4e0a9420883d70c461c042ba81d903c20ca4327864922950a962b584790c450a362fc800306b61b3c073832302c71a9c182828d2ea9039e001835b01ee03a42918114802f000c1ae829502fe01349f785bf0bf20d6c2cf832301ce032407b80e910e60a040b18053080e004cb0085d10c4a0a4c3838213002e04542098438852b013409ecc6d06da335200bc84b109a205c3ad9611002e04f20bfc00306ba18ea009c01302fe58044dc423f982622e2111c22306da0dcc512422394220de460441e1a1fe3f2484a87fd21d107667e690eb22061ff484b41638bf2217a078d67703510186129828080a3322c1b68c2c802f2fc40878d60802726d44db8629137100360ec8aba8007018400186b100260034388839902c6005c8e18695242e4fbc655826d2841005e0b182390462000c03080130f36005c2278399001a13ec6ba860927de03c40f0831f0e5e184c229825d07324fbc229840700a2104c111914f1b2a57bc15d84af078e15f467e8c1d157e2edc2b6849e84474124819904b087a41420f0c0130c12058c11b823101e2005c00184fb0daa08e40308d750d6200349f78483044e08541cc80c90632078412e826d106219d437886250e5e166cb00822326e212a444896270af614bc385884b100216fc2ce85a1234e3652111c59b2c024fbc15d952715b212cc3e491bb0e162654b3041e1890632aca06881d2e0903c603080030026003427d93ef0c12058c11c82310f36005c227839901e20c7ca01825d08a6184a078c013000601842938163046e089c18c80f103c206542b384ab0a2907862418609046e089c2939459095615042a18887012230fc2a340f180c21ac400180130732058c1188017090603a40788527001a13ec9f7860903c209b4655964529e90786416867481e3149c078945905d63c6a0b1c0610006149c35880130e220c9418e86a70d421a6c1818db71e36470c9989217002e18240b189f7072a088c0f0823f032a159c28a423f8906149ca2c9353080e144402841e1801a0e649f781e10b7d088e397806083c3101c028842508c2095c1fe823e82c7)) (q (ReplayFast.packedGroup 6 0x11ac3e187c108ee1edc1f74385a2320b34884809d1f52028486380212226021c1c2925f0f861efc94684770fd23a7431c850d02625e3c09c84c508f10e1616691090142431c04e8fa90042444c044862f0c620e1488684770f861fb4235853b0856140c9ba4477810e49e494683ff2f663a742629071026204e423c4165a21e025c884847702ca12ae166911882cb44440498fa90042444c2558165221912ae015961282cb025c8848165114912663278405222d05960219111012e024c0b284990566272c1db44999f521d5487741658042444c04487310e7649143e3927108de16c40b24477812e4424010911309321cc439d92450f8e11dc23597f3075210acbde911889534dacbde93ff0b8a1352252c405221911de0109113012e4424bf9911908de191c1fd85b108ed126604b910901120b1c88384990846007c14b449981263ea421f8498893f373474e4499a556443224acfa9004a0084b92911288ff40c421b911084230544838409fafae143c2e193788043026404f8ffb1f5200841088e9c886f06140c490ab016e4f32108c0a3218e02647fd80a5221210dc1089030886f1ccc94182ab1d410846887802108fe44640529109010e1cc492282cb22160844262979b222a0dcc83882f98292033a108c3f91bd639341d4910d222210dcbde4021813e3ea404c8ffb004a028c86380a52212021c75d8ebd02625e3c09c84752062033c05a84c5221e0164398924505960b1c6f583f92216441c88683a905f208440238020891f04c4bc7813909be1fcc818447f814a0b348844479819e40c223ad0c71f525e3c09c8839206111c67128e230e01012e02f804a818f22ac44987b3018d07260e4899c88cb07342f7404fa62a013a22bc15f03cd08ae29580fb045509268bb8249212511560268932889f14d440a950c889b24fc49d8469128110f628896ae875b0eb421892d92bd601aa21cc45b064110a60ab84278982353a058cf55080602c219dc33b1b7d0ade15b8b74883f1abc280441d965e24b40e78b6887fb000c17543f78dae03bc1b043f3a59601721f7c63508310fa6324846c87cf140c2a543dd80421d7cb0a43258d920c921ebc1cf24ad00060008056878b1a5c35296912d1901e679985fd0b1601e21dfc5db07a10ef671d8d4e835f06bc0d580b72db1073609896e5039a072c65741c9916e072c0e48cb2877701242f9804d04aa55fc351852b1112130c1e0857b27410dae1b5860d1ab10ee60da97a0876f080c00182448223123435e85352a1a0a9cb01884b109a21443e587d90ff61ffc268855d006604441fb97fa876714d4246921287170df452a4385886615dc4214383885a11aa1b9d255248a1334a3493c686d718342e04363ac62190a18fc1af063e06b21aed02b1f3e04d482f435b9af203fc3af88cc86a73e942cc8fbc86a304e48704339861247e2002c40700090a3634c828c864b17ac37543238a664814992431f83625e8215ec6d305790bae1759455163d0c5e21386a8844f089c9cc43158ab6491ca37430d8a5e11445a9430b965a073c49542a587c24e64733846705490c163ff92032a8d0be626d8dd885d70db41b78b3485cf033c45042bd86125a6a07cc0f907d25bca146c6a30d4e232a106d67b041a0a3215dc4b706d50ade5bf85db16f50a9e620950c854b104c7834295856e0a0a146c51d093a14fa145c0450489092e1cd8948848701d4119805f07d203e4025423f80360c1c1289672847339f402e422780f614b49448227035501de2968077289508de1738428844b089411988df111508c696396e0844f02dc6a7421d816a56f20a3c147252606a2109c37d143503b607692ba81cf03bc07341e1926a0df448541d98a4e145a0e2c0031b8106763768a8082ef1afca5f411fa6b6468c6d3411b8dda127443240e5809a039436885890bda5382072c17903f603941f381d881cb07ec38481fb02f21b5c08f817f0e26187c02683eb01ca180cb88822d0426218c95d819d034a0712072c1fb0c3e05e40268603106e05dc1ab80e502365a3c9219430838b289c280417f83f6187c0f094c2823f13c40fd870902f207ec30f817f00921b7c41991bb10761ca441a87cb0c7a149c026800307820fac27486032e22084c43189192a8a100c20385750aca2fb423282dd0f5205cc08f81c5070608720bfc17f02f103b601f80ec84471a8c12596f2843b3e5c10e93d323da12c46a291e51a7d087610e865314b1084e35685a90d3a1c02106c1c1213d07ee0018a7683c3180ca4541d98a5616b412593bc82ff185c3568f1b0d3a50ea0bcc0032835058e0de809081db0a5c076413f8e0206bc0ef871281ef021cad140f38d52084c23940e9810e557a009c6a5111d00360068bcf0d862faa006c6c50d8e3572001c013001a000c18086cf06a209541a39507024a0e6a03cd4cd082100762968454801b000c006835d0d92004c18082552a0e486c05a81492ce5000e00684ed001a0d74b62800301e6004c77b830129fa1b349ab97632f1a03dc0748227027e59cc12f872f29f618f437b8163003a152c8bc84dd22ed003603c800d0025058e29684ab083a3ae4b13963b03325a0c99740d78a62360203ec01100f9000e06b800301e658f4bb18ef71e7e226c2f4400d9dee003209fc6cd0e1e1bac12f9672822b09741a240f381ae) (q (ReplayFast.packedGroup 6 0x24c7d480972212027c88a809d218e0084889855900ba1cdc39d87710f8e075c170925e80df00bc7fd80972212024c7d4809f222a0274863802122261564037876f0ee64a343e382c70e7e441c88b80711e561e0c02b910d21de008c2d282b3076d01c60b2802f1ff6024c7d480972212027486382c7220e083c06680bf010e04c409c847520620c0401f828f00e203fa037c02f1ff6033404b91090126027c88a809d218e0084889855902ca021c0ea81d3074604c4885834108e900be04f9115013a431c01091130ab2022423587c10f8a4a0c3b8808303aa01ac017802521de3ea4136910905be01ba041c0e9206202748638083010e06140c482aa81130084889843301124432074c0212226027c88a809d218e1564016818f03ba443404495ed00d50226041802122260224215842f26ea444204ec165014212da041c503013a03a485580831ff606240c690c72062026c05080ed008a09f2076c1650a06027407490ab01063fec0c690310172027c84f84a88107027c0b286a70a0603a428a851f0dfe427c855809d030a02548638187206202e4041977306320c0c07640e9813a06140b280871cc9027604f8231013a431c04d817108ee3fea04ec1711ff60084889809f222a059404381c70ab2027488580e920e2077488683a90a721fb43f7925b0ee6588c0e9903108525e3a1d4c09f222a133488741dd886657b4335409d813e445401091130ab205c47fd81dd03aa0e8c884809d1f520fbc88741dd813e445401091130ab21dac3b987e90f8e14ec92f87030c8e5a7c88c41718042444c04f911502ca021c04b80952212431c2ac80cd098603a605f890106821314093853902621fbc3b981d2819b0084889809f222a0254863855901265e3c0e9876f251a11fa04fc1650042444c0ee84b1218e05c488684d11f520334795802b0e621ccc39b876125061dc41d490ab013e19ac02a81d31ff6155c04b80e92212140c1d1816f221602bc25e409f877a3fec0b8910d09a2033404f43a982e2443401084d1019a3ea479587310f3e13540b29113010e030c0be941507510ef60b8910d004212c426880cd1f523cac398879f09aa431c0b29113010e06241de90ab2222030c0be850327c913560c28171221a008488984d11f520334719809f1ff5134604e910909934864261c2cb221505c60b884071f5112f64809070877b063c1de44b9a63a42aa0b8c16500a612c4863910f02e2025c25bd109058e12d6beb9106819b12c40ee81650d4a1a6c0438ebb1d7a04c4066978e89630774044930e8753140c9f2911083bb12c488781dd221a024c7fd80310042444c21984c51bd61eac3db9283075112c626281dd221a3ea424cc0ad221d11fe02e8fa883bb13140b2849909be443c838847f080e3ea421b8481218e479c2b38e91215627f40ee968888ff0594258809b08fe431a258c13102ca021c7d48135206202e402384c1020a0c041cb44a9830a000c0834499a216022424c90c70c6e123a24cd10b086e3ea404e848f8596442223fc133206210a600180b9085110de247910e877b10dc81843a981263fec04d90c7278640c4043806b08fe06140c4850305575444855416582ca0084889910f077a3fec155809d0136442486383a9221a10cc018840f222e193c23687c30f8249e43db92831bd611fc26285030aa90ea620382ab877a3fec88781651f5205c41d48089218e18dc88482ab2dc112562628dea85571ccc94182ab1bfd0ea60b283bd1ff600848898433221a02248878171218e18dc2c841719ff63ea401280212226071c1d4848f082e1d043b2876f0f721f0c0c9910d02e211acba6842b085e42acb77911082e30084889855701d2140c23f842f22221444855818903a20db40b8447f810e4f0c035934108fd064e0c98e32877b059404980951f52105c02e80212226059488780931f520254863848f012e4424044873b0f8e0ef4237855705963f54885448f898a137c7179070877b05940498095082e027c88680972212008424c9112813f025c88480931f520084889910f011200ac1de8e8d00ae16c439d87c7013e191c326863f2231027e0109113012e442475d8ebd2ee2444416682c72232027c8834417a18e123c7d443bd8126025c142416582ca08c688780870112008488991150ab2431c2a68ffb082e44441de8087011200848898559218e15347fd80a1221211e404380890042444c2ac90c70a9a3fec04d8fa9046237fa20bc0212226156486380a12212021c044854d1ff6026c7d483b1085e11e4c0087410e7a49e43cf8e4d0a62105a23cc299070b0aa414f90ef1da2441a0b2d115221e05947fd8385218e026c23bc477092a444223bc09b1f5200940109113101a0ef60109113011210ac219955922190e161c2802122260fbc7d4809d22120b1c88384770f861f0493c87b725060ef488883b1085e393496c8417099a42ac281922d20e10ef60109113077a4ec492490ee877b10ac21983bc88ef008488980891d7611ac237873f085610bc3239117095244421f7c3850042444c1d487c308d610ac217843322220ef688683b52f790ea602981c7010e3aec75e9279251a3a74098978f027211d481880b5019e131436984db1bd60fe488683a9098208241de43858042444c88c82cd2212028404e90c71f520e1488883b1085e) (ReplayFast.packedGroup 6 0x494428281ff065a1a2201dc01f218e06cc00481310346443c0108ebb1d7a57dc203840f09d215d48869117025a1c041d580ef013e03a415c964505dd00be8878e4d07fe444499383cc8013002488684051ff6007c863803b036242ac0db9115221e05c40179071099a00f48888009221a3ea409a90310982011c0da910b00da023c0988ebb1d7a025c05d81a105a259142ff82ad220d02ee08083af01765eba0b8c00902db101c886403d885e22a201dc009221a01b4017939520e2007c863813100423aec75e84071f5204d481892f92216078cbd081a10aea1c04168910705620a4a017c02f007a00ec7d4403d8262007c86381b32cf6050c010882e8077007c863802f1ff604c403681b3025a00248868021080a445c077803b222207541e685d1043613eca0b403b885e00ea017c03d003e431c0d98131024e006c97c802e807b13140368009221a3fec00f90c702621b4c15e816d206200b40b881850316445c07781d70bea505c275910f007a5604b94821b222211841e641d783163fec004910d02da05c40c29031005a0af4262801f218e06cc098834d060e00f688b8021221e5ca488887f5007a3ea419b83cd03ab11843d9418b801212920b8c01f218e06cc098802103c505b6004910d026205960018129816a109a084d27f00d501b60048591221900ee01280590e664a0c035880d030a155c0f240099ff600247d4843325561ccc941866b06fe37fa004cffb086600c4036800f007643bc20791170b32042488493b10ef61d040048f7c8213443c2198031003e431c1d5972d07a20f343d08853248a44546f584cd098a01beba0907080db103c88b806f1ff609b4877843300da1e949f183ab221d01b621980310e8219ac1bf806c80df445c0018ffb0866007c86381310042442413f864f00de42ac0d8846d0f824a0c5ea866a80df193c219813108da10cc01887c30f821e94941866b00da06140c68299053e40c48838103076e12b42ca83d4803f04c400f8fa900de41c40999031080e00e4205910f221a444c1d5840f0006445c06690ab015e04a47fd8189086607743358089259a04242ac87450a1244243e397a4825301bc8388131026640c400f8fa90072101c886840b2226443c1d58003019a42ac057840f001603a4084c06f20e204c40999031003e3ea401c8407221a102c889910f0756000c06690ab015e103c88b82dd04da43bc01a93e30f421e9492287610e2a1f0cbbb8deb108607d40fb81f308d61b0c26581cb105205b41b282da8017445c010842b01020a64076826d2606002c8779107078e0f240f9821e81db442413f82b31149002e136930321de441c01a859903e6002a074d10904fe0b1c93a9106819b02dc07f8105030a06642568ffb011310ccb71406f803e3ea4037840f222d01be098806f003e3ea404480b38816444a044d67b098a06e42039715221e443488a8deb0ab249e43e1873f24be11ac8848649085a4464621911080df007c7d48131215601bc8188407221a102c2079113222e443c1d580b3222a022404e40b380420704b2180ef112a027e8879119079a4a64324950e813b02742059113081e030400d8407221a42ac8188187038e3aec75e91150ab207747fd809f22165b2c1a18dd90166442413f82c7220e0acc8fb40b3881e445c0018407221a40c413690ef0b3202cc73c93d92f7e28ca059c40f2de606a437c85270dd6140204fc2cb05a244240419106813b101c88690ab2062061c0e38ebb1d7a4b5c88a840b081e444c88b910f0ab207747fd8037011204a409581bf051a442c16582d12212441c13682af24f64c0c87788850bfe59b4296859928b20daa044c187098a37ac3d587af1c0e1dc45d9836d03a901be00f8fa9026202d400196d900de1394bcb406fa22a02d4098801f1f52000cb6c84e5025613d420784f1222e102c07791130ab22db200fc06f00a6071c20b9115027240c4bc780b50262443c04490ab013a007c03884ad0982427c886802b0756000c07f8d79007e3fec0c483ad2dc610cc888842b239e444a038c0030205007e00181bf030a023c8559115016a071c213910d0056027c09591a5068e59b435986cd003e52d4add85011ff64c8469e83ad0842444200fd0ab222a071c25f81ab095a06fc885910f00a6126426397e100e20eac01581bf2216023c06683fb003e1ccc02c401f840643bc0f7801f0756442c3c38719011a0f4c059842b0b2e16642109305101644440c59108819b1eac3c3808d059610ac9829108813f442c75d8ebd09b613849898a50813b014c0e3910f027240c4bc780b5026204a42628003084e02b4886408980a6071c037813920625e3c05a8131037204247fd979d2cf6136c2629677221e02d4012808922220274213910d1c9a10c475a409d898a1b4c8878ebb1d7a0c741028045092221b40e2910d05324f146f54089acf6136cb3b86d3016a3aec75e937104120c74b3d84c5037202d40108427221a37ac3d592830cd621bc889406f80a6071cbc7806f0111025e16c91188113014c0e3813920625e3c09888410111024e00181048113442c16884b4810f0eacbab83f881070abc1484071a96e0a3a037c341060e00be88582d1052e441a010c08702ca1a6c04e90c7005e3fec0498fa900de06140108131027211d48188301007e0d6a010c02f1ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x2402d8459003e008402280030c0618240838489003610ac1228299262d01e67fd80530032016c22c8055003e0084046801b001e02dc85583d900060a140818093091201e4baf409380123a74399928300aa4434018842b00d606240aa90c6811b007c1ec800327ed016e02a910d0032007c888805b016a00e47d484090292445c0498101007e01140468ffa81270154886801f00b600e47d4802b222200240c280931ff63a742188e128127016c05a8149003e000cadd405b80321024838805b2221023687785992261016e02a910d003200242058fa9221e149488784c5099a016c88a408588b600ac887800900425bac7958e8d0e620f343b0979b221602441c381bd259e42aa02dc019221e0154886840b1f5200ac88b805b0e62491493885b1079a5e6c88582cb1cea442202dcfa90012016a02ac4030031011e0048238807302d401c814501250066887801902aa431c0a4907102ae3ea488984ef001238bc2669115010a011c202808d2156132488480971ff600940c492c906ee015204bc01902ae3ea40aa90c7029241c488984ef1c5e133488a8085008e101404690ab013e1d940048283146e061404b83f2813f3ea4004871c811b445c7d4800908fa06f4888871d00421f0c048846322320fa416982cd085610bc883910926063fea042c019029241c40aa90c72226055c7d48e2f099a4454277800900424434208802b1e560eac74685d90e621ccc92a81931ff602148558199033611f44118b9f292d021671784cb099e02bc728871905f6161c414880b0f1e0b641984019a226007c00480210032431c059910d010a3ea401c840f221e445c00183ab02065b640668185016a42ac838808d222a03ec26285010dae027c269910b2c5e1da207dcda51bd503b600481d303ba1dcc7fd87c7001611aa046c55906e61dac0e94085811a0024059910d1e561cec3e387370ee21cc43b0925500a6431c00f80c900423af40c28e331ff606640d290ab03a6156488a84370fe61404838806d1d225bc404289812ee247fa059d0c7011a02cc0b290708167443c2038fa9001238bc26284cd222a5ed42a58503030a007c00487672de242ac05b81bd2432353cac187692215023600f80708033444c00f8009004202348868047080e3ea488780b30a9e04048ec9115014e41c42668019278d02ce8898fa9221e00240c2819f032a3fec85580251d3a1cc43998761250601ac96d842b22220ed433c87e3084e04a4053907106e605bcb769114811b007c0468fa9081e443c88b80030756040c0c2819f1ff600c4219866b021203a43a088430f4a0efa046c1e7001206140cf8e331ff5021600480211d763af47d4802b00aa0b8488493ed05de0a0c15c86e480db492c7ad403d92e225dc2ee8972803f12b401e91130982443427280850856007c7d484bf081e445c88784f701d2210c1e6800909ea02cc05d873508c237ac046806c81d30eac3d592790f0e1f0c9f190ef04da4424327846c8177021c51d89a88167187410387092a69021e2ee829c803f0024015801f1e55021604384c1221a00f48898009004213dc272896f08663feca4b80fb010a256a043c4c1221a00f488984ad0012443c1d580b301763ea401580871e5502ee00484f509ee25dc2078049222d02ce260910d098a443c1d584f509ee002401084331ff653b401f94970102431c0c2819901d642ac0598fa9081e002c0769117079e02bc136907121de5b442cc80ef135102ce262800900563cac02a87310e6e1d843b881d30ab244543f99071012f0db49674087a1461cca01ec087097612fc27b84e500da00f4771408d8012083483884cd222a3f5488583450ed1021e0048409222e13d427284f7082601244cf89b51372263427a84670a6a113ca928625284a086a036c0090a96261c88a403d947e5a0a01dc0490435007e88787330f0e0232004c03d1ff600ec7d480092226007c8638131004215cc03681e50a9e06cc88a90710806443c88684cd010d01b60c2801f218e00248898573007a3fec01d8fa9004a3aec75e806d0342100c886866708125b8488b8285221e1cc439983ab248a4a0c94c806b223210ac24b406d803e431c01d8fa9206204d483880092f26444a01ec0092226007c863803d033e40c401d8fa9026a5e4c838403d8012444c00f90c7026200841c9803b1f520024889801f218e04c475e81b50366442c8388135206215bc247403b81660026004801f218e04c4010803b03c6002400f90c7026206d40d9834509f613c40018455020640c201dc009003e431c09881e68013002400f90c7026200840cf903100763ea409a9071036607ac004801f218e068c0108ebb1d7a15d4380803d221a010c225928f0102442415a88a4807b002400f90c7032e42ac0cf903100763ea42ab813520e206cc01380ab221e0eac02c880d254a1cec2168eaf0f8e1534888846f08c218bc88c403b8012007c863819f2062065c85580ab034606148878ebb1d7a00dc01d9071080e103c8869117007a155c2b38575222a1c042668deb0fd649e428387c322221cfc221928f221100f6098910f0042002400f90c7033e40c401d9071080e44341d58037032e42ac20780ab001600cc88b81a3030a07acb1581b5222a442c2668deb0f561ebc70387870e32479c967816f06d24f8c1e8858305fe) (ReplayFast.packedGroup 6 0x27404984c509be443c8388deb017b47a4b114093a21e0274000801901263ea473c80bd0ac206a42889598817b024c7d48e79013a000400c847d035214842124093805e44341d5809d0a5e00048638019206200cc20980091e563a3439892450ec237ac36180930aae11f485580ab030e1d1c0b78bb30e2a46ac24982f50b0e47f2049c009005e443479587370ee2027401080930121027600090c70016444c00c9031001244542ac93cf00df443c3b580bd001200bc886876f251a3cac7d49279222a000486380191bd602cc04b837300cf0274838400b8002007c8634001803240c4017910d0066008475d8ebd00023fec0058459087615cc244910f0816102488b806f2232019cbbb406f887611643308659270a537c21140679f520024740400ba226443c004802f221a002c7d48f2b0e761f1c398924500ce00047fd884300de41c4ba081b3001e0084048846122320b4c31782cd220e11b4884842b260501be0338037001200bc886800b1f523cac398925500424f1c0834037803240c405380a900dd002e017910d0042103c88791170756002c074814507f60f342308867006e442c92a848f001200840ea885320e24f1c88a40378756006481880330f421efc1e885db08d9002e0008ffb006e443c017910d0756103c00c800b206102060108037003240c48868033001237ac074842b00fe483c040818521561c24055898b078e0382033c02f221a002405e87311e56019c7d440bd898a00bc88692451bd6443a033c4c500023fec017910d003240c401b840f221e445c1d58deb01d2002e215920f215602ac0054001805e443400c9031017a1314000815d221e102c8898007086637ac0c2818d24f242ac3e192b51585000605e80671f521314017910d003200248878001019a1cc205ec019005e40c405e90ab031a001c2058fa9221a00cc0048e270856040205ec02f221a0064818800900b641c4054853d222a443c044d3c7099a1d5c9698dea805f00648188009005e3fec0aa910f0806001c0c7818d218e42ac2038fa900021cc402d907106e614f488a405b817a5d02017c3b5003240c40048021005e10fc021807f030a101c7d4802700ae1ccc91c805b07ea12b427b80e1015202ac838967b2155016e2028021087e49f4116881300b6010c010843f00fe117c228954480b710fcaac402d803240c40d981b90972431a003c0891f52006481880fb015241c405590ab0372001c0539113005a0024010809100ae1cc4399924525064b6c888845f221e44541fc805b098a5d0486340fb81123ea400c9031005a019c004800101f64b22044c4072226443433587410e9249e40048e331f520064818802d011212bc0a280df221e19ac3a087a524f21cf42198109075637ac42183d10e2a1b0c10b85db05ee48da0a2c019206202a4055907121560544b3d8495221d022633587410e9200b4044800701c104262198108805f443c021843f00421eb493e83b5098a00648188009080e10142728fa9222e0fd4013822d00ae204c39880a7248a0514017907109be11420aac4c5001200842038403080a443c7d49113222e3a74398924507f20ffc00383cd028a118483884df222a016c3d990c680b70064818818f0ab2016a0a2c0090902479c0108e2f278e431c083c87d2229040600c9031215606347d480ab001200848868e33222611642b98489221e10241d58e9d222e1cc49228761253244640b786590cca1984281867681f71ccc91c837b01bd03b638685f32675007e03c80ed221e0064818800901f61cc439b92450ee2007c0c2818f1ff648f4288911506e639a4838401f88b200240108403221a04042448409222e5ddc88c8665221221bc4d9801e820300242ab81d281f7006496e903081db0064818800908163ea40138827221e102c7d480192062009c855818708ce104c00481d30806015c98e910d0e623c1c066d2451bd502ce26284cd012e59ec8384097899a0842049c019206200240db81bd218e42ac0c381d280633cac73e8382803f06ec8854019803213c400f84fd00e1007e00c8557001206140188ffb007e067c0cc90c72156024c88680972226074c3b7928d1e563ea400f910f081e41c41d580af01d9025e049910d00623fec0cf90c7003206142ab800908163ea401593b2812700c47fd819f218e061400c85570012074c3b7928d080e11fa02ac42b08d500c600c81850aae00c47d48055218e016e004849e80ab00c40c28019032a076c855805520e213a40a14055808a3ea400487311d39011600492550ec24b14967838f064e0e5c885403182da061400c85570062102c0ee9112806306142ab80091f5238cc8898573093e431a00fc4f100710066004801900aa443402d801f030a0114215843b1ff600c4046ce2700f3102c7d44045803e061400c805b08b200240108489008a3fec03c840d0cda3ea48848479259101e688b801900b611640108489008a3fec00f818500aa4434004910f0756102c7d48e9d25921cc414c92452532446433283852211011600c805b08b23aec75e803f088e112438086690cc2023200fc05b0032008400f843b292d007e00f80451f5201940384045803201e47fd80091d3a1ccc941805b08b2008402290ef01261224215931727620a6488485ff0121024e336865d011b12ac88440458032)) (q (ReplayFast.packedGroup 6 0x22b436e88330f1a0cd42dc908a817f000c00c85e1120d005605f85e1002a163205fc0bf01ce043c6a940bf8bba177c0738015821e172a002c0c90176000c00c80d9017a03bc06885c9017e001400183f720b1001605d80030032036405e80d501960344064813309e201542e481c701de02fc2728915000602ec0608015000a17742ef80e71afe172c6b886dd2bca47d2002c0ef017e14ac05d80c71eda422402f8005211607bc1d58844818f000c1fb40c1838e101c1fb8f6c817f14ac07840bd8b765c8c69140bb817626bc4d185e1043502ce386861b0c0e532a058c37528a5027e58d80492651027697583c2812f000c1b040938fa25762046c1352039003648a800c81133d6492186a124621bc491592bb0d2a5a62043c6af0235021619986872bf9020611a97b901c901fe11a85fb0e1a0ba4058407d86ae3c9203cc04d0435019e204828480b703bc00c805b00ce086a037d2b32fe1019e06c80ba80b703bc6914057849a274a02ac4f507f900b6301802c808f13dc022c00327f100fe4ab8375124500f60a48128806f212c2d9884c806714d4937403180062bea016c12307da088a010c0d301a22be200fc03f016e066407f4019ae620ada007cc8100060d52004c001275e05a2003d1a722b10006003840b1f5200648188027005a0004888910f00121a02003c02d221e000488880192062002472692d30e76001c9428fa8800f00840c280071ff6003c863801f03be0004888802d221e39343d59239222613a4203840f0102445a00fc001222200b48878e4d25a61cec00790c7003e00648188009250a57dc7d44021805a007c887800f218e000488880192062002401091db1f52009c3404021801e431c00f81b30042155c8f18033222600c47d44033801e431c2b9800f218e007c0d98021029e0792018c00f218e0004888801920620024013803100ae443439d87c708d610ac21793d51ff500b601684c5001e431c00f801900425d040a780c1017e031a016c4c5001e431c00f81b30002444400c9031001206140168fa9004e053c01b805b215600cc2b391150a0e4b9a019c00f218e00840f5402d898a003c863801f0366000475d8ebd029604b4b3d828d215657dc27d851b001e431c00091110012159c2079115222e141c0778992803f443c00790c7004241c400f802d099a44540db815d24c100b683880012222443c7268019206200243d791e70225007e88780012222006481880091f52009c3408fa9003e41c488784c5099a445400790c70ace06dc00c9031004e0004888910f07620024016911300ae1cc439d92450f3e1f1c9389341083211b431385032b524462016c00f218e159c0db9682803f006481890710152443c00790c70012007c889802d221a102c7d48089222a06dc2b4802f098a5a0a017c0331d0237aa016d071003e100c889401f88560004888800f218e0084217842d1ff6443402193d524fa483c0c290ab003240c4054800f218e0004888801f0e9e381c0b78507222a06dc2a6846322320b341699109055e441a00fc019206202a4887800f218e00249e39115036e101c7d4802700ae0114398400fa21e003c00f910c801f000488883b1001e00b48898559001210b4018846b1f521f0c01e93dc803f00b400f8ffb001e444c2ac80090042101c04f876f0f8600bc0e9402d805a01e201ec4c5001e14bc00c80b3099a025c033402d803240c4201910d0066003c00480570e62443c746837320e2102401e802d222e442443483cc805b000488881b927d600b201ec02105960b348858de5223100be0c280550f59003e0079114803f0064818818f000d003e887800122220064818801f005e003c26284df1c9a02f4838402f803240c400f910d00660004888910f076200242ab856309f613f4889842d006211ac7d487c3081e49e43d2911710860f442d88595010e38fc01e401f8002444488783b1003240c40048021080e10147d49117004e015c04f87310eca49141fd83cd112a06f40e090ab20e2061c5d9836d2dd5003e00c903100424434007845b081610247d49117012206f40e090ab20e2061c042400fa21a000488880092226003c2078fa91e561cc43cf83e727c9003e88680012222444c216910f222e104400790ab037a007c23687c30f8249e43db884327ca0f3428195a8803f008432488952231003e0009111222610b400c903100660ec400480210156061c0038ffb003e5e941f4800f2212446487784d324d2442c3d082d10e2a441c0f78082803f061c05580330f861f143a4877101be0dd40e8400f80024444bd2826d2211002e52d854a8003002c7fd8001218e0064818818f000e00bc88680330012007c215808c8017443c0058047001e008404881c322165f841659109055e01f4148400b80320004037800b088206a2037c047001e00840b14047801610ec889802f221a0004863842b003240c4004911500de15640e9846b030e1f0c02390ab24f23ea40598dea801f002c21d91130002431c21580192062002422f841b222a01bc2ac81d308d606140c387bf21560dcca3f907080170004863802f221a006481880090042002c8898093011e117c230910f222a01bc88c855903a606140c38e7900fe42ac7d4800f1e563a34023817d0e62497c28187e90c5a14ea049c001218e00bc88680192062) (q (ReplayFast.packedGroup 6 0x392c238967b0279053e35893f8823f03bc424411d812e003408e811f008a050e6e98e7f0dfa1bd435786fb0d62074409c81b9017e04f605a814e823f1aac79281250d5a1a3c34586af04c609b40008ea31e2a16e42e9821b02de047c4d1897d136216649f8411f8dfa1ab4355821b02de03bc0bc8241080e38e4789810f0b322f7a08ec6ab001a3c9404b8125023a047c05e8263000204f40cd821a827b0124792411f801a011208ec097001a049408e80bd00890476347868b04c6174a05ece7f0dfa1bd437d8dd303a204e406780be812f1a3c34580a1012e035c04880bd0b623c542e9951504b2098c2308ea31ba65e5478c40bd8142025c00686ab01ae3c94024821b0336000412c82631d46374c08e8d4b03d63c742ab80bc823b049437e86ad0dea1aac35786fb0d62006400280bf1cae397c0a181031bf6396471c8185015e5b8439887611ee9035e09286fd0d161a4c34881b5036e06cc0d883491e4214540bc81db03c5025e00686ab04c2025c06b80a10d161a4cbd08e55036a0d3a06bc2610d1e1a2c2e986ab01ae086c0068261023a076c2ab827504d6047c2b9813d03a602f46e385b91bb902f63aa873b0f8e02f209ececf0b723d2205ec6ab04361ab4358846f0c8e176c05e411f832e379c0ea80290c8e352c7018f5c81af0034130811d0d56025c1938275038e049416e86ad0d5e03bc08881971dae379c41a883f10021e7406b855703b6498c7ae8a1305aa0b5c127842b074e46fc2d8815d023e330208ec6ab012e0284345869319b639141a740d78d56107a03ec1310dfa1bd437d8de71d26381479292c902b2063c238400d801a0134024807c801b047437a86fb001a118422c86712a2a035c0ea400d823a1aac006886108c6545410d80d71eca3d3c2de81931dad035e35686ab0d62006409e94a6801b0494032811d09fa023c37e868f0d161aac348851303d210441e0800d0ba612840f2400d8d560494358800d05d22a1a006c6ad0d56086c0c486af1a261ac403a800d01ae04f48d193352ae904f635581a504350036355821b0d5a1ac47af813d003234a400693372e1e0dd418882bb197d07a609286ab1a9621a4a8a84a116963d8208ec4fd023a1ea43588a7683cb0984790413d86ae3c8208ec1250dfa1a2c34986ab0d2207941ab811d1e4a0d2407781c3027a128479040d78d5a1aac06b8d5683cb01340cac6ab0329078e355804d0941077e0e181bb0d561abc3588dd31cfe38e47908e591e3a01742ac87310e6e514c0079255117a3a440c2944f071507460e88e3883b304dc13a8de6824b0764092839d037e070c9eb412583be0494347827704c24ee20efc1d903bb3c3c07ac6ab01e90766b998125824a09bc13c8277098a3a8c6e9802903af101478a8a3d1e250756355863d16963d920e8cdd3026e39fa0d2c6b10bb65c3a092c6ab024a065635882ea8327098479241278d6223c2092c125009218f47b28f2504c20b5c76b41258326049409386ab04ea3c9478a8001007716e401d419384f20496093868b0d261aac27781a5032a086c02281d1042a064c42481d51dae379c0eb808f024a392c1a781370bea3a4a0ebc691110e2184798833d05aa3cf20eac4ef024e1aac0d281950436074410a8193109207546e38029098a1a4c3488ec72ede3a9c7658461110e1514b1c41d589de049c35581a5032a086c0e88215032621242dc81d5067a0b5479741d58d56065410d85b70b72049c27782ed034a074410a819310921a2c349834f1ea2134c9eb41d1832e074413581d39d2e16e475541d18002066e2dc8f14832b049c0d281950335069613782770325066e02481979d6209ac792419589de049c10a8193109203bc13b8ed705d2065433282d71ec9065635895330c4a0b548e08a8883271824141412789de098413186fd0dea1abc37d86b11ba6064c12b80110036041405f8179024e38e409a8044824f1bf40939677113a023c0ec419384c2098c3558dd304b23a8c01482651e4a0bb426280ef0436064c0928f150b6a3ca46b48ea71e31064e02286931e4638e409b92431cfd063606983048317000c47340e9800603a207dc0ef161e07f4074c0e901f506262be85851b35061e91b87c9062612ca0bec1e923d905c630e91d282df32540018e6c80ff01fc0fd416d96ba0dd464e416988c63f520b2c1871179058ebfb8cd282bb330460b8c8c82af0c9437b96de80eb52ac0ab404b80ea012a0abc0031625055626d95a682a3054415182a91db9054674d829f1d3d053eade8102829706cc42e4149ab0a0c6c6e44145830a05e2094c6470b6201242f2412382a659da08dd1750b72459208ac45b02c5044607786de82130364007410781a64fe2080cbfb06de000c59340ff80062c3a07dcb2306da2c32078c375173103a61b7837517ed039e0018b0a81cb40f484081351f71038631683b281ab490c0b5408b81160d72068d0db21c6166485e40cda95a514a065cf6d0089031e138811481831be4ab540bf9c2e38643804021927a00844f780d9139d005629a946f0c5a0c544258469100240b40884005800a005205ed4a7003100560018019294e086c2ed8328800b02ec001801901b202f42728015000a02fc2c685e101cd02fe05f8003003203042ef953e8183139405f800300320bcc05d801501de24546c9809701de) (ReplayFast.packedGroup 6 0x2ee37e81ad02f102ae006929300f30b5477a406f8262003435686af0d6252d4081818500de37dc012866b00d63be42158a5c80df04c435786b102060034add819f016a39ec09b8e3480b7003435686af0d624aac77c87552dc2016402e8e9f1bee009c0988e151de60524a5a810300f62972014c01900ce003476782c91e0500660148067001a1ab435586b100b63c0c0378f5d0032012405e80790432367c1718cbe80f30034033802900b601bc7ae807904b63c0c37d8125057e36fc1c482cb1e6901e6033805b1e3901be1348f1c80b700a406b80dd00b60a648e48269001a1ab435586b100de006402480791d3e193ca52407980920ddc03c406f801a3c24758829b1ddd016e06e826901ae003405580290d5a1aac35786fb0d6204746df838906ae0cfc03780190092049402d80bb058a04bc32780db19a2383475283a32f46067c738412f801a1abc70a8e352f46067c09b8e7a81b71d5439c87230c9e036a08ec0dd04d2003401486fb01ae0afc08e81258d5a1aac0248ae0823b003478482cd0c7a3d9206ec0290d6223c40068ef30c9a18f479440db86ea0b9203cc6ad0d561ac403c8cbe81af003412d8ef304b6097c79280490c9e1ac4355970e815702ac12d8dd2815700a406b8de700921aac356800d1b9e019c6f0864f1b3e1ac437d8dc32c0a0afc6df838900fb0b2c6eb402980fa036c2fc800d00ce02ac03e85b10df63d3c2088f2504b600a2055c0ab00fa17e48e482c71ddd00a61628eb12e5600a402c8f571bfa49c2055c07d001a17e4784407d801a02ac6e780670bb216c437d8efb0822037412d8eaf1d3e1d5401487331d664a0c3bc8eff2e5637dc16291c900fa209206ec00d1de602ae2d880ab024e193c03385d91e92104405e80290eaa3acc3998f5325065cac70081450ea502f6756825b1e3902ae35880671bc2026632788f080fb00340a88df71be20a6c6fa4067813201f403380ab0d561ac40248a868157003437d8b5e813301f42ec8067017901f60338403081200447a28de71e9e01643989245092a10246f38067080600440068f091d620164398924501561aac35780dd0ac614040b38439013201f41548e0481bb10247a784031e8a0eac35586af1ebe0fe42668e4b037e121428081531e49036e6f380d784d2374a05fc00d05ae3ada05ec00d050102ae0068409014b3c241658f3c802300446ed80351b8501e610c8b3480df3cf4006806985963c22033c40300ce096c037806702a601bc0348079026217647618dc71c5a0174398924507ca3b1c1b997771da6377c76c407980f200341648e3480f301a42ec868f0d16174c052806f00d2019c35686ab0d620064694835702be01e406d80dd001a16e477d8ddd1d120e94b7540a580de019c12d800d02b2025e70a82c91c1d01be033806900de212403340839c3e16e4707406f81de1764347868b0d56096c2e9821b1cde5dba034c0670dfa1bd437d806f01063d147a7802b075601a423880971c96054c12d8ed705ae3d940a58e9302720112034c6ad0d5e1ac412d81590292040c76b95850532061402c80a70e6607e49418eef00d20acc70240979e9e025c052825b1dad029609a92850e620dcc7af82d71bbe3d9204bc68f0d165622041c27300cd01be03382731bcd019e03384031e25019e0338dd31e5201bc79292ab0e624914bbb8f1480df019c12f800105ae3ca2033c00d00ce11740378097010618fa04bd13509d213f42b98097008901be100800d0d5a1ac405282451da20a2c0118ef31ba637ec770829f29d601ba052c00d0df60a5c16040838b62374c78a8f1900563aca008c02b00523aa2006c00d04de09942fc801100ca182413b80a50262049427e8405081202f40558083024a00046e98ea31e263c540f883ab0a4a07b40538df9025e3c842668e38815704c437e868f0d161a4c37a86fb0d221d341a588e50002374c7518f131e2a0be40f883ab05ae02fc0f68f290156377c9ff8e59033a350a05ec0bd0107020c00040bd80ca04c40df81de814b003413b82650002490c041c2d51e1d004600880a1001a049413c827704ca09bc06b8dd300023a8c0f58029080a159c0eb8f151e263c8426683ab1c722bb4053974080230034008827704f2020a04bc1430179020e6e981250dfa1bd437d86b1010602fc0c481d127f1020e73f86b102724fe2029c3752dd50046006801104ee09e46e94011808a014c35786b10206003409286ab01060044280408384ee3db2008c00d0dfa1bd40088579024a070413b80bc80231024006c179023a09d413080111b8e025c006814f027a1a3c34585d30d561ac46ee85b907ee086a008c00d012e047413a814f027a09ac13081250dfa1abc35880111ce239cc0c780a52b7a06ac00d82cf010639da052c1250d561abc28086b1296a00a40c286fd0dea1bec05b8199084e37bc69e8e872dc2166489887331d164a0c21e80690af20a64052848305dd063e37e8e0b035204d4b3d8e288023003404b814f024a1bf409b8139002206a4b3d8e088023003404b811d029e04dc0c2826b04c2049435786b1031238ac01487550e664a0c0c780b7033204146f4801100d20a64bbf82911c61063e71686fd0d5e1ac4ade81ab00360b3c0418e3083131bf435786b12cf6087209ec1250dfa1bd435786fb0d623a4c6f381d90272)))) (q (q (ReplayFast.packedGroup 6 0xba4b6995ad05122cc4762842d1dd5024e0888835102e03bc41d8729003a2004001806703f6139427892b926b6585c1ba8101019a23c40ba861b05d210b493695ad05b205da046c0ef022220d440083c100064d6c95c4089809a007410a81fb00ce05e429592a909ca000c0778111106a20f4400875d0b3a168c2c1858107820f2c11296f309ee51142788047019205bc8eb841d1fbe050408692a48093000c0338049009a044441a88010b464ca404f83c123ae0dd4064837d2de62882033c0670099007600e80e880cf000c07d801d812602540268111106a03bc0fd86210dae14b403d801d251206b404682150112019c23d939907825cba046c52d00f606b431080e300ce48ac95e401d803a02340268111106a02543e580c909de0dd408087ff01fd025e06c80fe812b01340888835102e03bc0fd8093011a0dbc40080950d6a0bf495b4095811a0134088883503f6024c1b78045003a205c40080ef185e036478b82fd18d1024ea0f808d8006013408888351002027c10a8817163607ec2bf80ef26b60f0430a941a80df1a7c03740838a2601d203ed6d9000b00142c94079800a0c5a037c005051901a6002833880cf001409f4065800a03ca02ec0050389015600291ca80a70014b324039800a58ca017c0050d5100b6363979e8057142caa4855c803b00740268054803b000ca0d801d07c211ec9cc81fa803b00b4278801d0053000c066401d89e200a427a801d027601d200ec05509ca044441e87fb106a205c40080ef07c2000c2818a77273200741528467288a011c0b78eeb0d6e325c17e8c928053000c3108a76803306cc0d340118d9a1baa006c48d01264df2002c019000a00440068f0b1e52099c0374019802200341668ef304ce02fa002c011005609c4008840f001a1bd437d840b0cf6006435686ab0056058434784070d161ef40028f0904ce019a00cc02b005e0044014805d0d5e00e435580190a02014c9eb4019803200ac017801108161bec014805d0d621aac357803902060034032819f058a2a1a032c6f500a64d6202ec0110056099c00c86fd0d1e1a2c37a86ab0df611c420584070f7a020c10d402f82c2004200cc02b002200640ad811f002200ac00c809b02b6019413d802f0d623d7c02e8f3d1e9e02749eb8e4b099a05b2032c02b0c4a46fc032805d8022003413d8068805f00ac0088019013606dc3a540198d5e189437e86b1005e14bc02e80c900ca46f400c898503525c54029406580560044077806510910176017802b00221abc3588161081e0174b6c80b500a5017637a86fb0dfa1ac41fb847080a700ac008868b0d264864bf18848805f00ac008800d0d561abc017805302c214049eb82670072025a029c1790dfa00bc357802b00220034356868f0d161bd435586fb0816101c0b0840f0a0219ec9eb87bd028e0014052403b801e23fca29402f80221bf437a840b0af100ae008800d0d623bcc0148f25081603f404c8f1c8053103c008401980ca0046008802b003200343b6898f0871004600c868f0d16004494a86ab00523cbc75f860900763cf2014c69300521a2c008802b09be0d3c07a40298d26014c00c8029090600ac008868b2d0607041a780f5005e375a029c02b003200a4241800d0dea1bec0b49280802300ac00c8029090e045400c8029090e003437a86fb00ba00446b49280802300440068dcf0056070c6eb80f504a20a5c029405d802200346e780190052120c015845b0dfa1a3456481c300f9014e1638dca80230044014802f003200a4243802b08b613bc190884903b900be00c84830056116c35586af2d06152cb168fd5037a140c07a8e831cba4c7470d97b702b20772008c0190052121c015845b0d161a4c304832101220704b4c802b036e06f40e08327080600440ca80ef1c9639ac2ea8e92805701e402980290032003437a86ab0d5e1bec2438409080619cc0178f051e863d2c7af802b07564aac39987390f4604a402e93d71c8e5edc0ac815f1c423a3c054808d0e320c9c0f7825705923b4a02ec00d1e0a37941658f38805f003437d86f5081219cc20184870d561abc01797b7098a4f5c6f2805d1df202b477d405d80ba0b2c0568f2c80bb0b2c797402f8812100c098815302b2057c04a802f00ba1cdc39c87a3025202ac7208e1f1d120b2c7978d4b0376059473040ab80ba1cc416483731c5a0b2c1638e3d067638c2017c6fd0dea1bec7a78f451c9600bc2384095801a3be477d8e351c2a00be266802e80f300a400c8079090e003477986f50df610243398de507e101e69eb8f211c7201e42668f1480f30064014805300f204c42018f150a4a3c4a03cc6ab0d5e5eda029cde300f236ec01480190d561abc04a97b70262100c6ee8ddb099a37ac3d791e70226014a04ad3d700f300346e7802900321bd437d8487081219cc6f2807c80530064006876c804f04dc022401980520064347868b11b6009c093864d003218f4037c2c91db1019e1648ed680b70b240004053aa2e36e2013c067001a3c0c6e780191d6e01bc0138ef302b20112013c00d1c2a019c7818dcf00323adc03c817900ce00347818dcf00323adc037800d1de60614013805b0e6648e40a98e350152037c0af80531cf501e6022806f80b61ccc941800d02623bcc0378e15027204d473d8e35015602ec04a809d00f1) (q (ReplayFast.packedGroup 6 0x3dc2339381174d03de0018067004a020406780ef00321924083917513d608bc0908226806b000c01a40bb800603bc076810901020094033803f003203dc1ce95a52622102c20180452ea602ec9d28115021a007208acf6d00061e2438185331f8e011c43492d5058504361ba815c821704044b08957078e042a01fc10d08d200fc089c4690222044c1ba8c7c822703c41ba810126fe03fa088cb3b16862bdc0428b22821b043406e93f8821b231c0868ba9179a11341eb8bc0821b0dd408080ff26fe259a085cf0d23d904260778028820f0204067823d020103f6326914880af1bfc18f4021930a00841c68057020e03fa07dc00306ea2d72062d2430689030e1cf8e52805f0314061802e81f301b400ed67f166d0046008801c81eb055c00e40ed81da0072079c88d00390366192801c81a7485c00e40c98442007205bd745003902d6b9f801c8167481c00e40af8dc60072054c6cd0039029e364801c813b1c3400e40998dd6007204ac6e70039022e27c801c811313cc00e407f811201fc81f4089803a13ec040801d0032098481b835f01120f0c16a904c8113007400c8261206e09d41af82d5209a02641dc808a80ff01fc164903680ff01fc12982c7052e40ea03fc01d00320d646df82c7207501d600e86c904c24e0a00fc01d00320d6400f800300d9007e00e808900ea007c001807f0032413484a80950152155c00c8131026a04cc7e490e9080e09c413381e72dae45f487f911d030a06dc0d881f11baa463c85b87650a665bc2044c08900ea000c03f809d00da00648c781532c85027600c8533011a016a044c01d00fe155c00c814d06be000c4eb801f00fe02249fc407580ea0072044c08913a6072c069902a8113000c4e8401f803a007c03ac01906b20e6200fc01d00320d6400180990262040c064807f00320274046806d00b6425403a8e5f003e43a40d781371f9101d600e800300da006404c8131020601fc064809d011a016c84a86e9232205dc0c290b7015e5bc43b2925b022e1b049cd852f008e01d421395850d4602248be85ab21fe16645ab409d864603fa04cc01d0006006404ac35f27f101fe001807181de514a036d7ef2c3d016e00e835906be048cb218098809300743058003084e104201ac02527f1006601280190089009627f801c80330074305800300323f04208802521be04e44c4803d2085009600e91630c1645c401a85b522e616c427d84f500b604c4b18836300fe595401297a9211900d600e84fb0032182c27a805b22c645c47e080350b2a01244078799248a1cec92c405b800600647e0813103ce040c86f8139208500d600e80190c16104400184fb09da3f040988025211a00f4821813921be58c498788ad2e825ea48b780472ed2027a012c01d030a006430584f500063f04098810b026e34e486f819f296a5aa4803842b004a384c02c4019803a000c78f813101e602d484680952086020430584fb00c6101c27a807122be5b64a5a9163014e02dc04e806d006a451c00c825d00b5006600e90b307560614305917109f643dc2cc80b30b6216d48b986431bbe118400c804681670124408880f1c0e4914b788401016500d600e83ab0c1645c4136826321ee00042cc80350b724c2c4078048813b00748b886f9011a14b437583e70d9245bc00c809f013a16d48b940b5803a13b400e8003026202d4821810b01e6437c03384fb01c6073c07f810101b22cdcb8082d9089d02d600e80b509ea5b62079c01d01e604c400194fd01de5b5cafb81b7036a45bc1a2825506c6592c93640f3803a13ec00e81312dae57dc0db81b5211a45bc8aa84ed22c613341c840ef89f60072075c3590039037e1b380de815b18b405640e98c02007205dc0bb06a23f0a071c10928a5037e00181e70392040c81140dd96b62ccc5c08085160d036e6908d55197a2dcc1eb8da0800f0074302800681af26644d8853502dd033e2fb801c817f182c00e40bd8a6214cc5ae40bba08a033c46c40b387ce45ba056c6bf24e61ffa055c48d0d7e1c92052d2032419027e0b785371ed50276230832e8137096c1624019803245aa04cc15500e90256846813321bd00668b785072165004e43b81730032004a030c22900c1021629a838d0109024e281818280eb145403a408d8a4201d2044c4a300e9021e3768074809708cc02540378d8600da03cc30900f10206276801c80cf13d400e40658c0e0072026c0b3003b000c00e82ea809300742f1404788a201d200ec1fb01020072015c375020100760c58179009a044441e87fb106a1f8440080ef00ce011c24e80750936122c0fd852b0056085400e80470d4e019c10a8edb257100760268111106a205c0338047093a01d435386a30d3e1a6400e81fb0afe4c8c1448243009100ae99485a3078208ac04f91d706ea0324278802a809311cc12880648057040465885310055011e026806702f203e40338179011a5bcc075804709e2139402481111066000c95c857f0112024c187837502021ae4392849300ea08dc43b9445010d024e0778111106a20049ad857f10761ca400e806728a6024c59783df077623c2049c111107e1e7441e87fb106a205c0e78eeb0c220b6416683a6811303bc08888351002000c044806703f613c495c935b008e20f43fd883b0e52205c00e85b12c2e024ca2988f10c36) (ReplayFast.packedGroup 6 0x405480d30046001420580c704ba006490c872d0c8600240b780170492192407e40058046085400080b70df21bbc05f80a9003a00540698067000e16540018285048e006c6b680cb000a56ea00dc0030206037c3c4801b0fe20782011c001016e1be437780bf003a019c003859504b209b40378011000202a400180411ada026402e402186a63f1200ec0150016000405480d300ce001c00181e72c620d8c0628185017e02dc377801d04c6028417785f5078a096403c803b0042569421583a100f60414011803d0066400a01ec06b0e820b6494680591f7500ce80485991ff10086000800b002a02fc062801d04c6104200ec1e7000202fc00a800b0152008400e83090692394c03180a30821008600080b70df202fc054801501a60d8c0f3800b00ce001c00194b5004252ec0da8033018e00dc166803ba2f245842cc90f8806f45248a2859921e500ce00080b70df2079ca5d81b5008a114c16580e4804302fc0d892632dae104200ec001016e02fc05483dd00be104414392630362030200ac00b002a59ec008800100ce000c05b86f9043a58a200ad7932bee02fc2084011800202a40698067000e000c08180df0036176c00880bf208d004603380010152034c00180df000e040c00d85db03ce261400880bf21c50046001803b00020c9c07f877d002a5b52005c0010152034c033800700060f04202840700221be4005803d1142079c06f801b0bb6438c7e29047032250b409c817d11f9006e0f3800313be01b2005c001080a004437c840700ce000c00584a7129200cc44c824a8017002c000840500221bdc203840300ce001c2ca80a9003a00dc01083b5008601dc3af801a8087000400886f907ea5dd4021831f050d00de20380670067000c0f387890701008600e800b0002101400886f9080e52ec0109631019500860338001080a004437c86f70806001c2ca85530122020c03986f30125007600580010152019c0018d4f0172006e1cd83488017000420381810152001c2ca8069000202a42028407047e023c00886f90806000c024801b050e21ac005401b800202a42028407047e100c02480110df2000c00d8813063e506a00dc001080a101c04780110df2000c005c00b0106011406690990a6649b2003c0290036001c0bf8003003a005c1f1817f00ce000c463802101fe332c31983b2804314d4001836d039e15743fb87cb18564df458e401d80ce00a400d800702fe000c00e80450042073c0198b1b06ea008607f83b30c5251ca00ec00327f2000400380e900221bdc014817f000636f459b8b7d039e18f458d862721ca079c0909177061a20da00dc1070201001e001820b0036019c00080a901a6001c001852f0242377cae78001064e000c010801d2b1a18b442590e50f960c2c01b897b002a1ffa01bd37d01fd006e001801b1dbe14d4a8d401b80ce000c00d89ab1b0633043078b77014a4df2010c00f132e038c0568d7e803702fc00d401d81b6269a00dc001000e459436180a901a600448ba86f90b6a45dc382864306c6023c870880705ce423c265803705e21cb41a44007800605bc5b88d7d1972365c4d183d700ce347a000c025003a020409588ad2da2590c03380ef00ae03b40018001000e035c04f804713be073481140078002009400e80812d96590c02b80ed167e455a000c025003a0204095801b00ae03b412b800101b25b2cb21806501de001c08d8021008e14c4028402180ae03bc00e80252c860204b65812b01b2006c0768257000e0194000811b01c222b4b6880670006008452b902281c314d402840d981020074012805701da04ac00d82572d9605bc1c8800680af020401280bf00ad026614a828480af007402b86f9048205e202bc01d0256006c096808f2d96026405382570c8600040048b3f05ae456a027c6bf091a14d48fd401d803a013c11a81fa809f007407480f501b213140bf80ef0006009403389bf01c21bdc30f80990d2e16ac1f583db080e100c1438395073217fc3dd928f2f42006cae185530846015c3c4817b0ed2013a070c01d01ea03a4a9787db0b5d036607b801d01c203a406c86f70b12169c077817f00060204a428403003234741ba95b328a50386040801d01d2000c1ba8a7d0e1208d411687da803b009400e40bb94fa0de405a808d13b102c604680b4803b020400e406d88ca408a00ec0ef00ce02ec00e8003008a01b4058810101fe03849d3937f01cd0386a298caf195a15f400640b1800603bc05880bb00da0214083406d81de019c05d801d000601b408680b101de007405d8067021a2a7c001837516062be407080dc821b04045d48ba51742038407f406d80ce02ec077800300da04045d080ff15ea0ecc1bd862501922a32036c0bb01de000c1ba945315f6073c036925281f715f404e810112be03fc24695b910520f1ca7b861912ad02ee05d800301f604261b68b2081f70dd405dc0bb01ef020408040bb817600944b540bb975a00740018cc9166e33042be800d006b019c07f401d800602ecb2780bb000600d4040810901f62a140e780ef004a043c82c80c3210e0dd4001801c817700d40338081021202ec07b81078006238207bc1cf24a6277400183d700d902ee01a80bb00ce020408480ed000603fc07b810117524dfc06e40f780ce03fc04081010766123429a818d0c52))) (q (ReplayFast.packedGroup 5 0x73c929808115f5000607780150002000c002c00701f100060008007073100060338001002a000c00d9453000e004409880090016020406e80050032073c74290eb00aa003c08990ed023243a2007c64b0c92003a00cc019166d001603394b5000a58c40d080d5233e015403e95a52d51000670e80150006006ca298007002204c4004805501020374088801d08d2023403f80012b4a102c80c9025026e3dba00ed453017a0f9c827401b80ce514c098810303ce40940e781cb13a5006603380ff01de514c0408101076618a458d40178006001c57a810f020100460018081002a0044003822f002a29f45448015010a01c200ac375002a001c150401580ce0bcc1ba80ff01020404009d6c90f1e480416a802c802329e41b880e6801f073c2b88eea801b003c006862d0c4a001c0018ba9019208ba006c003001a18cc58d400f8c4a18b40018a7701922792006c375001e16f4006857d05e61af400987030656004441487d709b203da009c375001e16dc00680130f1e212c179801501fe03dc2be82f30d7a12340558186802b13940809201255a022c044895e80270dd4006857d05e61af4009400f86ea00342be82f30d7a003c198878f002720a4008c06701fe123407b400f801a0dec2be82f30c5a1af43128163006a0204080848d10521e3c01680c9004a2442006c37b0c6618b43128375001a32f40648ab2801b05fc665400180b60002005c0af0001002604a8000800b033c000815f000a03bc0f3400581de000c53b800102be020400480050002002c2968009001a01340af800300ce020407581c7001d0036000800302be002c0d1852d11f61bfc053840324c65694025801305d2026c2e94005800203ac00180052e32514cb93951b06ea32c45d0857f0019002e00081fb00160254075815f0186004430d80b505d210d2008c0010102057c07581fb0016000c0048067038e5694014800f807e03fc2af87f70f96000c936801f06ea04049be810a8017000404a80550002057cb1880a70d3a490c0b585d32ac6099c54140098002057c053817f0b12000c49b80ef00ce05c411d845701e6569437886ff00121544abd800b03625b5a005c00100ea018432d8410801300e4017957a800f03ac000400581de019c007400181de00140008255019e5014000800504aa033c004839b000d00260678001037e5d2a003c00101525d1a002c081004a001c00580bf000a002401080070016007405f800501a2005401390688013000405b86f90dde007400a80670152000c004826309ae0d1402992af2b7a0042004c001000a02fc003800b006e02a406982cd0c7a00ea002c0bf002a) (q (ReplayFast.packedGroup 4 0x33c662400580220014a74800501de004430d800d0426019c0048081020203fc8f687cb00ca53dca33400581de29dc30d8005001a019c040810100ca03fc8f687c90f961f7c0098c73196e52f46584013801253dc8d68c7d082a333a006c067001202040808065119203bc07f8011078e057463994f7004a1f2c9be8956800f004c00380bf00220034033800101021b14179802506ea25ac07d892f088900360408007002200d4006802a8027019c003800f004a004404088e9005603fc006c2f30025001e003800f1322019c07f80bf00020274003800d2a3a08ba006c01106f6004400a8017078e003200bc00706ea2eb2006c0bf0002004400683750102001c5468101125e0a9c5d04015800e03c2008c011017e000404080ef0212004401293f928a6073c00395cd002a00c41c6924f0a66021c05d401580ce004401293f928a6001c0428af907660ddc31280c914e900460388067001e2cb401293f901fe00441e380bf1646000405980810c4a2cdc1d98100802300949fc8b370102019c07f8101002e013a007c17f01d20002005c0bf0001001604380b080030094022800300ce001404b8000800b0014040800b000203bca29800f15ba0214084400f80ce03fc59b800f0201002e07780070015003eb80813324a5002ea298b0915ea) (ReplayFast.packedGroup 1 0x3001e00441ba8007019e00040028a7700125472003c007046d001600286470015001600380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36660 : (runProg 6 (evenMask 217) (s36660,get4 s36660 0) p36660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h23 h28 h30 h64 h69 h84 h93 h96 h99 h100 h108 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36660 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R Z6992 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4968 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5515 u93 93) u96 96),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u84 Z2707 84),Z6082,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z296 u69 69),Z4286,(R Z7238 u28 28),(R Z296 u69 69)⟩,⟨(R u84 Z1019 84),Z5201,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2072,(R Z5610 u96 96),Z2072,Z2072⟩,⟨(R u57 Z2941 57),(R Z6312 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z488,Z4745,Z7536,Z488⟩,⟨(R u121 Z1265 121),Z5321,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2291 108),Z5750,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6512,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4865,Z7774,(R (R Z650 u69 69) u93 93)⟩,⟨(R u30 Z1521 30),(R Z5416 u127 127),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u57 Z2515 57),Z5841,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3496,(R Z6754 u28 28),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,Z7069,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),(R (R Z4987 u96 96) u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1919 u69 69),(R Z5542 u93 93),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2818 126),Z6158,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4402 u93 93),(R Z7277 u99 99),(R u71 Z368 71)⟩,⟨(R u30 Z1081 30),(R Z5230 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2119 121),(R Z5626 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6360,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z532,(R Z4786 u96 96),Z7604,Z532⟩,⟨Z1338,(R (R Z5339 u93 93) u127 127),Z1338,Z1338⟩,⟨(R u126 Z2384 126),Z5776,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3325,(R Z6558 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4888 u127 127),(R Z7830 u99 99),Z691⟩,⟨(R u30 Z1609 30),(R Z5436 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5861 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,Z6790,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7128 u28 28),(R u65 Z67 65)⟩,⟨Z909,Z5023,Z909,Z909⟩,⟨Z1959,(R Z5561 u93 93),Z1959,Z1959⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6206 u99 99),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4554,Z7403,(R u65 Z428 65)⟩,⟨(R Z1126 u94 94),Z5268,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u108 Z2177 108),(R (R Z5642 u96 96) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3031 57),Z6416,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4810,Z7659,(R (R Z572 u28 28) u44 44)⟩,⟨Z1379,Z5370,Z1379,Z1379⟩,⟨Z2429,Z5793,Z2429,Z2429⟩,⟨Z3375,Z6600,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z749 71),(R Z4924 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨Z2635,Z5972,Z2635,Z2635⟩,⟨Z3690,(R Z6843 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4042,Z7199,(R u84 Z184 84)⟩,⟨(R u84 Z1001 84),(R Z5047 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),(R Z5579 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2912,(R Z6266 u99 99),Z2912,Z2912⟩⟩,⟨⟨Z462,Z4654,(R Z7450 u28 28),Z462⟩,⟨(R u23 Z1191 23),Z5301,(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 Z2225 108),Z5722,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3103 108),(R Z6454 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4832 u96 96),(R Z7747 u28 28),(R u108 Z592 108)⟩,⟨(R Z1443 u96 96),Z5392,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2481 108),(R Z5812 u117 117),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3441,Z6706,Z3441,Z3441⟩⟩,⟨⟨Z799,(R Z4948 u117 117),Z799,Z799⟩,⟨(R u100 Z1749 100),(R Z5495 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2677,Z6010,Z2677,Z2677⟩,⟨Z3735,Z6892,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z6999 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z4972 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5519 u93 93) u96 96),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 (R u84 Z2711 84) 100),Z6102,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4314 u93 93),(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨Z1023,(R Z5207 u127 127),Z1023,Z1023⟩,⟨Z2080,(R Z5614 u96 96),Z2080,Z2080⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6322 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z492,Z4749,(R Z7578 u28 28),Z492⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5754,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6526,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4869,(R Z7780 u99 99),Z654⟩,⟨Z1557,(R Z5422 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2535 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6759,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z7075 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5003,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z5547 u93 93) u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2827,Z6174,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),(R Z4430 u96 96),Z7292,(R u1 Z389 1)⟩,⟨Z1088,(R (R Z5234 u93 93) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z5630 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2964 121),Z6370,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z541,Z4792,(R Z7616 u99 99),Z541⟩,⟨Z1355,(R Z5344 u96 96),Z1355,Z1355⟩,⟨(R u126 Z2391 126),Z5781,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3335,(R Z6566 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z701 u94 94),Z4892,Z7852,(R Z701 u94 94)⟩,⟨Z1659,(R Z5440 u96 96),Z1659,Z1659⟩,⟨Z2608,Z5866,Z2608,Z2608⟩,⟨Z3642,(R Z6808 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7137,(R u65 Z71 65)⟩,⟨(R u23 Z930 23),(R Z5028 u127 127),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨Z1966,(R Z5566 u93 93),Z1966,Z1966⟩,⟨Z2884,Z6224,Z2884,Z2884⟩⟩,⟨⟨Z440,Z4578,Z7415,Z440⟩,⟨(R u23 (R u7 Z1135 7) 23),Z5277,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2202,(R (R Z5646 u96 96) u127 127),Z2202,Z2202⟩,⟨(R u121 Z3046 121),(R Z6424 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4819 u93 93),(R Z7695 u28 28),(R u108 Z576 108)⟩,⟨Z1390,Z5377,Z1390,Z1390⟩,⟨Z2440,Z5797,Z2440,Z2440⟩,⟨Z3415,(R Z6634 u99 99),Z3415,Z3415⟩⟩,⟨⟨Z770,(R Z4933 u117 117),Z770,Z770⟩,⟨Z1730,Z5476,Z1730,Z1730⟩,⟨Z2652,Z5980,Z2652,Z2652⟩,⟨Z3707,Z6851,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4070 u96 96),(R Z7205 u28 28),(R (R Z268 u5 5) u8 8)⟩,⟨(R u84 Z1005 84),(R Z5051 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2044,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2044,Z2044⟩,⟨Z2920,Z6284,Z2920,Z2920⟩⟩,⟨⟨Z472,Z4686,Z7456,Z472⟩,⟨(R u84 Z1221 84),Z5305,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5736,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3117 108),Z6472,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z609,(R Z4836 u96 96),(R (R Z7753 u28 28) u99 99),Z609⟩,⟨Z1461,Z5398,Z1461,Z1461⟩,⟨Z2489,Z5818,Z2489,Z2489⟩,⟨Z3449,Z6718,Z3449,Z3449⟩⟩,⟨⟨(R Z808 u96 96),(R Z4952 u93 93),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1753 100),Z5500,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2693,Z6034,Z2693,Z2693⟩,⟨Z3750,Z6898,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7038,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4977 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R Z1867 u99 99) 100),(R Z5534 u93 93),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6120,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4342,(R Z7255 u28 28),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5218 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2091 57),(R Z5618 u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2952 121),Z6340,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4771 u96 96),(R Z7591 u28 28),(R (R Z514 u3 3) u15 15)⟩,⟨(R u30 Z1294 30),(R Z5331 u93 93),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2336,Z5758,Z2336,Z2336⟩,⟨(R u126 Z3304 126),(R Z6536 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u30 Z664 30),Z4876,Z7789,(R u30 Z664 30)⟩,⟨Z1566,(R Z5426 u93 93),Z1566,Z1566⟩,⟨(R u121 Z2548 121),(R Z5853 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6764,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7097 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5010,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R Z5551 u93 93),Z1931,Z1931⟩,⟨(R u23 Z2834 23),Z6186,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4446 u96 96),(R Z7353 u28 28),(R u1 Z402 1)⟩,⟨Z1106,(R Z5240 u96 96),Z1106,Z1106⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5634 u96 96) u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6394,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z546,Z4796,Z7622,Z546⟩,⟨(R Z1363 u28 28),(R (R Z5348 u96 96) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,(R (R Z5785 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3351,(R Z6576 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R Z4897 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z5455,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z5870 u117 117) u127 127),Z2613,Z2613⟩,⟨Z3649,Z6813,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,Z7143,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z5038 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1973,(R (R Z5571 u93 93) u127 127),Z1973,Z1973⟩,⟨(R (R Z2899 u54 54) u64 64),Z6240,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4602,Z7420,Z452⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5281 u117 117),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R Z2210 u44 44),(R Z5650 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3059 121),Z6432,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4823 u93 93),(R (R Z7734 u28 28) u99 99),(R u108 Z581 108)⟩,⟨(R u84 Z1422 84),(R Z5381 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2451 u127 127),(R Z5801 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,(R Z6650 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R Z4938 u93 93),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R Z1735 u36 36),(R Z5480 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2662 u99 99),Z5988,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3713,Z6884,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z287,(R Z4202 u96 96),(R Z7217 u28 28),Z287⟩,⟨(R u84 Z1010 84),(R Z5055 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z2057 100),(R Z5599 u96 96),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2925,Z6294,Z2925,Z2925⟩⟩,⟨⟨Z478,Z4722,Z7492,Z478⟩,⟨Z1235,(R Z5312 u127 127),Z1235,Z1235⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5741,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3197 126),Z6492,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z623 u5 5) u15 15),Z4853,(R Z7761 u28 28),(R (R Z623 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5403,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u108 Z2497 108),Z5825,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3472,(R Z6741 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),Z4957,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5504 u117 117),Z1757,Z1757⟩,⟨(R u100 Z2698 100),Z6046,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3756,(R Z6907 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,Z7044,(R u65 Z27 65)⟩,⟨Z882,(R Z4982 u96 96),Z882,Z882⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5538 u93 93) u117 117),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2812 126),(R Z6132 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4370 u93 93) u96 96),Z7269,(R u71 Z364 71)⟩,⟨Z1076,(R Z5225 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2102 57),(R Z5622 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2956 121),Z6352,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z520,(R Z4780 u117 117),(R Z7596 u28 28),Z520⟩,⟨Z1322,(R Z5335 u93 93),Z1322,Z1322⟩,⟨Z2346,Z5769,Z2346,Z2346⟩,⟨Z3319,(R Z6546 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z683,Z4884,Z7796,Z683⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R Z5432 u96 96),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2576,(R Z5857 u117 117),Z2576,Z2576⟩,⟨Z3613,Z6784,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7104,(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5018,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1953,(R Z5556 u93 93),Z1953,Z1953⟩,⟨(R u23 Z2843 23),(R Z6194 u28 28),(R u23 Z2843 23),(R u23 Z2843 23)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4462 u96 96),(R Z7381 u99 99),(R u65 Z421 65)⟩,⟨Z1118,(R Z5244 u96 96),Z1118,Z1118⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5638 u96 96),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z6408,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z557,(R Z4800 u96 96),(R Z7643 u28 28),Z557⟩,⟨Z1367,Z5363,Z1367,Z1367⟩,⟨(R (R Z2423 u15 15) u39 39),Z5789,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3357,Z6590,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4903 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5463 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,Z5958,Z2623,Z2623⟩,⟨Z3665,(R Z6829 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36),(R Z3998 u96 96),(R Z7192 u28 28),(R (R (R (R Z164 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u84 Z997 84),Z5042,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z5575 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2907,(R Z6254 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z456,Z4622,(R Z7444 u28 28),Z456⟩,⟨(R u23 (R u7 Z1149 7) 23),Z5290,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨Z2215,Z5712,Z2215,Z2215⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6446,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4828 u96 96),(R Z7739 u28 28),(R u108 Z588 108)⟩,⟨(R u84 Z1429 84),Z5385,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2463,(R Z5806 u127 127),Z2463,Z2463⟩,⟨Z3433,Z6672,Z3433,Z3433⟩⟩,⟨⟨Z785,Z4943,Z785,Z785⟩,⟨(R u100 Z1740 100),(R Z5490 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2666,Z5996,Z2666,Z2666⟩,⟨Z3719,Z6888,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z292,(R Z4258 u93 93),Z7224,Z292⟩,⟨(R u84 Z1015 84),(R Z5195 u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z2067 100),(R (R Z5604 u96 96) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2929,Z6304,Z2929,Z2929⟩⟩,⟨⟨Z484,(R Z4737 u93 93),(R Z7530 u28 28),Z484⟩,⟨(R u57 Z1248 57),Z5317,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2284 108),(R Z5746 u127 127),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3202 126),Z6502,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z638,Z4861,(R Z7768 u28 28),Z638⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5409,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2504,(R Z5836 u127 127),Z2504,Z2504⟩,⟨Z3489,Z6747,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R Z4962 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R Z5511 u93 93) u96 96),(R (R (R Z1787 u3 3) u36 36) u39 39),(R (R (R Z1787 u3 3) u36 36) u39 39)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6060,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨Z3760,(R Z6949 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R Z6993 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4969 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5516 u93 93) u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6092,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R Z298 u69 69),Z4294,(R Z7241 u99 99),(R Z298 u69 69)⟩,⟨(R u84 Z1020 84),Z5203,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z2073 100),(R Z5611 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2945 57),Z6314,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z489,Z4746,Z7537,Z489⟩,⟨(R u121 Z1270 121),Z5322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,(R Z5751 u127 127),Z2295,Z2295⟩,⟨Z3231,Z6514,Z3231,Z3231⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4866,Z7775,(R (R Z651 u69 69) u93 93)⟩,⟨Z1553,(R (R Z5418 u93 93) u96 96),Z1553,Z1553⟩,⟨(R u57 Z2516 57),(R Z5842 u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3503,Z6755,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7072 u28 28),Z35⟩,⟨(R Z890 u20 20),(R Z4988 u96 96),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5544 u93 93),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2821 u117 117),Z6162,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4414 u93 93),Z7280,(R u71 Z369 71)⟩,⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5627 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R Z6362 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,Z4788,(R Z7612 u99 99),Z535⟩,⟨(R Z1339 u94 94),(R Z5341 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),Z5777,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,(R Z6560 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z693,Z4889,(R Z7831 u99 99),Z693⟩,⟨Z1614,(R Z5437 u96 96),Z1614,Z1614⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5862 u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3633,Z6791,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7132 u28 28),(R u65 Z68 65)⟩,⟨Z910,Z5024,Z910,Z910⟩,⟨Z1960,(R (R Z5562 u93 93) u117 117),Z1960,Z1960⟩,⟨(R (R Z2876 u87 87) u127 127),Z6212,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R Z7404 u99 99),(R u65 Z430 65)⟩,⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2187,(R (R Z5643 u96 96) u117 117),Z2187,Z2187⟩,⟨(R u57 Z3032 57),Z6418,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z573,(R Z4812 u127 127),(R Z7688 u28 28),Z573⟩,⟨Z1386,(R Z5372 u127 127),Z1386,Z1386⟩,⟨Z2431,Z5794,Z2431,Z2431⟩,⟨Z3376,Z6618,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z751 71),Z4928,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,Z5471,Z1717,Z1717⟩,⟨Z2640,Z5974,Z2640,Z2640⟩,⟨Z3691,(R Z6845 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4046 u127 127),Z7200,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1002 84),Z5048,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2913,(R Z6268 u99 99),Z2913,Z2913⟩⟩,⟨⟨Z465,Z4662,(R Z7451 u28 28),Z465⟩,⟨Z1197,(R Z5302 u127 127),Z1197,Z1197⟩,⟨(R Z2241 u99 99),Z5723,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u108 Z3107 108),(R Z6456 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z593,(R Z4833 u96 96),(R (R Z7749 u28 28) u99 99),Z593⟩,⟨(R u30 Z1449 30),Z5394,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u108 Z2485 108),(R Z5815 u127 127),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3443,Z6708,Z3443,Z3443⟩⟩,⟨⟨(R Z805 u96 96),Z4949,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1750 100),Z5496,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6018,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3737,(R Z6894 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3786,Z7001,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u65 Z851 65),(R Z4973 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6110,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4318 u96 96),(R (R Z7250 u28 28) u99 99),(R u71 Z327 71)⟩,⟨Z1032,(R Z5208 u93 93),Z1032,Z1032⟩,⟨Z2083,(R Z5615 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6326,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z493,(R Z4750 u127 127),(R Z7588 u28 28),Z493⟩,⟨(R Z1282 u93 93),(R (R Z5327 u93 93) u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5755,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3237 u61 61),Z6530,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u30 Z655 30),Z4870,(R Z7781 u99 99),(R u30 Z655 30)⟩,⟨(R u23 Z1558 23),(R Z5423 u93 93),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u121 Z2541 121),Z5850,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6761,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,Z7077,(R u1 Z39 1)⟩,⟨Z895,Z5006,Z895,Z895⟩,⟨Z1924,(R Z5548 u93 93),Z1924,Z1924⟩,⟨(R u23 Z2829 23),Z6178,(R u23 Z2829 23),(R u23 Z2829 23)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4434 u96 96),(R Z7322 u28 28),(R u1 Z392 1)⟩,⟨(R u30 Z1090 30),(R Z5236 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R (R Z5631 u96 96) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6374 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z543,Z4793,(R Z7617 u99 99),Z543⟩,⟨Z1358,(R Z5345 u96 96),Z1358,Z1358⟩,⟨(R u126 Z2393 126),(R Z5782 u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3337,(R Z6568 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4893 u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5441 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z5867 u127 127),Z2610,Z2610⟩,⟨Z3644,Z6810,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z3882,(R Z7138 u99 99),Z87⟩,⟨Z932,Z5031,Z932,Z932⟩,⟨Z1969,(R Z5567 u93 93),Z1969,Z1969⟩,⟨Z2885,Z6226,Z2885,Z2885⟩⟩,⟨⟨Z443,Z4582,(R Z7416 u99 99),Z443⟩,⟨(R u23 (R u7 Z1137 7) 23),Z5278,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2204,(R (R Z5647 u96 96) u117 117),Z2204,Z2204⟩,⟨(R u121 Z3047 121),Z6426,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z577,(R Z4820 u93 93),Z7704,Z577⟩,⟨Z1391,(R Z5378 u117 117),Z1391,Z1391⟩,⟨(R Z2448 u127 127),(R Z5798 u117 117),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3417,(R Z6642 u99 99),Z3417,Z3417⟩⟩,⟨⟨Z771,Z4934,Z771,Z771⟩,⟨Z1731,(R Z5477 u117 117),Z1731,Z1731⟩,⟨Z2657,Z5982,Z2657,Z2657⟩,⟨Z3708,Z6853,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z4086,(R Z7208 u99 99),(R (R Z269 u5 5) u8 8)⟩,⟨(R u84 Z1007 84),(R Z5052 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),(R Z5584 u93 93),(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨Z2921,Z6286,Z2921,Z2921⟩⟩,⟨⟨Z473,Z4702,Z7459,Z473⟩,⟨Z1224,(R Z5306 u127 127),Z1224,Z1224⟩,⟨(R u108 Z2274 108),(R Z5737 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,Z6476,Z3119,Z3119⟩⟩,⟨⟨Z618,(R (R Z4837 u96 96) u127 127),(R Z7754 u28 28),Z618⟩,⟨(R Z1473 u61 61),Z5400,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2491 108),Z5820,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3469,Z6735,Z3469,Z3469⟩⟩,⟨⟨(R Z809 u96 96),(R Z4953 u96 96),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1754 100),Z5501,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2694,Z6036,Z2694,Z2694⟩,⟨Z3752,Z6899,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,Z7040,(R u65 Z23 65)⟩,⟨Z859,(R (R Z4978 u93 93) u127 127),Z859,Z859⟩,⟨Z1871,(R Z5535 u93 93),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6124,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R Z7256 u28 28),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5221 u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5619 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2953 121),Z6342,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z4774,(R Z7592 u28 28),(R (R Z515 u3 3) u15 15)⟩,⟨(R u30 Z1305 30),(R Z5332 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2342,Z5759,Z2342,Z2342⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z6538 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u30 Z666 30),Z4881,Z7790,(R u30 Z666 30)⟩,⟨(R u23 Z1568 23),(R (R Z5427 u93 93) u117 117),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2556 u117 117),Z5854,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3579,Z6779,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7098,(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5015,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z5552 u93 93),Z1937,Z1937⟩,⟨Z2836,Z6188,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z404 1),(R Z4450 u96 96),(R Z7357 u28 28),(R u1 Z404 1)⟩,⟨Z1108,(R Z5241 u96 96),Z1108,Z1108⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5635 u96 96),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3018,Z6400,Z3018,Z3018⟩⟩,⟨⟨Z547,Z4797,Z7624,Z547⟩,⟨(R Z1364 u28 28),(R Z5349 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z5786,Z2404,Z2404⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),(R Z4898 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1675 1),Z5456,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2616,(R (R Z5871 u117 117) u127 127),Z2616,Z2616⟩,⟨Z3651,Z6815,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3986,Z7166,Z141⟩,⟨(R u84 Z947 84),Z5039,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1974,(R Z5572 u93 93),Z1974,Z1974⟩,⟨(R (R Z2900 u54 54) u64 64),Z6244,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z453,Z4610,Z7421,Z453⟩,⟨(R u23 (R u7 Z1145 7) 23),Z5283,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2212 u44 44),(R (R Z5651 u96 96) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3060 121),Z6438,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4824 u93 93),(R Z7735 u28 28),(R u108 Z582 108)⟩,⟨Z1423,Z5382,Z1423,Z1423⟩,⟨(R Z2452 u127 127),Z5802,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3427,Z6654,Z3427,Z3427⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),(R Z4939 u96 96),(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,⟨(R Z1736 u36 36),Z5486,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2663 u99 99),(R Z5990 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3715,Z6885,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z288,Z4214,Z7219,Z288⟩,⟨(R u84 Z1011 84),(R Z5056 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2059,(R Z5601 u96 96),Z2059,Z2059⟩,⟨Z2926,Z6298,Z2926,Z2926⟩⟩,⟨⟨Z480,(R Z4730 u127 127),(R Z7512 u28 28),Z480⟩,⟨(R u57 Z1239 57),(R Z5313 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2280 108),(R Z5743 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3198 126),(R Z6494 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z626,Z4854,(R Z7762 u28 28),Z626⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5405,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u108 Z2498 108),(R Z5827 u127 127),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3475,Z6743,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z817 1),Z4959,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5505 u117 117) u127 127),Z1758,Z1758⟩,⟨(R u84 Z2699 84),Z6052,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3757,(R Z6910 u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3806,Z7048,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z4984 u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1899,(R Z5539 u93 93),Z1899,Z1899⟩,⟨(R u126 Z2813 126),Z6134,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4382 u93 93),(R Z7273 u99 99),(R u71 Z365 71)⟩,⟨Z1077,(R Z5226 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z5623 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2957 121),Z6354,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z522,Z4782,Z7597,Z522⟩,⟨Z1328,(R (R Z5336 u93 93) u117 117),Z1328,Z1328⟩,⟨(R u126 Z2377 126),Z5772,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z6548 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z685,(R Z4885 u117 117),(R Z7821 u99 99),Z685⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R Z5433 u96 96),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5858 u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3618,Z6785,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7113,(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5019,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1954,(R Z5557 u93 93),Z1954,Z1954⟩,⟨Z2857,(R Z6196 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4466 u96 96) u127 127),Z7398,(R u65 Z422 65)⟩,⟨Z1121,(R Z5245 u96 96),Z1121,Z1121⟩,⟨(R u108 Z2166 108),(R (R Z5639 u96 96) u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3022 57),(R Z6410 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4802,(R Z7650 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨Z1372,Z5364,Z1372,Z1372⟩,⟨(R (R Z2425 u15 15) u39 39),Z5790,(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,⟨Z3359,Z6592,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5467,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z5962,Z2629,Z2629⟩,⟨Z3670,(R Z6839 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z4010,Z7194,(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z5043 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2012 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2908,(R Z6256 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z459,Z4630,(R Z7445 u28 28),Z459⟩,⟨(R u23 Z1151 23),Z5293,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u108 Z2219 108),Z5717,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6448,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z589,(R Z4829 u96 96),(R Z7740 u28 28),Z589⟩,⟨(R u84 Z1434 84),Z5387,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5808,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3434,Z6680,Z3434,Z3434⟩⟩,⟨⟨Z788,Z4945,Z788,Z788⟩,⟨(R u100 Z1741 100),Z5492,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,Z5998,Z2667,Z2667⟩,⟨Z3722,Z6889,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z293,(R Z4262 u96 96),Z7225,Z293⟩,⟨(R u84 Z1016 84),Z5198,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u100 Z2068 100),(R Z5605 u96 96),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2930,Z6306,Z2930,Z2930⟩⟩,⟨⟨Z485,(R Z4738 u96 96),Z7531,Z485⟩,⟨(R u57 Z1250 57),Z5318,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5747 u117 117),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3204 126),(R Z6506 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4862,(R Z7769 u99 99),(R (R Z646 u69 69) u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5410,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2507,(R Z5837 u127 127),Z2507,Z2507⟩,⟨Z3491,Z6749,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z825 1),Z4963,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R Z5512 u93 93) u96 96),(R (R (R Z1788 u3 3) u36 36) u39 39),(R (R (R Z1788 u3 3) u36 36) u39 39)⟩,⟨Z2703,(R Z6062 u28 28),Z2703,Z2703⟩,⟨Z3762,(R Z6961 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z6995 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4970 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2709 100),Z6094,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 Z319 71),Z4306,Z7243,(R u71 Z319 71)⟩,⟨(R u84 Z1021 84),Z5205,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z2074 100),(R Z5612 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2946 57),Z6316,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z490,(R Z4747 u117 117),Z7538,Z490⟩,⟨(R u121 Z1271 121),(R Z5323 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,(R Z5752 u127 127),Z2308,Z2308⟩,⟨(R (R Z3232 u61 61) u64 64),Z6522,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z652,(R Z4867 u127 127),(R Z7777 u99 99),Z652⟩,⟨Z1554,(R Z5420 u93 93),Z1554,Z1554⟩,⟨(R u57 Z2518 57),Z5845,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z6756,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7073,(R u1 Z36 1)⟩,⟨(R u84 Z891 84),(R Z4989 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5545 u93 93),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2825,Z6164,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4418 u93 93) u127 127),Z7284,(R u71 Z370 71)⟩,⟨(R u30 Z1084 30),(R Z5232 u93 93),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2123 121),(R (R Z5628 u96 96) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),Z6366,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z538,Z4789,(R Z7613 u99 99),Z538⟩,⟨(R Z1340 u94 94),(R Z5342 u96 96),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2388 126),(R Z5779 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3327,(R Z6562 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z696,(R Z4890 u117 117),Z7842,Z696⟩,⟨(R u30 Z1620 30),(R Z5438 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2602,(R Z5864 u117 117),Z2602,Z2602⟩,⟨Z3635,(R Z6796 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R Z7134 u28 28),(R u65 Z69 65)⟩,⟨Z915,(R Z5025 u117 117),Z915,Z915⟩,⟨Z1963,(R Z5563 u93 93),Z1963,Z1963⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6216,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4566,Z7409,(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),(R Z5273 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z5644 u96 96),Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z6420,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,(R (R Z4813 u93 93) u96 96),(R Z7689 u28 28),Z574⟩,⟨Z1388,Z5375,Z1388,Z1388⟩,⟨Z2434,(R Z5795 u127 127),Z2434,Z2434⟩,⟨Z3380,Z6622,Z3380,Z3380⟩⟩,⟨⟨Z754,Z4931,Z754,Z754⟩,⟨Z1720,(R Z5472 u127 127),Z1720,Z1720⟩,⟨Z2644,Z5976,Z2644,Z2644⟩,⟨Z3692,(R Z6846 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4062,Z7201,(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1003 84),Z5049,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z2024 u99 99),(R (R Z5581 u93 93) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2914,Z6272,Z2914,Z2914⟩⟩,⟨⟨Z467,Z4666,(R Z7452 u28 28),Z467⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5303 u117 117),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5725,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3114 108),Z6460,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z599,(R (R Z4834 u96 96) u117 117),(R (R Z7751 u28 28) u99 99),Z599⟩,⟨(R u30 Z1450 30),(R Z5396 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u108 Z2486 108),(R Z5816 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3445,Z6710,Z3445,Z3445⟩⟩,⟨⟨Z806,Z4950,Z806,Z806⟩,⟨(R u100 Z1751 100),(R Z5498 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6020,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3738,Z6895,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z7006,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4975 u93 93) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1863 100),(R Z5532 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2732,Z6114,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z329 71),Z4330,(R Z7252 u28 28),(R u71 Z329 71)⟩,⟨(R u23 Z1038 23),(R Z5209 u96 96),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u57 Z2086 57),(R (R Z5616 u96 96) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z6328,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z497,Z4768,(R Z7589 u28 28),Z497⟩,⟨Z1288,(R Z5329 u93 93),Z1288,Z1288⟩,⟨Z2325,Z5756,Z2325,Z2325⟩,⟨(R u126 Z3301 126),Z6532,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z657,Z4874,Z7784,Z657⟩,⟨Z1560,(R Z5424 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z5851 u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6762,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,Z7079,(R u1 Z40 1)⟩,⟨Z897,Z5007,Z897,Z897⟩,⟨Z1925,(R Z5549 u93 93),Z1925,Z1925⟩,⟨Z2830,Z6182,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z395 1),(R Z4438 u96 96),(R Z7325 u99 99),(R u1 Z395 1)⟩,⟨Z1103,(R Z5237 u96 96),Z1103,Z1103⟩,⟨Z2136,(R Z5632 u96 96),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6382,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z544,Z4794,Z7620,Z544⟩,⟨Z1360,(R Z5346 u96 96),Z1360,Z1360⟩,⟨(R u126 Z2394 126),(R Z5783 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3339,Z6570,Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),(R Z4894 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),(R (R Z5442 u96 96) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R Z5868 u127 127),Z2611,Z2611⟩,⟨Z3645,(R Z6811 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,Z7140,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 Z935 23),Z5036,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1971,(R (R Z5568 u93 93) u117 117),Z1971,Z1971⟩,⟨Z2888,Z6232,Z2888,Z2888⟩⟩,⟨⟨Z444,(R Z4586 u127 127),Z7417,Z444⟩,⟨(R u23 (R u7 Z1139 7) 23),Z5279,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2207,(R (R Z5648 u96 96) u117 117),Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z6428,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z578,(R Z4821 u93 93),(R Z7716 u99 99),Z578⟩,⟨Z1392,Z5379,Z1392,Z1392⟩,⟨Z2449,Z5799,Z2449,Z2449⟩,⟨Z3422,(R Z6644 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z774,Z4935,Z774,Z774⟩,⟨Z1732,Z5478,Z1732,Z1732⟩,⟨(R Z2660 u99 99),Z5984,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3710,Z6854,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z4094,Z7210,(R (R Z270 u5 5) u8 8)⟩,⟨(R u84 Z1008 84),(R (R Z5053 u117 117) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R Z5586 u93 93) u127 127),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨Z2923,Z6288,Z2923,Z2923⟩⟩,⟨⟨Z476,(R Z4706 u127 127),Z7460,Z476⟩,⟨(R u84 Z1227 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5738,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z4849,(R Z7757 u28 28),(R (R Z620 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5401,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u108 Z2493 108),Z5821,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3470,(R Z6738 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z810 u96 96),Z4955,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1755,(R Z5502 u127 127),Z1755,Z1755⟩,⟨(R u100 Z2695 100),Z6040,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3753,Z6900,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7042,(R u65 Z25 65)⟩,⟨Z864,(R Z4980 u96 96),Z864,Z864⟩,⟨Z1879,(R Z5536 u93 93),Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),Z6126,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4362,Z7260,(R u71 Z362 71)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5222 u93 93) u96 96),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u57 Z2097 57),(R Z5620 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2954 121),Z6348,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z4778,(R Z7594 u28 28),(R (R Z518 u3 3) u15 15)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5333 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2344,Z5761,Z2344,Z2344⟩,⟨Z3317,(R (R Z6542 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z679,(R Z4882 u127 127),Z7794,Z679⟩,⟨(R u23 Z1571 23),(R Z5428 u93 93),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2560,Z5855,Z2560,Z2560⟩,⟨Z3591,Z6780,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R Z7100 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z5016,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5553 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u23 Z2838 23),Z6190,(R u23 Z2838 23),(R u23 Z2838 23)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4454 u96 96) u117 117),(R Z7360 u28 28),(R u65 Z415 65)⟩,⟨Z1112,(R Z5242 u96 96),Z1112,Z1112⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5636 u96 96),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),Z6404,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z548,(R Z4798 u127 127),Z7630,Z548⟩,⟨(R Z1365 u28 28),(R Z5350 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2407,(R Z5787 u127 127),Z2407,Z2407⟩,⟨Z3353,Z6582,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R Z4899 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z5460 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z5872 u127 127),Z2619,Z2619⟩,⟨Z3661,Z6816,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z3990,(R Z7178 u28 28),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z952 84),Z5040,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1975,(R (R Z5573 u93 93) u117 117),Z1975,Z1975⟩,⟨(R (R Z2902 u54 54) u64 64),Z6248,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z454,Z4614,(R Z7424 u28 28),Z454⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5285,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2213 u44 44),(R (R Z5652 u96 96) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3069 u127 127),Z6440,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z4825 u93 93) u127 127),(R Z7736 u28 28),(R u108 Z585 108)⟩,⟨Z1424,Z5383,Z1424,Z1424⟩,⟨(R Z2453 u127 127),Z5804,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3428,Z6664,Z3428,Z3428⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),Z4941,(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1738 u36 36),(R Z5487 u127 127),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2664 u99 99),(R Z5992 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3716,Z6886,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z290,Z4226,(R Z7220 u99 99),Z290⟩,⟨(R u84 Z1013 84),Z5193,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z2061 100),(R Z5602 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2927,Z6300,Z2927,Z2927⟩⟩,⟨⟨Z482,Z4735,(R Z7522 u28 28),Z482⟩,⟨(R u57 Z1242 57),(R Z5314 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5744,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 Z3200 126),Z6498,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z629,(R Z4855 u117 117),(R Z7766 u28 28),Z629⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5406,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u108 Z2499 108),Z5829,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3486,Z6745,Z3486,Z3486⟩⟩,⟨⟨(R u1 Z819 1),Z4960,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1763,(R Z5508 u127 127),Z1763,Z1763⟩,⟨(R u100 Z2700 100),Z6054,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3758,Z6912,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,Z7050,(R u65 Z32 65)⟩,⟨(R Z886 u20 20),(R Z4985 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1902,(R Z5540 u93 93),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z6136,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4386 u93 93),(R Z7275 u99 99),(R u71 Z366 71)⟩,⟨(R u30 Z1078 30),(R Z5228 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2115 121),(R (R Z5624 u96 96) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),Z6356,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z525,Z4784,Z7600,Z525⟩,⟨(R Z1336 u94 94),(R Z5337 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),(R Z5773 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3322,(R Z6550 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z687,Z4886,(R Z7822 u99 99),Z687⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5434 u96 96),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5859 u117 117) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3619,(R Z6786 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7118 u28 28),(R u65 Z65 65)⟩,⟨Z907,(R Z5020 u127 127),Z907,Z907⟩,⟨Z1956,(R (R Z5558 u93 93) u127 127),Z1956,Z1956⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6198,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4534,(R Z7401 u28 28),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),(R (R Z5246 u96 96) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2171,(R Z5640 u96 96),Z2171,Z2171⟩,⟨(R u57 Z3029 57),(R Z6412 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4803,Z7652,(R (R Z570 u28 28) u44 44)⟩,⟨Z1373,Z5366,Z1373,Z1373⟩,⟨(R (R Z2426 u15 15) u39 39),Z5791,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3372,Z6594,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z5964,Z2632,Z2632⟩,⟨Z3672,(R Z6840 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36),Z4014,(R Z7195 u99 99),(R (R (R (R Z166 u3 3) u8 8) u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5044,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2013 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2910,Z6258,Z2910,Z2910⟩⟩,⟨⟨Z460,Z4642,(R (R Z7446 u28 28) u99 99),Z460⟩,⟨Z1182,(R Z5297 u127 127),Z1182,Z1182⟩,⟨(R u108 Z2221 108),Z5720,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6450,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4830 u96 96),(R Z7742 u28 28),(R u108 Z590 108)⟩,⟨(R u84 Z1435 84),(R Z5389 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5809,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3437,Z6682,Z3437,Z3437⟩⟩,⟨⟨Z795,Z4946,Z795,Z795⟩,⟨Z1744,(R Z5493 u127 127),Z1744,Z1744⟩,⟨Z2668,(R Z6002 u99 99),Z2668,Z2668⟩,⟨Z3724,Z6890,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4274,Z7226,(R Z294 u69 69)⟩,⟨(R u84 Z1017 84),Z5199,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u100 Z2069 100),(R (R Z5607 u96 96) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2939 57),Z6308,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z486,Z4742,(R Z7532 u99 99),Z486⟩,⟨(R u57 Z1251 57),Z5319,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5748 u117 117),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u126 Z3205 126),(R Z6508 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4863,Z7771,(R Z647 u69 69)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5411 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3493,Z6750,Z3493,Z3493⟩⟩,⟨⟨(R u1 Z827 1),(R Z4965 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5513 u93 93) u96 96),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u100 Z2704 100),Z6068,(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3763,(R Z6964 u99 99),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z6996 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4971 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5518 u93 93) u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u84 Z2710 84),Z6100,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4310 u127 127),(R Z7248 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1022 84),Z5206,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z2075 100),(R (R Z5613 u96 96) u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2947 57),Z6318,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z491,Z4748,(R Z7568 u28 28),Z491⟩,⟨(R u121 Z1276 121),Z5324,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z5753,Z2310,Z2310⟩,⟨(R (R Z3233 u61 61) u64 64),Z6524,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4868,(R Z7779 u99 99),Z653⟩,⟨(R u23 Z1555 23),(R Z5421 u93 93),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u57 Z2522 57),(R Z5846 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3538,(R Z6757 u99 99),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z7074,(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R (R Z4990 u96 96) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5546 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2826,Z6172,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4426 u96 96),Z7285,Z387⟩,⟨(R u30 Z1087 30),(R Z5233 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2125 121),(R Z5629 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,Z4790,(R Z7615 u99 99),Z540⟩,⟨Z1341,(R Z5343 u96 96),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z5780,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3333,(R Z6564 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z699 u94 94),Z4891,Z7846,(R Z699 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5439 u96 96) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2607,(R (R Z5865 u117 117) u127 127),Z2607,Z2607⟩,⟨Z3641,Z6807,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7135 u28 28),(R u65 Z70 65)⟩,⟨Z917,Z5026,Z917,Z917⟩,⟨Z1965,(R (R Z5565 u93 93) u127 127),Z1965,Z1965⟩,⟨Z2878,Z6222,Z2878,Z2878⟩⟩,⟨⟨Z436,Z4570,(R Z7413 u28 28),Z436⟩,⟨(R u23 (R u7 Z1132 7) 23),Z5275,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2200,(R Z5645 u96 96),Z2200,Z2200⟩,⟨(R u57 Z3034 57),(R Z6422 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z575,(R Z4816 u93 93),(R Z7692 u28 28),Z575⟩,⟨Z1389,Z5376,Z1389,Z1389⟩,⟨Z2438,Z5796,Z2438,Z2438⟩,⟨Z3413,(R Z6632 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z758,Z4932,Z758,Z758⟩,⟨Z1729,Z5475,Z1729,Z1729⟩,⟨Z2646,Z5978,Z2646,Z2646⟩,⟨Z3696,(R Z6847 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z247,(R Z4066 u93 93),Z7202,Z247⟩,⟨(R u84 Z1004 84),(R Z5050 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2030,(R (R Z5582 u93 93) u117 117),Z2030,Z2030⟩,⟨Z2916,Z6276,Z2916,Z2916⟩⟩,⟨⟨Z469,(R Z4670 u127 127),Z7453,Z469⟩,⟨(R u84 Z1220 84),Z5304,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2272 108),(R Z5731 u127 127),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3116 108),(R Z6468 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z606,(R Z4835 u96 96),(R (R Z7752 u28 28) u99 99),Z606⟩,⟨(R u30 Z1455 30),Z5397,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u108 Z2487 108),Z5817,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3446,Z6713,Z3446,Z3446⟩⟩,⟨⟨(R Z807 u96 96),(R Z4951 u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1752 100),(R Z5499 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6022,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3739,Z6896,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7008,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4976 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5533 u93 93),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2735,Z6118,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z331 71),Z4334,(R Z7254 u28 28),(R u71 Z331 71)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5212,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5617 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6338,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,(R Z4770 u93 93),(R (R Z7590 u28 28) u99 99),Z503⟩,⟨(R u30 Z1293 30),(R Z5330 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2332,(R Z5757 u117 117),Z2332,Z2332⟩,⟨(R u126 Z3302 126),(R Z6534 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R Z4875 u127 127),Z7788,Z663⟩,⟨(R u23 Z1564 23),(R Z5425 u93 93),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u121 Z2547 121),(R Z5852 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6763,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3841,Z7080,(R u1 Z41 1)⟩,⟨Z899,Z5009,Z899,Z899⟩,⟨Z1928,(R (R Z5550 u93 93) u127 127),Z1928,Z1928⟩,⟨(R u23 Z2832 23),Z6184,(R u23 Z2832 23),(R u23 Z2832 23)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4442 u96 96),Z7329,(R u1 Z398 1)⟩,⟨Z1105,(R Z5238 u96 96),Z1105,Z1105⟩,⟨Z2145,(R Z5633 u96 96),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6392,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z545,(R Z4795 u117 117),Z7621,Z545⟩,⟨(R Z1362 u28 28),(R Z5347 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z5784 u117 117),Z2401,Z2401⟩,⟨Z3341,(R Z6574 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z4895,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1668 1),Z5454,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2612,(R Z5869 u117 117),Z2612,Z2612⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,Z7142,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z941 u3 3) u20 20),Z5037,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1972,(R Z5569 u93 93),Z1972,Z1972⟩,⟨Z2897,Z6236,Z2897,Z2897⟩⟩,⟨⟨Z450,Z4594,Z7418,Z450⟩,⟨(R u23 (R u7 Z1141 7) 23),Z5280,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2209,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2209,Z2209⟩,⟨(R u121 Z3058 121),Z6430,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4822 u93 93) u117 117),(R Z7733 u28 28),(R u108 Z579 108)⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨(R Z2450 u127 127),Z5800,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3424,(R Z6646 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z777,Z4937,Z777,Z777⟩,⟨(R Z1734 u36 36),Z5479,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2661,Z5986,Z2661,Z2661⟩,⟨Z3712,Z6855,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z4114,Z7213,(R (R Z271 u5 5) u8 8)⟩,⟨(R u84 Z1009 84),Z5054,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),(R Z5598 u96 96),(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨Z2924,Z6292,Z2924,Z2924⟩⟩,⟨⟨Z477,(R Z4714 u117 117),(R Z7491 u28 28),Z477⟩,⟨(R (R Z1232 u87 87) u96 96),Z5310,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5740,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u126 Z3195 126),Z6486,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z4850,(R Z7760 u28 28),(R (R Z621 u5 5) u15 15)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5402 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2495,(R Z5822 u127 127),Z2495,Z2495⟩,⟨Z3471,Z6739,Z3471,Z3471⟩⟩,⟨⟨Z811,Z4956,Z811,Z811⟩,⟨Z1756,(R Z5503 u117 117),Z1756,Z1756⟩,⟨(R u84 Z2696 84),Z6042,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3754,Z6903,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R Z7043 u28 28),(R u65 Z26 65)⟩,⟨Z873,(R Z4981 u96 96),Z873,Z873⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5537 u93 93),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2809 126),(R Z6130 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4366 u127 127),Z7263,(R u71 Z363 71)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5224 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2099 57),(R (R Z5621 u96 96) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2955 121),Z6350,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z4779,(R Z7595 u28 28),(R (R Z519 u3 3) u15 15)⟩,⟨Z1317,(R Z5334 u93 93),Z1317,Z1317⟩,⟨Z2345,Z5766,Z2345,Z2345⟩,⟨Z3318,(R (R Z6544 u28 28) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z680,Z4883,Z7795,Z680⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R Z5429 u93 93),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨Z2570,(R Z5856 u127 127),Z2570,Z2570⟩,⟨Z3602,(R Z6783 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7102,(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R Z5017 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1951,(R (R Z5555 u93 93) u117 117),Z1951,Z1951⟩,⟨(R u23 Z2840 23),Z6192,(R u23 Z2840 23),(R u23 Z2840 23)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4458 u96 96),Z7365,(R u65 Z418 65)⟩,⟨Z1114,(R (R Z5243 u96 96) u117 117),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5637 u96 96) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z6406,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4799 u93 93),Z7631,Z551⟩,⟨(R Z1366 u28 28),(R (R Z5351 u96 96) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,(R Z5788 u127 127),Z2413,Z2413⟩,⟨Z3355,Z6584,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),Z4901,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z5956,Z2620,Z2620⟩,⟨Z3663,Z6817,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u36 36),(R Z3994 u93 93),Z7189,(R (R (R Z163 u3 3) u8 8) u36 36)⟩,⟨(R Z969 u87 87),(R Z5041 u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1976,(R Z5574 u93 93),Z1976,Z1976⟩,⟨(R (R Z2904 u54 54) u64 64),Z6252,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z455,(R Z4618 u127 127),Z7425,Z455⟩,⟨(R u23 (R u7 Z1148 7) 23),Z5287,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R Z2214 u44 44),Z5708,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6442,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z587 108),(R Z4827 u96 96),(R Z7738 u28 28),(R u108 Z587 108)⟩,⟨(R u84 Z1428 84),Z5384,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,Z5805,Z2454,Z2454⟩,⟨Z3430,Z6666,Z3430,Z3430⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z4942,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,⟨(R u100 Z1739 100),Z5488,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2665 u99 99),Z5994,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3718,Z6887,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z291,Z4246,Z7222,Z291⟩,⟨(R u84 Z1014 84),(R Z5194 u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z2062 100),(R Z5603 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2928,Z6302,Z2928,Z2928⟩⟩,⟨⟨Z483,Z4736,(R Z7526 u28 28),Z483⟩,⟨(R u57 Z1244 57),Z5316,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5745,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u126 Z3201 126),Z6500,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z632,Z4857,(R Z7767 u28 28),Z632⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5407 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2500,(R Z5831 u127 127),Z2500,Z2500⟩,⟨Z3488,Z6746,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z821 1),Z4961,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1779,(R (R Z5510 u93 93) u96 96),Z1779,Z1779⟩,⟨(R u84 Z2701 84),Z6058,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3759,Z6915,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,Z7051,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z4986 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1908,(R (R Z5541 u93 93) u127 127),Z1908,Z1908⟩,⟨(R u126 Z2816 126),(R Z6142 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4394 u93 93),(R Z7276 u99 99),(R u71 Z367 71)⟩,⟨Z1079,(R Z5229 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z5625 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),Z6358,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z531,(R Z4785 u93 93),Z7603,Z531⟩,⟨(R Z1337 u94 94),(R Z5338 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2382 126),Z5774,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,(R Z6552 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z689,Z4887,(R Z7824 u99 99),Z689⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5435 u96 96),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2584 u58 58),Z5860,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3620,Z6788,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7123,(R u65 Z66 65)⟩,⟨Z908,Z5022,Z908,Z908⟩,⟨Z1957,(R Z5559 u93 93),Z1957,Z1957⟩,⟨(R (R Z2874 u87 87) u117 117),Z6200,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4546,Z7402,(R u65 Z427 65)⟩,⟨(R Z1124 u94 94),Z5266,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u108 Z2175 108),(R Z5641 u96 96),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u57 Z3030 57),Z6414,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4806,Z7655,(R (R Z571 u28 28) u44 44)⟩,⟨Z1375,Z5368,Z1375,Z1375⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z5792 u117 117),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3373,Z6596,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),(R Z4923 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u99 99),(R Z5469 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2634,Z5968,Z2634,Z2634⟩,⟨Z3689,(R (R Z6841 u28 28) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4022,Z7197,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1000 84),Z5045,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2018 71),(R Z5578 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2911,Z6260,Z2911,Z2911⟩⟩,⟨⟨Z461,Z4650,(R Z7448 u28 28),Z461⟩,⟨(R u23 Z1184 23),Z5298,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 Z2222 108),(R Z5721 u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6452,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4831 u96 96),(R Z7743 u28 28),(R u108 Z591 108)⟩,⟨(R u84 Z1440 84),Z5390,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5810 u127 127),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3439,Z6702,Z3439,Z3439⟩⟩,⟨⟨Z797,Z4947,Z797,Z797⟩,⟨Z1746,Z5494,Z1746,Z1746⟩,⟨Z2671,Z6008,Z2671,Z2671⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4278,(R Z7231 u99 99),(R Z295 u69 69)⟩,⟨(R u84 Z1018 84),Z5200,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2070,(R Z5608 u96 96),Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z6310 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z487,Z4744,Z7534,Z487⟩,⟨(R u57 Z1253 57),Z5320,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5749 u117 117) u127 127),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u126 Z3207 126),Z6510,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z4864 u117 117),Z7773,(R (R Z649 u69 69) u93 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5415,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2512 57),Z5840,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3495,Z6751,Z3495,Z3495⟩⟩,⟨⟨Z833,(R (R Z4966 u93 93) u96 96),Z833,Z833⟩,⟨(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R Z5514 u93 93) u96 96),(R (R (R Z1790 u3 3) u36 36) u39 39),(R (R (R Z1790 u3 3) u36 36) u39 39)⟩,⟨(R u84 Z2705 84),Z6080,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3775,Z6968,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36660 ok36660)
