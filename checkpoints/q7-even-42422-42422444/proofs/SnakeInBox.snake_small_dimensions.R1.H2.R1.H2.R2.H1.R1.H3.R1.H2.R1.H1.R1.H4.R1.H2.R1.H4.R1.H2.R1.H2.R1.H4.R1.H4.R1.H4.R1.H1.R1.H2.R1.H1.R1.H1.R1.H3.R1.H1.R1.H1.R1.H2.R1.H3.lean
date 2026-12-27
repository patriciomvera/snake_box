import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s39273 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 972858889278324756) (lf 90117)) (node (lf 53328528777241) (lf 8486313005409049673752) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159877) (lf 864785692495446060) (lf 7047159877) (lf 7047159877)) (node (lf 9076870068535266394310) (lf 8855446078252865290324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1269899) (lf 83571339624459) (lf 8191237156723686408214) (lf 1269899)) (node (lf 97318390292621) (lf 126454307012636) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 8855301945472603127860) (lf 16040730831) (lf 16040730831)) (node (lf 62129722499121) (lf 136347898544234) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936845489248239752) (lf 98965106933812) (lf 7969930278730879074340) (lf 936845489248239752)) (node (lf 3557187605) (lf 1116978477548650524) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 918834387998048310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007723) (lf 8781397851398063046664) (lf 1007723) (lf 1007723))) (node (node (lf 2214797335) (lf 9060728922) (lf 7969930293024530235454) (lf 2214797335)) (node (lf 106115691372703) (lf 13690945612) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 8486511185782886891584) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 738667307118886924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3506545) (lf 7674737328758622568468) (lf 1204359)) (node (lf 11476983971) (lf 8265006119719660945432) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 954857685043019820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084387) (lf 8456454230) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 112711552966797) (lf 11543085067) (lf 747682203089240090) (lf 112711552966797)) (node (lf 4228259887) (lf 7527082315773431414812) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 954862084163272756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919390896) (lf 630578716770140168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801122323) (lf 1035927978913873974) (lf 7969930279830390702118) (lf 46732801122323)) (node (lf 105015642841255) (lf 1116978477951549468) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 1008906378532306998) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 8191237149027105013768) (lf 3260675) (lf 3260675))) (node (node (lf 118757524684948) (lf 136347495776267) (lf 8191327254005001420868) (lf 118757524684948)) (node (lf 1581232) (lf 15033172054) (lf 1581232) (lf 1581232)) (node (lf 123709823844560) (lf 8265096220299510841420) (lf 123709823844560) (lf 123709823844560)) (node (lf 3277113) (lf 7969759128750899150860) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 882787994900365334) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 9150539907251877609496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1116987273641672748) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177933) (lf 123152416637018) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187979) (lf 14228217940) (lf 882796790993436704) (lf 1187979)) (node (lf 16040452263) (lf 8855256896282189807644) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 98964502954036) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 6493929528659879837704) (lf 1859763) (lf 1859763))) (node (node (lf 117108525703317) (lf 112155958018059) (lf 8781541985277836836906) (lf 117108525703317)) (node (lf 8120705079) (lf 116560312827956) (lf 8120705079) (lf 8120705079)) (node (lf 52232909840411) (lf 1080963974583681078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 8781623031379431981064) (lf 3244303) (lf 3244303))) (node (node (lf 33537050976269) (lf 702645113209454616) (lf 7969930299621600002122) (lf 33537050976269)) (node (lf 5704884293) (lf 15435907174) (lf 5704884293) (lf 5704884293)) (node (lf 15906414757) (lf 1080976068271882316) (lf 15906414757) (lf 15906414757)) (node (lf 3490121) (lf 7674737324360576057356) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 810731504870522904) (lf 7231916392896497319958) (lf 1122439)) (node (lf 11745468587) (lf 1035911484293300248) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7527091336166825705524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 9150621011627589025888) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 16643981323) (lf 1071964470836232224) (lf 1140957193)) (node (lf 1080969475564880044) (lf 8265096193911231774748) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 117112149942421) (lf 7527136373262611120182) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 936823494652723208) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 116556688949259) (lf 7969930285327948841008) (lf 84022336846697872777953286)) (node (lf 4362575925) (lf 12214681654) (lf 4362575925) (lf 4362575925)) (node (lf 69825498701915) (lf 8855392024062220468288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 8191020978444014092300) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 7527046284777389129752) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 810742498040643628) (lf 126457193447558) (lf 126457193447558)) (node (lf 108203214782563847118569510) (lf 1080976069211586636) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408215) (lf 7231799298206673846292) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 7305676346494193844244) (lf 286731)) (node (lf 87045020344130017658339344) (lf 7527091320773662916632) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5973352457) (lf 8855301941074556616748) (lf 5973352457) (lf 5973352457)) (node (lf 9076870068535266164902) (lf 9150621005030519259220) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 810733698323546123) (lf 8191246163922941165590) (lf 42334217707533)) (node (lf 97318390243469) (lf 10470015004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 918833285802065972) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510795824) (lf 972854493581082636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812127763) (lf 98963160465419) (lf 7674701309857208188966) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 8855446047466539712540) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401685) (lf 8486457137089800208438) (lf 5973401685) (lf 5973401685)) (node (lf 1711434936395595836) (lf 7231916385199915925512) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 2214797333) (lf 123152416636939) (lf 8781695118660283990078) (lf 2214797333)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1008911878103760960) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391789) (lf 909804095509102604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335435) (lf 3506547) (lf 7674755343157132083220) (lf 1335435)) (node (lf 1351717) (lf 918817892639277080) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 8855392013067104190508) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288176133265261609002) (lf 1117015860944044118) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046286980976582794) (lf 12080021515) (lf 6494019610548032061466) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 8486313007608072929308) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 98962087002164) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 7674476113383164837896) (lf 958563) (lf 958563))) (node (node (lf 29139004465157) (lf 100064014286859) (lf 8191327237512327004198) (lf 29139004465157)) (node (lf 135802505322663) (lf 112161729380396) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288921) (lf 1116992771199811638) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 7969885227341442498568) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 85772107743256) (lf 8781695121958818873412) (lf 1269787)) (node (lf 5033746499) (lf 1032278) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 9150539935839179931724) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 7231916387398939181068) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 999881586956828694) (lf 13221568645)) (node (lf 100617059360931) (lf 1116976278525362200) (lf 100617059360931) (lf 100617059360931)) (node (lf 121509793849541) (lf 8855446056262632734764) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 126450951569498) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 15033171979) (lf 855780690384781344) (lf 1695889)) (node (lf 11215908654132681342992) (lf 7822284264148849655836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 9150593965840568942644) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 7453160220494521352200) (lf 958549) (lf 958549))) (node (node (lf 99516339626117) (lf 1008918473160097803) (lf 8781587021274110623786) (lf 99516339626117)) (node (lf 8120606745) (lf 126455917625396) (lf 8120606745) (lf 8120606745)) (node (lf 12765696389844702937114) (lf 918839883140268096) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 105563317338136) (lf 8191327260602071187536) (lf 86322065875085)) (node (lf 14295802051) (lf 16107044970) (lf 14295802051) (lf 14295802051)) (node (lf 129757540286628) (lf 1008918473831350348) (lf 129757540286628) (lf 129757540286628)) (node (lf 3391821) (lf 7674755338759085572108) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9739988966106397196292) (lf 954846692946640920) (lf 8781442895090918227990) (lf 9739988966106397196292)) (node (lf 1417261) (lf 1116976278525526040) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8264961099116549947444) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 123153758896224) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2214731785) (lf 918828887084204043) (lf 1044943972181000224) (lf 2214731785)) (node (lf 1466419) (lf 9150539909450900865052) (lf 1466419) (lf 1466419)) (node (lf 990910679573217476) (lf 8265006136212335362102) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136356019617974) (lf 1071931485487104008) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 100615582834835) (lf 123151745466379) (lf 8191327243009885143088) (lf 100615582834835)) (node (lf 4094074909) (lf 112163071557696) (lf 4094074909) (lf 4094074909)) (node (lf 69825498701855) (lf 1008911876090413120) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 7231799293808627335180) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8264916047727113371672) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 7084369473998944649260) (lf 5973270597) (lf 5973270597)) (node (lf 131407277777095) (lf 1035944469373567060) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 8191029990041315360788) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3162479) (lf 7305703368091958116372) (lf 548899)) (node (lf 1335331) (lf 8264961083723387158552) (lf 1335331) (lf 1335331)) (node (lf 12101460473105837752328) (lf 918828887755554860) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7584161895) (lf 116556689129556) (lf 7584161895) (lf 7584161895))) (node (node (lf 81000833945388945089052676) (lf 954848891969896476) (lf 7969930271034297679894) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 774704903854850076) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223439) (lf 918833287144243252) (lf 6510223439) (lf 6510223439)) (node (lf 132507192074417) (lf 936845487368699952) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 98964502642699) (lf 7305793449980110340134) (lf 14161191059)) (node (lf 99517749035156) (lf 8855473069064303984668) (lf 99517749035156) (lf 99517749035156)) (node (lf 66526963769431) (lf 954863185017077814) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7305766411889671651336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959257) (lf 1117015860944044043) (lf 8560181070686570725444) (lf 5972959257)) (node (lf 4362592289) (lf 14227816532) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212121) (lf 1035933475868033088) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 7231871351402665394188) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3424633) (lf 8191327227616722354196) (lf 1597603)) (node (lf 12148056227) (lf 918817893981454360) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 1008900880974135340) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 126452293746774) (lf 1941613) (lf 1941613))) (node (node (lf 385041) (lf 12214951990) (lf 7969786158045244817434) (lf 385041)) (node (lf 11879702699) (lf 810733703289798684) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670284) (lf 1080962874132316212) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 666607513789169672) (lf 811091) (lf 811091))) (node (node (lf 86321931657363) (lf 105559156588555) (lf 7231916403891613597738) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 123156845821996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622493337) (lf 8855446061760190873654) (lf 123709622493337) (lf 123709622493337)) (node (lf 3260681) (lf 7674755336560062316552) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 7526974227183351070744) (lf 8560226107782356140102) (lf 10537361555)) (node (lf 15235326147) (lf 16107044954) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 1035940071327055948) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 7969786150348663422988) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 7231871356900223533078) (lf 11074183301)) (node (lf 1035923583015338118) (lf 83569997987864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 8855473077860397006892) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574823) (lf 131948912394330) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302663) (lf 868363) (lf 999895880608120864) (lf 1302663)) (node (lf 106114751783085) (lf 864776897476165660) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623812) (lf 9150620987438333214772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147495) (lf 8559964864919107715080) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 116557292945492) (lf 8191210149419573297200) (lf 6641530511650192507012)) (node (lf 12819259563) (lf 12080627764) (lf 12819259563) (lf 12819259563)) (node (lf 15101305037) (lf 8855355995265201438784) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 6272559594774731063308) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 10201284632) (lf 8781650092559614853200) (lf 86321998758028)) (node (lf 14295801989) (lf 16107159664) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 1035940071595622476) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 7969930265536739541004) (lf 3342673) (lf 3342673)))) (node (node (node (lf 83572078723204) (lf 83568923705355) (lf 7969849206241004863510) (lf 83572078723204)) (node (lf 24741897609229) (lf 98966515908636) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 819754096684089396) (lf 6375989323) (lf 6375989323)) (node (lf 131957436039342) (lf 1080990361923174502) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436088337) (lf 819754097288069172) (lf 1044949469739221024) (lf 5436088337)) (node (lf 12148170915) (lf 1035913683047989276) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573102740) (lf 7822338321638029361206) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13872496543863466164312) (lf 6272640657369000624136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 711652314142883974) (lf 136348502523990) (lf 7305793463174249873470) (lf 711652314142883974)) (node (lf 11732417495893667069982) (lf 123158187999296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364418591) (lf 1116998268757917760) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293473) (lf 7969669056758351577100) (lf 3293473) (lf 3293473))) (node (node (lf 10671579287) (lf 774702707247513624) (lf 10671579287) (lf 10671579287)) (node (lf 7047094343) (lf 8264961094718503436332) (lf 7047094343) (lf 7047094343)) (node (lf 128108608413863) (lf 1008922871206723668) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7305604288900155785236) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 7305793440084505690132) (lf 1204357)) (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 918828889097732140) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 126450683035734) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552868493) (lf 85769020735499) (lf 8191327228716233981974) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 9150359765465805717532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 954862082821095476) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057660081) (lf 999913474338046032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 100064618561590) (lf 7674737338654227218470) (lf 12013756563)) (node (lf 4228309031) (lf 1116978477548781596) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882073) (lf 100062672371766) (lf 66526426882073) (lf 66526426882073)) (node (lf 14093884496544365527102) (lf 7305793433487435923464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119307280507017) (lf 126452897923174) (lf 7969930296323065118788) (lf 119307280507017)) (node (lf 12953567408) (lf 131955623329876) (lf 12953567408) (lf 12953567408)) (node (lf 1013431976714764496) (lf 1080969472141819968) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 7010528436916257636364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 6125012669280108625942) (lf 1409359877)) (node (lf 12148056197) (lf 954846689926742040) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531386436) (lf 1008900880974168108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 1117024657037197398) (lf 7584194637) (lf 7584194637))) (node (node (lf 385055) (lf 13691314252) (lf 8781541976481743814682) (lf 385055)) (node (lf 11745452199) (lf 819740899860201500) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 1035926877187555380) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023651) (lf 7969660047360073564168) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670547) (lf 105560230330379) (lf 8560172049193664806954) (lf 117108525670547)) (node (lf 4362526773) (lf 11543756844) (lf 4362526773) (lf 4362526773)) (node (lf 123159866671256) (lf 8855473083357955145782) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244301) (lf 8560226073697495678984) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8486204919017992585240) (lf 8781623065464292442182) (lf 18143888236557)) (node (lf 14161633475) (lf 15033253984) (lf 14161633475) (lf 14161633475)) (node (lf 15235326117) (lf 112158642454604) (lf 15235326117) (lf 15235326117)) (node (lf 3293511) (lf 7674728317161321299980) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 702645106632753163) (lf 6494019608349008805910) (lf 73735)) (node (lf 1400875) (lf 1008889886529028120) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 9150666019036560490540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 131949851967578) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 16107044875) (lf 891820483057057824) (lf 1695903)) (node (lf 132504104607917) (lf 8486421093999130017820) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486509076) (lf 98964503085108) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523800663) (lf 747672307484590088) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957683957892) (lf 1008922871206674443) (lf 7674737344151785357360) (lf 7822230220957683957892)) (node (lf 12752142490) (lf 12214517814) (lf 12752142490) (lf 12752142490)) (node (lf 14832738461) (lf 954868680159297600) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 7305577262904345001996) (lf 3244315) (lf 3244315))) (node (node (lf 120956816359564) (lf 131951596797976) (lf 8781695132953935151192) (lf 120956816359564)) (node (lf 98531217821735768159698950) (lf 7822230229749414133804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1080976068272013388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 8781623033578455236620) (lf 3473749) (lf 3473749)))) (node (node (node (lf 221195) (lf 83569997447179) (lf 7305793441184017317910) (lf 221195)) (node (lf 90673421238059478307651596) (lf 116558702215196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 864790090541957172) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946225) (lf 1080990362862747750) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14026940557) (lf 954862086109429812) (lf 7969759141945038684196) (lf 14026940557)) (node (lf 12282388627) (lf 1008892084881145884) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 8486421108292781178934) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712122584) (lf 7453232278088559411208) (lf 16712122584) (lf 16712122584))) (node (node (lf 1253401) (lf 7114276875) (lf 7969885257028256448574) (lf 1253401)) (node (lf 12953575607) (lf 136352327729216) (lf 12953575607) (lf 12953575607)) (node (lf 123160269275294) (lf 105560230543424) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 14966579351) (lf 7822230218754297856024) (lf 14966579351) (lf 14966579351)) (node (lf 7047012361) (lf 9150404810258172526636) (lf 7047012361) (lf 7047012361)) (node (lf 135805726941383) (lf 1117009263874228308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408225) (lf 855765297221861396) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 999880487445200916) (lf 155653)) (node (lf 53328528777233) (lf 8855247886883911794712) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973254153) (lf 8265006130714777223212) (lf 5973254153) (lf 5973254153)) (node (lf 9076870068535266394278) (lf 9150593983432754987092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1400971) (lf 10469212171) (lf 8781532967083465801750) (lf 1400971)) (node (lf 130304007577771) (lf 10469851164) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 9150449850652492824628) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 1117024657439916144) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 98962086723595) (lf 7231916401692590342182) (lf 1204243)) (node (lf 4094074917) (lf 85770363420700) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038389123694614) (lf 954863182332723254) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1007707) (lf 7674611221371986198536) (lf 1007707) (lf 1007707))) (node (node (lf 48930482233367) (lf 8456454155) (lf 8191291221909447508030) (lf 48930482233367)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018337) (lf 1008911876761583680) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 765688905285763084) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3359091) (lf 7969885233938512265236) (lf 1335431)) (node (lf 12013854883) (lf 9150449835259330035736) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 8265096202707324796972) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076801099) (lf 1035951066443415638) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 882790193923620890) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 7822230220953321111580) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 8855392017465150701620) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 6124949611188743929864) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 29139004497941) (lf 1080963973643681803) (lf 8191291208715307974694) (lf 29139004497941)) (node (lf 105015642841239) (lf 98967589650476) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 1035927976699183158) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 8560172030501967134728) (lf 3318163) (lf 3318163))) (node (node (lf 972861642219094152) (lf 8456585227) (lf 8560262135479863541828) (lf 972861642219094152)) (node (lf 1597507) (lf 15435874390) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 8486457149184428113996) (lf 1859683) (lf 1859683)) (node (lf 3309881) (lf 8191120057635816423436) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 891795194289324054) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 954846692342661144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301387) (lf 94566456442924) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177901) (lf 1080987063388209242) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 1106006) (lf 936839987327189024) (lf 1187975)) (node (lf 16040583343) (lf 9150404801462079504412) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8486511179185817124916) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7010438362724686807048) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190661) (lf 112159246467148) (lf 7674755355251759988778) (lf 99516071190661)) (node (lf 8120623129) (lf 12080300084) (lf 8120623129) (lf 8120623129)) (node (lf 50033349713947) (lf 1116992771602710582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8560289124092278980616) (lf 3260687) (lf 3260687))) (node (node (lf 10478020867438799962132) (lf 94568200896536) (lf 8191291228506517274698) (lf 10478020867438799962132)) (node (lf 5704818693) (lf 131956831289446) (lf 5704818693) (lf 5704818693)) (node (lf 129757943185604) (lf 1117004865827717196) (lf 129757943185604) (lf 129757943185604)) (node (lf 3293515) (lf 7969885229540465754124) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 7305703369191469744150) (lf 1237127)) (node (lf 11611234467) (lf 8855473066865280729112) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 7822239241346715402292) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110621361578709332299202606) (lf 1035951068054077536) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214731789) (lf 16644137080) (lf 936857579513495584) (lf 2214731789)) (node (lf 1080961229026328720) (lf 8486457122796149047324) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121510599237829) (lf 7822284278442500816950) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 972852292208558088) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517438318590189256710) (lf 9060434006) (lf 8191291214212866113584) (lf 84023517438318590189256710)) (node (lf 4362575917) (lf 131953610063926) (lf 4362575917) (lf 4362575917)) (node (lf 53332690001999) (lf 9150539929242110165056) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 7822194189957278826520) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 8855247897879028072492) (lf 126457663250566) (lf 126457663250566)) (node (lf 128108608643271) (lf 1117004866230616140) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 7305586274501646270484) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 8781415872393642328084) (lf 548875)) (node (lf 87046200935750735069642768) (lf 7822239225953552613400) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094281) (lf 9150449846254446313516) (lf 7047094281) (lf 7047094281)) (node (lf 9076870067985174806694) (lf 1035944470984310868) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217674757) (lf 819740897712504843) (lf 8560181045397803286550) (lf 42334217674757)) (node (lf 130304007577765) (lf 6641602571436743295004) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 918833286070501428) (lf 16040714439) (lf 16040714439)) (node (lf 13577312604388730732592) (lf 114357061681184) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1080962874132037643) (lf 8191210143922015158310) (lf 10134659219)) (node (lf 99517816152213) (lf 9150593952646429409308) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 954863183674900534) (lf 66526426882133) (lf 66526426882133)) (node (lf 1941725) (lf 7305703361494888349704) (lf 1941725) (lf 1941725))) (node (node (lf 1677893641) (lf 1080987063388209163) (lf 7674737355146901635140) (lf 1677893641)) (node (lf 4362592317) (lf 136353133035596) (lf 4362592317) (lf 4362592317)) (node (lf 1585320401457315872) (lf 1035933474525855808) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 936825693675978764) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7969930269934786052116) (lf 1597579)) (node (lf 1315075282931302404) (lf 918817892907712536) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112163810721930) (lf 9150539918246993887276) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261412394) (lf 126450951569494) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046286980775231620) (lf 12080734260) (lf 7305676349792728727578) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 810733701947621404) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 1008905279020646452) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 7969624018563054534664) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 918839882200645643) (lf 8781623047872106397734) (lf 46732801187861)) (node (lf 135802505322647) (lf 116559775957036) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 100064014581814) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 8191246156226359771144) (lf 3383707) (lf 3383707))) (node (node (lf 10404098780955983101962) (lf 6641530511643681980440) (lf 8560199086184591867974) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 15033172058) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 954875279644983372) (lf 1892579) (lf 1892579)) (node (lf 3309887) (lf 7305703363693911605260) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 1044917583901622294) (lf 10000375941)) (node (lf 127005875298467) (lf 83571340132376) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 9150593961442522431532) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1080990361923141722) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 15436144742) (lf 882802288551657504) (lf 1302667)) (node (lf 11216124826914795126800) (lf 864776896402423836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 116562394103954) (lf 1008905281033994292) (lf 116562394103954) (lf 116562394103954)) (node (lf 958517) (lf 7674521149379438624776) (lf 958517) (lf 958517))) (node (node (lf 117108525670533) (lf 112157300195339) (lf 8781623050071129653290) (lf 117108525670533)) (node (lf 8120705049) (lf 12080463924) (lf 8120705049) (lf 8120705049)) (node (lf 12765696388194831515674) (lf 8265060184905422045248) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 666609712812425228) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230805) (lf 112160387203096) (lf 8560262142076933308496) (lf 121506572230805)) (node (lf 14295867589) (lf 16643981418) (lf 14295867589) (lf 14295867589)) (node (lf 129757942939812) (lf 8855446073854818779212) (lf 129757942939812) (lf 129757942939812)) (node (lf 3440973) (lf 7969903243938975268876) (lf 3440973) (lf 3440973)))) (node (node (node (lf 684626317392527492) (lf 954846689523597323) (lf 7231979443291280621590) (lf 684626317392527492)) (node (lf 26941055131685) (lf 83571340296216) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 8486322028001467220020) (lf 6376005711) (lf 6376005711)) (node (lf 131957436235982) (lf 9150666047623862812768) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288473609) (lf 94563771711499) (lf 1071965570347876384) (lf 3288473609)) (node (lf 3691421747) (lf 954848891365916700) (lf 3691421747) (lf 3691421747)) (node (lf 990910679573217428) (lf 8486367065097252634678) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2039929) (lf 7305649318299359805448) (lf 2039929) (lf 2039929))) (node (node (lf 100615985504407) (lf 126452897726550) (lf 8560262124484747264048) (lf 100615985504407)) (node (lf 4094009373) (lf 116561118134336) (lf 4094009373) (lf 4094009373)) (node (lf 69825364451415) (lf 1035933474257289280) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 7305586270103599759372) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 8486276976612030644248) (lf 4228112407) (lf 4228112407)) (node (lf 7047012421) (lf 7527091331768779194412) (lf 7047012421) (lf 7047012421)) (node (lf 131407277777063) (lf 116555346788436) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 8781325800401094754324) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 7674638249566820237332) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8486322012608304431128) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535097922191368) (lf 918828888023990316) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 8121032807) (lf 9150666041026793046100) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017446539126980612) (lf 85767678558219) (lf 8191291199919214952470) (lf 81000834017446539126980612)) (node (lf 1062946280693907620) (lf 8264916049926136627228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223437) (lf 8855355988668131672116) (lf 6510223437) (lf 6510223437)) (node (lf 132507191877809) (lf 936845487771353136) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 864791193073483830) (lf 7674728331454972461094) (lf 10403111059)) (node (lf 12148048020) (lf 9150620974244193681436) (lf 12148048020) (lf 12148048020)) (node (lf 53332287348761) (lf 100061598629942) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529118) (lf 8191210127429340741640) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893705) (lf 123154363039840) (lf 8781541999571487998020) (lf 5972893705)) (node (lf 35738356162593) (lf 123159530176596) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 1080969471202246720) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 7674593209172499939340) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8560262109091584475156) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 94565114232876) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 131948912394326) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 12886007872) (lf 7453376403172240179226) (lf 647185)) (node (lf 11879702695) (lf 7084369465202851627036) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1116991671688151092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811059) (lf 7231790284410349322248) (lf 811059) (lf 811059))) (node (node (lf 99516071190675) (lf 1008911876090232839) (lf 7305703380186586021930) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 126455380754476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762026649) (lf 9150593966940080570422) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293449) (lf 8560199052099731406856) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 7822122132363240767512) (lf 8781587036667273412678) (lf 711654513434574986)) (node (lf 13624729795) (lf 16643981402) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 112157300277324) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 8781442889593360089100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 7305658333195195957270) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1080947480969560088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1080958476085968940) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856897071) (lf 136347495776346) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433735) (lf 1138794) (lf 1071953475719790624) (lf 1433735)) (node (lf 132503030849709) (lf 8855301932278463594524) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486623764) (lf 1035926878798266420) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147479) (lf 693629111553441800) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 116554004594699) (lf 7305793455477668479024) (lf 7822122132367603810436)) (node (lf 12819194011) (lf 105565330604086) (lf 12819194011) (lf 12819194011)) (node (lf 15101304989) (lf 9150503900445091135552) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 6493920523659648335884) (lf 3326231) (lf 3326231))) (node (node (lf 120956816408724) (lf 123155503644696) (lf 8781695128555888640080) (lf 120956816408724)) (node (lf 954875284410613892) (lf 16644030584) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029942616103) (lf 8855473095452583051340) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 8191291194421656813580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 83572548509830) (lf 1008889888475185176) (lf 8191210135125922136086) (lf 83572548509830)) (node (lf 26941055082509) (lf 100066027552796) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 7527136372163099492404) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 1117019159479009382) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 864790093561856052) (lf 1071971067906097184) (lf 5436219409)) (node (lf 12148170899) (lf 85769021210652) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 918834385313693750) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 7010510420318724866056) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 819738705199775878) (lf 9060728918) (lf 7969876249829001691198) (lf 819738705199775878)) (node (lf 11732696719620923899934) (lf 126456722931776) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 15034212558) (lf 105561572687936) (lf 15034212558) (lf 15034212558)) (node (lf 3195173) (lf 8781325796003048243212) (lf 3195173) (lf 3195173))) (node (node (lf 12819095707) (lf 6715425574329711493144) (lf 12819095707) (lf 12819095707)) (node (lf 5436399625) (lf 8486322023603420708908) (lf 5436399625) (lf 5436399625)) (node (lf 131407143526599) (lf 1035944469373599828) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 7969687075554907602964) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 7674728321559367811092) (lf 1335429)) (node (lf 11476967587) (lf 819738703521300504) (lf 11476967587) (lf 11476967587)) (node (lf 50033081294923) (lf 8855355984270085161004) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 7114276950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 95118293049477) (lf 1080949679992307723) (lf 8781623039076013375510) (lf 95118293049477)) (node (lf 1433647) (lf 774704906270769180) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 954862083089530932) (lf 7584096337) (lf 7584096337)) (node (lf 132506789224625) (lf 5460866824533992112136) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 100061598367755) (lf 7969885243834116915238) (lf 14161240211)) (node (lf 4228309015) (lf 85770363551772) (lf 4228309015) (lf 4228309015)) (node (lf 6510288981) (lf 1080963973643943990) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 131948912394251) (lf 8191291225207982391364) (lf 119307280490633)) (node (lf 12953567408) (lf 136353669906516) (lf 12953567408) (lf 12953567408)) (node (lf 123709958095064) (lf 1116998269160849472) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 7231889365801174908940) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 747680004065984534) (lf 2483101701)) (node (lf 810742502000967812) (lf 8265096191712208519192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12249124497688531386380) (lf 1035922479141044268) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194605) (lf 131949851967574) (lf 7584194605) (lf 7584194605))) (node (node (lf 647199) (lf 13690830859) (lf 7969930273233320935450) (lf 647199)) (node (lf 12819226795) (lf 819740900128636956) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 98963160776756) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283283) (lf 1080969471201902603) (lf 7674737340853250474026) (lf 117110136283283)) (node (lf 3691421721) (lf 100067638165556) (lf 3691421721) (lf 3691421721)) (node (lf 136354006204568) (lf 1035927978309894198) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293453) (lf 8781587002582412951560) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 702645111867277336) (lf 8560289158177139441734) (lf 15944730714125)) (node (lf 15235375299) (lf 131956428636256) (lf 15235375299) (lf 15235375299)) (node (lf 15906709701) (lf 1008918473160212556) (lf 15906709701) (lf 15906709701)) (node (lf 3342663) (lf 7969876222341210996748) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 10201653272) (lf 7305676347593705472022) (lf 188423)) (node (lf 10994466657705893576714) (lf 8855446045267516456984) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8117504253868195217548) (lf 1080958477025542188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324271) (lf 136347898544218) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695919) (lf 16107266160) (lf 936856480001851424) (lf 1695919)) (node (lf 132503030833297) (lf 918820093004709916) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530437) (lf 9150666023434607001652) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800631) (lf 855758700152094728) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957885309060) (lf 116555346771979) (lf 7969885249331675054128) (lf 7822230220957885309060)) (node (lf 12752076954) (lf 12214550582) (lf 12752076954) (lf 12752076954)) (node (lf 1008927826794610844) (lf 8265096213702441074752) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277083) (lf 7453151215494289850380) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 810742496966901804) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798918) (lf 1117004865827848268) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 8781650055176219508748) (lf 3490133) (lf 3490133)))) (node (node (node (lf 352267) (lf 1080947480969019403) (lf 7453367393773962166294) (lf 352267)) (node (lf 90673421238057828838834188) (lf 10469687324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448523) (lf 8265006135112823734324) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 1117019159881777254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456905) (lf 954862082686615563) (lf 7969786163542802956324) (lf 11879456905)) (node (lf 1466531) (lf 1035913683048022044) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 918834386655871030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708339416) (lf 7674593206973476683784) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 18143619768341) (lf 131948912263175) (lf 8191246185913173721150) (lf 18143619768341)) (node (lf 12953575599) (lf 12885934144) (lf 12953575599) (lf 12953575599)) (node (lf 123160269275294) (lf 1080969471202115648) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 7453178237092054122508) (lf 3260711) (lf 3260711))) (node (node (lf 14966841503) (lf 810731501582188568) (lf 14966841503) (lf 14966841503)) (node (lf 5973352517) (lf 819749698637578284) (lf 5973352517) (lf 5973352517)) (node (lf 135805726941351) (lf 116556688998484) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440993) (lf 882786895388737556) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 1071938082556870676) (lf 286725)) (node (lf 53330676293661) (lf 9150395792063801491480) (lf 53330676293661) (lf 53330676293661)) (node (lf 7046995977) (lf 8486367059599694495788) (lf 7046995977) (lf 7046995977)) (node (lf 8781695141208057757862) (lf 1035944469642133588) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1663115) (lf 774704900767711243) (lf 7674737329858134196246) (lf 1663115)) (node (lf 95119232770189) (lf 131951865233436) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 864790092957876276) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 76973665943564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 1008905279020367883) (lf 7231979452087373643814) (lf 1543675923)) (node (lf 4094074901) (lf 8486511165991677591580) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 954863182601158710) (lf 1777753) (lf 1777753)) (node (lf 958525) (lf 8560054936911655288840) (lf 958525) (lf 958525))) (node (node (lf 1677910025) (lf 9329164378) (lf 8781587032269226901566) (lf 1677910025)) (node (lf 12819292319) (lf 126457528238156) (lf 12819292319) (lf 12819292319)) (node (lf 53332689952801) (lf 8855446067257749012544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 882782497342226444) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3391859) (lf 8191246162823429537812) (lf 1597575)) (node (lf 15235080355) (lf 864774699795087384) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 8486457131592242069548) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 123152416637014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 12080021511) (lf 891797393312579610) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 810733700873879580) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 9150539922645040398388) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085497268139327664) (lf 7231754255613330292744) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46731190542357) (lf 1116992772206690358) (lf 8560226090190170095654) (lf 46731190542357)) (node (lf 100617327796375) (lf 100067101294636) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 100062672404534) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 8781532959386884407304) (lf 3350935) (lf 3350935))) (node (node (lf 118757524684936) (lf 131949851967499) (lf 8781623064364780814404) (lf 118757524684936)) (node (lf 4765294659) (lf 16107044950) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 954875278302806092) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 8781415867995595816972) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 936831191234117654) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 83568924213272) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323595) (lf 8486511174787770613804) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941709) (lf 1117015860944044122) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 737291) (lf 792726996127137824) (lf 1302673)) (node (lf 1450033) (lf 819740902544556060) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1008905279691817012) (lf 6107586579) (lf 6107586579)) (node (lf 135255098540210) (lf 7231799291609604079624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 117108257235077) (lf 112156226453515) (lf 8191291210914331230250) (lf 117108257235077)) (node (lf 4362510361) (lf 12080332852) (lf 4362510361) (lf 4362510361)) (node (lf 12765696389844703002698) (lf 7822338327135587500096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293455) (lf 8781695088973470040072) (lf 3293455) (lf 3293455))) (node (node (lf 10478020867438799962124) (lf 98966247473176) (lf 8560226109981379395658) (lf 10478020867438799962124)) (node (lf 117111747289283) (lf 136354877866086) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757943185572) (lf 112158642487372) (lf 129757943185572) (lf 129757943185572)) (node (lf 3342667) (lf 8191246158425383026700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 7674638250666331865110) (lf 1368199)) (node (lf 11745452195) (lf 1035911485635477528) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 819754093999734836) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 1080987063388291168) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3288473613) (lf 1106046) (lf 972886377069330464) (lf 3288473613)) (node (lf 1080969475564880016) (lf 954848890023739420) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311307415701) (lf 864791189785149494) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 999873890375434248) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 6040502283) (lf 8560226095687728234544) (lf 84023517546408279848181766)) (node (lf 4362575901) (lf 136351656640566) (lf 4362575901) (lf 4362575901)) (node (lf 69825498701911) (lf 954868682575216704) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473693) (lf 8781316788803793485836) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 774702704563159064) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 9150395803058917769260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 116554273046612) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473751) (lf 7674521155976508391444) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 7010555462912068419604) (lf 286739)) (node (lf 87046201075363972919787536) (lf 819738700836945944) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047159817) (lf 864785694911365164) (lf 7047159817) (lf 7047159817)) (node (lf 1908841) (lf 1080980466318524500) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 8781541974282720559126) (lf 42334217805837)) (node (lf 130304007577741) (lf 6715389547731715719196) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 8265060178308352278580) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 122053643190304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 8560145025396877279270) (lf 10403094675)) (node (lf 12148162724) (lf 1008892086894460956) (lf 12148162724) (lf 12148162724)) (node (lf 48934106603545) (lf 8855392018564662329398) (lf 48934106603545) (lf 48934106603545)) (node (lf 1933532) (lf 7674638242969750470664) (lf 1933532) (lf 1933532))) (node (node (lf 5972893717) (lf 1117015860944044039) (lf 7969885260326791331908) (lf 5972893717)) (node (lf 35738356260897) (lf 13691240524) (lf 35738356260897) (lf 35738356260897)) (node (lf 1585320401457250336) (lf 8855473088855513284672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 972854491231813644) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3375481) (lf 8191291198819703324692) (lf 1335443)) (node (lf 99517413499043) (lf 8265060162915189489688) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263322349706) (lf 954857687458938924) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288167125515646877738) (lf 1080990361923141718) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 12214919222) (lf 7453250302382673575962) (lf 139275)) (node (lf 7449468967) (lf 8855247889082935050268) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 1035926877187522612) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 5534689829625983565832) (lf 974947) (lf 974947))) (node (node (lf 46732801122309) (lf 954868679756480523) (lf 8560289140584953397286) (lf 46732801122309)) (node (lf 135801968320663) (lf 11543429164) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901657) (lf 8486511180285328752694) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 8560181037701221892104) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 6715317487938654404632) (lf 7969930297422576746566) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 15435874394) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 112156226535500) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 1071939182068498454) (lf 11074117765)) (node (lf 127005875364007) (lf 1008889885857890328) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 1008900882987483180) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 1117019159478976602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 15435874315) (lf 891809487940616224) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 8265006121918684200988) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 1035926877456089140) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7969669054559328321544) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 1080976068271767563) (lf 7674701315354766327856) (lf 117110136348821)) (node (lf 1405158271735988248) (lf 131953475846196) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 104576584825607806998102042) (lf 8486421113790339317824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227927) (lf 6051198665889813790732) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 116558433779736) (lf 8781623070961850581072) (lf 121506572230797)) (node (lf 117111747289221) (lf 1032298) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 9150593979034708475980) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 8191264172823892541452) (lf 3457357) (lf 3457357)))) (node (node (node (lf 684626317392527492) (lf 83571944112152) (lf 7305766419586253045782) (lf 684626317392527492)) (node (lf 33538393350187) (lf 1116976278928293912) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449747535) (lf 8855256909476329340980) (lf 7449747535) (lf 7449747535)) (node (lf 131957436235950) (lf 1080987064327864416) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957257) (lf 94564040146955) (lf 972891874627551264) (lf 5435957257)) (node (lf 12282405043) (lf 85767947468828) (lf 12282405043) (lf 12282405043)) (node (lf 972894631594852500) (lf 8855301946572114755638) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147497) (lf 7674584199774221926408) (lf 8121147497) (lf 8121147497))) (node (node (lf 100615985488019) (lf 7114244107) (lf 8781623053369664536624) (lf 100615985488019)) (node (lf 1564735) (lf 12885606464) (lf 1564735) (lf 1564735)) (node (lf 52232909938719) (lf 105560230510656) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 8855211858086892765208) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 7822239236948668891180) (lf 4765294601) (lf 4765294601)) (node (lf 135805324288199) (lf 1117009263874195540) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 6051225691885624573972) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 7969786154746709934100) (lf 1106053)) (node (lf 2885984291) (lf 819738702179123224) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098593296392) (lf 8265060173910305767468) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 8121098345) (lf 1080980467258097748) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 85767946993675) (lf 8560226081394077073430) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 774704904928591900) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965261) (lf 9150503893848021368884) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 1044931878425788464) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 7969876236634862157862) (lf 12013723795)) (node (lf 1499191) (lf 1035913684658733084) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1008906378532274230) (lf 8120901719) (lf 8120901719)) (node (lf 14093884496544902529086) (lf 8560145008904202862600) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84122774184073) (lf 123153758814219) (lf 7674755369545411149892) (lf 84122774184073)) (node (lf 4362575921) (lf 126458065109076) (lf 4362575921) (lf 4362575921)) (node (lf 123710025179345) (lf 1116998268758081600) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 8191102043237306908684) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3473785) (lf 8781623037976501747732) (lf 1089541)) (node (lf 12148121765) (lf 918817895323631640) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1116987273641639980) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 136347495776342) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 12885426187) (lf 7674737332057157451802) (lf 385035)) (node (lf 12819243183) (lf 7527091322972686172188) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360118928) (lf 98964502921268) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 679987) (lf 7305577260705321746440) (lf 679987) (lf 679987))) (node (node (lf 117108257235091) (lf 1008911876090232843) (lf 7674638261661448142890) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 131952938975276) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930329) (lf 1008906380545622070) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 702645110525100056) (lf 8191327255104513048646) (lf 1286173)) (node (lf 14161600707) (lf 1032282) (lf 14161600707) (lf 14161600707)) (node (lf 15638225093) (lf 1080976068271849548) (lf 15638225093) (lf 15638225093)) (node (lf 3227975) (lf 7453340366678639755276) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 8191102048734865047574) (lf 13221798021)) (node (lf 1035927981531652230) (lf 83571340165144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 1116987273641803820) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324327) (lf 8456585306) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 16107044871) (lf 972881979022753824) (lf 1695879)) (node (lf 132504104607919) (lf 9150449837458353291292) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974708232082422267924) (lf 1080962874132480052) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147447) (lf 6125012661583527231496) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 116554273030155) (lf 7674728336952530599984) (lf 7822230220957885309074)) (node (lf 12013887643) (lf 112162400469046) (lf 12013887643) (lf 12013887643)) (node (lf 14832804045) (lf 918839885556187200) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 7010429357724455305228) (lf 3162395) (lf 3162395))) (node (node (lf 120956816408716) (lf 126454038577176) (lf 8560289168072744091736) (lf 120956816408716)) (node (lf 1630279) (lf 7084360466799689891884) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 9150621000632472748108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 8560226075896518934540) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 1008889885857349643) (lf 8560145016600784257046) (lf 1138699)) (node (lf 33538393350157) (lf 105563585773596) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 7822284277342989189172) (lf 6375989319) (lf 6375989319)) (node (lf 131407076245678) (lf 126452293779558) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 999917870841004064) (lf 9731940489)) (node (lf 1499315) (lf 1116978477548617756) (lf 1499315) (lf 1499315)) (node (lf 48934106488855) (lf 918834385582129206) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905708339416) (lf 7231871349203642138632) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 819742003801809030) (lf 8456421387) (lf 8560172060188781084734) (lf 819742003801809030)) (node (lf 96114251527134608588390430) (lf 12885770304) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123160269275294) (lf 1008911876090445888) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 6051225687487578062860) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 7084360455804573614104) (lf 14966579355) (lf 14966579355)) (node (lf 7047159879) (lf 819749697295401004) (lf 7047159879) (lf 7047159879)) (node (lf 131407143526567) (lf 116555346821204) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 738671705165398036) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 8191237155624174780436) (lf 1597573)) (node (lf 12013838499) (lf 7822284261949826400280) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 9150503889449974857772) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081641) (lf 131948912263254) (lf 16712081641) (lf 16712081641))) (node (node (lf 112710479093893) (lf 1116978478555529244) (lf 8781695096670051434518) (lf 112710479093893)) (node (lf 3288719403) (lf 6715425576528734748700) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 8265096207105371308084) (lf 6510223377) (lf 6510223377)) (node (lf 1085498367919587536) (lf 5534653800828964536328) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 1008906381149601846) (lf 8191246172719034187814) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 9150666010240467468316) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 1116992771199778870) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 7674728314962298044424) (lf 3227907) (lf 3227907))) (node (node (lf 84122707067016) (lf 136347495776263) (lf 8560226106682844512324) (lf 84122707067016)) (node (lf 1581246) (lf 14228111444) (lf 1581246) (lf 1581246)) (node (lf 123709958095056) (lf 954875276960628812) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178809) (lf 7453250294686092181516) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 792716001010778134) (lf 4630585349)) (node (lf 1368103) (lf 8486457120597125791768) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 94565114265644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 136347898544214) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 14228185172) (lf 8191327230915257237530) (lf 647215)) (node (lf 16040452267) (lf 8486322014807327686684) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1080962874132348980) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 675614713043927048) (lf 2023603) (lf 2023603))) (node (node (lf 86321931657349) (lf 1116998269764829248) (lf 7969885246033140170794) (lf 86321931657349)) (node (lf 8120623157) (lf 105565196386356) (lf 8120623157) (lf 8120623157)) (node (lf 136354476007576) (lf 1080963973644107830) (lf 136354476007576) (lf 136354476007576)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 33537051025429) (lf 8855139800492854706200) (lf 8781650087062056714310) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 136354475212896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906709669) (lf 1035940071327088716) (lf 15906709669) (lf 15906709669)) (node (lf 3408201) (lf 8560172032700990390284) (lf 3408201) (lf 3408201)))) (node (node (node (lf 319495) (lf 10200743947) (lf 8781415873493153955862) (lf 319495)) (node (lf 90068884478223274941366282) (lf 9150593950447406153752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 1116987274044571692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291535) (lf 1035951066711900256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574581133446) (lf 16643981319) (lf 972885277557686304) (lf 7600842271574581133446)) (node (lf 132504104607889) (lf 9150503880653881835548) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530389) (lf 1080962875072053300) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 882780298318970888) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1080980466318344203) (lf 8781541988576371720240) (lf 1237015)) (node (lf 11946770586) (lf 123157516910646) (lf 11946770586) (lf 11946770586)) (node (lf 1826911) (lf 8486457142587358347328) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 7674512144379207122956) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 10201579544) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 8264952087519248678956) (lf 113263053914246) (lf 113263053914246)) (node (lf 108203214782563847118798886) (lf 112158642618444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539285) (lf 675621310113693716) (lf 3539285) (lf 3539285)))) (node (node (node (lf 614411) (lf 1116976279532273688) (lf 7674728322658879438870) (lf 614411)) (node (lf 90673421238059478307602444) (lf 10469720092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448519) (lf 8486367063997741006900) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913457) (lf 1117024657037197418) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940553) (lf 98965106901044) (lf 7674737337554715590692) (lf 14026940553)) (node (lf 1466515) (lf 85769021243420) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 8855355989767643299894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712007896) (lf 7969741112153366380552) (lf 16712007896) (lf 16712007896))) (node (node (lf 1677910037) (lf 131948912263179) (lf 8560181067388035842110) (lf 1677910037)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 14966964382) (lf 1116998268757950528) (lf 14966964382) (lf 14966964382)) (node (lf 3309863) (lf 7674539165976971395084) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793629) (lf 810731501850624024) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047094341) (lf 7527136367765052981292) (lf 7047094341) (lf 7047094341)) (node (lf 131407143297191) (lf 8486511196778003169364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 891794094777696276) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 6494019607249497178132) (lf 155659)) (node (lf 53330676293657) (lf 810731504266543128) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047159889) (lf 864785693569187884) (lf 7047159889) (lf 7047159889)) (node (lf 9076843046387410583718) (lf 8855473099850629562452) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 810733703893778460) (lf 7969885235038023893014) (lf 1155085)) (node (lf 130303739125925) (lf 136349911810076) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714443) (lf 7822338320538517733428) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 792710508083281932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 1035926879402246196) (lf 7305766428382346068006) (lf 1812111379)) (node (lf 3557072917) (lf 1008892085552283676) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 8265096208204882935862) (lf 53332287348821) (lf 53332287348821)) (node (lf 892989) (lf 8781415865796572561416) (lf 892989) (lf 892989))) (node (node (lf 5972893719) (lf 1035951068658057312) (lf 8781623061066245931070) (lf 5972893719)) (node (lf 864796144030826654) (lf 13691076684) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 9150593972437638709312) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 891789696731185164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3424627) (lf 8781541973183208931348) (lf 1204363)) (node (lf 8338730055520019054755) (lf 7822338305145354944536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 954857686116761644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 1080987063388209238) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046280383705464964) (lf 12080701492) (lf 972862187813208090) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 8264952078723155656732) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 954862085505450036) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 7453115184498247565320) (lf 974965) (lf 974965))) (node (node (lf 46732801155093) (lf 100064618856502) (lf 8781587019075087368230) (lf 46732801155093)) (node (lf 105015642742935) (lf 105564659515436) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1080963973643976758) (lf 8120967257) (lf 8120967257)) (node (lf 3482023) (lf 7674737322161552801800) (lf 3482023) (lf 3482023))) (node (node (lf 118757524668552) (lf 136348502573176) (lf 8781650085962545086532) (lf 118757524668552)) (node (lf 5033730115) (lf 16643981398) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 8855392030659290234956) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 7010555458514021908492) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 972859988789952534) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 1008889885857857560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 1008900881645305900) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 123153758814298) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 15033491552) (lf 1071950177184858144) (lf 1433745)) (node (lf 62126769446957) (lf 7527136358968959959068) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 8855446060660679245876) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7305586267904576503816) (lf 991349) (lf 991349))) (node (node (lf 117110136316053) (lf 112159514902604) (lf 8560226092389193351210) (lf 117110136316053)) (node (lf 8120705077) (lf 123157382692916) (lf 8120705077) (lf 8120705077)) (node (lf 12765696389844703002650) (lf 918839882871832640) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 10478020865789331144716) (lf 100065759117336) (lf 8781587038866296668234) (lf 10478020865789331144716)) (node (lf 13758931139) (lf 15436071014) (lf 13758931139) (lf 13758931139)) (node (lf 127558517031076) (lf 8486511192379956658252) (lf 127558517031076) (lf 127558517031076)) (node (lf 3375437) (lf 8781541968785162420236) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 918817891967762443) (lf 7969786155846221561878) (lf 1630343)) (node (lf 783720904639398026) (lf 1080947480969691160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 819754094268170292) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 1117015860944126048) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957261) (lf 1032203) (lf 999907975236206624) (lf 5435957261)) (node (lf 1080969475564863632) (lf 8855392004271011168284) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 121510330671253) (lf 864791190053584950) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1044909887320227848) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279781031942) (lf 123154362794070) (lf 8781587024572645507120) (lf 84023517546408279781031942)) (node (lf 4094074925) (lf 12214845494) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001951) (lf 105559156768832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 6493929530858903093260) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 774702704831594520) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 810742499382820908) (lf 5436399685) (lf 5436399685)) (node (lf 135805726957799) (lf 1008922871206690900) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 7969669061156398088212) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3506539) (lf 7231916391796985692180) (lf 548883)) (node (lf 87046201075363972785569808) (lf 819738701105381400) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12101532535098593296452) (lf 7822338316140471222316) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 66528037642343) (lf 1117009263874359380) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 918820090991050763) (lf 7674755344256643710998) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 7084324429206577840156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8486421107193269551156) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 127551201411104) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 98965107228724) (lf 8781505954281794551846) (lf 12013707411)) (node (lf 12148162708) (lf 1035913683316555804) (lf 12148162708) (lf 12148162708)) (node (lf 6510288983) (lf 9150539923744552026166) (lf 6510288983) (lf 6510288983)) (node (lf 69826975227999) (lf 7231979435594699227144) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2214797321) (lf 1117015861950873696) (lf 8191246189211708604484) (lf 2214797321)) (node (lf 4362592305) (lf 14227783764) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401054597152) (lf 9150620994035402981440) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 7969732107153134878732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3408249) (lf 8781587009179482718228) (lf 1597587)) (node (lf 11611185315) (lf 8486421091800106762264) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 94564040491052) (lf 1679437) (lf 1679437)) (node (lf 109412288176132714901618730) (lf 1117019159478976598) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 253969) (lf 12214255627) (lf 7305703371390492999706) (lf 253969)) (node (lf 7449600047) (lf 9150395794262824747036) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 98963160743988) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 5682263782215928414216) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 105562176700480) (lf 7010555475006696325162) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 11543461932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930389) (lf 1008906379203444790) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8781541966586139164680) (lf 3227913) (lf 3227913))) (node (node (lf 10671595675) (lf 7084252369413516525592) (lf 8191291226307494019142) (lf 10671595675)) (node (lf 14161584323) (lf 868442) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1008918473160179788) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 7674638245168773726220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 7010510428015306260502) (lf 13221601413)) (node (lf 819750800901554310) (lf 1035911484024766488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 1035922479409578028) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574827) (lf 126452293746778) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 15436177510) (lf 972874282441244704) (lf 1695883)) (node (lf 11216124835161333678096) (lf 8486367050803601473564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 8855473082258443518004) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 8191029983444245594120) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 112158642372619) (lf 7969849220534656024624) (lf 117110136283269)) (node (lf 1405189058732671000) (lf 136351522422836) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 15101305045) (lf 918839884214009920) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 6124985642184786214924) (lf 3277079) (lf 3277079))) (node (node (lf 121506572181645) (lf 10201251864) (lf 8560289163674697580624) (lf 121506572181645)) (node (lf 13758931077) (lf 136355548954736) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616163) (lf 1008918475173527628) (lf 61029942616163) (lf 61029942616163)) (node (lf 3490125) (lf 8781559983183671934988) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79174032212100) (lf 83568655269899) (lf 7674701301061115166742) (lf 79174032212100)) (node (lf 26941055131661) (lf 94568469331996) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 9150404814656219037748) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317645164718) (lf 1117015861346893920) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288604689) (lf 94566456066059) (lf 999913472794427424) (lf 3288604689)) (node (lf 1482931) (lf 1008892084881113116) (lf 1482931) (lf 1482931)) (node (lf 990909030104334484) (lf 864791192469504054) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121032793) (lf 7969732104954111623176) (lf 8121032793) (lf 8121032793))) (node (node (lf 6715326495144419672198) (lf 131948912230411) (lf 8781695110963702595632) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 12885639232) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 1080969471202082880) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 7674521151578461880332) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 9150359763266782461976) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 819749696221659180) (lf 5973352519) (lf 5973352519)) (node (lf 135805324288167) (lf 116556688965716) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 7231817312605183361044) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 8781442893991406600212) (lf 1138821)) (node (lf 2886000675) (lf 8855256894083166552088) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098593280008) (lf 8486421102795223040044) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175145191) (lf 1117009264277127252) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479126669) (lf 1008892084880637963) (lf 8781587010278994346006) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 8855211860285916020764) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 918833288486420532) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 1044931878828441648) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 100064618528822) (lf 8191237165519779430438) (lf 14161207443)) (node (lf 4228309043) (lf 1080949679992946716) (lf 4228309043) (lf 4228309043)) (node (lf 5973401625) (lf 1035927976699150390) (lf 5973401625) (lf 5973401625)) (node (lf 14093884496544902398014) (lf 8781505937789120135176) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307280507029) (lf 1117019160485757030) (lf 8560199085085080240196) (lf 119307280507029)) (node (lf 4362477601) (lf 14227947604) (lf 4362477601) (lf 4362477601)) (node (lf 123709890961617) (lf 105561572851776) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 6494019602851450667020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3506553) (lf 8781650059574266019860) (lf 872488965)) (node (lf 11611185285) (lf 954846689658306584) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 94566456410156) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 8456585302) (lf 7315742765) (lf 7315742765))) (node (node (lf 385031) (lf 12886040640) (lf 7969885237237047148570) (lf 385031)) (node (lf 16040468655) (lf 7822239228152575868956) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 1008905279020679220) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111830139851395718072385586) (lf 7674512142180183867400) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 99516339626131) (lf 1035933476472012864) (lf 7969786166841337839658) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 136350985551916) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354476007636) (lf 1035927976967716918) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 702645110793535512) (lf 8560262136579375169606) (lf 18143888236565)) (node (lf 15235342531) (lf 126458870415456) (lf 15235342531) (lf 15235342531)) (node (lf 15638225061) (lf 1117004865827684428) (lf 15638225061) (lf 15638225061)) (node (lf 3260743) (lf 7305793435686459179020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7231862348606289805445) (lf 702645113813434392) (lf 8560036930209727168534) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 8486511163792654336024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 94566456573996) (lf 121510062301325) (lf 121510062301325)) (node (lf 61030076833839) (lf 1117024657037197402) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 16107233392) (lf 999903577189629984) (lf 1433759)) (node (lf 106114751766673) (lf 864776898818342940) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308434414017740820) (lf 1116991671688314932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800679) (lf 7674539163777948139528) (lf 8523800679) (lf 8523800679))) (node (node (lf 7822230218758660702340) (lf 1008922873824018516) (lf 7969876242132420296752) (lf 7822230218758660702340)) (node (lf 12752142506) (lf 116560447045686) (lf 12752142506) (lf 12752142506)) (node (lf 14832803997) (lf 954868679890862144) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7231790286609372577804) (lf 3195163) (lf 3195163))) (node (node (lf 990878240020267148) (lf 10201415704) (lf 8781650096957661364312) (lf 990878240020267148)) (node (lf 6912925767) (lf 7527082324569524437036) (lf 6912925767) (lf 6912925767)) (node (lf 61029808365639) (lf 1035940072937799756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 8781587004781436207116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 83569997447175) (lf 8781505945485701529622) (lf 106507)) (node (lf 90673421238059478307651620) (lf 112160655638556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731143) (lf 864790090273521716) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 9150666050922397696102) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 918833285130780683) (lf 1071975465952673824) (lf 11879456909)) (node (lf 12282388643) (lf 85770363387932) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 8265060179407863906358) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712122600) (lf 7305658325498614562824) (lf 16712122600) (lf 16712122600))) (node (node (lf 819742003734659206) (lf 123151745499147) (lf 7674737351848366751806) (lf 819742003734659206)) (node (lf 11732696719070564040734) (lf 131954281152576) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15034212510) (lf 1035933474257322048) (lf 15034212510) (lf 15034212510)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559))) (node (node (lf 12819095703) (lf 7527082313574408159256) (lf 12819095703) (lf 12819095703)) (node (lf 5973270537) (lf 8855256905078282829868) (lf 5973270537) (lf 5973270537)) (node (lf 127008828350631) (lf 1080980466318393428) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 792714901499150356) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 8781532965983954173972) (lf 1138823)) (node (lf 15235063971) (lf 864774697110732824) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 918828890439909420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549880550) (lf 136347495645270) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 112711552835717) (lf 85770362912779) (lf 738675003700281370) (lf 112711552835717)) (node (lf 3288719399) (lf 7084360458003596869660) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 8486457135990288580660) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367919587504) (lf 5682227753418909384712) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 8560181054193896308774) (lf 1220629)) (node (lf 34638307581975) (lf 1080949680932519964) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 100064014549046) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 7969876220142187741192) (lf 3252619) (lf 3252619))) (node (node (lf 972861642219094152) (lf 136348502524010) (lf 8781587035567761784900) (lf 972861642219094152)) (node (lf 12953567408) (lf 737366) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 954875277229064268) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227961) (lf 7674611223571009454092) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 855766396733489174) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 954846691000483864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124497688531337228) (lf 1080958476085837868) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1974509) (lf 1035951066443415642) (lf 1974509) (lf 1974509))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 8781650062872800903194) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 819740901202378780) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1116991671688183860) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6124994647185017716744) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 105561572507659) (lf 8560181056392919564330) (lf 99516339658901)) (node (lf 4362526745) (lf 112162266251316) (lf 4362526745) (lf 4362526745)) (node (lf 1117015867454554264) (lf 100064014712886) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211535) (lf 8560262102494514708488) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 9150287705672744402968) (lf 8781695123058330501190) (lf 18143888187405)) (node (lf 1613893) (lf 15033417824) (lf 1613893) (lf 1613893)) (node (lf 15637979301) (lf 112157300310092) (lf 15637979301) (lf 15637979301)) (node (lf 3457353) (lf 8781532961585907662860) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 774702701744422923) (lf 7010555464011580047382) (lf 581639)) (node (lf 10994736874783047434250) (lf 1008889887871205400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132620) (lf 7084369478396991160372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438291503) (lf 8855473106447699329120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 16644104312) (lf 999906875724562464) (lf 1187857)) (node (lf 864788446912544912) (lf 954848888949997596) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330785989) (lf 1116991672091082804) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 891787497707929608) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447000599) (lf 1117009264881107028) (lf 7969903263730184568880) (lf 47832447000599)) (node (lf 104465551409306) (lf 126456051843126) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690034775) (lf 954868681233039424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 7084324427007554584600) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 8486313016404165951532) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214755541699262988326) (lf 9150666036628746534988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359063) (lf 6493929535256949604372) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1155211) (lf 83571944439832) (lf 7969876227838769135638) (lf 1155211)) (node (lf 97318390292645) (lf 123155772080156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 864790091615698996) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 131949851967594) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202705) (lf 98961818288139) (lf 7969885242734605287460) (lf 14027202705)) (node (lf 1482805) (lf 1080949679992815644) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 9150503894947532996662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040507) (lf 8560036922513145774088) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 136348502523994) (lf 8781541996272953114686) (lf 18143619768329)) (node (lf 106115691372719) (lf 13690912844) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 105561572720704) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7969687071156861091852) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732825) (lf 8264952076524132401176) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436383241) (lf 7822284272944942678060) (lf 5436383241) (lf 5436383241)) (node (lf 135805189808295) (lf 1008922871877861460) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 936830091722489876) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p39273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f29a8c31f0ef94d3e06482e48e8f1d1c05f534d8e220dda98fc17f263d1cf639e80bea69713e41cb8b6ca69302fc39e88390f1e4d1e1cb82cea56b4ad41205345830a1df2412c841104a1ada99fc059267d4d0e3978792a6831154259533f807601a299ec17f01d20a7c3be533b8bfa19d295fc393059d0dd61c883748efb016497587f50efa08fc0068005257d4bae02c87330ea24baa96ed2dd04894ce638883748f53204c3d453378d360b8a960c0bf258208323c3c7f50f0d4cd615b8674a667018c0fc81708f771eb43dd52f3a5e602fa998c04d050a4cbe10d823a8e7f1cfc05f52cd817e4b340d5532d856e1a72973d2e704114cae0289329843208ea993c0c505bd4c963978738a64704240b053218986157c2a352a980ca4aa212dc07b04b54c7e02c80e903be08240b0931da5c21db298dc6190ded4c662f883e2a5f31b3c51fc56124a51f4603f80f705124be2392c7250fa126ee4dd8123024e2b924ddca3f025626ea98bc2b3049d4c56384882f108220fa989c36d073901ae06280d100d51ca639487daa5530acc9545311909e1fae42087ea906320cc41847458e8a02fa987c7e70ffe21523eac8410fa948f609f830e8f031e0491e82c88e2f1b642b28716907b20f4384484b909a212c94b530d858a0e82985c48101b94c260228070a60f20e43c05305808e01c2981c2170bb2091a980c82b0ef14b9e3b6872f90561cba3c1c05b017e4b7c0b342cb8f064b9c165473790761cda902d2af0595208e35b8709240a208a97fd2fb0e2d4bf6363929725f71c24902884a8e571cac425927c9087210c38452f9809a028a978c07b00ba085c978825d0eee4bde41d8782a5bb4b743bc52f580ba4bc2979c73d10721cd2392c0bf0e4a1d1a3a0c741017d1ed641587b4a5e3085c12052ef875213e41ec52ed830a4ab23a6c10925b51c7e02392188e37016c0758185017e1cf43a0871b0e3e1cb43a692eb80d2000c0b052e9808e48823cac795017d4b9e41d879080d7011403552e5810a11ec06e52e3a5be02fa96dd2db017d4b86415874c9b1b19546c652df8e9a4b764158740a5b71d0c91b81608f2b1d14166c2cd0e471c8c3ca52d98c9e281a3a5c8390e954b5e02d803b01d205fc956c069017e4ab4396475b90261d6a95dc3bf0b911dd695d8774a5ab07940b052d3872e0b22968c8390ee94b3e030806a8eaf20ec3ab47b190721ec2966c75710761cfa965c76904154b2607792c4a58f01741cb823f04121dd441c8768a58b0824961c0bf25834ab43b4474f8e9e204c3bd52bf82c201a495ec74b257720e439652b98e461df295bc84f1013210440452b58efa02fc3918744a567085c11f52b185924abe05f878f255b20e439e52ab80ca0afc954c219049d4a9e03282bf0432094240ec6870e4f1c9c40e406d81ea01b2952c6cf0e2a47d68fa86f0a5470074018823aa543012490c529f891215f2929c52709361854929529d8aaa13a2111c223044a1b12394c729106d4a6e100858a812f025c23152998da2184c37852978d9e49f294ac6310e191e5e4208796a52704fc94752918dba0f5c27d528f85da0c3a940c0db0af51636384858d250220fa946c6e50df14a0e941858a843f087c019528b8db61c5a944c13f250f0bbc18752858b124a0e3ea928190821fe293fc14103a549f637f8716a4f70bbc93cc147061d49de32883d7236549d628783d72371209e41386b6a4e71d8c3ebc8330fad1fa63f4884d0ebd49c630d926f8dc61bda936c7d324d721343f452698fd2213441646f58c361bd2933c6b70fda20cc413526589f6498e3e987df909a1f7a930c35906b60bec133479990661e6292fc2dd05aa037292ec6e10a26057c27e525b8572099a92cc5550c8a0f2c22c52578dfe1c4c34292559096213440c52538de212e62c4883110661fea258c4b1019212e2928c5c30e1613a2927c6c90a1212f4268524d803200bc1e9524b843a086c1ae524986b20d74923c08304360aec133524580c203ec035407180c201c2212c3b30849490e0428483076610b2920d24121ca0fc48765241880e0fd4871523fa47e3cd41f88f28a47f48ec79c83f51e4d48f641c878e8f4b20e43d2523b880e0fbc79652398f6e48de409874e8bc70f7c2f185ed0d8948d6177830ca467033c06a8032843f087410f86c4a4631a7435282b7245f123406e522d8222132a812c55108bd3fa68188fe909ea4092915c6e30df548a601783af0762056418586c4a44f154423152258c921c32911c06101f601ba910c06100dd487e15b8672884b02142418424a43b164c3865213810a0eb4909521b88fa15de03383ab07bd15ce2bb80d90ae5486603080fd00dd485e030847d07bd485603080fd00d9484e220847b0849484623e83dca41f08e41188032a41b1564386520b8e06107431a92098a8a481e38487e9240b213441e52038e0618d420e862a84ef1c0c31e827724031c243c5881f108947fe32491fd8aa21c328fdc6c30d7607c40f98332a3f31c0c20e854aa3ef17f48f451f5905a47ce426884aa3e3046c0d951ef898e132401951eda3da18dc5e451ed966a08d45a651eb8c760b1c34551e984420ae412b51e78e06157c2618544a3cb18e421c51e396ba14445ac51e196da14445b851df86822d8a8eecd710a1e361a378c6c70de1476e24a849b1b99) (ReplayFast.packedGroup 6 0x1dc1b282050389505e37884d10c1a0efc2e1541588fe12bc06e5413897e152a3dcc05d0f721ed495c874100120902a08c07d08e61cf2a07c0190475503603f81d4a81708249d2808ea813013c0525407885210b41d692269f4f0a8c1578fa6a30b459c1509184a80b016c27c88452472059aa01c03f00b6038c9ff883328031d2c39a53ff837e023a9fec2a107260dc29fdc2a107261d143d58370a7f3154c0ec53f7808602929fac4810cdd4fce3248460a7e303240638670a7df0c6c0b053ed811e4e9410553eb81f64fa60249220a7cf16b4019409381ce010421b8092859709ac10a82caa7cb0b8c06d84b4a7c703ec03953e182f201ca2f9c5f30bf21b129efc647052d4f762ab870c876f0edc1da86c4a59b01ec15392cca7b70c7c991874f047d4f661d883d2a7af11f41f253d58d721bda9e9c48b07c94f46176830ca79f15649c353cd88da3f3a9e5c46b0e794f2603181f701b94f1e18e8160a78b005c91053c3856e0b7a9e0c2b70d220b8a9dfc31926bd1a6634c870ca77b038401b8068a777073c38653b98aaa1c329dbc38705ea0d729dac37d01b94ece15a81fb26d54ec6320920c8e7307ec39c53af82a6056c087830ca75b190438653ab821605da9d4c05507a54e260fb806327114e9e01783dca74b1cdc3b553a380324b3a917c32b06461b123a4c29f0ba619f43304739858648ba097c08f025e1d2439c53a1863a4b543a78244a7174e2c9af539f863a4b529cec43701214e6e2aa84eaa733161c10546958d2a1c329cbc7f10a894e561d583dca63b0eac1e944f38b0613cc105931d02c54e4e27c8166a5971cf496553918b9a0f929c7c3370f094e360fb810b02dd4e2e3bd87a106994dfe161936d89160372165c29d0596097299ec2c3070d4c0e18e92ffa6be1d3c96a47558212077439a875503554bf607c8455014d1e0603d826b042a1e02979c18b00d10ec61d883af0d890a3e147870ca5e301a495e92d4a5df4bec38952dd907e4b5e3fe8588a58f1f3c41f52bf897e0f0426852b5808e4b3a19bd30126bd0cbe19786bd066d4a9607792c68f030a743c0528b80ee4bca91fc05d256948ee02e92dca4531bfc97f45e380ce178a8f2c0532451477602292ce909b077c96b484985424afa423c05f2605211623892ee90831bfc97e483b8c1a48fa41cd1e123b920ce0ef937e80df019c037482b80ce4db2414c1df2679209e15292f0903f1bfc95248178dfe4a2a40ac409247501a602c80688c5f1c04317462b8e0218aa316c7010c5918a638086288c4f1c04313454d8e0615322a4c7030a9115163818544835701e40d5423f80ba08fa049c0770125097603d825c835b01e40d6408f80ee023a210c07d08410f6602f83d884870174121424780ba091a120c05d0481091602e824482cf016c0b3416380b6058a0b2c05b02c9058602d8160883f01f420f409180ee0242409c49723c90c26365830889ab1b2426a44d98d92136226bc6c909ad134e36484d284bf01ec12f47138dfe1c4a2a5c7030a95151e381854689a31b2426847158dfe1c5238cc6ff0e3120464198826900720cc40147e390661f8a3ffc84110511f2642087c88f1321043c4476190821d8238ec82b0e391e7e415879e8e9320ac3a4473d90721cf23d7c83910211e6e3d7879a8f1b1ebc3c647678f5e1d9a3fec7ff0ff91fc63ff87f08fcf1ffc3f347db8ffe1f6a3e7c7ff0f9d1f063ff87c0901b207c4064805903e20123e6c81f0f991efe40f87be900f21344034801909a20023d6c7ad102d1fd63fa88148f471fd43d147a190261e823b7c8130edd1dce41d87728e132124384483f908e1c22414c83f0e111c8642287088d6f20a435b40138e42004a38ec71d00254b9e074805925cd4d7e02e935ea5ab042402d92d4a4ff155c93f531988fa4c6298bc065262d4c8638193208e2f1bfc38b525b8106496a908c067242102ae03f80aa814f01fc05351f780ca47da127c065049d109e042842688570214215425780ca095a129c06504a50946032825084ab019412a42678106099a0b7c06302dd05d6031817482ef018c0bb407380c201ca052c07f0149028e03f80a2815301fc054417380c605ca0b8c06302e147c604091f0836702040d943e180ce0f821f1c06707c50f7603383dc8deb1b8c37a51e980ca47a29c4c2c326151e063c0825ca70f191438652e7a5ce01a23c5c81f0f154e1615080ef07260b22991c1e700ba0c7c991406d8086018403643df804200bc1ef43e580ce0f929a2d2e10f4d1eae3fa87aaa56703ac9a24779855601740f383710ef24aca9c1c31d0ef91de63bc882b0f4d4e062b28c2e8f8b1eb43e25245808e49123aac8390ea94dfe082817b02c14df60239222a6f70c1c5a7537997b631041a38c00a6ef12349aa53758d3603ec159839d05c94cee245933aa42b012490a5373857a19d22a1c54310451d0e07a8742a6e3184492b47438086488205fc743017d2b6e0dc8adaa6df03ec9b2536d81fe11f406e536b81fe4da623f80dca6cf13e46d653658046006c03752f3a5e6024a9b1c5651c311ece3ab87b2a633019498c5361a63a083296ed2dd017d4d7e15292b2a6bb03fc9adc08305620372214c08508514d6616d80dca5bf02fc96f8162885b0214216535797862f2432a8bd0a6ab019415980dca6770b0499d535388fe)) (q (ReplayFast.packedGroup 6 0x5f47584921831e062c0c28fdc82cf091c3a78166922b0354068857890c7248443180d50186245425993b9126f035406184b70c8212ca48ac06300c22452490c86302f214e248ad093030a3cda439c65123a1218e431887301a203542bd861d0b9a035406980c300ce019425b8673224646bc2ec91d090e7562c431c8630a661414ace926f10e624544904873a4de567406880d50af61414069806500c65684439838720e624dc36f83d712d524de49b836f133121ce06880d50af6568428286f70dc621cc1ce496b81a203542bd806512e6259c4b585890fee47cc38985d90ba244b2439c36d130e0f5c4b9887312cd261e4cc8873130d5686033806500c6422418e911c90e71b34432d59f24f9218e282887310fe56744318865073a0db4ad0486590c621cc43f850510ca0dbcad0c8172b3f4b5c42a559d8dca1bdaac6d58d24b9224613f82de90af224442b559b8c8e08d4a33830cab3322b442d833b114d565e032806305da0cd2acac06300c2565476581811dc156560c781852089247632385ca922b247448b958f1229564e03380652b2316ac303558f897a4a442c4958d8fbe1fdaac5c6191195562600d824ea7fb07849fe5587853e48fa9c1c1852705561617a8358ab07084cac0c2ad048155fe2ab84e8aafb0124038557ba4660f92abcc5f129c155de4df89af068e26aaabac0c9018e19d2962c1e107224b12ab9c223049d55c61c782ceaadf028c90680a6aadb15040d6534d83de0abc9a6556b83ca04240b3556987761b12ab3c2a5048d23e61a28b4e90d320343f7485790ae21a40958860912323e44438127112123e6092812311f155960328251005203723f4c7e90389558e36886f0aac318f421c555f8aa61672aaec6330ac2555c35886af2ab7189caacd2b70e25555e2b08633294a5532aaac6cf0de1554e1b59552a8d717142e1805528d5554e31e808d2aa31c843e6843eaa9f0bcc09d8310aa9b15842a2554ba58e204aaa4c64d0b4a189aaa3c64901420a52aa2c04f0155550e1cd9541858a1a1aa9fc07f0106191c11a8296aa7b14cc37c553b8fa654e63ef84fca21f0c748875537824a545aa9ac6df0b4a208aa99d113063a41f2a98c4950d09442e8858f6f08623da2885c433086a41f2839d073063a442aa97c2e3074154b6a60858aaa5747cc38a5529823e135aa93c6b70fb61342a92c41d23cd548e3258714aa431b04186550b80fe020c16c950aaa3f3fd40dc8f4caa3b1c243b381c6aa3710742a25519897e134aa8bc4bd0a1a134aa8ac6e102be143409284fd2a27498c26955118f361f72a87c61d0df5543639087270d09542e3218294aa1320743905507a5f61c52458c8b1067a22aaa82c3132a074df41d05501896e117aa7fc5610a8d53f638581d4a9f701fc040855303a953e639484d2a9ef065c0e854f5819e030425b543fa87e210aa79d46509a13e360dd8f8ca9e30ae41108250a9df4af40b054ed85665382a75c04f014d53a635686b109f5539e37f86370caa1ffc42794d4a9cb479c288855f0fd61fe42c554e380f60a743a254e184320942a6fc10925bd537603e84710e79536e15581ef0e815366a6c85810b0e437aa6cd1a10b0a4372a6bc0f70502029aa6ac6d70e29534e24583e2a9a31a6c23e84b4a99f00bca5b91ef02a5212e425882ca99b10cc2188f56a9971a1ca64c7271069531e3eb880aa98b4c442a353cda79a3f5c2398fc8a98710241ff907ea79b119c9e6532580a2055a047d325011d53063fe883ea97f020c15d80dca97b04140848f48a5bf016c96f54bb84de085c12d54b980aa00caa5bc5b1296b1b9c362409981320a52a59c0db01924d9412854b18cfe0b3aa57c1f1022605daa56c48907c551de2419476a5c7077c9718164a9570acc17154a98c52529e1b6825906ad52963f888550fde203432786270d5a1c4aa51c28d05cf03dc05342e185ce031c17054a186f20bd41ab545b8ab2516aa4fc4b50b39527642785a510494ece9d983a0a937126c92b54998a6a1bf2a4bc49724ad51ce2a79472a7674ecc2d054958aa651d2a49c4bd0a0e134aa45c4bd29154a0e25e85070aca4a0c26954918a0e159438b948f8b1652363fe8854a917141c38b84d30fae2142a44c5530b35521e35e830ea90b153c38654298a9e13a20adc6e5285105560ad801902a9520e3278714a90308d4186547f8b860efc268547d8d7e170aa3dc2bb070d51e61cd86f706da1b3438a547787660f92a3ac6470e1951ce2d0859b07424ecc1ce54718c7e1a92a37c7210e4e1a2aa36c0f9014d51ae1d683d2a8d3187437e54678d821722a32c7db107d518e177835c8a9b15ac2a65461897a517e3ea84d0a89f18cca27545d846a0c42a2dc0a103b1516611a8312a8af18dc315c83d100e18aaa2ac721101a18b2a29c6bf0b8a170c02a83af07a551461e585c8a89f193c315544d900e1f1aa25c7d50aca51263fc8588a88f16bc01954458ac21522a21c07900fa504c25f94418fda50fe3eb84d2a87b08d491a543b892e50e631c843aa86f052c27753e78b5e4f9aa1ac807107950ce28e84d3023e07629acc2d326b150c631f870ca85f0b1c13c542d8256071aa15c2d9074150a630e86f6a84f0b641cf5425a62a1bc2a11c7cd0fdd50861778356a83f0b64350541d8436099aa0dc07d00ee125c21d541980f2) (q (ReplayFast.packedGroup 6 0x4ac102836f1ff159662878dea9fef04ac1028ff7071e3fe2b2bc12b040a4002b2ac10d02b1594e66c8cd5199a32bc24d9276aca31a8435282bd0c2e19d2b27c1871482144451b451f8a3e586a93ac65524e95936800902b0b0a40c2b25c807289d58f61a38b18aa3b1b241b4812b2a39400e15e86708b031414b1e85810b0e53642679002ac7b58f48cd858321b5592636786d518e1591e479890d068223c2b22d5552c870d04638462b8e0218aab20c6ff0e023362b1fccdf19b6335c37f9435289d58f6267902d0b063ffa9f6c0e327d958560fc817689e7078c27952cd83ce4b327c6c6d31f19574e36b95d2aae30a84ab854b181e652c2a6dc05d29b54b4e07792d2a80b07b4a0253db85564f6a959c29f2565572e2479614ab6b0fe4ada55c9ab92572aaaec64f2ab955b60f4956c91f30d2c47c54a58c6652929cec0e72739534607f94d0aa2b12f4a8a533781fe4cda9ffc03f27fd4fbe0f593ee8a9b130c2a6425b854e096a424c0ef1091211e1548846908b017c422441f88ce107ab02c1f52c0958ee0fa81b2abc300fcaf055498c665522a55c0fb295558e61b788169067016c419406f81f601bab01c5e52c05515e0fa91f091ef1ac42a5487990f218fc46c48ed89124e5243cc8f700f201f4a2b88ed0aba21e42a48978a8370db41cf48e9892e162243cd45711d21c2c318807d00ee1fbc3e6941b0876262424788790b4158de37f8703130558d603e896d23ce25e2476c8f728ae23a431896351312506c3e387cd24d6191c47648ef8a0e1342476c6cb0c6223b41b3963691db01e403e88ef288a23b2b1bc7210dfe268ab1ac8f70e16166c43cd45711d218c443c895b00fa01dc24a83c108761f2c3eb924f12d921e6a2b852f0a6226841a48878a8af23a431894570c8e18c403e807700f623bca27880f0f9e125421d54578e021b2c03e807b06ce515c03e807700f6480413c867f0e421f3421d48e98d9618c403e807b0c8e18fc322894b129a23a43808367286a513c4a7563385ea0cc2b18c1272a2d58ae986868a91ef58ac32288f6ac5701f403b86310c7e242c24a843b0f8e201cb158908ac5f1b64389562b8c7e58ac485562d89d21aec37d562b80fa01eca278910ac530acc12a52f38432094a057c31d030a041401c92f302c202e40578775848a1dd403452f380721d4491b92b90e62091405892f2ac4f1b0c19a5329808e4ca2b12c2ef06b1588e0ba93ab034d588607c80a8a70b09ac9c2561f890e0af4337561d842608faab3c2172acd544e02881589f1b12f47c6850b2a25429e613863b1c193e3628584bd09fd3dfe1b4836b17c93ae67bf8f8d214d3aae7718eab1d9a500c75c561b92423b340be8eb89d5b153c275418d8dba1b4c36c8e7a830f24840c3818d1d59586607f859eac2f1b9c1f0561587e65792adbc6e70b56180241dd5b71075584e07d82e4ab8f0d7413f9248902b56dc79c88151e7d56deae395b6811f04aca454037806e023a9fbc0f527ed584636283b12c1f16cc01951f58d9e47d4389560d87564842536ca1b140e0cf4536441f874e10c420f560b8bd24f4a92dc22124b5582615583192475023e070808f00d1581e0c780e900d1581624285788cdb0b7c32182e48cd719ac06d866cac071ae435f82232c030acc12847738ee61dda4b3c04f0145255e00e83dc92a3259c4ab851112a1259e28e850b12cd57fe1b082eb104556062ec9580abfb15640ec55d980c657641f683f320f957ee2aa84eeabf30f9c79b55f7897e1342a2fc4bf28bd57d61099586a98353042c755f38b2a15d2af8c5970e1957be0ef80ef25bd57b611d85c8abd706fca05c0e3281548e691c83d8abd3132c3624f7f837e06dc7bf55e783da13e40b155e5abca0ffc20291b0abcb462c2059190abc7578c20484032315578e8c683ff235957860df80e30121570e01280150a9e570aaefc5c32bbb1afc27755db9dba3b841f38edeabb3018c0308ec507ce3b2aadac3f12b69575ea648684abab0c7c41447258b56170a250c7250941574e32885daaba319441b794d48e531ca426855cf81d60a7c39e92df0e5a000c03455cd87ea100478c55cbab9646342069190ab97100c20291b6ab930fb41fc83f72345571e1fb83f307f2472aae2c217247d4bd615292f4ab8715441e955c19e5a0fa479155bf8c861c32adec18303be0832798cf31086a3aa2addd4e90bb556e686c83f321b556deadb8409081646daadbd1ad081a46c23dbc7b70f6a48dc3a0800702c556d61f58f1cab6716ac2e253518c3e16ac2e4460985564d42302c6090d721812850c1df214156c601b92acab5f002c1ec50a5ab5e42940dd8f86ab5f06fc0db8f78ab5b1d2c0b055ab8d9e1c4a98ac6372629537e0f294de9d6305640ce4eafab563ac474d81b91d5d56aead58ea103763b4aad5c1bf036e3a7aac5d493122b047c0ce486390c6562c48a95a6ab5318fc2e14eb5897a4a42759c0671d660fcc1ff90189d67019c0308eb507ce3aca4c3c06300c2261aac5c8632b16231aad3c06700c256948dd840b1e5556961f983f11e85568e09384d8ab17187424d88d6a25b12f4268512380ce018c0308f3d1d9e13d4795486390c61be448a86e30dca230c45688cb07ae5682839c1871d79218e48a8862930f24844c381891fbb0604756498780c62484030896b9d7a) (ReplayFast.packedGroup 6 0x2f44319862b107e19343f891e71c9d070638081c11fcd2a0e1eb91bc8cf345ccb3286cb17722f3437f8bc9172e2a0c5798ad10a365b742b2820524ea19e4a964b178ca238124ddcb1702563832340c42d005e00740ac825908321a044dd86cb1b1a40145669435177540163658e6d1cc62b5cb534d8d810a0984216802501ba007491083ad2006490c20c8d8c9ff32ddc19c8b629fef0ce45b34d8d8d9609647fb8d8d150a5574a1a8acb86c22b2a6c6c6cb06d250d45cc812b2cae36348024ff78d96096456b8ff92cba0d1454489dd2dbe3fda7fcd6b11c292b5e1b4836115ad26ee3808259083226ec7f3cc7b198e2a9c64e83650d9259aa4ddc42d003a00bc0ac900304b210640e0c1c1169a55745a24681885a00bc00e8159200645cc8018bb9085a0074910808504c2009406e83bb0772490c340835103ee5b7c36289bb0de63f9cb2c4681a0062ee43659665085a0eb41dd83b9248610647fc89bb17925b8437f92750cf21c2441f879b0fe20c2435a82e905d6553436286e51a4919e63408679205d5b86b4e8d97163608147ff56df83ee06727fcc42d003a488480192431ff15b760958a829ff353c40d386f32c662e5c7fc8ad0a06f10b41d683bb14420e82802d005206e1614817551598d227fc6558aa7193a32dc665856b2a292bae155938295cf2b7c575955d15cd3f9e28d8af32062408c27c8fe6ad273804b498ae0ad9f193c32a8e5ead8b193c32a8e06ad8715842b28de4ad2b3854575969386d25ac2b28c64f0caa333a0e0ccdd1562329c66986330d921694326849b28aa3f5c0e0902ea4eb403c80983e7202145ce66a8cd9199a32ec6628eab8ca235a62b0849b23a120e69218259083210bcb5d96510192036423284a5090e1c342a8844f08921a8434e827f0c1a187475586170a6e578c41c8d692d8e5b247018df11bfa379c32a856b0a2a47d26b4cd6922e6146c29396cea2e745cc10292752aaa20bc3f588090c5e2bec8f38af0a4eb2c4c93a8af4a2e7437487283e721d935a66b48e171bf62bacb5e8dee9ad3146cb61483990725a4c6c38d891aea35a48b98d80ad275b14b499555105e1fac404862f1aee479c6b556939b1e49d46b855e3ac9e360c6ca8d5f1b2e49a46bc4eab8c1a19dc5a596d90b92185c36096030a6e3aac6538c9d193e49d464c4eab9d5632dc6658cab1992330c28491738ad65a4a755c2692d2a146cb4b836d06de45cc1ac81b30032043408992211d560fb4af156db897e5532b6ccc7918ea31ec6418c8524d312fcaa6851d24d25552b6bc4d109f60f9c2c45173a2e6468488a8fbb21ba46640f782ab00ba038c2c284a09077146c2848caa902b20ec40a56d3897e5b4ca0956d5aa9a5b4e93684d0ada30d1c70156cf9c1249d46f656cdad8e5b261a396c8ad9715ac71156c99c8a38a473085090ad619548eb56c7868e39bab61c3471cb639ecb618e3cad8b35cc6bf8d912d870f5c2af91b4acd30bf41ac9655022626bab1ec2fd2cca2dd4b6183592c7a59a2b61c36d2ce958f60d4963cad2f146cb4a9697196649d466856978d9e1bc440f882f0caa1fac65691e719715a566608ab1196a5af466f56938caa47d2b3ad6692d2659d4b3d83472d2958f6b1e942d0ebe49aca0983471ca559d6b4b8d82aca310b41dd83ad144259427fcca83179a3fe45b05651885a0eb41dd85c30b920a14b2d84432ca1596e34a8462a9cb1af41ac4caf9976331466b94e5195d595e09582051ffa3fec1f38ffeac9f0d1c5e545e7885a0eb41dd85e7144309fc2e44581833e160428f8a212cae26e44da89bb24ea2702b26c19d2c9e586c4d98a41146e5af451c5577833a55dcb3a961b068e2972abbc19d0a3e3fdcabb49af833a26ba510c5812c9926be29e88392c3628744d7965b14415b069349298ad7f49ac3fb5659acb259322f3c42d075a0eec1dc85e708861a542e145e786aa1a842f386a495472a8c64e8ca519325af610294e493eb067463a8c7b0a3e27d2b5dc2d92d7610b41dc83bb0e1a110c35086a5284e0d442f3c6c50bce4dcab5dc4a52d73121c3505623ac460692b5bd35b07355ad61759534ad670d1c19c8924ad035a0431756b18c6650d431596af8c9a382ab56cd65286a3582b55c3d70bb518be2d286550c5d5aa671d96a71c6159766c48d911b322b5c24d864d2cb95a9e319864d0c5518863108712ad4b086c2e456a3aaaa1bc43698cb4ad4304aca49569f8fb620dcaaa4ad195a2364c6b68d971b1604ac32883d7204d5a7624d8e7e95e72bcc7198e251c6e38ac0958651093640bab4dc64f103d5a6619c8d2ead2f2b446b6808f1b2d5a5658c808f1c695a4e6cb83471d015a46556836519015a3e66c8717195d5a364298714ad170674665851f140d5a260ce8cc90a3e2812b43cab106ca3212b42c3cf2d0708dc2e45669acd2357aa1ac6ff28695a06408880aacff1b1c3648ca4acfb1944a6a4acd86d20d84566567b9cce59e61a38d82acef0cf46975675830e1424523567386d25152971c05b25c559c62ea91f4acdf09fc1cc54558e025152b36c5050df559ae3198721101a513caa48cd2acd30d1c70756678dfe1ffc4179554a86b513c3199434accb0da41b08ad0acc70cf4b30c349138d2b26b30836906c22b22b30caa306ca31d2b2fcaab06ca31fab2ec12b205d596e095964c9ff3)))) (q (q (ReplayFast.packedGroup 6 0x2b861a38d7e804b009457041c1a41a070258fccdb2d26332258bc6db06de1c5257fcc750682318a572d6e918f52b8606a842c91ef12fc2ac96db0fda1f5ca194839891e16723cbc7010b4a1b5cb4047058e0a1aa4355862d10d2152a382c83d28aa49ac47b41c184b2106441c81c10f2e1c148fe8a3f06d22b845724a3f99362c5c6504705947e2bfc3828b1f23fa0da493a944f0c9e1b3c405880d10a61c4ca0b84bf0a425b7aa0bcaf915db1594576527586d22a2258fc36916362bf458e91fd160d2c7625f851d2db65b7c3f6470595fe5bbc8fe870495cf2aa41b28c7c8d031a0455247058e0a2b9ca2786cf101620c43eb8b1d0b562c7c25f9416963f32dc28e96fc963b513c4058831163a5574b358cc2963b32dc65c851d28812b9e3838cc11562332c25f851d037a18b4356861515cd2bfe57f836916325b748fe8b0a95ff335cb4991fd199128fe51f8b1d06d22c7c57f84bf0a425b7c3f696db23fa2c2258ed1fd2dfd28fe66d836916391e5e13088390382096420c963f0d961e5c51f92752d1a1c043199435107a51546fd926b0d62152c0d48347067a5ab4b718d10ad1b38446fa92f923fa37fa93ace0f286a385a51fd6e12486106470a8e13147e47f47004a3f8d9e37dc706825924ea15842938a3f105e20b43f591f3288a49f40d4836d2b0a0cf46864a3faaaa183419e95b71a191e5eb1f86cb04c220e40e0825908325a343cb8a3f0e0218cc3ff884328aa20bc3eb85a30d5a1ac4a0bc521282d28fe5e691fd0d9e1484b7c84bf2e06134c0958a3f160d5c0e29087db106e5bf630a9554adf31b3c72092532dd7159470d56a7868e365aa20c60f2ac51e5eb70924308325a9c5e891fd0f2d4aee1a38d7a8f2f1e5c0958b092dfa2bfa3cbc6cb28821e5c25f852109a61f4c3ed926b106e5b6caaa860d067a56dc69847978b56390c28e96eb105e1e5c3ea84d309b21ad495d56ebaaaa183419e95b71a4d51065d884bf2cd6397c28e94412db55a9eb5391fd1cc95a36365825908325a34b7c87010c6650d4421945516421e643eb85a30d621acc09596eaadf33a047298b19097e04acb8184d30fa649acb6d96f8ae07146cb7cd1fd1ccd5a3620c8e831cae2c74095965723fa39aab35c6d70caa18bcb2e880d06da5a32b2ec4bf0e02169436b862f1016203c40887f105d25974a09563f9072070412c84192cfe58fc6508ca7286a328ab1fc41904b220e40e0967f2c7e5904b7c91fd2cd55c0630a86f0acd75bfc31994352cd61ffc4219455199616ac41787d70d5a1ac428e9416adff33746638cbd2dfb14742b096db097e1fb43f588310fae1fe4aaa84d12df70ff42c456f988320964b3f963f2ddf47f4b7756f790621834aaa56f58ca2183c40f56f386665bc60f8811303655bbe66c86cf1976335451f8cc4ac7f336c66b86332c7d499e2d29266a5774aec18456ed8d665bae18484d7257708a495d41bd897e202c40787d70fe206f2b74c34118d15b9e1b4836115a95b96557836519055b8e1bc9584adc3121c3384ae78de220bc3ea87eb03792b865738ae0adbf1f5c18284d2adbb2c04aae8b20ad633a0472996a98dfe1352b53ce7f1ca226ec73e9695adb612fc28e9440962f2c5c65341bda82606f42695693997e557466f567386da59760d48358aab318642d586789d572ebc2b096db0fe221546c68bc0960739444dd96568e4b18643924ad18936530226ad2072db5070638684490aa20704243847b1072490c12c84191fce3aac26a86cb16062b44b498adf8d9649d4aae96b106d22b7a93ad6c51c0e37dc36b862f0ac25562568cfe704b22b44306900495a31b2c3808ad12d9e49d4a2794351016203c40683690fe2214c5828af9282653542d286d7097e06a41b6881105d20d6293ad6cf1c86397c58484bf0b4a1b5c317812b10161f5c40184d709a60fa42ed4ad195a218cca27864f24e92b46b2e8b1115a22bfab2ec12b1762595eb6d84bf0fda1f5c5794b038d965a54b2b8b032009595e3658e631cda2c342d286332ce52c0e3068bd10c662c0c25f9657162a193493a9548acb3202440d8684acaf18cc365870106d204ac93bc83f0fb62bca581c6cb1606393c1b48d8b8b4a515226ac25916a2401430684d51b1540169ea85c289ab1b24b288701200a330c6638aa7196e169431786332cd612fc405880f10121f5c40187f11036574c2a5868507de06f41f384d4a00b59448028633289e49d6404881b206f126c3425005997a2b446674eaba00a40dc8b98e0d1bfe37d47558e04a2e745cc5dc4a838ad62a0a8b9d1730ac25b6c25f87ed0fe21f5c42a92751b1a2c3c0958af2a4eb26ec57951739ca2392424d92771c3540de72a8b1b1cd2384409584bf0a36134c3e9926b23ce38da802ccc519aa33646508cbb199a1584b6d93111b193f9e30c926e9b1b1b5c32887129b17326c58bcca32aba3272579c51b09a52b46b6d88690c5d2b3658b8e0c959703fc172468186ca31e20e0c8390e1a15442278443038119e637186008c57364c3288d8a838310b41d683bb0b86186481b842d005e00740ac83ad07760ee480182612486096420c85c9045209fc34080c5036619e40e086cb15a20bd43159005159a50d47fc462b8d9618ac7fc955d286a0da45654ad386d20d845694ad18d8a0d6437283868c571b2c3808ad72d52) (q (ReplayFast.packedGroup 6 0x2f94a2a861d0e1a10b422184870d3927d6b278cdf2bda33422c0c429085611ec243971f036a10a4215802f090e11ec06c80db0d92490c20c966b0852121c23d85812caa5b922c0c42908565154243847b0e02490c20c883d0b02201cb8e4581885600bc0188429090e11ec06c80db08322b7c12c85812caa27d4668564583520ba41ae41bd836a06f4b90809908325bdc1b59644adef06f4b9081b501325bdc38086c92486210c41894550e1a10b422184870d3a593c30697250a425552b92ccd32e471484ab156f7883218dcb22cbe728aa1c3421685510886121cb228bdd0d3a1fb428e96f6ae4310a4215847b090e5c7ea0f9454ac8b2f6cb6d8bdc95bf06cc56f41bd836a06f4b1ec0990d01330eaf68cb92db6330a340d4552c7a10b20dec419248606d421480db01b211ec243842b005e59ac0d996450d025a1cb278ae72bda14840de564588560eb41dd84290e021b2442188310b861724306971f167a1484b22571f85ea571c4ac571d992e57b4b278c8eacd706cc3648635192e322cb278c8f2cd6096456fcadf06b55c6e27c8f60ae331c2c29a859aabeb57d47a7571785ea52841bc86e52e2b496c198571380364c5ab88c5650e255c3e2d286552d55511e2e585c5079e511ab86c33d1a0d596e40495eca65b4cb43524b138dfe18dc390965b0c1a185cb338b12a66b4cd435256d78ffa1f9c3ed86d9097a1594b6b570b8d824922b7fc2f52dbb1b9c19a4d8b8dfe1b24384883f2cce1e6c3ed860d09a6136435a83bf1b160c22a79c6c929e55b6640395ecada352841bc96b8ad9b497c1d056c98a42599ab63ccdf0caa3342b5ec4a90d395ae692d9632ad67332c32a8cc2ad2f123c325869cacbb1c046078c250c6a5972055c04d01555a2e19e8cf097db0cf45f65689962a2c3428e9562aceb1af437b566f867a34fab34c4bd09a555a61dc9568acbb1c84b2dc80d2bd9595630e869cac9f185c4d586050d4656dc954564d867a2faab23c34718195156018801d28a958f606d80c905be2562af6c5a50caa189aabbc6370c6a2f5aa91c0ff05bd547630695230d392f561b5836517a954561b0836717fd51963e7843ca8ab0eec1d695eca4eb0f4c2e45173809a029257fcaff194a45cc6b14affa4ea2bfa9dbc34716d53de619c8d329bfb0d1c5de4d8b8452172a555c34716e927f636483690256515435896dc93eb16ac30b85c50b8608dc1d69233084d26be1a38d54935716ac30b85c492b311ecb5c490988f6109a33cc0870531186e30d86788b0318d46c5451fa8ca1362227c4932981110617a94b688471594a9641c1890e19d204cc1c10832490c2f3870d0aa2113c2218449052a0a5c11b8f79013203644ac81f7085a00bc1dd81590b86183430b861d0d222aaa04cc1c10bce1c342a884430892113c14a8297046e3de41b6822f004a490c042841908820264211869d0066185c30e82fd26fa0d74b2a81130a6e147c4d796750b025934b638dfd1be25bfc6f345818a6e160228fc90913ea5a245a3819d0a3e27f44d596bd13f53de6921841906ae0d6c36082f505fa59542e181b30c1a185c30e869103e22aae29b937d155626bc7bc89af0a6e593c2c0c5812d992aae0ce853712122aacb6c968b2a2a5a5c28f836f13e502660428487058602628b9c3391a1d3de6b2696d095bf06cc9db4aa39a0a0dbc6fd49a19afe479c6b9495985ea0e141ab490999362a8c63a45e785b20a4c14a844f051d11069ac809905861a8204cd359013203720e0d20d23fa070492185e7088211ec223842d0776172438f890900f201dc7bb8f7907da3a7a484c4430882111c23d842d0776170cb2d96b3096d179e2f3924303825c2c38649058256510a2f3d24304c609840e0841906a6591cb5996550bce1c3422784492dc224144ac8adf13423aac484835306aa09648b988cd0b56172413f92e90d8a1b9c29b94af2aee26ba755c3b9023648cc2164adf84b255644668eab22e62b7a755c9891346266c755895a92b310640e085e706a61c3448282612dc21124227924304b225644d0890906a6096420c9173119a16acb3785c8a2e71b2cb1b807900ee45ca4acc9050d9658dc03c80771fce23344ac8adf22e758f4319864d2a3a3f6c44b88950ac2227a4acc905134645cc4ad490992ba25644aa955d12c124164818909120a242caae891095bf256456f8960ac7b2694b2e897c8bcf591cb2a96b306a6490c0e0807704b21064b5d870d0892179c06c848703661a7408986170c3a488446685372e1a59a4b1e96c92c9a2562b64c5370b025b244ca570d920659fc55588fb2cd62442b85c07900ee113c22497099ef23df41f38f76934326244bc89a31132256c4d0812b2d295ace06296b2ae0f03242165705840a43d2b81c08523de13a427583ad027200cab7fc65515055bf619e8b6095572aac63f56f98ad61512503ca07068631c2b77c42d08f6118ab76c0d9070d5ba62b58e24accb193c2b591f4acbf5994b2f56b383660324657c02f08592aae6628aab040a32bab23c019003a06cc06c842ca86f15541e69436927b149c28a8e249227591cb59893d067a244ab6ec7010d92210ca2a87990fae168cb764d95ac9e3652b56c7eb28915a3642a8d8cad0300bc00e8156ac7f19445415433868e2deaa0bc4a90b3949d61a3833d19c528961a483471449) (ReplayFast.packedGroup 6 0xd9c60556438dce16cc3624f799ef2361a63ec56b0ac238a263dc5c904fe1a82510d2b7144210aa5efcc7d06c62f7a5eecbdd06c631eaa1bc555010a50dc01983ad08c658f60e484eeabc70d741ac94738576099aa2ad643190950962498588a83f1b1ca12531586da0d6a95bc09924d319049dc43f5880e10041fa918aa40f14c4a394e618c7e16ac30b85c29b1f1b3c3688dd6888739bcaf68e608133110c04c8b96998714446f54aa58ac21fb442894452ce64a5a510c63f28a9110e2218cc30c8228845528cc3888610a423d84870bcd2ffe32a95ed256e53522f3c63f2ca9160617a86e50d89110e04c84190b0218fc38692070886179c22485511b1e515421680db17b223dca508cc31bf2385c6158e0317fe3822661cb2b0c6e330a47bc8f704cd2f6664d8ca717b2327464f8bff8c6e2ffa903c63f2e41469e16a839a99870cf466145e78c825aec2f34cc39a2234246828d0717ff15845ea46818c86507a2c0c099083218fc34085811ab235946ad85611986110cb7b8d8f17fe357431b8bd4998718fc92184190852351423d84870c6a593c5ea8d5c8b031a0404c8cc30b02469c221c63f08861c328d3c0991986160431f84191b1e0d1c6fc8e171c0638242b096f717aa18dc6154d8f8c7e490c2d586172c9e170c24383c70859160631f9243083210a4215847b090e5154b278581068e37e470b8e031b5238242b08d818c6a2f5225cc4b92aa9330e66186818c7e16043404cc38132326c64e92430832329c2b0863f1b025bdca2a8bd9085a18dc25284871985360631f9243083210a4643847b090e18d4661d64f193e2f56af692b728d52c8619c8d249627571c2e44a9f8aa606cc1ae46818c7e1a02545cbd515160d8c54f4a8f86c20da41b38a8e812f156404b4aa58c825bda549c1cd052d026631f80988e531bfc3648c3d188e301cb6d8361240d135637f86c9183237246df836709a906f668096b51bad02660de8099144106f65498729037a10645529455085a10ac2528487241a1a745838afd16362c64306926891ef16bcb52444d8d9e12fc37f86c908325b6c934969511ee1fb43068301089a2044585c5a30b852ac638996970b112a9e37f86c9199a31541b396b0954b1ca420c96f7085211ec243869d283e1834af18b4a8e531ca45538a21a8aa10b421584a515490ba625f87010d92169432a86d72bda2884405884f10220ba438a4aa78e5202663868099085211ec552c4872ca902662ac8098953749ac4038cc28e531ca4549c58128aa47f4215458195221c342a985510b0210a2548c47b2c791ca60de86c9248610643949455085a10ac25284872c9e1c3434e85590c1a2a6c5528a9115322c2c1b3851b16252a463648a910c422a4c1b3852116252a463648af9152214741b38b12954b2a945579269154d2a6e38086c915362ac4590968906ce4c52510c5a5097e1c0436487eb10122094a098a210c5d26be38086c90c424de41b386370e420d1c40696c692b32154a3547298e520b644ac96f708511ca638086c92486106439489af1b02363c6c383612dee10a46e6847b090e18d4b27883d2db239826c7c6c924861064b7b8429085611ec24383ad2c9e469c25f96db0ac21fc442a946b1b1e37541b0920aa8d7195436b8712a34f39346e186550782124c8cf4d81a34e490c20c96f7085210ac23d84870776593ca35860d2e3e18d42909555068e20bcb2d8d80ae3f0d1c6a551a7a486106428e86212dee10a4215847b090e0eecb27946b0c1a55544178809234e18d41a396c7abda35da8d3c3471a9126be394924308325bdc214842b08f6121c1dd83ad2c9e51ac30689af197e332464a96c70ac20f048d349af968e14749349555191632e441786352cb51ca638087292dee26bc6f18d9b1cb639bc31a83c10a360d84b8ec4bf29e526beb7b8701135e36246e78e4706c218d425f85212d8126beb7b89af15c15bde9068098935f12fc28e8701083226bc31a96c10782124c3e5d6df0f9610e2b60c3c129e51ca60de92431562330466f8ccb097e14749068429192e11ec243964f19a60f043949298acd70cf45f846b7867a2fba310c4bf0d9e1c0436496db0ac25a5466687f10602215431086b6acaf0cf45fd4ccd8d925b6c58e920693eb0d8c41f42e986da0ba41ab41bda48610640de89f528aa10b421584a5090e593cb2a91fd179a3334095965717725a545d74ccd9976335c6628ccd0a365b04b6d56579ca6595c733564581b600c4133563d895210a293bcc3d2d2a311a4fac1b5013227d2510c2592c8927f65fd8c3702be27c20dec1bd06d204ac38081b50d92490c20c8a21013258f48fe89fd28aa1c342168443090e593cb2a92772cd618dc41e88072bda3934b2b8e60acd7312cb2b8c40a4ef1c043648e5b18ba39bc25f863724ed362e0d4835a93fb47f41b4812b24861064a2a870d085a110c243964f0d3a18344fe8d8b16625a5459749fd86d21c043648b390c6e210c4fe883104b20cf4a5097231a7558f60da963d1441362e31b85211b1528862159455036a27d6214847b0b03121ca0f842b005e036406d8adf075a0eec5108958837b06f42c081b5013227d43868f7f0886112430e96550e4a070699681c093eb06f42c081b5013259ac38086c92486106441e880728aa1c342168443090e59544fa566b8c6e))) (q (ReplayFast.packedGroup 6 0x4d8a581c449013210645818c3918923134618cc311807130c2b594a50a892c0e04c844916062c1c38086cb08320d9c31b8721107a20348f9926b18063f9c68c8e6d2a92398a68cd5ed1a325b3c71f8e230db615ac3894c0398061c04365883d24d647cc390880d0832346419e8bbc9a3334c493b8d20980739bc19e8d34960f528458384292c8a10aa58ec6bf2ced2c1e1e58645004a5b8ca5081b111ee031c06d8265085a0ee425b94369607155c38086cb08322c1c6018c49189a0d84319938708560ee41dd8721107a2c7440691f324d616045814b078e021b2c20c83670c6e1c8441e880d23e649ac5838d191aea362493bc64f289e2a9c313825906da1ac41ad81a90a95346620c870106ce1b2c31b8721101a2c1c41e926b23e6490c2ab8b1d1a322c0c5df4d69aab2181c24382c10ce12c0ea278aa704b20db46c58b029a331064aa4939706da0e0c55396e12ab2398a58ec3391639330e26196f8963b1c043658721101a1064386864508560ee41a38443088234ca583c3670e021b2c31b883d24d61c844068e431cda3614af68e5f0b562c1c19c8d30960f0bd437386c51c4e12ecb7c4b0386de34842a68d1495fb14ccb6c4aa78c9e189c3568714952b1bfc3818e548897047c0e9444988960eb4215844b0c8a112438649bb8a4e58fa394c7032e3913566cb8d790c5635a2226c2c70d11112e04c844d2d8e112c20c9243137610a421587990192036423d8487005e007405181b302b22a5458e8aa70e525b8c26a8e112a963952553c79908321bac553956e952b1e64b6386cb1bfe39046238b071b921c0c25f812b011a210c7ab8f590fae0fa426949bb8832191468c8afd214e58444dd8b030c7630f462a85612db61c943f8968d189d26ee85389bb0c762a540959276937726ecb4a8e5095fb191468c92432d8e1b2c20c8b1d19864b34aa58e5515fa1bfc09588430fae524c70d554b8d961064b7552cd9c22383cb3987250cd5330eb63841919853466b6386cb0832390473292cd188d175e30685c6889b026422586cb0832490cb90844d279e10a4215879901b611ec243803104ce1ca4a508b1d09aa384472a8c57097e0d9c68c44d58d961bfcb3984d5092e552c1b38c3d18aa2fd425f85612db6556417586db235e47443f68c4f0bae2042aa5c6ff0782552ab39c6ff0d96309cb39836725f52c763658c5306ce2c72394d2430d961064b7b8b1d2e4a5bdc36586ff107a47ccb3996b12ab21ca2b39ce0f2ab23812b37ce7d0c763152b08ce7f0c76315a9cbc2f50dca59ca394d6f70d961bfc41e87ff23e649ac40d8e050e525b6c7248d790ca20b1c24d86889c0b37d44ce8e04963b383472896a91cfd113604c844b2e424e5cb08844d154f1064214842b0f32036c0188267294259bc375833d1a162a9c692444d88322c743228cc3214e18ec61e844d18ad2c761b38c27187a2c7462b4cc38d96330cb6897259c223954b75c4bf1a31330e28e8cc2ada31b2cb1fc6152ccd584604c844b2e421bac20c96110ab21e64ab756118132112cb9086eb08321c34318956f868e357c6bc8aa71b2d4e5e20c8e0d1ca239fc3818ccd0c6211343cc52cd8c764e5a8a2c03305f65842715c6e72da130ce2b2929a90e7124caa947999c56376431e8c52898b0de41ce444b8132112c26283cb0d6b0eb421544c5a4861064b9086b5085210ac06d846508f6121c01886cb098a39447298c3d1caa38acaac8798898b099c3658c331c5613141b38c1918aa315c7f384970ac221cc6274e2b8c7218ec60c44c58e0620f48f9926b23ce1314aac8e2b1c6e26762b08d8c898b1c0c41f87cf107a49ac62a899d1bb63a0424b85612a9a511421d91450d5e1314044808d259a48a2619c6cb1bb2314c1b3863d1a32130c71946b5ae42191436586b51ca2394c61e8e550e4a18ec3ccc3670dfe392441e86d70ca247ccb7587128d6b15543229243083255bc27784e9023e5c943cc863b06ce1ad23cccc5518ae1c943358c4f2c7e30ca35ac7030d96106441e926b23ce38dc38186cb107a49ac42187990c8a1064aa686b5061208a4b3b9450ae4b141473e8e7f0e4a15847388e330dae0f5c26191e709f65c8e3f187ecaadf155432286bf098e172421680c908f6118c026956eae431b2c20c8e411cca311c31d8367272f389426187031cd220fc2b59396ae2b06a4b7156798d9e1b5469f4d198e0620fc3f891e72a9a38da590cb211af1112e22586cb013210645559679085210ac06d803104ce528419e8cfb17ea34f4692863906ce1c0c41f87f123ce346297ccc5325f2315ab3cc645277159de2aa83cb09de191401286c10b5e0eecaf1842d021a036423d94370365112eb3c96770aaa5c54225870cae2b5c5421683b909de13a419e83491a5e2964a508379032e496c197571581b25c54277833d069234bc52c96e3026a05040d957158d761b0c19e8d2f29420de4b8a5677885210ac06d803104ce5284b3b571fa33646bc1f68f36adef0d841b38c06adb3050427841c38402070ab63c36906ce2a52b5dc36718095ae61b38c02ad4b0cec4f552b786de1c5a510c2b30d3d1a062b28bd481330264510868118f7190c9ee4681a56e10a4243847b14421a0406c842b005e036c56f8643075a0eec63d569786ce2a62b44c56128d559ceb5c8356acb71584b1c565586c2) (q (ReplayFast.packedGroup 6 0x1bfc34084490d9627f420d8e511b7e30f424b83671c3620fc2b2850f25ad106e1e584b1077e1bfc3658557036a158438c883d107e47cc93587fd1b66124caa8858d2386162403b808701c6106c0ea81d9035205042a386af24521c4c157819110ee4b126d9c3cb1bb2126c2c4850f1b654a5630a95d72aa938ce1a386cf0dfe1b2c2b092f906ce20f441f92292a5a47cc3fe833d06920784ad58589055e03c41b882090f4a1da26c5c5a50caa52a4a6a46ad94d21ab268ccd191ca218dc61f4d198c6618ec61e4a698aae4a52420d66f0c6e18cc62c4825904a18d431b8c1c904b315431e8dda8d5b210434085570d5a20941b08367187a300462097170e1a50c45f78645185e30fc36d8c130aca193c389849710aa495c3fe860d0b121414b1648258d5a210437f86810d9627f49e7882514d2193c68c85650db24bba68cc6cb14d2193c37f8e1f1b5a30bc24b8721107a1c9c8f986850d12183416282c728f2359a534c6ff1ca636fc41e883f092e386c8f987fd0aca36342c48e490a0a299e30c922a904b1bfc3658e511cae20f470e91f30aca51ac7f38e4a8d5b210437f868108921b2c2ab856113fa1ab41b083670e32299cb39864f2aba107460e8bfd2e2e30445f586d909860bac389884f10a220943f185a524ba305c4f086e32a79299e2ab93868e330d9c6298c550e1a191460c84971fce19ac627865109624742356c9fd0ac21bfc3658721107a20fc40691f324d61ff468c8a670c5a51ac20e8a690c53193c38987190d5a1abc1b686290a8e09646c54a699bbe3f9c6e94a678dfe1b2c41f87fd107a49ac8f988430fc615842ab8a671b1a38cc24b858d0b1214140c884e909e21aec0a08a6914c24e5e30c86fa9c67376c7f38dd094cf15842ab8e7d1c66130c990871703520db49cb83591a7a1b0c92e84e90a66299a68cc5570c8a4964230848f0b12141427484f10d7e1b0c0e4924928a121062ab929509331a044fe93cf108212641b38c3d187e304c3278497185e2c762b285112b3e56aa24cc6ff0d962c7468c84990c9e591436786ff0d9615946d684970e4220f439391f30d121c5495dc2c52835126637f86cb036a37044bd897d107a20fc8f987fd1c3a159428887172b56162c2c482af0cb20d2424c92c49a331bfc36592bb0c9e34642b29645a5f656aa68cc3471acd2c7636589bb1ca1210636785570ac221041b083672c8a2c74929884106ce306c20e8d811c563462b39c5611836107425896578926470a58ecbfd083a2c72b22d6451083158437f86cb107a47ccad588410c5a193c20e8b8890831584420836d073a2aaab23c14103b159161b392f8ac7f194492b563d987a18f46df562f980e18f46a7556f8aca359aaa6c41d17a9552e31f855724b2118434a85c30b961afc360963d24911a065df868117554eae989871498630ce4690493d892a1a22340c68113fa4f3c49e83671892305420e8c30927b24f437f86cb2756193c390883d101a47cc93592031b5e15acb1752038c9e10749018aa70c4e09641b686b106b606a48fc54379a962c5c67b53ab8dfe372c20e883d1c4e49ac66153798b865c2c2e55363890212da98ad6e3294206a412c8704a59b1bfc20e94350e4220f412c880d23e60d5c1b68aa6927b18cc31b8c488d0327f47328e41127a1a047334d6985fa1b12340cc470c760d9c37f86cb1c4a15ac36c84c30d02360cb8b8d2f05d620f4914882323e649ac1b685a31b1a1c4c2a38e5d0c9606a430c86e30c06496c1ad46819c4a1b642b58c470c761bfc41e91f32c7248a43408d2e927b3994623863b06ce1b2c30a893d2ccd183e328860f0d0933a67bc833d068e33a2583c6070c062c0e24583dc93fb155ca184449810a112424296050af2035c0fd926088930bfc22449a18b5618646b4468186da4e5a224c449013210642ab9243004a2c0c4d08b07279e10a421580d908f6121c018801d07720eec1d695592e0613bc2c0853327561a0462d8c43186e27f460f855f092e424a340cd81187e30bc61d86330d0136062b0955d183636046284b07934202649668c5d262a2c1cb2b5315ac8e3172966c9a11606112404c92cd18824de458386b6a59b155c20c955d18b22c745838d19867a2fda58ed55d0d96302438683610c6218b24d0cb032486112438086cb013210641b3863713422c749e78429090e55649668721107a20349358d18a59b1c043168721107a20348f995ed1c96348c70c864f0db65c4258ec09908922c0c4d0863706ce1c043658419163a20f4935931523ce4b3298acd1f067a38f2966ce5b17ff0cf46954b1d8c6e0d9c2ab87010d9610643908709101a1c9c3cd862d17fe193ca1a8b1d0c4e10ac2d186b307720eb4277811f061208a413585c70c1a1a1a316c701107a49ac390880d0ac25114aa681a90d621abc316922924ef096498a4b1d963a19141e585c30c1a193c93b86db067a387c2b2949aa4ef34a468985650a2247d25ffcd27067a395a4d0c63706ce490c38086cb083226849cb836d07065b84aac8721107a20348f9926b17fe346668c95491c9e479c7184d199cb2479c71d4bff97fe1c5c5538e2c93432c1c17a863706ce155c38086cb08321c3432284290856036c01883b90776099c22086c506ae1b341b68721107a20349358d1913420d1c74195491cf534665ff92290ac2) (ReplayFast.packedGroup 6 0x549466a86e32486268293fd54b098e10ac93f8cd5992632f466a841d2cad4be60458557191250c49e78cab2a9618a42b984b12a5a4be424d91ceaa974b1c660855f196954b6655861924fe54966588c93197a335466e8ccf0abe553297cccb1192632f466e856b0926473a963c5650ac232a28a2c4930d092f9e642836317cd31fe5f0836318fd32262ab8c890282549464481410aae451497c527f968a2cfc5a8927988922d2a8a2c08b191205040a689fd279e2c7c93c9145258e06a4306835906da49fa655ccb7195632346628ccb198e300e20e8c02aa4b1b0c97c5479883a18b2a0dcb3d06c62c8a9c3c0d304cd4b1e35f91450b8e06a49245279a4f227fc28c8caaa4ff2c7c96396a3105e20b43f591f32d1e49fcb4d8cc1192e549465a527f99621c5c66e5145991212ec04589fd029a4f3c8a28b4d16962d1459f8b51083a555a93cc52b0a2227ea8a2ccb7195632346628ccb198e451420e856b2949451665b8c8d23f23312644c55709e214f42ab84ef0d861afc25d84f10a0a4f3c4fe808b24fe06a4386914524f207649c38c890b8e0134a5183a0991351e430696a319120db41ab839f056203dc1714c89905a47cc41787eb2d1e322465487171981322699091f9191145162ab89fd279e13bc93f81a909e21414045941b24f64514a3cccdb19ae32fc64a841d2d254516b2084bb0c521b1c8a2882f2d46510630a8b4ca83749ec9c3d2c719924c5630a8cc6963f335c65f8c95083a2c7a97cc53d09d14b5ea57819ca58f32dc6558cc519963324b328cc6a38318f464851458fd61ffc8a2836318fe31cc8fc8c78a28b2f845eb91f917b540a61ac835b010630da715c08101060d6a6eccc37006606c4af14db38a5a14545234d69819215d2340c6811c8930de17d82fd0065306e040807f03ad30364e4833b16a52ffe24d91ea95fb1c0c3808e5295c31c0c3808d7894db5bbc2304a6b86c25ae2512c7011a4233dc4c2c83d24d647e24a3c33d124d1c6632786db0e31250e1a48a14811715cc04546ad85f616bc36246818d9639ac6e68c4b083a0d9c24a92c72ac1112620e955c883714cc37e408b8892106c045841708760f2caa5443b887618d431b8c1e8877315c31e8ddc882f584431b863318b5022e20d86810d96155c0458417077e0f2c1e483d10876261472a8c431b8a396c4c0870106ce50c42498e2109625544287808703b2075409c814109c213940d7803314aa05c42d790910b02057c695443b8d9610ec356894306ce143c61b49438e060efc39087cd0a1e250a356c50f1c6d10ee1e586cb08760d9c62b8c1f083a124c536443b8e060f2c1df8721107e1f343fe86ad0876250e4a383cb1b7110ee4a1843a8d5b0f2c6ee84930d59105e0458557279e105c6e28e5b2862388472c84970e9a29542898e550e021b2c62183672982081c6bf9717067634aa3a6c55715f9105e3658557082e141427881410e9a28941b38c370a2627c2512c50509d212ec5128529149528962af8513241628d23a6ce370a2629aa20bc9fd082e0d9c62b8ae118b5105e4fe87030d961c8441f880d0ffa105c3a689431b72107471e8e3b2a923f9c71849438e0620f493588430fc6155c2af91e709864c8420e81a92dc6074c680814124ba28d23a6c7030d961c84406843b1b72107471e8d73186e38ec16384972a9251bc718860d24dd10ee381883d24d6155c2af91e7264254b420e81a91aaa074c10381411469105e73f8ddd092e1ab2045c4490e9a10ec1e5852713fa12c4045836718b6310c60f8497083a470427283052051022e29383cb077e1c0436581b50e4220fc3df87cd0e4e1ff44a18c431b8a39642498615298210fc2c491eb082e078c045834925cd250e36587010e421f341e583bf128628944a38db892870f2c1df89431b721c0436587210f9a251e20e84930871250e261894688771d344a189fd279e10ec1b38c5b18862b8660f8497083a29b661b87998abe5ab48f3443b92861c043658843106210ec72c94411c9e2b847158bfe88771c043cc8a251b72107498a86cb0e421f3437582ff0aae38ec24b843b010e07640a08a69869229b2512c7010d9620f4935855f2642130c90581a9067a5b8c68047998aae1e6427784bb128e0d1c6b949478d96157c1a3920b1aa9250e2ab85050a2214ac2788141149521de1b0836718191e660a08a248e9b395454a86cb18ae0d9c41f87fd279e37744fe8e7f092e149c356c5890abe38da20dca69083518a63cc86350c6e18cc60d449980b61d3220dc6ad07961a0422486cb0932106c4fe84b10c52250c249894706c20d9c6008c41187e5c5c3278bef185e1b6c2b28876928f250c24986ff0e421c9c4a3850f1c3a193c342860d0a0a184470f922b1c31251e4a186ff107e1ff424985890aca1bfc4a187210e4e0f441e483bf0aae554404381d503b202040d884e109ca38743278685239a18343358e1f0dc6564c8a2494387a20f241e58dc31b82250c4a3864f093636b42b2850f23a2472433584db0b561b8c6b491448c530f2c36585610c520d9cb39955d0c9e107424d8c110db221de2878719ab3e1c4a314c5610dfe1c84421883d107e18b440687e323e649ac3fe841d0e3218a428783cb1b691c662b0946b0b12126c1e58ddf1ba636d436c84c30e2613ec32583d52ab1106e24c86ad0796))))) (q (q (q (ReplayFast.packedGroup 6 0x10e4044c7cd0fb1004e0368bdb002602241b381211882315460e8c5d097e107428d83c12da904861b386b70a3a0d9c38384bf024204b462b83c1092610743e5412d897e14742b096df0ff65092090c3672c99022654a86cb036a0484412883f0f821f3c3ed87fd0a8634a47298c411b86396c28d83c109265b5ca7984d9298255442c484390982049c096808908e215a419c8d7d25ce08241ce84110eda0db43da94e707b1150e365883d23e620fc3f886810a86169e28d83c10e51150e3658ddb1bc633fc31686db0ac20bac2a184438c461c4a090c121067a06ae0d5863d0c6a2fd20d5ccfb0c6e2faa090ca95067a2d6c365883f0ffa147419e872907823404b3385612df5004e0368bdb036a5a3400983672cd6312a009ca950d9620fc3e787db0fe22fb46998dcd1cde26444c6954d1c8a399c22182eb07821b6c9058823083a10f4a9681e90b52169c01f812103561d6c0094bed952a5494365883f0fb60cf467b92bf1a412f6e5ed8bed1a0a0cf46fc4bed991232fc1b38bed185532fe3658cbf1c1e59cc6d44cbf8d965a2c19e8d0b28f23442644cc890c7a18d46134c899b4a18dc6074bdbae1a380a132c06d04ca329417a93cf0c423834b3f8cbf191213145ed4c89acfe32fc8e087ed19b206a4b718be718fe322420e96daa38359fc65f87d72bee13141e08c88997f2f84b2082f5107e1ffc3ed87f1105e55dc8e08cbeaaef2f8425f8cd90e52134c936c1a9077e047caab92490b921c2c0e951c199160f0494c94f324da32e25f0d57723822f8266cd4ff2826325c20e8cd89c1b323465b8cc52d1a10741e087292da65c545ee462180da321c6538c9b1942327420e8561092628fc5ec969513f509969e7862104c92bce249851b0b11110e6e6954d1c8a47e47334265898a01b4b3b8afd104a1b2c17a9655107e1f6c2218e0d2d46555c92495e3003600c413283d311ee171c385863f0c1a584425f81d3023e2bcab51cafd107e1fc43ed81a90d02370c1e0924f1c3d383641286cb15fa20fc3f882f506ba0d5c0d4836d0d02370c70683c10a3652d425d94f28d0353fca098de3083a3a02221c8250d962bf441e8807107e1fc40368dcd2a9a3914733841d078247e422186812d2b06a430b863f2d1d59de41286cb1bf2380c7078c2b1b520d9cb39c41d0c5a385a310c4c50c4159be20e96d2accb307c621945f897e47e2719c8f704ce333600d803107a526be38187011c81188636582f5279e01b40da8a95135e18c431f966f0c4220f48f983472cee1474a2f8e33199a0f046aa4e3387823522666c6cf0a3a33342b08e33083a1c4c3278d50a8bf53ccb51926d897652d24d7ca950d960bd49e7806d135e0efcb328621068e59cca2f860d0dde514cb4794b503525a54b51963d2bee49b4a7f56a38ffe1ca441792991aed5a56b4687291ae959ce21d96731afe1474394545fad2a1474aaa9667105e517cb1e5695ad1a5b22b49c6af29e55a3eaab92490b8952d62d594b4935f0bd49e796650c420d1cb4786292cee5a4c30685c30b562aac4d78b6ead275a3c1a386210c5259dc28e86cb152a1ffc417955516f55a3e1a38e6115562dbc5b889af96d226bc5bd462190ee0d9c1b08a6b2dee2ff4600841d0c412a563808a94ace7391cb3985210e5158f6b1e86350c6e304aa7fc4bf29fd5a36b4686350c6e3052b46cdc90c7a311ab3dc613172959de365967b1b1236146a592cd1ae959ce1e08dceacdf1b2ca8a83472cdd37662d785ad1bb159be6b08d5f1ab235949668d44935f10744d7566580da4edab2bd5570c8a170c2e283c724963762b29c3c70b91429eb2a8c8306c62f92614d0a70c6618dc614564596760d0459e562d8ab2191400e809d079e29b2b08cafd10821b2c72d8e531882395c327849b06ce5432aebc2fb06ad393628d8d329c1b1b2c72d8e53188239341b394e69c0b38347028e10aa4b0cf428e9524aab30cf45ae55578d8216bcaf150938a4e356a00fc35906b6007c17d9092aa9b391425f8e02aa5b135c7014ca5aa5a332428d8ca4aa5b149c2908c9caa4b1484683550196ca0ce45bc5387868e0cf45a94187830e586a97cc34713914b6603f80850182033ca805029897a53ca4fec06100c6069200fc081003e40a24d0c9fd0a36149c4d0527f8c2a2762356c02d09961ab274ccc3706ad27f674c852113f947460e994af0341424e9c38dd89d33379c28a8e0299570f743024c1b810200a4af149fd8a1238a2012c0c3004926862878dec81171b3c36a86d11a75009606a8025096e1162036c43500da0f2c2ab89fd286212c431483d10792022c2b98cab1342552c24d886319aa09d48e484db09ca306c8168dd9005a16bc35685810dc605cc33583e1212605f48e892d92ca533562ab8141163f14cc27586bb2a7927f621a808b00da0f2c4fe83c908562c7c25885731956552c74c8cd5093616243fd88310c2a5a8a8cdccd90ac232ea74cc5270a1e32ca644cbd706c631ca5edcbdb06c631e24fdc5892d7e15223a6c6150c223342036c06d086b0bbc0a6830e80db32249e7874d0aae50c40458cab00da09d6294850f13f501b697c8c890116155ca1893cf1956552cb2086290e9a15cc258927f09de052c4d0849b2336162474c83eb080a1fe48d78f370ffe109403692cf01f6470c7e99163086a09d45eb49a1aa96) (ReplayFast.packedGroup 6 0x173c38586fb0a0a112c26945cf93564de220bd26f00250ba630d806d152a1b2c62082e90c521ffc40d884f1c0a105c6cb8c571cfe377473a8e551a7e0b1c24b86df097e1a2c34485cf2bfd105e3848417067235e220bc5610c550ba6036962d003e06a41748c29082e34642b094ff262218aa00fc64526f21c3c1e3801e9883186c03686cb188218a451281a905d1310617a86452d1e06a4b168c1b0dca01b41748c29082e34642b094ff10c61fb46ec87d70b860efcb3695f685d32a543ff883f1036213c3f88e05188253fc73f8e750c220ba2620ce511c9235e461e8b218c222ffa30dc06d286215640ad861b2c5e0ce40d5461b952a09dc0d4861b1c22377472a83c10a365c7230dc6cb107e1fc43ff884f0c3653fc590461b9bea357cb2d8d0a84b3075c009860d0c3a186412c870706ce0d8443b96f718123014327849b0dae495c2b08c0084b3004c30e93cf0c520964380860d03ae1b2c3ff881b0c3631047fc8b7b17fe2ce2620c7010d9618a43ff881b1ff2193c81b4c399b5637ec7058e150f971074aa4461b80da4f3c12c80130c32187430681d70d960bd43e581a90c351f2e3808629107e1fc43ff881b0f9613546118c3117fe5992618cd5528be35fa611cde128be396226ac4d518591f2e380883f0fe2308c3e5899c98471354b2e8c0f083a308260ac35d28f60d625f6c8630aca258a5edcc29082e3464319863729fe158462889598fe225624ced4ff165d1f2e380883d100e20fc3f8854329fe2eb226ac7010ffe206c26a8e0b1aca3854326827889ab1c0441e88070ffe206c2a196c51c0e357413cc2c70d0d0966009861d279e12c431486190c1a075c365806d152a1ffc4278e0504f206a430d881b05d2213c12c866b0c561c242ae856106de1354728461baaae004c036861a8c571f2c36d96390c561c4a3e5cd3d1b1a34da12cc84f04b230f46038c572cb62fd212cc84f1036096438486db102e1c542b0862b17fe3942384cd251a7a267469b461b85ea578c2c0802d0062132a13cca950ffe20fc40d87f104f20ba612c8c5684f353fc5d74259ad3a365c8f58e7e83af2efc009861b03ae09dc9e7968d2e2e01b43848bdb04b20d9c60a8c2317e20bac61c86cb083a0ba49378c4484b3004c30d81d7279e09dc3848bdb0dfe5a34b8b86cb0ffe20fc41e884f0fe2201c13c864f04b2480c37f86cb0ffe213c69086db0e2a1bdc1b694e484b301b4009861b03ae4f3c13b870917b609e432786ff0d965a343ff884f2e2e368467b86db0f961c541b6835b1b7609646188541286909e637f86cb00264f3cb46883d100e186c13b870917b649bc13c4bdb8dfe5a343658c471cca0d9c3ff884f0dee1af437183591cba0db4b3e47098e120d9c598478d90022062384c0130c32183437f861b04ee4f3cb4686cb0ffe20f440d880717725b3c13c86850c4712545c14279ad1a09e20ebc61b0d96004c0368a6b279e5a340eb8d891b9e39a462687010ffe09dc40d8e6d0c460ce45128d348c47183424a91ea83af4f3cb468a6b0c361b2c00986ff03ae09dc31187ff108620fc41e884f0fae1fc4403968d04ee01b4384878d0c9e2894a1b920317b52896aab82f5127b4924af18ccd0b8d1e36b4682771c86372c13c86e317d91c266d08e01240637c2311c6ff2d1a004c30686190ffe20fc41e881b109e1fc440396cf04f21a1c3118c15240630e213cce431b96397c20e95ec84ef18fc30e96752d1d075e37f93cf2d1a29ac30d86cb188e37246c1870910861e343eb893d1cca0b1c5128c471b063994163806d1bfe3724b468a6b2aae1b2c72084bf1882096413b82790452021c2e285c70e160efca9481d69883360c1ae82f52d31289630689af892a51ba49ec06d1bfe004c31f861d26f20efc9278e24803f03440698387003d1c3e2ac864526f20f3c96c96568c470b1c5b8461b8d96004c03681a9035e26bc3119717279e5a3449e8a250c360d9c60a8c4d18722fc420e82eb05d23f9c622461b83521b2c3ff883f109e1fc43878c311a421b6c30d8e430c9e4eaa30dc0812756187431f864b0caa179c34f8e3f05aa16ac415861a98631b2c41f87f1097e47e4615c5470ad636ba512c6cb18460d9c41f87f118a924f64d786cb1bfe39046238e69097e0d9c41f87f11855188e4d781a90d96004c0368a6b279e5a343ff883f107a206c3f8880718823154387862302b6289461c8d751c8636ec163864f1279289637282f50d9612fc8fc8c150a864c6c6e3470f9b9e517c723462394d6188c6188d748c471b2c41f87f10ffe213c25f941323f2151c5128d4b286e1c3c3114c559be236848fc84c31bcd310653586cb135e5a3441f87f11bfe390473484bf1857151cb748e4097db1bec28292be97b735d458b8d2093570efcb3687288c47188caff498d9036206440491f3289e529c55347cb8c9e1b6c38947c186ba0d6415d8e328f2f0f0492746b78e021ffa340cc010a8635da310cc130a8636f22d4c5ab0b8d0ba625f82e904b21e5a2b4c63f1355150ea7386550b4a52a2208c63f0b95004e00993cf00da2d1c6528411168a2f8459f84c1897e0f0424981212bee10743ea919b2891104600993cf00da32940368c9b190e328420e8a3f0c422f6431f89ab05f63984132c0550475004e13293cf002504b625f841d0a3604861e0849309a2)) (q (ReplayFast.packedGroup 6 0xbbc28e81d70fda2144a7f929703520db4b1241d78fae075a2d1c5610c1a55745ea85430a4e55544188aa48a87382430b8e1289ab09646ed44c1897e1f543f584d109a649b4a7f42e98ac2107424989a113f5075e0eb84d2835720248f98d8a803f007c03681ab0c1a186430e93cf0c52130426a82e9191a331465b8cc719961074b5984951536206434244d5990e326c650841d147d0ba6174919b1922096465d42e98c522d1426a82e9192d1356b28856105d2323c64986d729351306177830d061e49242de81cb0e1911362848523148d112e2878529146d110e0a48239062109de28d944b249d075e08f830e8357007c03693cf03562f840eb8ccb191a327465b83c11076331420e95f72da61f643e981a9101a47cc93582772406331a0ebd59d03ae325c6308c8b190e32442b0851b0886324c24d8718888715846488c8704ee49bc0d48c8f12b253fa0ebcbe103ae0ba4650841d24de2f62174c51b0981075e6608c9b0782124c28d8ca9258e4a1492741aba512009629c86fc803f06ac03682ff03ae00941b3801f187a309c62b856104b30f04249851b02434a14afb401f804a06ac03682ff0026007c0eb83670e0e04846168c210ac210745ea926f18490486383812d06ce1c1c54a959d0d962fbc62186db05d630bc28d83c1097a5b5c2b29527024221542214025835601b417f8013003e075c01293cf05d22a543658259191237d441e926b264237aa12cc2590b4e10eca7f83c10a361fb43eb95f684b32a543658e552c7a146c41f96d71c3506f636c85651561009603682ff00264f3c00f81bd0d962a5403682ff00264f3c0d58635107a49ac8f9801f03ae06a49378259172200945ce42598d9618d43ff87f9107a49ac421945f04b22bcc3658635107a201c8f985650dee1af46c58e1884b31f5c1e0924f1c4106ae03682ff0026007c0eb93cf2b3a2a540d58ddd1b4a33ec6df8c190db60d9c22586310c5209dc0d48258889715843659229107a0db493594ff0352539422541aba4de4f3c0d582e9835206f6b3a861a83572a54ace86cb035606f41b38c0f17d6307c1748c1283572a54365843b2c7a32240d5863705d353fc25f86db05d6499c60b41bd8d9620f4403883f0fe21ffc42782e9037a3714b3a8620837b1b2c41f87f10ffe213c25f802503790ba66d580251b3d096654a86cb1bba36fc6d28cfb29fe12fc28d82eb0db61fb440887d70b4651fa00fc013003e075c30e93cf0c325c5c036825906ce0ba459444178ffa2082174c6290c1a0ba420b812d165d105e6108c2d083a3602174c49318ae30f46298bf5189e158436d963e84b301b49e7861d0c32183431486cb152a1ffc40d884f04b20ba420b84970d0a193c3268bc6882f1b2c226851b082d113670a94791bed105e24986cb0ffe1fe42c4841707821ca45d844179c2a15846fb42e98d962a543ff884f1c0a124c17485a71ca109665c3825909361a14327864d1bad0ba63ff881b2c5509666f08dc12d12374a00fc1d7002601b400f870706ce0d8443b95152dee30042b093cf17fa1074b6d955d17aa1fb46048c050fae1bd47308505077e57da00fc259082e173c1748a9504b2075c365806d003e18a43ff883d1036201c26a85431872113431484bf0c5a364419c8d3a8c5b1b2c41e88070d020bac3164681907a201ca9a862d9a821f2c680461baaae24f22a1c6cb09aa2a5431487ff109e206c2a1862d0962186a316ce4b1a4635dc315c64f162d186e33586550c3635ec6a484970c22474a30dcb1717de2c8469345438c5a158420e946b1a9a58e467c44d580da0bd451281a909a911366e28e591c9e310c6bf84970c9a113226aca950c5220f440387ff103619ac25884d50a8639647278c43164235fa2a1c6210d02124c2a18e4b1876193c22645438caa150c8e98611187d135654a8629107e1fc43ff884f1036009426a8c231862517c6eb8b21183d0096316856129fe1074a358da2803f173c174825903ae18ac036962d003e06a45ed8081152a1b2c01283bf0dbe186c72c8e4f188635fc24d82c70c2251ba30dc06d152a58b400f81a917b6020401283bf0dbe0f1c365861b0e1230dc48c8339125d1c2654a86cb107a201c41f87f10d02267419c85431a451b7e36587ff107e206c42787f10dbe1c2428d87288e13382c6b28c2d1642385236fc56129fe51acb628d09162e3572315c6450b9e0ba412c81d7002601b417a968f03522f6c17a8c1b004a0efcb168645152a1b2c036862b0dbe37ec4c08dd90e111b7e17a84d50dbe1ca2012d62d0ab219140128dd90b851b7e372966c89ab382c70a861109a918ae32282f52d1e06a460d962d152a1b2c036862b107a201c36f870917da3762384c6e50b8616041df84bb2cda53ca36fcc210a8637ca315c2f51836158441f88630fe237642a384bb0b01173e12c801324de004ca18855905d209640eb806d02b6173c54a86cb087658f464481ab0c6a18dc2b084bf05d61b6c5fe8c17293a58e22e7ca950d961ffc41f883d04ee213c3f888070352173c3158d7f067234aa315c6cb152a20fc3f8862b097e517c0de462b9a220ce46b245cf8d96173c365862b067259d4340462b97de348cb3a85428c3730846f98d591546539a2e7c62d29fe158420e8d452c7233c2174c25903ae004c20b82e888971b2c42187d7097e) (q (ReplayFast.packedGroup 6 0x942728cc7f1679393616186749c931f7c75a4e4789f2537a720c52116ad38ce1a5881f13aa19544eb4e2f86822d9a712cf0d22aa0fb48ac4d83a46600cc25980d31b05381e1f58f28990f331c63c8c871bea2dbc5b48e0704b138865cd8c2f176604b45c549938c7e4f744c94dff8d7a564c61b4d898aae48cc09c81b103a5264e31f8c3d002618fc61e804f014202541e985ad1326171414486a51b121a7a4c9c63f0b7e48d43068c3d077e1d0c4c989a10a6e37fc47c870d039e069a706cbbd09262e2a703c71916e137769078da51bb9381619893c90669380e3738cc99b0e1b124c9c99319913806b0a819c9b67149c6d94dffaaaa20bc3ea8df51bfb134425e8d779aee2db26fad3b7168137c6378882d23e61c5c93e8d770e3137b619a8deb822e1b126eec137061d37668dd95a5239d37565918347164d373ea9085c49b93171436085ad0b5e0c446dfc1370065369617882f30065361e17b8d869b3f55d43504d97809e4bf26cac1f9034936460b4819e93eb27d49484d89890212ca6c3c2f90065360e33a86a29b033b4427c8f2c9afb0b041284d7980ba573a6bbc3471685332666393d1199135d62b28e1e948f5b0c5234d4baa9e0c44178803298f331e45a349939a96331a096c635025914664c989810abe25ca286c5190a1935c6261856b252135962ab91ef006604e42754d5d9aba357a643cc871b0d357e3098b729abb0d1c6acc613169133166628ca5068e32945cd851b18f1355e0b5819e9aab066c0e84d4b827e0c4a69dce4d1a1d33166628d630a36361a662c5212125321e6628c869a6f0e3c1c890ce9a6727741a28b50948f379c2b58df08f831f04526856b148d112e28d844a94ab29542af8a4a9a5315942b08b9e9a4334841c7839721ad34868a8839121a1346602983d302ae0bb41d848f996f223e44ed4cf191f2271266ccb7916ca0cfc4ed4cd78696332e1a089c699932f4c664834313b93326677834b1435331e5e9943316a133166be85611b0d330e3878b3b167a0cfc4e2410f821e04443624c1b8d9e306a65fc6190dc6181a65dc3470c2a2dda65bcb9b0a122e9a650c6e30dce313a648c55927e532365a88ff716f53226aa58b46990f354c6be82591ac531fe1a492f898f337f45b84c57892a315a628c49318a131de748946e98bb31e42b58c7698af18e4a374c558da238c2629c2b705c9313e5218c4e98a30f0428d9198989f54045a74a43a70e591250fc639292d0dee1bd93b48a4b14942918509149514966f78517148514362868d628a33146428585190a4a287a625c64f24ad290628a8cb0943b14546b945199aae146450e4a239482148c625450d9ae214345114a378a4214b451b4c4d8a2a355a520cded0a2e2902625c5091491311ea0e9420988b41f476283f320f1310e19d89da98831b3c3698e3a987f004c61ec5530e1930eeb7b8c7e98731b5c7174c31818e03141c34c2f9b2a335a616c3ab07c130ae20e8db698531b3c417884f2a3a1bc2613c2b5070d309637386029847193ca65955498431934b554c1f8db22f6c3894c1b8db21b6c68e4c19a61a1a1a60bc55d2abd151e2618546982703242be4c0f8a6a1be2606c4bf098637b2255c4ab09460372602c55709d530061b7898c97fb0d2c47949858e0226125f7c5b12c1d2fb63e984d297cf590c0194bdd878a13ba5edd30f09f92f660ae832e964354e44164af387d613ea336c66d0d452ac65b7834116b52a965a8833d16cd2a8ea2a833d068e33ba54dc38705860afc302487790ee2f9a535ccdf1b360ce46a14a3f8312162a512cf79199127ee079867f054648124fac7df1059151e370815f0a8d1c261ea86008a8f1c242a34819aa5620624d5c36d1319267619d8a5e931b1b64261856b298a49f24acc41d198524f65358bdc813b0274afe492f8e021b2cb5a49199a260cec52248698352074a41dd48f24f91f2e3e58367258d20462b085651c391f2e2b093808f8315842b28a448e331584ab7470f981a0d1419c89c68e135c8c27e46df890e55a421646ada8261a0643486268c5b019c9b64439883a10e2310c3b707c9186e28284d28b9f125421c45a780621ab22d1c33916e11356160957284cb09942e144c18dc213f221dc7010c6e27d220bc0d9096509b620b858883af56342c441bda9921a2a0bdc17b0b1501b63fc884f0379007e24284288027075c5d7826d03ae007c0098bcd00da2ee42d38b9684db075c00f806d1c1e3a047298e67279e158426a41d7803e075c1368bb51756004c9e7806d05de1304b1e852717022ec4249864f252909b60eb801f1765075e9e781d7177e075c21d806d04d90ba623d842884db2e340968b9c83af007c13693cf002601b41748b932d1a0bbc03684bf0a42075c3f6880b10a2168c31f87c10352517c61545a39706480c5dd42e98d9e0bbc03685610b4e494c2608b9884db4f3c00f801305de01b441282e91b9a312c70183c10d9209b473584c18c7e1c3431087c084db107424a864f259a2634ab086890f8e09b4b2542e9904a0bbc03684c11b5210742d1861b03520ba2260c82505de18b4260863f0c2e1f040d494ff0fde1fc440688551b1604b46ea44c1904a173c28d84c10ff118b641282ef0c3606a4a7f87eb0ff2173c31f870d0c43072c18745cf8ac2146c09685890936377a2d3c561097e) (ReplayFast.packedGroup 6 0x50341b687171096214430688310c0e4a6446544f79186231c28c80af09ee05e4431853c89ef02bc06a80d10af61c4c463806500c613dc43f8863110e2494478c2f50669221e4d386d9023e141403095a1110e257c272905510ca0fcc1f38f20910f269c82a948a90ff146446344f7a8a213da295c8c710c614662b288e489ef21fc46340af81aa03442bd8713118e018c03084f7034602bc28c852b10ff21f4436d04f10c514ae289961a8a331be44b840af80c601840d180af10da14acb0d40af80c601840d1806700ca1444b0d887f209e448c8da912921323fa4a1980ae89ef13dc4b9890f01aa03442bd88c700c61464891888713fa21fa28cc8c713fa413c1a4833b134e4a3449344f78042005427b89fd02ad13de28c886309ee23f44b8806300c20d240d2886c89ef146443180d501a215ec463806300c2448c27b8981110f144c0c2909889ef448c36c88c701a2019c03280630042005428891b522524264a1984f7252e221c0da8151036605e485e92d50ea24ae49d08243016200149784887910e1b64463851100ca44a4031909900ce46d427b9297224623c40bf81df068e4c7c00192e691e3231c28890f4910f448c36c8863118e0194031890d12021444261912921324a5c47888f3110e0504a1a48f3918e034401081b503665b8cb8288f29303069443e494786922ff2389d4550a32229c38988c3128e0cf4a2549479302251c26186e7133227d494c544b81aa03442bd88c7115a1b34a25836d10961834ad38864a8ab231c2938712a8a3018c030819ca8970194031832ea89312f427d5435830a2182a19c5d92ce14a5e82a9297063a2f6a389c8c70e26243447e88630aca243a4a8c31b220d1c4e4639433286e269ca1a80d501a215ec4af897112a2019c0328063289644a484c91b50e26213ca2487d52c6221f2389c6cd24fa1c4c18f85d9124a1b9c4cb544ba86650dc29b544980c6018442787d52b1550de28c8862a0ef0fb48ce45198a32231a827c87f0aca21b24b1c06700ca018c83b904f0bb241b228cc9630a3150d64d3856512e150ce46f88c700ce019403188630dca1b8c493833b12c6266443f897307ae143c299911b063a421a4b1c5650ac2258a493c9170aca249a82ac06500c60c6c18c9054a81f0cf4456540d80ca018c36086b90669501ea7c86f0a7ff190c16c869ea7f71b9cacb4cbf8b56019c0328cbe931f191caee85c892a325444af8507131d2a4621486411522501a9e1c5fd1af92b5e56b9686a7775b9cb7252b3854652c2648c31d25652a3e0508c9095172a3c54553b78c925a129dac64528a14eae07193fe9ccf191c733539d8dca303a9c3c031299d4e063809534a5b7016c96d52a583c24fea3dbc29f2549117602d87b688b71174385845aa6f31dec3988069000a09029b6c07929bd4cd6029924d02a54cc611a8298a64f014c1e9530d85e60c3a97ec5311d594be6298859a961708142c54823a66a1a72180c8430fae134ca798301077e2c2c4114ddba5f239f431c8ddaa5f318cc31a8dde9097212caaa48178ac2205a96bc08128194b3603f808508c1381eae48f1f1c0e3cfa8ead1d5236a0fe479e52c78a6e068294ac1690669435635d86bd023903d607a80a69a6f16b41e485c299d334dc8a7839721a92b966748ae4a4eb172c2e285ad07a549b696b81d0a4cf1b0435c833298731b3c61c4e5b807e0784a054e418bf61b1226bc4bf09ad38ce2ae859a9a771b9c3034cc99c8234ea04ace5b287a0252643c6e723de332204acc870aae38cc04a964711f1399e2d7822f0b8938861e994530881321e9e78e330c7e30f463c8c871c420d1c6fa8b45169604b459f4e4583b2075408693249aeb31f46ba8e449ca316bc7334c5581860354259418d831a315263fc341115923e663f88f899e3159496e4c7f9ca231fc6784ddd84723772710ce2118f1480e17694b6989b148462651f98a4e2d1a8e7c0510475470631f8c3ca3372d041e08b3ea2a30f0463950fb8792131c27750f98c7a18dc6a74fa18102020c1ae4e678c7e399a7c7c13d00ad113e31e844e875b02141d6427383f60d62138c273226e3ec413890fa84e73e3c13582731f413e3e7c7826f21f1435e23f857aa1a3184c5e34f0d81b63c3220bc0c5082d424e0f88170a06f01542e14ff781ae4c9a7bcd57527853c3606482de84cb01049ce421d8d8208741324e9187562052734c1f1022605ba70fc02d281d30ae70f8c2b1c690eb61d680329c0b38145a84e67803600c493a4e5f85b20a6204ac0951c6750ac72d4e0586922772662c62504b9264e1dc8426812b264c6628557012a05346f8c4ef1b131b0c1874095998a264c730807f0c7e396c04a809b189e0bd46f885c91cba1ae42d685af29e209846c48e049be30bd404d855700fe4cc4117835d06ae07241c184ef29c21aec8f780630669360e19a833103ee05c2662c63f198a0bbc9dd830e998b18fc61e89931cc201fc72d80a10136360c3068cc7189e331417a8df10b92397435c85ad0b5e53c4b19833506da018c0198169190e38cc47c4df1989e0bd46628cc718f21834050828506ae0db471086cf1be1360e04d8095014218fc61e8e6100fe170c2e586c10b5a16bc142828906ba06c46c14e5d86ba07343864e5b8c7e30fa609c0c518253956365967e9873063461c4e53857e)))) (q (q (ReplayFast.packedGroup 6 0xfc47b183e71eae4fac7a994c11e9603c4234805f03c61cf4b6f54c185360a7414f82a31ea23d3ca608f64adbf3d2c2c281e307ce3d5c9f58f53009203c43b480712db305e4b6ac39704195b460cc8f5ead9f09ac7a856c982ee3d1ab63d365019200c41ee56bf8e725c6ab4ec4752d3a3d82b5cc3e92ce55626ac49220ad6f0fac7ab56b5ae264882ab7c099090a55ba96ac18125a95ace0c08f4aad5b57147a880832d5a3a6c1c483971ea60ad407d96b31e9201e491d923f063a084c7a38f4d279209fc78656b3ab8a5ac61a98f50ab8b01ecae256ad80ba5aa2b55c1db03c61e447b056a9831e562c18c8f552d1e1cf491f872d000a581aac5c24524764b44000958aad47484c7ab547381de078ca39569d88de11a47ad8f5d010a21fab4cc0ef1e955a569218f5aa8e719f42e994732d1f01ec03c8f512d1b0d4c7a45473853e017491f92050422085c13494731ea15a2e7b0968983c63d2a648cc911e8d5a1e7a4968583ba3d2ab41d4791ea159fe1679677872e3d2a969c1f702ea4b4c74d81991ebe0fbc1f48f5d2ce74a847ab52d383ee0fdc1f98f5f1eba1e4623f95f284bb085c12e95811eb1097610b82ad25d23d3413582410b9a51dc7ad862504ba4bdc3c892d31e9559c62ec83a508ee0f62b36d2a10c8e4d42839d0731e3e0fcc8cc507387ce0fb479a4ee3861a4a3c02881528327064c7718185208d064e0c990729ac7358c56a812b190559ae2ac8458accb063c0c29040acbb05fc0b2565b83be13d40b25659803a0f92b2bc10525b5595623c873cac9b014c0ac4d579aae23e2b25cb73068e2d22426c4791099591e1ae81f306ad2b8e4dc8ae3024e2aa2b17d62f2c8e081c1008a74ac8f2dc40ff8a7eac5f274c4e4820513513f7626184fa92d71b2caa9492192423f744b5550b87e60f9c7914f3787fa46b2471c5350ae5236e79b83f9235d233e2ca86fc9147592c46788a311b609a400b80290ad2518c11d48a391c6542c4519647116d261631a8984aa17236ca85860d0c7e005c01494632c5e3e82b25c61311c5591ea9f88ab868e22aab22c6712b6d590e24b858ea59b12f428584d29fe719149664eb99d723fca966c55507964b32b1ec6eb11f1236e471861511b51a0620e86350d021512af2c54f2861547e35e86c10c01427e046843e9feb18341fc95e491c758f44714fedaa3e3fb27c0cf81213e06ec7fa563fabe21a92b1ec60d01060204b3a835ca5b3191496c56318baa3cbab17c23b0d8217127f8d0a51fe158b603f80830c8e0a529e2c0c1278958ae17a8fa09de33bc43128f00ac3f06e4105546381060204a3147b3908a1eccab6561183023b7aa23c645288d583e32285c2abbb15541e595dd2769580e38086350ffd57fe32383d12d0557f614b80f7014957862d7822f2769573e1b587feab4f1c2c34e55a18e860672ac9c58503c60832ac6d24507414d0e9a182ceab171cb4034445588aa5022abbc1fb0b354abe0958a7e94bf19a434f4a558f82295452f40f381e64aba9c9d3932c521a7aab9c60b2ae60c843625573857e55caab7c3b9085955860878032aaaf10742159194a1fb098c1ae4eed9dda0fdc87e554d85e20c32aa5c647046a56caaa4c6470b89550e2aa83cb09d109ce0fa827298431844610553580b254d2a9cc0eb01de03cc770553580b6017c763552d83ca077475e4bdb8db22f6c93e552b897a1b6438b85650a0e2f6aa94c53109e1549e2a981b281eb1c2c14a4043808603d2a92c05309d154868969265897a4992a8dc4c32a355476348961eaa2b19142e552fb8aae13ba553c6510dae495a354c219064e1a9e15f824e8c4f1c0431986a7101a189c55386a925f51a9e42987210d4e1c52a80c47d07c51c163808704a9ff1b243ff50a38a5e1bea7bbcf77037606dc7c24f779eee06fc8514ff19fe23d62a7cc0fd29cb4844800c01d24413fce7af8ff303724002a67cfef03723fea7f8cffd03723fc29d2cf5707d23d62107c0e3037e57849d2820ea9970a3c6cb41918302063c0c88ecca98b07ec2be503387ee0fe481954c1844217ac12854b78e1a114c34c80ff096952c606280d909693f760c489211fb952a61938398a94f11b423b8fc0a55f0a8c95792b28f033d4c7a687811ea1527607d83a0a6c3077c9b0549b83be06049b0d36102c14ac603d829d04d64ac24a8c31d12a1525e07e8072a91f011c11d947f8c8e170a9ccc0f1273151ee2d586190b8951e611082b9049d01ae085806b02dd424e0899092a74705d40b980c5274551561768051061d512e0058011802248faa1ad60329da1722a19c47908da1622a00c4790cc94e860858172a7270b0412a536983ee05d298fc37b2d6e5082973d2e719c20d1c63052e786820cf463952978abe162a894c24b0475448e6d2803302660c3a82ac14d251d413e1b6881b2a853fa62aa8462860312f41804c198dfe541a5fed1ef09d127d640288528c1f125430749999692260619e8b5e92e7193c367839d06da520c42987271831249eb2c8626875b01541d648138a0e204c044912c924b11c42358479238d240631c8b8691fb18cc31a8b8891e717c42bb4887a50e08ea43fc0fd00c207ec9b4486381060ae406e47bd83da4e4a28cd5e1280220ca27bc7d50f7902be46184f7015e1c4c45388c711ca0cf445685650a0a019c0328063065e) (q (ReplayFast.packedGroup 6 0x6c91080b19e963d1c74d80e902fe1d247b293c3043208847a68f51007601a439687330e961c8c4268f5501624e14b2e484d83b607cca7294bd02c51d2674d817f01d2076c3db884d29de0004001803b25b63d34151933b0e923d4aa77c17f109a03a40ed970b00d2001ca77570bad5a01640ed80e9109a4bc49568f49055e07cc7aa558982ba0314ac481a100e5562606289571eb213e47b081fb1eaa0c0e181921692af036406289572441499e06280d72b111e8e23b80c527d23d5c18a83e71eba1c7c7a687a324ce3d529e1c0d704a217ac9e18f591ec64ddc7b180c527d25adab2ecf632cba3d4ab5fc1851e8d5ab60c78f4a909b0c5406280d7049e51e410c8f511e9a01ec15496ad109a4d9474d56ad86363d52b2ec0d901ae1a44ad5c5eb0cdd564e22e92e300f6002c7a883d90b9a53c299dc0b11ec63a6c06b95791eb20fb4975c5bf1ead02c67aa831b01623d9474d80e903b64bac7a6803b25e201a47a4872d03ea1d2c7b0965d09f24cec7ac52eb81623d9474d95ab06eb0fe47ac40b19d3603a4ac98f4903ea02c47aa831b1eaa3d8438880e903b64bac3d58374ab5708649e155939eaa02c4ad58f5908ee564aad5cf550162564c2398f5b076603641ee5593821201e40ed831b25b502c606c80d70c1a3a6c05882a9055e0a8c7a88f551ea608840fb81f303f63d2c7a38f49297a3d840bf87491e9a00ec03492f10e5a0c543a582572bce3d642fb93950b8d1d261c292a882cf019c45180dd297e0a6c15f82b51ea23d3c7a9821702ce09043bf87ad080a102c3a48f571eba1894a8ed2131eb521360fd8f4b109a3d82a72c2211ea208647a68029004653942fe97172d7e3d62a72c2211ea200c4014802327a63d6427c84f51ec23d7c39c81fb2e3a539408054df85523d9414e8f532e2e5c729edc1f702ed4dde1fc8e9aa6eb03ec15982512442011c02485a8a6df0c9c9b793751eb94dbe9f58f5726de17c41f38f58a6df0acc9b78250a5ff03b40c79592a473019419286c50762045c8f784ca84873d2c078818100c2090c2e685d90baa3d947b193471eb648e407d8f53053e0e5cb0e97350ef548e6243808505861ce406e8f6103e613e47a4807925fe537c7a8829f2a3a3d4a121c2131e9603c40c081df00c2090c3bd92372e6a05940b096ad072e13e4a5e82ad1ea63d840408f6501f61ce23c8c3031eaa3d2c0c081df24723d3c9bb877b246e05940b084f90f2252f29bbc2132b0258741218f6505360a7c240970b1ea548e67a581810f470afc07e8f4b03be4f14950922110fe3d5c00d8f61074a094427c85cd247205921b9d3eb2dc10c0e9ed8f5d00be3d2c0ef818108d203c4b678f4f06360e441b6973526ee1d4497087ab0f461db4153834f069a08341048f51060616141108373035201e405f82a11ea6561498b4373838e1d7c8f9837106e60abcad553779e96077c02f816502c213e400394bd1ec202fc04081f505420abc7a98f6501f64ddab9acf4b01e206040ef92370ede05940b0820909f2040ca5e81b52c763d82b67c31b04260aac11f96738ef64c0491b8741000e05829edc31b1e9606040ef92671e9e084c155823f27b61dec7a4923702ca13e43c8cf6103ea1e42933d67301fa0c6c7a5839106da08a40ae83bf2e6a499cb9b93751ea60e642e48647164e496cb675737877e08a42e35735ad6a0e645a9573386363d1a90bd2e91e9940068009216ae6358747a6572fa8ee3d6a9bfc40507ca0eac7ab4167914617542e98f5926fe3d92004c0070012059aac3c07b042e561aab5c29b05660ad47a78f55042e0c7c123c2470e9e55aa3dbc47708e61edab96c1df03c25cae7a383271ea95c5e03d85fd1eb2017c2f58f6301be032406280c701825c5c74d80fd2e0a3d747a58f5308d21a0c14e826b240a5ba4b94c3ef1ebd5c5e2fe97169bd70c9c0bb81151bd5085610a82a504815c7606f80fb1d363d2cb8e8f4f018e5c9c7ac9723ae460942b93c0fb1d3603fcb92c3f31eb95c8e01880c907c95c8623384691eb651dc7ac571d83be0a949c1571b82f205fc0b78f46ad9313e4b6457179eb217ac1fc8f62ae274e0c7a7570d8be252cc1f2570b8b9a175433986911ec55c1603080fb01b94b5618a832725aa3d1ab81c73d001208fab7bc0ff2df23d72b75c17901be4cfcb7542a780f60a9c3a047798ef2069c3bc8e9b08ca5bdc7ae84691eb25bee9ca96f987fe3d5ab7bc7791d3602cc05e846502d605e43ba8f5908ea57cc7b04775862a4e54a8083dd1eae173437383b7007a0c943ba8f4e8ef306643bc535d853e0a947a9935d1ea1539624095f28ef353947ae87791eaa0c8c19596f71eb211dcb4e82c31ec95bde1db9210a9cb11a423387b7ad2a3d623bcc77901fa069a3bcc1a71e9605a40b5806302f20c5405d8465072253947ac846f08ea11dc7ad8f611eca021406e82c1057a0adc7a78f511ea6085c3db8779036a58ec7a456ef87664842a5cc3b1297157d6032933f00d23d3401a8219007a00cc1d88f56a68f017c233807d01e20f9c1f796df1eae3d7c7b093eb1ea65304b74873d0ed21e3cafa96d909364d1ab75c5bf1e995ba60ed81df03ba3d1c7a48199022605c2999cf5f03324ccab73c3271e9d57d6233807d260a3d34afa96e51eb157d6a5685cd0be257d2b72d57d2dc30f9c7ab56df80fa) (ReplayFast.packedGroup 6 0xa947b28f531ea202d413393590ce102d67a782ad1eca121c7ad848b1eb20ea42468f6100424e947ae82a51ea20a7c7a982ab1eaa02dc05a8103005e00640138c3706a63d242a0956d0eb21d743e2841f1eae571c7a682130e3a00ec9f58e9aa74b0ab47b280b109024d729cfc48708594de601883e0a6df077c7a54247855a13e42ec8246a6db016c02e96e71e8d4d96236847708e63d747ac8f5b010a20aa9a4c1eb0e5e016c18182a71ea21cb4003873d05560a847a78f5326923a6ca7885fd266d4d2611094f10bd64dd299bc3f31eb14c8e1ff8f5707620fcc2058f591ec617c41f0530b83d6016c1818001000600ec0b08f4d25c253b41f98f590bfa3d9423682af0e814bfe0f08f4a909b0ac44264791891602c415b9705002e01ba2f7c0ff00e602c403093c525863d94910801d27d63d5c38f8f4d0bde3d3c109879125d748447ac47919af23d841f495811ebe1dfc0cc87bb1e8e13e4b3845ef8162018407f93c525863d946bc8f6108f2488400e871f1e9a1a6ca5585ef2d6a5c34b36831526de3d6437c87911e8d4b0e15b930aa5630e241818f4b03c64b0c97f52059ea20844662c2a9198927ee7a593471eb6121404280b113f63d4c07d93550d223d3c2ec8f6493f7530433b8f4b2dd21734234830300be27ec7a692e9260a031c0cc94e1072e3d1c7a782cf063a1e4c3c793012e0527eea6086770b9a3d2c9a38f5b08d20c0c02f806113f648147a895751eca1764a788f4e93f7121404284690606017c05880dd13f63d3c2ec8f650e720af47aa8f5107264ac24fdc0b110c60b047a88f6500f609ac4fd520580f609ac9024d7988fe02c46bc9267abe63d7a6bcd2a1274a1d463a88d791ec653e4723c01d00de3d4c1d98f5b00fa0eac7ab8f5d08ce391c1fd8f5e9c8f53047a580ef295a5ba42f485f11eca3d3c33f805d269135e63a883ab1eae53e41fe8f5c92af05740d0475189120f720f8c0b105360a8cb828f52816302c43a88e9a816307c47ae80b11eb20364b7d47518162255c7ac4693a5d63d32181c0f11e9502c60f88f5d0162090e1f98e9a83b7173433940b181623d1c0ed81990d25076e0f897291eb902c60f88f5d08d202c47a781db1e9603c412184f91ec207ec0fa8f551e9252f4155831f00f24b6c0bc817f0d263a6a121c1f11eba3d2c078846906063d540f98f49048606049b6424381623d3c14f8f5306063d540f88f5d08d20fcc74d80b11e9e4df47a6831d04850c0e0f88f5d07e63a6c3a88f5f018a0c0a3a8c1f10e930fbc7ae4733803a4b3a0f8c1f10e663a6c06292a125d210443998e9b018a488400e801925d207c406880cb288e52c20f8cf4b01623d3c3a48f53053e03bc0f8474981b2031406b869b05c612dc8ff94b083e31ccc74d871f1e9a3d2c0588f4f0e9206047a381f703e207e46bc8f551e923d8498080790ede536a3a4c0b11e9e499c7b0876f0ea201e40038f4903e207cc7a38f550e920c7c7235267a4ce07e47a3526783ea3d240fd8f5501623d3c18f93231c8f1d3c723476f88ea1dbc7ac4e4781623d3c3998e9b0e3e5cc23a8c7331d361c7c7a680b11e9e01740ed80bf0e8a48dc95c8d790ea23d1a6bcc0b11e9e07dc7aa83192c391d463998e9b0e3e3d340588f4f00ba076c3a494bd03e65b3c7aa474981623d3c0ed93c68e6702c47a787331eaa07dc0f987511e8e3d243a49237273d1d263a48f630e663d540fd8f610ea207cc7a580e91af23d643b78f4900f202c47a7805d03b61cc499f8f4d1c8e02fa3b7c47908e23d943b78f5a9c8f02c47a780d7054a0a7c9334d798e663d540f98f4900f23d2c07481fb1ec207dc7a394bd0ea21d247b180b11e9e076c06b847509f2579c6bc8e47246e3d4c15287311ea24cfc4268f4c8e671d247b180b11e9e076c06c80c505564cdc7a381f103f23d247b08f4b00f203a4b5687331ea61a6c1c893650ed208342bf84b6a6cb02c47a7805d03b6537439e8f5b08f211d47b28f590edf0eccb054733ad5a4cdc7a38f4b01d207c47a4807903f23d843a48f6303b6036406283930e6608342bf84b701623d3c155805d03b619dc34788491eca59543c74733ad5a4cdc7a38f4b01d207c47a4807903f23d840588f4f055601740ed87690ede1cf49bc84750b9a1ccc7ac533781623d3c15581db1e9603a49c152679ea23d4c426c27f266d1e8e0748f4a8e931d241ba475183ee5afa3a4c0d9080a4e547ab473388e25cba1b8c0d9018a12da12dc38f05420dc2058c0b104b63a6c933816b0d270314039425b9e96063c3a480b11e9603a402c81f91ec207dc7aa81db018a035c034872d0e621ccc39793070ede1e843918751049e51e410882191ea23d349c282a704b63d4c23c846b04d20b8c7b286931eb91d460588f4b03f23d840fb8f5503b60c540b589cf07220d3c1a6820d05fe159470247498162035c06880cb007600f47a68f570432094412786e7064a05b4a5c40b1816203143a493e10f451d263a48f59109a4d923a4cf6324ce0c547a587491eca3d1c0ed96c726ea3d4c07782a30cfa0604ac4839702ca0b3c3918750a6cb1e8c93383151e961d247b28f4703b611dc9b293751ea603bc15195892b254d9606293648f47499c3a48f651e8e53943d18f58a9cb035cb6393c38be209423a4c74927854cee0c28e9a909b5acc7a34749818a))) (q (ReplayFast.packedGroup 6 0xc0caf98f5c8cb304647ac80bf1e9e17640898f470cb20c7420f465982263d1c05f8f4f063a195e08c8f5908ee044c7a381e5016a01e405f8f4f0bb248ea20fc1191eb2044c7a381030042009c05880df060603747ae847f08f63d84a028f5a817f00b405f841f2d3258047a9441f8cae044c7a3841f057e0acc7aa8f530636047220fc0bf083d195e08c8f590042009c058846508ee11d47b28f61058217de60980dc817f04647ac8021004e00b405880bf057e17dc12783150cae119423a80dd18263d8232bc1131e8e079403c80b5020617feb5992da8bef173408c8f5902263d1c0818021004e00b405880df06065a6406e8f5d1ea611fc23d93171ec23d6c18a9404817f044c0d490d5005a02fcb4c85f6817f044c0d490d5005a02fc2fbcf53262e0be419940bf9eaa02fc7b185eb1eca0d7c08c8f5908ee04760898f4700f2016c9528f4a817f3d540d481191eb2044c01080270162183408e82c1017e1194234865701b902fe08981190352183408e82c11c363d1c0f2807900b602d408180bf246e0d7c3ac411da1aa547c30086bf0239178e23e8f5c83cf044c18e8f468233079c0898f4702320dda15dc2b505763d4c7a896992b8904660f38315005a4c5ca3c824f1ea63d4415f969902323d521efcf55297e3d421bbc31d1e9d079e9d384891ec2044c7a3846503da11f47ae8303020602d42418f5b00fa4b6c0bc80c900324b3c99d41678e9e559a08cc07b02263d1c05a8103004e00b405881eb02323d4c0b38f4f0566079cb828e9b1e9605fc1af92db26ca3d942fe825086bf044cb9941e782323d4c0b38f4f0566044c7a381eb00f6016c05a802d08ca1224241848b017e1d147b08f5b1eca1ea43fa8625269a1c4418a86650b9a095a0b3c1131e8e07ac03d805b016a0c7c0b384650912122c05f8f611eca1ea49a6416782263d1c18f821702323d4c0f5807b00b602d401783df0f0a1e9c3a0825f06ee19647b287911d363d2c0bf877c8233044c7a381eb00b600bc08c8f4f063e0d7c23284890916538c7b085e31ec904660b38f49023604640898f4703d6016c01685f703ce036c23284890916095ca718f611eca0c542f1c7ab26990f7e98093912acd059e08181131e8e07ac0b381ad03d2079c7a7831f005e0d7e1f285cd2ace1dec3d493fd1e9507a624484831ec215047ad41e7816a044c7a381eb00b6079ca7187f5005e07a47b283df0b9a17c49218f631eb619f4312866083cf00bc23281e703d317f41f241e79eca11ccb4a416782263d1c0f5807b00b602d43ad80bf08ca4e9a089c02f02ce3d940f3811327a63d62089c1e902ce3d941608f4f05863d5415e8f51277e07a40b38f6505823d3c02e81131e920adc7a996990bc6036c03c80b5005e4c0494f874083cf07a40b38f6505823d3c15e8f51056e3d4cb4c82c31eaa036c0898f49022e04542e685f303ce3d620b3c1e902ce3d4c15a82b105663d547a88f4f06be1ddc2ff85cd0632559a2ffc35f0eee07a40b38f5305663d3c15a8f5505623d442ff8f590632211a2ffc1e901b60f7a1afc1e902ce3d4c1588f5105663d3c10b80db016a00bc97b825f0c4a39020b3c11303d2059c7a782bf057204541af425d803248820b3c02f02ce11b423b92eb1eb9059e02e96990bc607a40898f4900f2045c08a80b5005e1d1495c81671eaa178c0898f4900f207a406d802f07ba1f120b3c0db018e0aec7a8821704ba560474d81671eb1178e089968682cf02c40b385e31ec507a60f48f5b25aa32ba0f4c75d1eca11cc013802101624b5406e80df0bfe3d3c0898f49016a040c0f480b68ebb4b543ae8f55022e04540178e4d0b9a17cc7ac8e41004e008405892d501ba037c3ae8f550bfe3d3c0898f49016a040c23781e91ec25a1403c923b062a4b4a0f4c05d00f207a405f875b2ad94b5696a85ff0226386c9e387a38f463a6a9e3cf4906063d7423d8f5b08fe3d842a0847d1eca3d2c0778f53278e17bc30253c79e9e0c0c7ae847d1eb217645d652d582263d24b42801925aa120c23d8f591eba03241f983ef1d365b4496752d582263d2403c80b508ca17fc7a7805d017e1d6c064875d1eaa040c00c8f5b2ada3d84244847f1eb23d741f98e9b25a605a496741e783ce02d401795c5253f11bc720c42d1eb5386e01080270162037c18180dd09023d723e2cf590bb258223aec11306da04541ac45ff8eba1f122fbc5f70bfe1b123e2c02d049d1d66b5981608caf3d7407e9376883f00b412840b5816a0a6c016824f016a107c7b282a91ea20abc7aa83531e92040c05886571eb24a7c9218f611eb655b43ac92e125aa3d2a32bc02f004e008400c80b5083e3d941548f51186e0abc7aa8353064e04741bc82a31ea6496c13f83110536195c7ad842d2ade4d3a32bc02f004e008400c80b5083e3d941548f51186e0abc7aa8353064e047401691ef1e8e0c547a482a31ea6496c141829b020602c420c86571ec215cc9b590251eba0f9c9268f568caf150427c94050cae386a20fc41f0902122c24684871eba3d647b08f5b0f670fccb6f8e9a8ebb0be4089832706b11c761f88f62883f009c14d8021016a00bc00c8c37083e19d42fa8e40883f00bc05a829b020602c408b811b1e8e10b47a48f5b0cea17342fe8f590f6602de2be8f60816b0a6c0108027005a02c47a782ad053e) (q (ReplayFast.packedGroup 6 0x1bc7ae81e71ea63d2c1b98f4703be06041cb87511ec2161421387710e464aca0f3cf4b278a01bc7ae830306e63d1c0ef805b01f6079c7b2846d26fa488403981811e9a00740d083371eb25c347a7831d055a59ccb0e433780de0cdc7ae41e780de3d747a580b10f22107c7ac93471eb501be1b98f471af23d840f38f5300de3d6427c860d023a17bc34d8f6517522e8c3288ba483cf53e4a6096990c1a04747b283731e8e3d2c0c08d791ec211e40ef8f59243213e400d804908ba3d5cb3883a51e9e0f642e681e72b2501be23e85ef2cb201ba213d6992da9107e24382b72e090dce00480b102e206647af8373083e1d247ac441f86e63d640cc96b91ebd0dce0cc8f5f1e961d447b081e306e653e47ae437386e63d4c9f583fb1ead0dce1b994c1058a3d2c181848f001202c420f8f59072e109c0bc81990ea208347b0859f0ed2490c0bb8f5b29ba4db41cc8932884f00240588170883f0f9c7ab83ef1ebe0664abe43739e9600242c2858726663d8219bc3d506e63d4cb7093e901923d641f88f631e964d1c7ad80850cfe0a8c030846900be0c0c05883370e465b940cc8f4703be0e5c3a288d92d9a22d219bcf4b072e4aca164c1ed03de5caa153c2a70577102c7b142a7a6f24f0a135c0b126aa091e7a5818f2c5253b47a6803b1e9603fc7ae805901be5cb4034872f29e25c847a882a72e3a5caa0edd21b1ead047608e8f6303b61a3c9f841db9ea61a3c24080b1048e3d7c15d826b01ba020c7a881db2b563d3a135cf5f00c2019c74d83f71eb1076e7af82bb0d1e12040ed967704d5076e0ed92f484d70a7cb4c826a85775a6414d82c3057a0b047aa8f511e9e0c641c7935f04d74c043c982c904d63d3438f8e9b08060fdc7ab8f590756582a123c68f090212dc7a996990b2a3d847a5876f03c60aec7a7805d048e173433782c3057a3d547a88319066e0a9a1afcc911d350aee05882c10bd65592123d6990162017414f95872d523d4474d8083057a018406e411d9ec61a3c24080ff023a17bc2f48e9b1eb2059c1f694b71ead059e25a8551096d04762408f630d1e487a08cc3150d360c9c5658f5507124ce2089c11307da3d62089c2b301624f0c7b1937511463a6c05bc82b016b102c7ae40b381fe4b0a013ce9b016602ec05e80b5016e02c401382b726d502de0048029002e00ac04288a31eb63d8c2378f590bd255ea05ac0652e25009e7a58e9b1ea6004423280b1004e3d3c05b8595282a02d433940b788ca02c42bc40b58bfa17ac8198f58804f02cc05d80bd2705004616082c31e9e57547aa40098162009c010802f02263d1c08c8f5900223d24004846508ee11d423784691eca3d847ad8f5d084e58147a584ab05820adc1618f4f1ea63d546bc95d51d35002615d80091ec202dc7b28657023a0d7c0898f47016a040c7a581df048d02de08c8f5902ce3d3c2ec80091ec20aec08e835f02263d1c05a936f016d0d7e0048f6102323d640898f47016213d47af835f060604747ae80db2be50d7e0898f4726de044c7a381671e9e0c740898f47016a040c1af8f650cae17fa1afc2bb02ce3d3c08c8f59016a176491d80091ec2008401380b100fa3d6c24285f682cf059c15dc0091ec2036c058857c83cf0c54129416782ce00447a4811b02323d6401780190042009c016824f04a2380c2f2871c82cf00247b0811d02323d640898f470042009c0588f5d08fe3d2c06e81df01fa3a6c0bf816709ea499a0b3c1191eb2044c7a380b502064b7c03e83ed2d463d6a08ec021004e02c406f830301ba11fc7ae4009805a00247a7811d057e059c18a824e82cf00247a7811d057e044c7a381ed02323d6427c80111e9202d408181670f0601ecb584167805a059a08ec0091e9e00b47aa835f023a5a647a982b302cf107c2e68250823b3d5408c8f590206044c7a3835f03da13e405a87830cae3d9438889748013079c08e8f5302323d6415d8f650bb2059c0898f4703da13e405a8103083e00243c1416782323d640898f4702060ac415a8f511eaa0c7c0b387bc8577195c15d8f4a8caf00bc03e939f1eb50aee08e8f53056e386c0898f4703da04647ac84f9016a040c123411d82263d1c0f681191eb213e405a81032d323d2c08e824783024b7a08ec07b1ea200447a481191eb2044c7a3810306a63d5418f87bd017f4d149fe40b78f72512c1ec401182323d640898f4700b602d403c81e5017e3d3c1238f53023a5a642e680b71ec213e423a87470f7600441ec40b7804e091c7a980b7004202c415d85f6848f091c7b280bf1e9e044c7a381e5016a009c05882b71c360aecb8293831d350aee1238f6502323d64243848d09023d6c7b087b31eb904760898f47017e3d3c18e8f53016e02fc7a781191eb2044c7a3811d1eaa0aecb4e8e9b10523d2a15dcf53023a3d54b4c82471eca044c7a381e500f204647ac80b502060084013878309f23d84aba8738823b02dcb4c80bf1e9e047408c8f5902263d1c01080270162119423480dd1eba03f474d95d51e9502deb4c82471eca02fc7a781131e8e04647ac80b101b60b0c7aa831f023a11d405b4247817e3d3c0898f4703ca04647ac80b50bb211dc32c82471ea65a6432b831f05763d52123c65901b604647ac80bf1e9e17640898f4701620ac415a8f511eaa085cab5831f048e13d432b8f611ebe) (ReplayFast.packedGroup 6 0x3d8c08c81671eba03cc7a782b30be20a9a079c0f3042a3d32121cf650c4a234a10ac1671eba3d4c0598f6300163a6c2df96f881e7059c7ae8f530232019c07980b104861cb496882152b063d447b2848b26b5090e0058e9b0606079e00480b1267e05e40c281e682cf3d4c05880b31ec6046423e824302ce3d3a121c2b30be255920b3c0b31ec61a6c08c847d023a3d94058806726b63d44154816729a210bc10b870d088a114c7ad8f5708e618941d384210f861e1c12f411981663d8c7ac811904861a6c25a816700163a6c386845304d70fb47ab4243816e3d72115c2b11121084e30b94ec82333d640058e9b2e4a02cc07980db01aa033c7b1800b1d3602c408e869b26d611ec7b282e31ec23d6c08c803d00761a4a08cc26902323d3c1098f4d109a3d443128826823308ac39693070f4a1ec4121884502323d1a109d5830ee6084a121d31728f2481208cc2c902320c9c1578f548457002c74d96071e95084e1348213045509060bc81e782e23d1a079c0f31e9e17340598f6303ce09047b285d91eb251dc1218f5d0d36534490d847d05c2059c9f9424381663d8c0f382411eca03cc7a785d91eb217340058e9b07fe30b47ab42418d22314a0f3c0f31e9e17340598f6303ce1a4434d82d51eca3d7415685d91eb202c49b2800b1d3601640b1947709123d6c7b0807d2561079e0798f4f0b9a02cc7b181e727820b8c7b280db0bb23d642bb8f5728ee088c7ae94d102ce1914230422380160ffc74d41e781e63d3c16885cd03ce3d642ec866b1ec9079e05985cd01e63d3c0f38f5d016251dc0b184890446122c7b242239ec23d6c233807d00163a6c02c82ad2561058e033816301b9079e2e680b1023a3d942ec8f5908fa20ac0b1c02b07c903ce2e680b31ec60acca7694f101e63d7434d93df05c503ce2e680b10566559407980b79eb202d600582428167002c74d80b1114602d42e680b71e9e019413580f31eb217440598f6481e70acc0058e9b054e178a05bc0b5114602c42e985d51eca3d6415b862c816b02d40058e9b00ce0dd205ac0b51eca228c306800b0162058c05b8f4f0c0a03cc9ad80dd1ea21e8c15a807b25ea3d54980800b1d3610147ab88ed0f6e536c7b040b7816e079c7ac416f82f205ba05bc00b1d360acc45180b1016d0846111825083cf002c9bb416380163a6c079837500164dfc74d40f39146002c74d80b101b60fe405b8f58816b228c0058e9b016202ce05980b4801f5c6c7a5400b801e3d640058f6301e6079c7ae40f3801e03ca037cdeb1ea9003e007800b1ec601bc7b2816301fa3d74245833707c9003e0058f6300de3d943c88f5302c603f47ae88a300c200242e685fd1e9e0a7c00787932602090410882131e9a011c019833787560ff47ab400f80de3d943c88f5300163d8c2fe8f4f053e058c07e8f5d0d06003a0b1c06f1eca1e447a9848b00163d8c4518f4b00c202c406e829b05820af41618f4f1ea23d5410b81630b9a09049808793270a485a0b1cf4b00de3d941618f5503c20af47a8807b0f223d4c0058f6305823d3c02e829b2d32058c7ae868310921e3c39e84671eb60ecc9e9406f80163d8c03785d11eb2174c7a785cd066e031cb91433780163d8c03785cd0ba23d642e98f4f03e34884a59965882c703f4800406f82c63d740058f6300de3d640f3d2a12d6d058e03780f39eb2002c38e406f8c9601bc0058f6308fa3d7433d80f31ea63d2c2448f6108fa3d742c2800b02c62f0c5db95a70b39058e064800b26fa4fa42d440f380de120c7ad807d1e9612247b081e308fa3d742c2800b1ec619ec18184650192192c16282a30d46235425093e9299901be0058f63114602c40378f4f01e63d4c07d935481e701bc7a796c71e96058c7b081e71eaa07841c98d791eba11b40058f630cfa0b143258f5d0d46236446a80f283cf002c7b1867d058a192c4518f4b057e21fc1278f5d0d465cb49b6846d03cd058e0058f630cfa0b1445181f10c963d2c03080b108f2078c0b18f55057e037412780fd26da3d7435181e791b20e5c079416388f21c4442486630f5e1e3a037c00b1ec6228c0f88f4b0ea23d840f181631eaa079c7a996990cfa01bc42441e78ea23d840b18f550e223d2c0f1847900163d8c45181f100c202c407d935b1ea24bd4ae2877f06061eb47ae94010c4a5bbc7ad416388f2002c7b188a31e9602c4a398f53056a5c12037c05d00163d8c451806100121e4c3c7930128220904ac18f5b04223d341d980470065003eb4c967e801701bc7ae83031e960dcc7a381df00b6079c7a994c1066e3d940058f590bd2582ca3b801d1c8e3d6c0388f6129ba16143b496d880173d2c1b98f4703020cdc7b2806f1eba3d2c9a38f5b090e0dcc7a380090162002c27c8f61001e01e47a4963b27f215d2007c00b00de3d74181846906e63d1c02d8f4b03be079c7a994c10e7a1da427c8f61066e3d949a38f5b090e02c41f38f572afa5b642bf857a80173d2c1b98f4700de3d7418181e71ea6530423481df08ba002caf792e307ce003c18a8f5707b24fa42e680c704aa0dda005c1e71ea653041b98f4700de3d742348f4b03be0c0c22e83ef1ebe0cdc7b293471eb6121c03d800700163d440b183d9057a4b841f385cd0cde1db47ab89fb2afa3d842c296d8866f01bc7ae841f1eb25ca419b8f58883f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d34a6f96828013002c74d800100120012001c00b1d360004002800300133d4c08082a3004e3d947ac83f90239000e0378f4f000200447a38005018603040058e9b0012091c0348f55006a3d44a6f82a91e9a3d9495482190bf60c84001403580d23d540378f4f00223d1c0058e9b1e9605fc00280df04420d4c7a492f1006a00ec7a6827f110d01a600280ff1eba01bc7a780111e8e002c74d8f4b02fe000405e80b901be0abc9858f6500d21cb49a495ac80df000415582a51eaa3d44b4680111e8e0c74000800501864e947ae800b1d363d2c0bf80df25e200f401d8f571e9a16fc15d402780020a847aa829d1ea20a8c7b2829f1e9e001406485fd23ee0c8419486208003000400580b1000a04040138f5b00de03ca013c0111e8e002c2398471004d02c600080bb00223d1c00280df00163a6c07f8f5d2e2601bc7ac846b08da3d847b285fd295901be0088f47001611a423b84751eba009e7b280271ec1000e05a81131ead00060088f4700163a6c0c280111e8e4dbc000806f1e9e5a3c0088f47000a037c0058e9b00b24ab4001803b25b63d3418a80b080df00447a3800501be002c74d8f4b03be4e0a000c0111e8e001406f800b1d363d540f58f4b02fe00043048f4e800301bc0058e9b000200ec7a680b184320014007c0c7049d00060088f471eaa07ac0058e9b00b2001406f92ed00de3d540088f4700163a6c0008007001e1cb43a5818527dd003e00280df00163a6c00480b1001e01a2037c0111e8e3d540f5800501be030c0058e9b00120c540378f4f016601ec03e80071ea23d6c11080b71eae0eb47a68f4b02fe058495e933e816f00140058e9b016e3d4c07f83ff1eb902de0598007062a00447a381eb00163a6c7a5817f017e0582059c3150166001406f800b1d3601647ae80ff1e964a947a940b380223d1c0f5800b1d360c54059871b1ea502d610c94b8816700140058e9b048e1b9c17a932280df004411e832e8023001406f80c100163a6c00480b102ee05c40bc806f1ea600447a78327065a0c947aa95f50e5a1e9418a825b2e5a3d2a008c06f00223d64002800b0166046408040b380de3d4c14f800b1d3600447ac8009016205dc0b88315000a0fb412283f91eae4b447b1872d2dd501be0088f592e4e0012008c0050192002c74d939500225bdc0804011801202c40b8817902ee001406f80c90186002c74d80ff0eea3d4c908950126ba0a842d886e700de3d3a002c0b51eb2004400284892d1500160028f5d016a3d6400596fb1d3500460028f5d00163a6cb7c8011016a3d6405980b71e9e0a7c0058e9b2d3201641d581630e8201f4b4a4163816a3d641ee930100163a6c02c80b32d32004405b8f4f053e02d47ac84831eb601f439f875709123d84a6e878f000a3d742458f650cfe0b3c1c480db02c63d4405881671eaa0e1c18a8353047e3d2400681e90359059e05980b71e9e0a7cb4c800b1d36016405a8f5909063d6c2448f6129ba1e3c0028f5d09163d9433f957082c700147ae8011016a3d6405980b71e9e0a7c0058e9b2d32016410b95c529c617343c383ff1eae0eaca3b93d31eb63d94312825e800b004405a8f5900ce02cc05b8f4f053e002c74d9699016211f4002811d1146037415e8f5102c657142e6840503b5058e00280b51eb2019c23e80b1023a228c06e82c302cd001605a8f5902de058c7ad8f65016a3d6423e80b100ce00140b394bf1ea2189405b8f4f042e02cc14f92f50eee4bdc12f400582c63d6c03e80b51eb211f40088067016602dc7a7829f2d3202c40f395c5000a0f7a0f3c0b51eb205be2e69500800b004405980b71e9e0a7c0058e9b2d32016400480b1247e48ec0028315063e4ab40b78f4682cf4bfc7aa4163816a03ce9218f58802303cc7a380b51eb2019c059800b1d3602c43db8f6502c63d8423584711eba3d6c97280111e95058e3db8f6501e63d1c05a8f59001623b47ab8223004e3d72079c0090162058a05ac009016202d405d80f302c705c43bc8176816b02d47ae800b1d36058c1fb8f5f2d563d2a0b1c0b71e9e02d47ae811901660a7c0058e9b2d32002405880f302ee05c418a81792b1504662ec85d5023a3d92079c0b3016e3d3c005835e816f002c74d80f31eba4cdc0798f5d016e036c0058e9b023223ccb7c411981e63d7400582bb1d3503ce05b82b91ea20b047b280b32d32002c74d80f31ec619f408c8f4d059618940b18f5a823303cc08c8f6282c7484c2028f56823308640058e9b016e03340328009080a3d5c02a803307560dd2079c0f326323d62079c0f32a3a02dc15c8f5105823d9431280f3057e3d540599699058a16fc3c083931e9503ce005826b1d3502de03280b1016e3d749728f5b023203cc7ac4119816e3d7403280b108fa037401588a31ec617c49eb40f3816e3d7403280b101e63d8423f886301ba3d44451811d048503ce05b8f5d0166002c74d83f9023a3d94b4482a3075211bc03e969900163a6c02c800901621d043a287b50f5603cc42283d91e8e5b2419383151eaa0e3c99c40f385465a640058e9b00b2504439685cd29c2079c7a640b780163a6c15d80b701665a640058e9b00b2002405885f12af252b47a68f61007611ac0798f6526f20a8c12b8315059251dc7ad807d0e36090495640f38be202c424581628167002c74d8f530166) (ReplayFast.packedGroup 6 0x3e5c89b94030336401a572c3d9053a452c7d290c70336500c80543d9a2da3ecc869819b2806405a1d4d37d02ca0ea205ec0472442031ca708219001e1734982817901fa03249be80bd02ca0e8c1d4d05d053a41a21d1c505008e488406394e10bca086400786e701fa032406280c100c20c9436286190afa47bc2cf89a082cb4df415782a905464164354912e817b02f405c831509ea05943a987bb07b20e8c1d483ef085a471c154914295c72b8c8ae82a922652b8e14e82a322812aae51d9572954701dc03e8f7a893301e424c4085810a1b141dc87bc954329ac1f791a5086e3f62535d193086e3f1a51dd1fb014928de07783970d2a1db43cf834c8c4f193c3134009a2b6455c8b4915f22c242c42188008944b0e5ca4d4a23a35a19fc8ad4a0180f601dc03e8f9c93ff153c27849fba3de13ba4fccfb1219e500c80a496796b22db41a08ba692131ef40d048f38dce0bb419948d3836a58ea43fc08510fe107a448ca73150e0d0453a48878b56523a43fc3b924050ae688582b91eda10dc8474869a8064042349d15b219a42bc7d585870d25218e1f7915c909b213427a839322b1213683784f522ed21265e78b37058e2de2423c1bf2589211656580db08651386270922c9057544cb2685c890531b94a9e4827904e0d841b48ac6904f31cc1b28aa0903b12bc350481987ae3fc20f2cd811e85077640c81dd03ca40ea40cd0a1207117c6a968ed303be3aea0f8d70d0be200c40f880c704a1200606380db293d1fd68d491390c4a465a3e2c1e303da412a007c00f24411f0e18e90748f7b018402295608cfb04c40e84107a39a19f48b040e5807e03941378106825f07dc1ce8ff6820f041c0dd812e82231b141878111297110ce07f84b6884310cc210445f8aa212a4352845f01ee117c4b384588f73142492784f7081d1ede3fb85888f6b18e441e47b38556182a3d8d5430d7e4ed23d7c64b0ead1eb636b856124f91eae3d585290a4632723d5c9ff0a3627e23d4c4970d151e9e31a82bc8f4b16ac03747a388aa0a623c9c6330c6a324a0acc02f003a05623c8d24d2c991e3e0df95508f0b1b243658c748f071b243658b408f032ddc4ec834516991dfe5b4877d868e2cfa3bdc4a90d49180630096388ef333f419c8c928eef54441844115822a4f6a3bac4c30ad613ea3b9cc1b0dc2350a3b8c49b092a36ea3b7c135028a00ca3aece2b24c11a4e0ee869284f318ec13c43e58dae0f923adc5092dad1d6614f94ba8307060cb2d47578db25c423a8c3f12a1517762a785dc8e9f066c8ee474b8aaa2f72035c19500d50636375818c8e93190c72f445581f21152015c02b270d1d1e9268d188e830be46f6473f8d8e599a396c36928590636367818c86ef0ddc5114723867a310a38ec63f2c9d1c6e1d583b509dd087e028821e8d2b077c0c0820c8d27038cb0f466f8aa21682279c18309e5199635d9626817f02fc83983f707de0fa478e40bf817e199420183fb1e4d19968c584091e3102fe05f918c8cc71ae4360823e84ab0afc12a4221ad260882330c4192cd519662b288648caf191c9ee462d8bfe004a310c61d27aa56a2304c3bf2b511806a468b0a8bff192490645fd8ac221922fdc651074d17deb108e848bdf18e48a245418b56564430082c10a81089e12582268bc74f8c1d045df8d9250fa2eec52f09d515de2a993b3073915d659086f08a93154c2d04541891a19c228fc11f10d112ae2d593b4890b0e3c40e44838e2a4954344446f8a424afa233d26309fd1196375809488bb153c97c44578aa2505a226c3cb1cc102fe05f91ac88971864ace44478c66308a222cc2f15562d2a219c4331cee195473e44338c9e19447394427954629aa210ce7b1d06193474040e180ee016407095b0883f448c0a1928e87cb169432a85dc87bf0dac046920104f90eb631e95ce874f206434243778a2a28da1bac44b089a28ec28b8de686e7387ca89435f80a613949268156866f187419640bb85ea0de405d96e284230ccc19a82bf04210cb631f85c486530afc12b431f8a5e1bf2181c0110c050b4625e86d3280d0b3e287855f25b90b2e36e87df100256ea164c6dd29d2177a15ec6c90a3d0aee78e84331e350ae6885907a85570edc1ee42a7803600b40a9426b805a00c4a238ccc84bf2b8c12f81250256280212fca3d0246327a12dc27f008e4a1c997424788ea13e41ec40eb81d6581c1cb9342848b4dcc726835684870bb49018be684834f9c11a806e814b04340d9404b8096029211fc3b707c102c611a870b016208cea33831084472b9451242218a3a507a10bc4570d2908569f385c683df0eec21541eb8c8247f20f4c64305b21a920f3cda50621076e1e695fa835b51549e841938d8e54220c8c54f0b41062e31c96c082df1254a864167805e00740a8416382c63f940c58eca82c705f40c28eb682c3157c71d411d9c32159471f41199c86204472c4113a49a549a080c101209206147724101831e060476740f387ae178205fd07307fe3ca205dc6e5016f424c19940b5883a52942a440b38322064a058c3c907a2139c6a5406f8c8e1722034c13128b500ee0fd857a806b08cc0a78310804f03e405140118d821ae4198400b88d607bc39e40098a824d9a002c44728da0074484400381e24f2a000c003062a01bc7a780111e8e000400280092552)) (q (ReplayFast.packedGroup 6 0x1d0c9be80df01fa0c5437385e5007e16fc02f80e5041e17340bc81651f5e3ee47c58fd700020e940ef8477072e0414419849925b64d843a98f7d00fa15fc3dd8fc9048e58147e94165808e488406394e1260a086400795b70e864df406f80fd062a1b9c2f2803f0b7e017c072820f02f201dc0b28fff21e6041423b92db03da304c877416580ee4c140bc8219008e003c18a922101fa037c9be81df02ca459c80984772cad059603b930502f20864023800f062a488407e80df019203143a1816508ee196c134826f24b645220b2c1df00b64b8c39e92db09f21da408281652059083e02d8179033645848e690ed1fa2043c23b839703be01dc39e849925c61da485d84f90412234c8e440e587ce083c10c8743008e003c982937d2442037c06394e1007e017c0728179062a03240628fbb1f7e3e140cd867f1cc22364132420f84321d0c023800f260a4df491080df007e017c072846902f20c5406480c500ee0f9c107819b04ca3fec08292db03da304c86f426588d2016c0ef92e30e7a4b6c27c8769020a059480e420f88d2016c0bc831521ba077c971873d09f21da48d081658af615fc1cb869481cb03940cd83e722ad03960bc831501ca0f9c7d440e588d201dc1f390cb201e077cb2b405f807e011c91080c729c2086400795b701fa4df4072816500be41942df83e720c1017e0239221018e538410c800f2b6e00fc072816501fa16fc02f909707ce420a02fc061008e488406394e1260a030410c800f2b6e00fc0728265033616f430c85bf02ca017c2f286e702f203f406f80c90e8611dc14e90451ede3f9403b81bf072e4b14837957323de14dc2bf9227041e264c15c429d81ca11dc0239221018e53849828219001e56dc01f8265033616fc0b2805f02f2037c3a1867f053a0f9c7b4807720823da483588471fc10a7603080472442031ca7080c10432003cadb85bd0b7e398430c803f01ca059402f85e50dce03f406f80c90e8655cc25d91ef0a6e15fc91389930572377c6d38dc1129a12846da86d307ce57dc2b6953a84cb059402f80472442031ca7085e50432003c37380fd01be030498287431ee2426c848904700ee11dc33f81a10f7a0e5c132832107620f9c83f426591e641c411d81e104d21e520b2c05f008e488406394e10432003c982817901fa037c06480c526fa1d0c3548195033252a467485bf1cc215f42cf816505520b3414e8fd104ca3f62166c59f206a099481542a98b3e43b413290f6853b01dc02f81bf053a475c8c391cd08d64b1214ec59f00be11dc13292c52301099633f8d8507ce53620b2d16d219e3ec48b0914f202a11b403b884681cb4df498280e520c606648ad40e5808e4c1410c800f02f21d0c0b282692652496c17f929304ca06540cc96f120463f0c89e80e5216d09967b5826f20b5059601f8047244203f406f93050e860594843908d20863dac842819b0cfe3f8c9d58397059a1cea0b2d30502f24df43a186a9032a066467490231f8645e487281bf1cb500fe02393050432003c18a937d0e8600fc571925b04d2059414e82650d5206648bc82a122b50a7614e82a31f8e46e487594030336409a14ed15b219a3eac0cd886882cb011c91080c729c2086400795b70c320592132d08d0546418a0b2c0472442031ca7080610432003cadb85e50dce03f40b240858432011c0079221018e538437393050d520c8404281a082cb141406082f50d8a02f68f789a10173304c2cf403f808e488406394e10432003cadb803f04ca496c05e937d260a05941d481990171099602382192442031ca709305001e56dc2f286e7007e4ca494985bf01fa03149be874302ba23ccab991f124b602f414e82a9054642a47cb9135218a44c40dc875504c90a7605c819b251d02e68b6829d229500fe0239221018e53849828219001e56dc18a80fd26fa1d0c134803f01720c9415083d90cb627e42df83e721c127e63a19305008e488407e8219001e0c54134865b018e53842f286e7018201844fc819b021e461c19094b907ce46924fcc3150b7e27e4a0183e71f7d27e61f3901e8cb747348798fd70336500c81743d987d20fbc2df919e864b459c1f783d88173011c91080c729c2086400795b701fa4df415180b907de0fa42df915481730a8c01f80472442031ca7093050182086400795b7064a09a42f286e7062a03f406480c526fa1d0c05c83212ae6196c4fc87bd010a0ebc22d83530afa002232dc0472442086406394e1260a003cadb832103360c3c30c8379198e196c22240b985460abc7d390c9229e500c0cd900c807f4c1413480b926fa2b9415782a3164200fc3548199229d00fe0239221018e538403093050182086400795b70bca1b9c0bc937d0e86419c82f903d1ece066cab98fdf23de186401f81bf0a6e15fc9f64b2195ca0a8c023922104d203f49be8b2107de4192590c2a3055e02e49828179008e488407e937d0e861aa40ca8fa7229a43248068587007e06fc9f64ae5808e488498280fd26fa2b94834916703320fbc8b64ae5808e48849828269017203f49be874305422c845728bdd0d520fbc8c24bdd95ca011c91080fd07de425a590c1790332066c8268f731fd600fc0df839728152b9684d86a9230d0c961348047260a0864007831526fa1d0c05e8ae507521aa4192835695cb2b9415482a3218a) (q (ReplayFast.packedGroup 6 0xb3694793fb023e051c166456d81a20e741bc940f114d135626a88de8a3324dc9dc8c5489eb19148fe43d980ce018c03095d9188a0f6484244d590b60d2445344838b7e02fa23cc06700c23acc810901b07da3ada239c0d101a6030c239870c88ef48d4057447387420a2ca1882e2804700540119475047511ae1f690e288d31874a1886f72b861ae4ad443d987fe3b1a1d4c53513f90e9629889fc8747156c3864325829a037a14ec7031085091e31b9380841f0dbca4840d58c72120a068c8b3041e0a7406a80d11166019c031806127f64a1c1928971132e0f5c123853b10fa053444e81ff1dbe061482142479166034406a9597053a0c944d393fb132e25c41eb9287023e1b34282927b12be091c3e987df0eea25fa192d287023e4fec282834b10b649ec166c8cb253220bc161c7d50553230c96688bc853b035406888b3053a4fec4fe82a90696216a154c06700c6018443e8971132e145c1eb8f29030a421a14ec8b3041f31fc06888de81ab0354107806100c603444868947034a2182107c0d111660d1c46f40d580c601940688913065e0db445996ff05ea0cd4389820f068a0d1c43e89a7132e25c4298895f01aa091c3e991f329aa19544cf4247897a186a107c505121e24344838613103e19545a540d580c6018448a40d180ca018c0688665281a1602068c8ad01a603441c3820f1166035430e8cbf11ae19cc472836f00ca232c328910f12c5083e06980d1070e019c0328063115a091c107829d07f22544836429d80ca018c0308ef3063a3b0a123c06700ca018c030824706360c6475f83f920a509be031806104cb599476281811db9091e032806306360c6482b420f80ca018c3e1910c84172544836831920a507c6319864d0d0907b6285912c832b2a5c1b48be283071b4c36a891681eb03d479c9077236105960a3945882234df40ce410985860e6a082c6c10d7a1b0c30384d52a3d040e34d83a081eb572c3a88f2c81cb19141e585552bbd037e2ab84f0817b18e4a9840938b5e08642e2404180823fb2048ccc71aea32241a3871880bf19ec341916c80833e040df81b71ee900fe39f8cc6801f1c448c0400d88da11e423991c280130f4c32295b28007011c10c9221001e4c1406380c929c2000c0f893950dce0304030888705da0edc20f40038432011c0079221018e5384373930502f20c5407e80c501824df43a18061000617ac2fa803f00820bfc17692930d8a47c40068c13250e044443f819b08b6002402d924100be02161f58f3680bf41fc8cc94d9146d016e8d191b707ce472a004c00920cd00360238219001e010400693048083011c9108003018e53842f58219001e567403080470432003c91080c1018e538400185f501fa17ac4438041260a1b9c91c85c10e860bd41d893d90dbe1ef481292c680830f24643403f808e086400792210182141498280c729c21b9c00185f50bd600fc443923905ea0ec4484403f8a0a1b9c07e80c100c20bb4362922b017900360ca928e80070864023800f2442031ca70930501fa56dc01f85bf00be0e8c00183ef001a0fa486d400d8b9a05e418a80df001a13d40c187530f76010423b95af25c501061f4919e801b0fa483e4003808e488402f80fd0192031400190e3001a15fc2c1857b235d0036023922101fa000c8d980c9018a003423c857d235d00360239221018e53849828219001e56dc02f83a301fa000c84290e303be1d0c7e0807700b600fc2f286e702f20c5406f937d25c61cf496d84990ed2041485a820b2b7a40840da8aab1099000e0239221018e538410c800f2b6e017c3a185bf00060fec7db4003808e488406394e10432003cadb805f074616fc00183fb20f1000e02f80470432003c91080c729c256dc2df800307f64362001c05b00ee017c28280470e860864007930526fa488406394e10dce56dc2f285bf007e05e418a80df03be161c107800d1542218c8c990270082043c1cb8a252b7a04243b5876921721cdc001809111a646f2006c743008e488406f8219001e0c549828179007e031ca7095b70b7e083c02f858703be057402d807708da4b6c24c873d0e8a040c00687350ed21e1c9cc95bd036a02141fd9018810b011c10c800f26fa488406394e12b6e16fc042925b04d2024c1cb9152810b017c28280470e860864007937d2442031ca708061018256dc2df80850476544c07a8bfc810b4c1402f8505008e488406394e10432003cadb85e50dce05e49be874311e62aac04290ab0d2642cc1378cc480bf00fc0239221260a03f406f937d0e86017c02d80e502ca07b40cd8fc322b643948dc807703be0e5c511846d0f2a09a4137925b227907b60b280e500be011c3a18219001e4c149be9221018e5384adb85bf007e05e418a80fd01be39840f68f871f8e3eac00081df294e19fc08288d925b507b60b280e500be00fc0239221260a08640078179062a037c03b82471ffa43ac082846d25b607b460990e6848f0594072805f00b6011c3a18219001e4c149be9221018e5384adb85bf007e05e418a80df03be083c8139019202211b421b8041251609a4137925b2011083e0ef8077020a146496d846d14d50596072805f008e48849828219001e0c5407e937d0e8645647e091ad21c6066c810940304d209bc92d913a81cb011c91080c729c24c1410c800f2b6e) (ReplayFast.packedGroup 6 0x2752038c60d0c7e14fc121807103d21294451942b070a0f1c0b681ad251e042c1d241ad8c1a07a4252863f0a7e090c038942b070a05b42dc88a3078e0f3c29581ad0e820cac1ce416d91461834a158385078e0f3c295957d185a18fc12185c509aa09ac35c816d117a0cc48d38250870b18fca8a85c30b5e2274008838102e2042c9478e1e84870f2ca3e954280e307a4252853f0dd6025403841ad8c7e024c6be93ff047501c631f860d070a06b41768ee300e2090c01786b92c2e1c34ad4845110290e16a15863f1146183446f83c7079e30b4abe852b04861ae42e2823b01260cbc1bf83810709237ea8a85c3043a235e35c8242919700cc30383c72b5122f61bf8385870a205245cc21d0b8914fe25286eb24d214fa252c8a311720f1c1e7852b03d21bac31f84a50a6e025430688bd0b72232c0b483a51056231c469c6eb0a6e069a465c63f114614ac45e860d034a216c910937d2aea1a8a45ec8a30c1a171426a86bf0d7222f2463d2a126fa51c2461c2771745107e118841e84870cd41218332917307a4306863f0b861ae436086bf114622e430388bd82d2084245cc60d0c7e545437584a50a6e011c459c051034d227672984ada9da0e6a252c8a30c1a34dc1e580e50b8616bc33d4385895a129406e42438126394a0f4c63f114618343738e610ad216ac02a889d0dd618fc04a8e610ad20e1445681e900aa228c3069453249a090c47c48ad80aa16ac37388a30c1a227402a85ab0dce228c3068ccd07a614dc1d595910006479445643858dd607a4730856900aa16ac3738095114618341e583c70a6e2684583852b0496000c2b994b5247222cc1c2962f21e922ce730856900aa0f1c45186e70c1a16ac583824b00661bac1e585370006043c456d2390345229e3068e610ad2015431f8e2083d339842b480550b561b9c31f88a30c1a07a444ecd37110f2c1c12587c283d307a4730856900aa1b9c31f88a30c1a0f4ca29924d07565644a5a82430642509c10e41e99cc215a402a85ab0dce228c30683c7160e092c019810f251e08ec0f48451286121fe1e0863d29e507063d986410952070422f487d86c22f7a2efc3690256177a436c4bd0aca2f6ca45811f02ba0672434c3471959218e1c8858a90c3424c1974847908e40c242dc1a1034a011490c48578a620642426d2af1725211e52a83491911210e0628d689067013c0ec47e980262b7a3e1c2d10c351ef6a30884e870b48b4b0d8a5487070e0c1c280dc80570074015476f8e16164c34e43cd829e1dba1e2c555079a13ac27483c50cf50f362aa84c705a219ec1e684f08f771b9c5838d3b098e0eaca1440b785ea02dc1ac47b38c825af23cad52509d513be10f84ee8f0f0bd41bc96f32dc51dee0ae952a8eef18f41ef476f827600ca181c37f049a0c0c1cc476b8ad6130c198833506da05745ed43038dce0ad415b830285f30be494a476982d200ca3a0c7411b051d6625e812b0eee134a3aac52b0d89054e08681528ea7193c2f747518c821dea3a2c4a90cdd1cf6700859c8e7702842ac81d48aef53ec2bb94888e7331ec00947378fd2152a39ac147251d10de1b6801088630ae40c2802180423cc421884371d4d1c6617282908e27157c2c646df8282155c29881d90b42365c06f46a985260a5c07b82e48d2b05346c446938d7e1b0c3d94683854e0c4200ac01513f5087e00a821e8cf700543b7441f802a107a2bbc0150aed02c600a80b0842b005410a41e7802a079a120c015048109ae00a826a8ccb00545f74243802a090a32dc0152971186e00a8e028c0f00549f345f5802a3a622f5c015263d179600a91228b0f00546e44583802a37721bdc01506f515ee00a8d648adb00546d2452b802a361a28cc015186d135600a9446805700540154479802a481a23bc01526b111ce00a873888d300549b543d9802a497a1d4c01524610e9600a920e81bb005406e4033802a00ca168c01523dd0aeeb1080a901ee1a820abc2ed0555034e08f928681a3191491340c38e064822057c3c52539019e9c7875880cb00540a48dbe80c3092c6124023ae021854a6480bc80430aec7524015804648d400a80650dca01841d49598802b018403283a90042005437c852f02ae261c42d40638b761c32030c4770047230c03180af00c202cc057802300ca14bc28c8066815f008c1ec8065015e14bc06140af87b2019405780c390da231a057c0650dfa1be435d82d100470e9403284690046034406980c3046a54ba011c3d900ca02bc23980230dca5662239c3d901a2005461e85530742391432294a28047019437b85bf0df200541ec802102ae215c23c859700450f6603283a9286d0e96295806485a316fca1442cd8b4a3082137ced1031e412a033c06300c202cc4c384e504de019c030959507b20f9c1ff9610855306140c08ee680cb0aa4032885b00c6018429e80b28553019442d88df00c6018426a8343115a4f4405984730a9e14ea032c8df00ca183416688c71186144436986f1105e1f54a28811f0552051c05742cd80ca183446f9451023e27f428283a511860b4445e42c3897a177a032c8df00ca27f20c1c2350c8e373a032c0d1073a14142b682cd00c601841b6819d24f6047c29b88e50306019c032857b0c0a192c38a82c3109d15ee46592992dea20bc3ea88d703d622f446187971171)))) (q (q (ReplayFast.packedGroup 6 0x1c401c81171146002417682de801301c408b8009086e1cd429880610c8e16ac2a7860d049a1eec2e0932b09e101862a788a30c1a34dc16d809300c2055e16881e8822f01c401c826b001201c43758303022e1c2c306954b0dce4f4429d815708be16642448540822f1b9c135860d2b6608c417688a30b56170c18180710dd606b4a5a83b10cb648b429d8117030e49fa181c6e704d60bb40048071114618349e8823104720c0c38594b50bca0ed4adb95910a820b04338845f0b390c0e30a860d0b56170c1df826b27a24a4caa582ff00e22cd45428bb117320dac38184bf064247b4a79426b80e209ac01c42718ad65482135c07128820f6c13582710c8e4a8c03894410c1a32ec1d0830305c60324049427184d618342d585c300aa1b9c13883d3075656440018071288200242458cbb073a13be193819c891730f43c84271801201c430683c70aa21b9c138809309461672135c26b00e210dea2083db869249fa190c6150a422e62135c60d0b5655240048071288209ac65d830307420e7417180c927e203ec373819d245e0c9c349426bab66191438585a90dce4c9c1d595b70a824fc42ce845f293d002603880090071046e323933081db09441598292807318543098bc2801316ac451860d0012191c73385c3007234dc3d940398c1a16ac00486470b8610dc375853704d606b474886eb0a6e268430680090c8e09ac0d685ab2a9208dcaa58e67086e1b9c18a88a30066186c0878117023615cc0c3884714aa42f484c8f3d239200e407692f084d71bac29b80090c1a16acaa482370c8e170c73386e7114609ac1d59591000648e40d2426b8dd614dc30685ab0012552411b8e670dce228c019852b04d509c647685408013228c00482ed04e20b7e126823104720b44a5a42718012183437582df27a20bb429e9305296a10dc03881570c1a4a3c91683db1029002616f86eb0a7a16ac37388a30c1a002412692a3160e092c99587b30b861c2c278424d8b561b9c451860d0b520f441e48886801301c416f85ab0dce183400493051c3e4a8c9928b070496093411d80550b86055c06480d905c605c403894410dd618c41a3925b0a7a061c138833306da0c841b394a113bd0c8636386ed1c0a1f0491442718dd60c841cd88f880130b7c6d986eb0a7a10dc038860d0b5255f440a860d0b5216ac2e28645249a1b9c3a3957d0756024c58380091606036c06480d924b6013c171817104e2061c59489ed13d2125c08342df8dce01c437588a30c1a0b7c27785c102ae0324974848b05da08c411c841f24060edc16889a10a6e381a245c4ef0c1a01c40ab80db283a036470f87a282af1b9c04992a302ae122a3d1d4a10fd113be21b86eb0c1a16a427780c927d21e8c1e483ab0a6e20523d1c8a305be18342d486e70b562c1c12587b309de03249f487a28f6716ac1e887c28f47191499388d289df18342d486e700e2024c1d5848bab6e56441268670812716ac3738b0707ba0934b2240618b561b9c04980610916564216fc60d2b6616ac2e180550dce1bac27788ad252608ec95182de89df1834ad985ab0b86015437386eb11460f2c1e3852b160e14dc125826b006510de03884370c1a16ac32385c309621144912443780e210da22fc47d090256da21bc5ab0dce228c30684b10c8a583cad983c7086e0e94087928e886f12c432295b30b56583c02a823b00c24fc49b141e98cf64bf2038c0712bca07a216dc01907a20b6c3a042df81262c1a16dc60d1a6e228c2e186bf0d7213ba0f4c6eb012a01c431f860d03d207ac453942b05be1a9499682db086e08ac22f924d1046036456f445f83d218fc0388437046e08d40f588a7285618342e186eb117a23e221bc0710c1a18fc16f81e903d6229c868967b2856399c46585cb0b8a49d41df86c100a65174479843718521f546fe42df80e207a437580950c1a07ac453863f095e129c16f869f08be45cc9b9829488bf1e8c2e542df80e2129c25781e90dd6025430681eb114e50ac31f8e671196228c23b845f046a4ba4af882df0f22355a16fc60d05be170a22fc071094e228c0f484770c1a07ac453863f1cce232c2e282df802207dc45c41e98c1a07a42d695a9077e1ecc375809500e2117c86886ff05be241ca3842df8c1a07a42d695a9077e18fc3d980710dd6025422f90d10dfe0b7c1ce8f0d1046241e24788e58d8e184c5998a812aa62e1216fc6eb012a01c422f860d0c7e0ad41bc82de83d31bac04a807108be1ecc31f88a30c1a07a436086b90b5e232c472890728e21a7c25793890661241e30687b303d2183403886eb012a117c472863f0b5e232c4518011056a241c34e83791ef1241e25784a7279123ce30985151745239631f88b885bf0b7c78684af10451ece03886eb012a117c30681c088bf398422f8751875e110222fc5690b5618fc30681e90f661d4422f86670fa22a4246fc6af0da253cc70548d78a3a142c6d748cb84a235f451048bd9146183445c81690c0d22760988d9084d705a419a80030347043c0d141e98c7e56a49d485c480e313140f4826b00e21cd426281e91ab901c6375809500e2227245cc6c111ad227631f83a28e83228c30685cb0b8a0f44303453fab521296271870c870b1b0445c432b914618344654071894a07a4038826b82da0d2c6af41ada60a55f42e5416d8c26) (q (ReplayFast.packedGroup 6 0x1b5401c86eb0de220bc3ea896716d61e5c0f58b68917b22f452149019a6e055a45ec56d0d871b0c23e456d91a61b5401c8a4323c21bc4417943d117902c6058953f046a1eeca2e90fb07a215b23e0c7010f81234e23e88d30aa6290c0e9c13f03b2074ca5795a091e70c841d284d48047193c01148ed8c8a4d44a8a48e58aa6050429891d091a711f43758013189e232e09f945883b7076c18748c78ada0c32456d3510b9505b60b682ef246a4a1c45695e2917b1c043638a750f822c9a456c23902a5052e1e4856c8273052c09c8606914f2dac9668b6c91470d941b08a9c910f125421f41f1893607c243ec6351aa1161ea9f86470b8a1b042c348738c6a33f2423c6370c6a2faa2c3c4430b0d1fa61b2836315191f0631b95ce8f77553c120806f0d8200d23bac01315151dce369877289c31b643ba44d5864213521d7c3af09c10c862d683208a3b01e4551411586460452110c51d04410b3e38182ce80b3016495647b38c66249a2f5d4630bd51e8e36389ba816354fc0584241aa7e09022face2b0be90b3636e82cc8b07160c0a4479380a64eba3acd3a1261a05ca34ac14d0d2a30123a5cab306d62fa23a3d24308b11c768be8f1507da45d2384c48109691bb62d986ec8ddf1bac2828db31d5a0dda361c1471b124bf20edc6c30e960bc41e681db0ad91a1634291c50c4a451a349c4c70799041ea0d836706c22c9a02fc05f020d1a0e43e96bb17bd19c632587088cd3193c3ab416d846205b2173cb6306862762144c28905cd199e1ce865bac4607dc0d242438c8a090a320c633120118563278b1c8c272b9c1b48361159d181623b827f2c8d17e60938a1a823b04742b096ca8917122c2f2c36906ce29ba2adca7306d62c92245ca7106d62c8a21bc1fb07390f7e07884a082930c3418981490ad901960328310865738bc5bd416d85e21a0a030c6ff0e0234fa01cc16d00c200e20b6c3df065611940b6432b8c1a060a0b6c32b0c260f7c030800916be0d0c93d816c86570cac30980612cf62ccc5c2848b086e0f0431e8729175910de599836b15010cae21b864107be0184451860d068605b46e7823904620cac01785e4886f184c03084368917101c200861317821c04472443780122d7a15ec3c105790f7e0308d5900c200243098980849f19249dc4195832a0d8c1b08be2832b30241b38c8080c31854127806103290876609859c80c3093c10e80610c2a00242ad88a308f10186127861500121834030954b086d065600485f880c3183410e85ab049a093c30a86c70026018420084070a4e31247328dcb07be2c22030c0130c1a08742d5824d049e1854363819524f601845dd927f17122cd43388a850402113a0cac24f00261854306821d0b560934004848b049e185400481950c521b1c030883f0ffa181419e8c9319ba50942b08cbc8c0b350467e94250ac2349a2adcb63068649fa1a4cc6d0692285a245cd31067a4c52127c24f00121834aa5848b148515067fa95b51e320ff4793410d821a3052245d42b049d11f623e8cd706862d4a23ecccb1391093e12795e504390f66349833d06862712127c6ef07b2087473083d10c1a18fc69b85ab049a15a445180091bfe122c118824f07ba11f432d86692839122e00485ab043a183437583d9049a02543638a8b152a150419e848b19121ffc3fc8223284a4b9a2a0ca950b5608743068e610dd60efc126809500121b1c2a0447d87ba228c3068cab0e3a496c20b8a9b0be9093e06d86671e1a093c351847d0c0915065ae8b2514e621cc5aa43d99cc20efc306821d0b56093437580950d8e156c1ec852d080e149c4f48a2d14b20f7c53f43d98ab6087473083d10c1a18fc69b8569114600243868dff09c6139c92485410ae652bc3338669160650741ab837d07b251c490a961b14aa475239ac56d0ddb0f341874693acc22cea2adc21d0dd60254004856924f639841e8860d0c7e34dc4518dff24921504334941d06ae0df470f81b287bf1c04aa9421d843a0f7c306954b0ab50f7e1ef821d0c2a2e621efc21d001218541ef85f9a3be2dda1efc3df0bf2148430a821d246a08c45e482ef279e578c5c481a9078259bc5d843df8c1a08742fc82ff0c2a1a4c2d580090d8e228c91a8229046208e40308a85166a2d8c1a189d90bca0e8419082c507be2e22349c63123da56ca338ca8506d62cd22d4c3bf0b51199602793f88bf308742ad41e9abee32f20cac19503d20dac556455b8012185421bcb63067a510210ec0090c1a087421b954b148510de2b4855b04620874730863f0012183421b854105be19a42fc86bd283a196ea10924903e62a6a301c36b06ca2c9a2ccc637164915ee1a38be08ab708740048a428a831a7c95484f18d3a5834302421da856087222fc3690eb1087631f870d0ad2398402a86eb012a002430688c7043a08c417784372bc60b7c22f81eb249a06cc06b837d188d117e29b845f0ab5087631f8e1f265e0874924835706fa06ca245c33d17c1117e22888150bf21a7221bd2a914be093a1edc6650c050ed61e4857a86430f1cb0740eda9e203b2181c79316950b7e2d5959107562c1a16dd0f9165218d460342118d820842038c0711ce218d46e9426b87921eca126c3cb2c1d07a617f83670329045e2d684c724a1024e17a8d8a80e318cc31c8dd080c31bfc3808e7e8013) (ReplayFast.packedGroup 6 0xbcc2b980bf07c603640b880b314aa25c20b0c14f28d2053c0068161077b1bdc35e86b9061e1394ad442a984de0aa40ee41618c3a053e1ef800d02c20f5430f8117185a090c2588814822f0ae40a78231022e109a0b0c3df07aa50f400686f90d7a0c3c0a786fd0d72058421983e3046216f42df83bc87bf00341ef84e308c3170438643df87aa0034a1e816107c610cc1ef80f4884f518c39a43df847208c40b085bd0b6e0ef61d087d1084e1cd416883bd1fd210a21eac3a1287a003421383d500aa08c41e4873487ab0034a1e84270b620f5415c83df029e08c41689250884f030406682e287bf0f54006943d0fa20ae40a783df0fd208c4185813b0bda02fa1efc555253a131c3228a6c87ab003493d8fe70a790d36249849b14650bce6d986ec8573362427642ad8aaa11820eec1dd1dee174478042a984de063c0c290430baa40ea152c2a51df6100c88942a588120fec77a42139e4257e4795420da34646642058f1e82db4c5c353839e81cf3bbc88083f321fd0036213800d285605b2006c937001a109c073830d0d820cb2073c0e703e7244c1ce40e7873a039c0f980a483bb174cb184111976e2e544618bc681cf109ca15830b2491003649b800c80bb017477e400da46a00341d040e3aa02245c908400d801a4a3c18782f302220e72006c42702661a5c154849912c600341ce81a5133e14da006c2a9084e1a4434d821305b216fc156869724861c3424c87d107aa047c16a941d0cee0e2417f800c80bb44541ff9120801b280422d8179034a14dc2bf859103ba017410685f1054a00840718ea11dd23b8400680e70941038e15285f100ba2804071831d1d923b2c767847107bd038e50080e3156a4f340068925037242fa106c45b069a0c7415c8b8b16fa3e345bf41dd88b6077410685411db23a8c76a802115b5083648689a7041a1db439793bc8933109c16c82d5283a5282071c05d0be20a9439880e31d7a3b4c77080e709311cc62f88ea11d3e3a7475480f109310d369c5834d0f421cc49de8f9b07fe3e7a4d3d0c107fe430a156c4270b7e0c2c099869b0d2e0aa405f8537073a0ab44cfc1f32a4e1c32156c2d92491038e07192c0854b0a941568f0685531874213426f855209ba4cbd679283d264e4eb8431170d263e3609548930f1b040374111a7b604424c0d2a925560e6a4a8c3d309623a42213c951084e05b249bd503126d25464a88981126f0c4c0a189369303540c4a8c951246925fe25894f511e525c679e91c907fe46824a8c235074225441ce47938c4a1fd41f6879292c74f6c1ce4951856a244c92382e3061603144a8495f982658624a8c913014a0d724a3c045126f527491045ed8bda249e1db92330555245e2f683b6922b1fa41d04913861e04540ce490d9f260ffc7c849099e120f9c78545419de23be2106c0e9041903d62a080f491d3060418e8ed89197014c02a83129147228c1ff840b1f79228e7ea84051f7118967998f050c4a3d12439c49b04d9211eae495c0902311fc2cd47e981fe4f923d3c9db179e2e9c5b28bd302be193c84e4793a37e46ac312913e874f193c1d346ed8dda14a42878a488ddb297428b8e288cff4c24982831280bf017c8ec916b0cfe472a0b0c0db019254ba08cc161023116c636085b10dd91d2e0af8ba68d5f2e2c20e8bb28b3318445e2456d8db25c3a288c4931bbd10ce21983a08233389c736856b023105864088161023109b6136868a884f566c11a879306250cae1e087b884830f041eb87b8802b0054aee40b9a9d651b405c40f9ae1e353200acff30796155432290fb14da013400a95e10146032407c842d24b1088e36886d31ad5079e3698511283d02c62b680b116c1074e1c78686816315b4484859901621d2c21380390dd6259c28a890c8163290c058847d0aa6074a0edc63310e505967f995dd276a04d40a28606816302c42b6847d0dd6290c0ed8cc908fa02c452181e70ada059401c85990e7e0caa110c241131d02c62b686eb016233243f480b10ada1c0401c86c70446211c41f941f0fb61abc1108d0719ee1e9c26842218ada02c43f487010446211c1108b550f4f15b41e08b56844700e42b680b10fd2088c38082352b360c4c1df811f1146341c3d38cf69147566c1df87010ada088431a8b54844315b401c822116ad088e38086eb04464b9c57f8635078208823f4c56d08fa290c0b2c165287a1d2a0b2c8cb002502c623e8039016249ec0b244278da61bac4b341658dd6088c97386350a4e1bac39f8426816315b423e86eb02ca050400980b1189d05963a581651146317c1b48ab28e971fa43a541db9fe6051c0ed45ef810601fc06080cd05ca0a522b6c3410ada2dd2151c4970c7217bcb2188e90d1650cc15181e32591231eaee83cb2bc2090611b801483cf54fc11a81e7028604cc12083c7118d079e11a86490622079c360965283cf08d4a9f831103ce1b049db4233aa3257dc08f83bf046511be6b08d5108de35ea487c775283d2436380941e921350f452148d39a8a57dc6a448bd8c6a507a2b6c3410ad90bc6322830d0d820bcc17885c9078e0f3c01948918a42145464c46c39b4214446ce46038e864fac14c456d8e021b5401c86eb11a615b445e8a430d862ddc4b3889116d618cc285941f287a180a1e2cff32bc20f12483c64f017922f645e856d189a))) (q (ReplayFast.packedGroup 6 0x190637894c90ea517964b98c70896b11fc144803914e62d845aa8b3b06d218d425a447f8d520a2401c833d08fe0d345a5864112e62d4223fc06705120cf45a08a71167e1aa423f836b28562c8a23fc33d0a420a245a58635007211fa296c6330c7233ea25ac5210a5910fe31d863917d503061b483671519019e35484b52856030425a82890bca21840338b6316762d54539863906d21e8c5b340678dd6191c45683bf051200e436a833d0de22cfc5a68067105e20d431c87c90e4e10fc33c868a90c355645a344b581820a2425a85e5a3f20cf48f144b5807212d419e85e516aa2c9431e852d8e7e2d9a25ac28916460a2401c8be114e20dac23fc73f16a111e631c863b17ad030606082890a9e50c41a6cb63067a2d32060c6a9069a19dc42b845d08fe12d40608478869b0d3414496630a5a27121a6c2892cc62d2c1a696490046211a1a6d663069a27da423c6eb14d2281a354c28914850aee626834711210926a7882490d51019636085ad0b5e0192054c0a92aea0aea144d3d1051120762e385c90c7e187a3fac513186507b6b4f81ec8e3b273496689ce8aeb191438e42258da615d2066c2250c0e03341284719810601fc06080cd0e3111f623e8cd8828704cc0a180328fd31c7c02d47d1abc619cc8f84289801a02c2026c04d05111d665fb863d19f91cd612992f32a99142e3ac8dcc845b142c4e74035806a0c3411687348f4f30d40468db68a17142c4e647a181fe12ca3acc5071b6d1a463488c1d0c7231623a5c14f072e11aa398c52f2519053e712814f12111cbe93995368e3b0ec42e44679858a19e2376c56b06e91a567bb94cf00011a4631e863b1bbd0ec61d895e888b321841ac4027804e1162342c63d05391036aba881c87eb10341fa8c0a814b578c33980a487eb10341fa446babb656e41ff846a8ce7035c13396468c4b39a460a81f706b1027ea0e85fa80af027c02b45fb86ae591c1c3425781b6095a246c48d0af917cea6995010d3917c62f8871c8bdb4ad49be85ec8be317c478783f922e117c620283eb1e2117b625786a48bd73654b11414b87a2052a2d8c0db2dd915062af8dc489f346248bf83f91e2d138e7078e090caa385a24cc4992d8a2b32256c5d30ba2441a250c0c7019219ca24cce152d5e3842238c47107de102479744719e760fdc8d943758dfe4bba08ec11d06e9118646d840b2b4a3caa1fac36515310216139859e80b7016c1fa8461233a0fbc8c8405b80b602148cc83f1231911861fd83e9236110ce06c962288633c4c8bd83f32305109eafe8292881b0dac1b18ad48803153c2ce43df87be063c0c08ec287bf40fc0c28eda87ab39a49c68358874b1b5c2fd411d823a393c2af8e3086eb04747314325893633f2152c63910e50176152805c85cf517411a898e843b139499a420d81b6032417141f38d5e2f2a0dcd0f107e643a2068c815263a03440f9840d0802101c78e41619c0e5724ae6884682933fc475783ed1eee00040a481b91fdd053e1ff83f322a505267fd83ed1ff9008601089da81a307cc068840307f63ce2068cf2308124672033c0670926126c5c440678c462eea006c00d2a0a019a006c067001a04fc9844067801a4f3c006816100ce154c1d0839d056a48d411a8915043a0b8a033c00d029e019c21a853880cf0584006820d00ce4a3437c85770eb21af4187814d06ea4f3c25880b301a1040e84894c31d99019e0b0800d05ce019c2ac8577078e4b642c1406785ce003434a806702c215dc465895080cf0b9c0b0800d0aee019c2ac85bf078e4b640a4406785ce232c00681610d2a0f4c1d5820d0b7e4f4492681730aee12c4179832500ce42448d68103138e27644e989cf0daa13e49294325801a0b9c2df8695249a08349e8817301650b9e173800d064a08341bb81610aee518c2c1802f12fe07ca173c00d28c6160c17380bf003a00bc01881610c3e0bbc2f6434d86862d52173c00d0aee00340b093cf0961083609f81a683e708340f983fd07fe3cfa0f9cf35080a472a0b0c00d029e058431f861d086a30f40124161812a00320a7c13f03e504ee30e80948207276c3a58b648043275c4ec969b13b90036006927b0cfe0082068c57300ce29548e44067869a296c24a8a2c804348d400680212bca040a010c021001a040c2a7846080430034081854f1be204ec0109429098e518c1d2402187aa003493d80210eb20584081854f1be213742978505287a053c1858981046203441ef82e701ea490c1f194d301b60324171899300ce00e42cc8bce80cf1fd431283ff00ce425418e912485cf50f41ef82e682130adc08442e7a87a040c00685ab0d8a1b34068862924f61d6407a92430be60b9c01c8b8b0862276a1efc267018e035c06d85ea85cf264c3d387f50c4a1bc417383ff106a1c9c342402182c20034081854f1be21374297943d029e0c2c09d927b062a0f5411880d1296a19ac1ef80f507c6490c06d80c901b2099c17181711326019c010862500722e2a033c8a300ce00e4202840b0d5e4652033c7f507fe45948928067228d0f7e95384ac87ab50f41d0839d01fe0ae615a82e282c30034081854f0b7a1c320a7c7d10741040e0819234822f13a438585c882070034081805504620f2421341038206003493d81610a7a045a081c1610b7e053c30b8103001a49ec29e82b90276) (q (ReplayFast.packedGroup 6 0x9d42c383450b67143c4e745878a5227222bdc9d3168e0d145b8452d8dae1b646f4452180e6525c6cf451f82ce1c6a288d56908550e9608e83a50231074e40d884f03a51406284902889b3126c05c44d18dfe33c2231c7bd0ead07c623181f0890b1b5c3288721090a541a24cc6ff0ca25432232c56510c61c5a0e9c65103a5118e3c682cc888f124c13b43958a3612f42b2929083a7074cb3e4381a3b6144473540278aaa009c156437f80120e841ce836d06fe0e0470280dd182e212a198c8d70d8506de0db932086072cd459883031659037607f80dd094e0b8a181c6d324a5042eb6e810b1b050b6e1a38b4d17fe2c8a15dd65116950a76373852b06620ccc1258768852f140411ec23d17b103f63a192e901fa118a144c2f9006509ce1bc80b681030204041807f29fa0a5a135c16b0349092606b80d90ce9089e1c382732abd027609e809c844b5bf45a54223aaaa20b48f986cf29064aec2234215a2fa176488640938ad6024a0f4cb3f067a2d520d5c5b3044d065611a8586832708d43dd40af898e02ba048c09118f104b62d588b881bf10bcaab40bd8efe2e2a05cc6d90cb1024e261868080cf194405e40058c8200142b480230e32019c0498641000a008c14485ab00de0efc01c8df50a4207b2049c5ab00de0f24aff85e504d5008e320800500460a243758cc70ad21dfc47c80390d8e35dc28a9555106a20c439384450126241c14e83470325024e54587750087154c0a0853101be15ec05c93f88047190400282890dd6331c222877f0ad218a401c82bb0d9e13440118194800b024c00286570cf200140498641051200e437584450e021b7c3ba81aa800b07a432082890dd623e409680930dd6001404a86471159001623282890c8204b416d80390dd637d4222861f0eb21c0429682231aee12f448786eb115a024c14486410eb2187c033881d0d7208440b48215027a1c2c0ec80431aee16b41f0815d088a00e433582250aba557c400800504ce1e4a096c12d03d3190414482ba825b190414486eb11f21bac32084d90126092404a82890606191c1df80390d52147c096882f09321f243ea82c5072a07a414c88d3010e221a096c6f12ac655546c78e4f1cea398c0968e0a893320bc41a87d50e4e07a4343868b093257dc3b844d98126092432386eb0aa602542bd861f24e911be89684d92bee0c1465442498512190404980670072004c15d86a905b60924029866484930bd436393d90d9a1bc441782490ffd11962328092874f026c7c741e983d20d1c2374249874e21da076c24901d915ee09e8832874f20b48f9882f101230ec6c586828327354460486851af503e640885a08127190407c82890072024c2bd81930606088cb2f88270c261b5456b84950caa169428a83a70f660e2c20e8d668af71bfc380875283270c0c11186c70e4220f439391f30af60d1c5a58a410326145465a419383260e3ca41457b8c1e2872049c64101f2019c1448303044600e4378882f105a20248f9809309a3507c39f87012d4e59020d5c6eb088a35dc63c884703cd03e6144864100ce13443be822300720bd435486f101f215ec417882d2cbe184c0d58ad68efb47841a391f88eb322ac45b457b8446507c07cc2230dd61bc441a8445198e201431a877d01f11346af284d085b715ec16d47538a2a38da07cc63501f21d4a307c5151ade35ac6a387590c1d211e31a877e89a30a243208df51aee12f437584450576019c01c86c7198e5554417882d0faa20248f984d10126580c3be430386060d1c423887d1b25211e31c86331a9d1d666b786391a8d1d4e6b686351a8d1b56569969081271c1cb2f8ad70126184a111c6d30da221a411146a9ac820d1c57044d189a2134c8a8812b07822b1a066c6b90d820cc41088169019919e632082892c7907b63758df51aee07b466341398d7e04e497d42118d7e0842008c5c901da00420c9c64f032509ae113826a8c83131403345e584c61f0a113c2f7044d14b600d802d199a085228fc73f11be507a25ac8b90b8911e604a861e869350c430f42a3a9425b8ca7896f1065d06f631e863918b5019e15181bd23c60a243758067012a06f41518b5d069a2d845aa8039069219045b341bd80ce52540de42a3837a019c32b8479067a0a243758ca5051211e419e86eb00ce02541a183410daa06d401c86f1106a20dc39387fd069a2d1c59f88a511520a8a23cc33d00ce0a2401c86a901622d2c1ce857706da14141a6969b16a106f60de801300cd0d263678b66837b019c14480390d5202c431483a10aee0b1428281bd08f223941a488470bca111c4a1447980720a2403386a9016206f403085770a0a154c05886290d8e11e429686790bca1d4c1b389970e7e20f441f8d1124d61f6c28f447998da35045fb83670e7d06f605885770a0a0e8416286290daa0d0c19e847911ca280c4fb86f1092a06f223cc33d0daa02c42bb85050aa618a4378882f0faa1fac25a84788ea733ec4b98d008a5b34944b98d2a887f10fc3ac41db83b614b469e45e58bca2d2a33ccbf512e62fea1dad5ff076912d65a58679096a25cc28f8c9688f332f46498ca30a3e2d2a14ec479053a32f2354c46500cd07a60f48ca28cf3328c4b98ca68a3f517c28f9518896b32f44b98cc088ff12049b9447988f22f8c31e8c9280cf019c23f84b516ad) (ReplayFast.packedGroup 6 0x1e5a061c00b01fa4e74262806703a62e6c72a8b37012a2f3c31d8cc70dfe21245d390a702de16ac28480c3091e2ecc394946f077e1834b0740c3898a002c07e939d174e019c0e98b9b0a12025472a8645166e2f3c31d8cc7214e2ecc25e856b0e52030c1df866083a7154c0a083cb2a5105be3228b37179e18ec6638ba70db21bfc42490a70c3e0c0c32f8e55173605bc247850928de0c043a6416f8c3e2124170866b08421d648ae83f122cd03f6262800b11f218a438c86e50df21bdc398815b0a0a183430c86a90f02183c07e86590ad61b0a07ec6511b1a214442987e30e4e3ad413c8b6c81131abc222406781121a0c04484c50016019c9ce8cc70dfe2a1c59b8a8b05c221245e780fd017a023431d85ab092a05bcb108e870eee26bcaa982290c1a16a20b7cfaf093a551405585d681fb13140058067273a2cdc5e7863b10920b845d380890b56331c37f8a8b0aa219140b788ed2c1e08a495180fd0c1a074c24784a30d16206c3c494ff04fa2e6c043842d0559074e3a3814e82df0efc1e5850117350226262800b00ce4e745d38a87166e05bc0e9848f095202f431e849117360f043cb8089213d1246253854f0a62216c2cd816b0af9074e5d38b371516074c42b80bd173618f4248459d9fee3c342be4491897a331c37f83c10a1253ca0e9cba7198e30e437f8a87166e2a2c3a284570a0a14c42ae8e55173612f422286370386177c668416f998e30e437f8a87166e2a2c1708849179e18ec0b7848f03a602f4b10808d1d0e1ffc40d84210d11074e59b8bcf0c7621241708ba71516191430f865f1caa2e6c28483010e9a12420b7cb37179e18ec54581d302de331a0e9cb37179e18ec5d38cc718721bfc54586450cde187c28285311caa2e6c18081d280cf2a2c47c86290e321b9437b873102b61bfc30686190f061aa43c0863b29fe206c427860f1b1a019c24c855d0daa154441c45278afa1672049cba717a62e2c5d98093179505be37f8b4f178a2f3c5c586cb02dd0a5e5d28bd117864d5c5418bb083a7337c37f8cdb1906334414b90a70e9a53fc0e94303a8ee5404616966a82df1844328816e85b7184403342c98b4a1a0214bcbe50c76336a0f3d3130e2d070e32a863706e9002e0f381c300162eec004868306062edc14b86f1106a20145d08bbf2e1e2ee214bc515174106365bb83471699002e0e185270012002c16d8683031a1bc441a882d100a47cc3ef86d1198e35dcb25871707ae15941b6829705911b4616d800b012a0a8a16dc1e7038600242938c410de220d439382db16ee004c151465f8cbe16bc12641c38386002c5de46838dce398430b856905be015489444b98db251ac4fa970e889f143c31e849309a1070e00581c3169d080e1f191b48387079c0058afd179e2cdc5d98bd3012a2a1c0e18b7905e608142b083670d962c2c22787f917161f541018b9b02565462101c3cb1cc22e9c25c8bc4838702545438bd3176615841b383150712070c0bc834f0f3a080c179c50f174d080e5e98bb315fa2e9c1b388dd0d96080c31b8bca8407130c36c8561084648a41ba80c303c2080c157941083870bcc4ed929b02461fe43b09715038511862308dd88cbf0c8433d80e4897335c43f38792893b3a4c63b44919d2e3a54a3741e783ce002c5de8b47166218ec1b38ba10012145439f8bbe86071b4c3688e2283cf124433b81e70c762ce459685650605079e24880090a4e126c54a849d16a22ce45d4836703cd127669484b88923002c5a78b3706ce18ec365849b174e143c2688bd283e318440f8426d89361e1a005c00b04da056c5dd426d801609b43ba815b089605e45d28b9917a22d3446a88d917860a8628d85650eb60e54ac788550fc21f8c24e84910eae1c5c3ea87fb0cbe524c2c5812b2589002e1368179098a1bac18a82a1177e112c3ba893d166218ec0058bb6890b15842c442a18eea126c262844b0d060a8431d84848d07146c2878b8e85431a0c1504485890a2cb2341c49b020e2a543c1872115a24b743938397023a184434542a18f0a0a82242cb3916660b3e2b285888543126c34188771ae60b3c6bf400b8ca21b5c30886ff090a1b2424c83752a0e1c843ff849f0e4e074c3438933126a0d3c150800b0f39121664e8d5b0d9612123d9c663185a170a2c4c589291a3632341c49b0dfe1eec30886830f651eee3dd86830f962a9a3ddc6ff09321ece08e92dc8bfb0db42fe47ab8ca24dc23c9c8550fc61fec232478d8eb621523bac82904db13140ad87750af609d43c0849b0e3218a437f86e50dee183413685650cb109b631d826d25ba0b1c3658b3c8f0f184424c46758f56146c33a47718996087a193ce53064e006c0168eb08ed3063c75b4755878e0f3c29544db8dca0f4426d83c90ea91d66335875882171b9c0854759884245ba3a9c41d1f991cae1ce82dd08e50a8e1bc82a30dce1e1a38dcf7f2d2d11660958b9a84e70bd413994a106f21b9ca7884588e33270c5918345164d1b565b489cb068a2cfa361c9d116de0d145a246a98cea2d02342c72b0fa519e6a4583912505121637f83610909183e3078b728ceb2dac1a289cc8cb319645a14665a61e35c232cc9cf068a2db2320c6d70db22e8a314cd3316f5184e2b286d9262648a2307c9d5068a2d222c3cd83254e538419980d702e108f61b6823c84eb))))) (q (q (q (ReplayFast.packedGroup 6 0x8f40e9800b00ae16fc06680d5060605043a8932681ab195c29b40cd8c8e16fc30185ab09560f1c1e785370c362274265409788960046262800b00ae004404b85ff00b609ac32387b307ae025463c80bd0926063425886112361017e733864700be172c2e18e53046e033204bd59d0023015c23c86e50df2056c008836d0c1a074c262800b0c8e015c282853301da053c16282b52c260b9456580c91086025c1f18a9501aa2efc5dc816f023204b431984950749053e005805703a603b40088647029e1d0c0cd829503330d4c0e8414f8dca074c00580fd00ae394c17c81990c8e08241428e5d0646053ca3a42098dca03f47298647052a0bd41a994f70669066632385c90422181c0cc83a681db002c0e9853302b61b9426286470b6a16fc07682f905ea0ec20a7c1cf0339004602b847903a6002c02b82410dca05e4b19801101fa056c3758647036a0c54a788251286a000caa380d701b615f425883e3029e05bc3a5846b2a72078c104876d0f3e0d3a120c4c5001616fc0ad864701da1b94b1941d3898a23e4372931b098a183c47c815b0f02002c02b865706fd04b66e38daf1b761994b3e40d581aa04b40e98de11cf238ec249824083a71b240e9849b04b218e43d483c128de206c3ea846e84b315046dc41d3854a375c0ac8db8825b37bc6fd8dab1c2a157c15240d5825a21b406a81191c3a09646da40d583a604742b086510dae126c06a8dac83a70a940118db0825b5b0c29688650926126c6d340918c9a19445e640578546015c0ad826b18f208f404881a3025a1b9c73086170b56331c1df85650db2118c3389520825b015c0ad8091054608f4135805b034612f463c8cc7072a1d6c3f087e3106e21543ea87fb253211946b184d28123015c00580910ad239842d5822f046e04b2048c2a300ae056c02d8c790016191c6638091005a08bcaf0874103a509ae6bb8ba68123002c151805702b608f447c8c790c8e331c61c80911a6e197c05e849304ea08dc019852b029209aa13ac05b11f212d40e981690e8109ae47c8169065e17f40b540918546015c0ad805b0c1a02420e9c005174e159425c84448123331c11e84450122195425c91f5174d015e0058057045e074c13181aa83a7015c0058e670c3e1b9437c800b00ae399c30f80fd0b5e074c26d8ccc83a7002c02b8e6705ee08bc2d7802d2bc2187c3728574834737d45cd416b83a62eca068c3c7006605a408781a080af09ac02b86e705124e5c151823d18f216ac13a800b0c8e068c05e84b1060200740b5860d2b66170c16f800301a105ae0c68639198e126c13b816b07822b220d1c2a300ae1b9c144939704d616ac13a800b0c8e0a5cad985c305be0c84001827902d2068a14bccc70dfe31e40c6849b1caa183422286330c9e54349dd86151aed09de66381ed174e09dc5cd428984d6015c225853684d7015c2d5800b018657fc22087c2847b31e43be82f282d7063424d87a3174e13443658b4e825b0f243e1405f8c8e170c2d6828880b7592c5e2405780160a8c13a812d00ae268429b818d0c3e191c3d9805b02d6584c02f87e91159017e9f492a10942017a0c6c18d179d05ae40a826b21ae02448ea405b818e036c25b805b27d220520acc49b2b1d015e0058275025a015c32383a2829353c47298356820f16fc0834057a51a567413a86e5085a002c096864700ae4edc2e4823d02b205240ce800311e1052613a86e5001604b402b93b7047a05640178647085a1724282815d02d6066417a8581124e55a425d91f111c60d641ae836d064e0a1422d848f052e052416842978cd60a5c0a482ad04fa2f6c2c48af0855b0ab458a416f82de5c7a11ec52b0479015e21685ad042216dc0b48199032e015c019442d878e1d541e7823c825b191c414861f042634dc019867b02d204b40d084a50b850f4627483c90cf509d613a82a3089623e21bfc57b0cea126c1bf865884eb0a8c30787810af6126c32c827506ff0b3c314434783121da2181c4b106050c0600586470602043c41543018962002c1808237060700141c0902b26f64402180c03302d20682144c6470b86172c35c82370511004607e864700210b4657c8b0d0ed62bba156caf703e22c6a13ec56115d909e67338033046e135211ec03302d20be472983328427191c11b83d1115905be10983f307fe463a083c603034d03f632385af045e1722061c6bf2bfe0b42033c561250a5462021c7030e2500fe2b2802389361622005c0670dd6008c04a84c500ce002c3758cc7151637543bf863d1aee002428a873e8017131403380230d06592c6bb86eb0a2a002c25480c30012331caaa845710ae20b42ae8e491be9008e03384c51baa063431d8d770da6030c004800b0a2a5c0441788350faa1c9c01f877f004612543cb91eb1bea010c2988107015629d40468e89283d00fe26280670186002c01f86df1aee37d425e818d0dd6002466380fd2c961b9c0b741d396de0d1c5a2416f8dd635dc28a81ed077e23b404e85a7047500fe2628a8b00ce06346bb86eb0a2a375431d8009007d055e2a7853102ae0b441e484e881fb1b4c28a9701105a1f7c41a880500120f5cb7a865109fe08f42f040c380ce58f4033800b054615dc282837e80cf019c262800b01fa4e7404a90a7166e331c5d38bcf0dfe18ec0618043017a39545cd883f0fb6) (q (ReplayFast.packedGroup 6 0x1cc1ce80ff298a557a06ec00307b2037450240ff873a0e84a7d807301fe0dea06ec723143101ce2a982e701b201cc1d080db019e51d406e42e781b6000c106c1570dee1af41798c3d061a17ec143941c80e70324039820d05ce1bdc37180f5295a557a106c2e70dee08341ce86bd0aa61c3417985c106190bce0018cc285cf055c06485492abe122429d93dd23820e842a4829d00e60a3407a84e527f108362a980030b621c34a1883a10c8e0832113c2e70dee1af4113837d0afa557a113c5530006089c06b852685cf154c37b86bd06b206bc29342e58f1a4ada051c0030699009e53680a32e0e009a168c6f70dfa1ae41268538857f2b043288abc85234ba40d2422b85224d5a05bc22b016d0ae6910807300320114156d3db03410a965a48b7306722d7a151c2ad18621a9c15f82a5070e006c91082a2855b0ab4a3c95d6855b0ab45338252855b51e46279421054b4aac91a42a383ee0a8c059870f13890a8e001865a853b0e8415c839c852f44948e985d923610a5689385d523650a46328864f17810a2635e8c0e84fb0c2ca89406580ca0cda13cc339168109de53c8b410246273213ac5091d6909ce2a7952884e31074313426b846a49d417380531239012e04a811b00965024044426184c20a5212dc6330db61584625425980062d4419d8b6684a305cc11b833f001a2db2125c0e9259502de17780b6837706eca3242419bf20f046e1423d8aca567c3ab423796860cec4e7417380062d62081cba7067a2d0a02dc05b185a0f84a80802f02e6040a0dcc1b9046e0fe41f88ee0846f438c2058ede845b1c6c7bf8aae844300bc0188c3f012d084e2a98e4481cf039c776840907de3baa108c6352bd908265b28c43169d07b611b822f0065074e0018a42837306e477341ab846a068e0018c4e831731a46318c6501fa27ca0bdc50b1b5105be5a1833916b105ae5e28a8710322e9a0b4c63f02d2172495093eb0d4105a638f937d0d41055e001847c829f1864aa4414397962f143578bd4826f000c374412d800602c2087d3d327ae1a7205ec0bd07d6101476f410b897a14240c540fd8a0e159425e8757183e213c42a87d50ffa05eca8b40ed8bd2534a06ac21b04fe096c9228143047503465968b6d058e2e92066d4790bf60afca1040bda1b20fe476e40bb81b64d3a05bc5fb056a508204ed4792c520a4204bc6730366578a044d45d046a261a02fcb5302be2db202dc3e307c2032439940578a3e0f82015ca6507ae292a010c71107bd002e1e5951480130da413e4003ac56002400182ed00163984a5a83af061d002e001800900ae002c17694b5252628ec9e882ed00be4922005c0090dce16ac00182ed00ae042c125802127a201440059309296a043c49383af02c1008600182ed0012015c085860d0016092c225930900be1b9ca5a869306ee578c05b909306da02cc010400b8006002417680570216092c225853b20aa00ac1e640098112000c02d929327a20bb494781370b0e1b9482a800b001214341a5822c80134f4494982ed251e04dc2c380090d9a047c82a86f1105e1f5438e834b114d0226001805b25264f44176928f026e161c37280950006016c94993d105da4a3c09b85870dca002c02f808881272f145e585a50125022630f82e110922f3c2cc875880b7000c02d823100ae017c17680a480d332dc5c58b9b174e2cdc25e887e80bf08d49e8405ba7a2000a02bd28f0005002e00680038006015c9ce84c5001602ec6638095031a09ac36c805b01a2068c284805f017a1e5c31c83c10fb21f6c3e688370b9e5c04044405f8b561b9c2a980a100d202740ea82f5296a0ec42d38eab151d016e262800300ae4e7400580bb012a0634663805b0c3e025c308805f03460efc06640bb8006015c9ce84c50176002c13580d50ad2331c117823703d6055c05e81a30f2e1f4c222926b12b205aa06ac00300ae4e74262826b017603440d185090b56002c3238cc701aa56cc2e182371c42000c02b939d098a16ac00586470b860efc36c86e706421d5413c816902d60ccc2b595f706da1a1206ac00300ae4e742628cc70dfe09ac05d818d01a2068c25e85090c1a035405e83c1031607b49dd40d5801647fc00140d18006015c2d5800b2bfe055c018822f0bca06aa05dc00300ae4e74262805b001609ac1eb86dd0176068c06895bf198e14242a880bd02d60f0413840d1898a000c02b939d0176068c02d826b0016063430f805f077e331c30880cd8a12004205dc00300ae4e74005854f0a62025c42b859b094e216c0fc857c812f191c30f82131cce240202bc0bb00ae186404b405780ae02eeace809784e623e202bc00b00ae23e4a15861e80af02ec32c80030e621aa4307815b0f021b9437c85050c1a002c3148011078247fc36a40118ca212f41eb86dd225a54843dc87d90fa615c424f87bf100a47cc3ef841301e659f457584fe800700442d5800b0c8e03342e183bf2b6608dc73384c5012e09ac63c86e703a6015c06880bd00060ed40d18447198d000ead985ab0b861b9c16f80030a6e34dc27284ef0539034632f853701a10336262809718f200440e980570016185c06680d5017a12c407681a30a6e3142076c0fd0aae050411040d58016004404b8617019a131463c818d093608f41358057151e10643cc816a819b131404b80110c2e) (ReplayFast.packedGroup 6 0x7d4067c0cb019e15f20fac64b0c7e0acc34e8617295a0aa40d281f504022f140f5855d043a089c2ce94750b22068c5e283d70b42081c2a784e304ea1424a9087e104821f5411942b38552164c34c424b8b2651d47fb42018c3a179c3b7869883eb192c0fa861d119e179a0fac63f243a192c15482d905aa044c0fa8200822718fc386854f05b20b540f582b304961d7408988f6856718fc34e861705ba0b6416a800d0e1a153c2c883790dd2169c13382b3244205a400c86c1153d0ace33380ee840f4df424141a583d6001437581a5046a081a0d2c1a502590abea91869c834b0b540f5800526fa18fc06e869d08d216540fc81a5002103760f58005001a18fc61e937d055e10dc00285910a9e0dcc70f80030dd605dc06e42af83d6001434d800d1c3e18fc61e937d00060f6442b83730e790aa6325829b8c7e1a7c35085930c2e18741a44227844e38d2125c35706b60bf4a934143904a050c5e9424788e246e2113c5a5043a36dc71e8c2b0c6a1954aad421d8dae1b7471e419f8b5a17220c3c399034503760c3819f01b908361fa806884130e840d1420785b2068a100c1fb0eb907865e283d7174d070637b81a2831305e40bec157001a03ba0b1d67d13ea0b3202bc057000600445ae405f80062d5a02bc05f001a015a039cd01092e350202bc1c100be01cc00180ef0dee1bf435c8505031207940f08057274605f4ac685c680af000c0e0805f01de01cc0f281e10dfa004401286f70d720624937800304021c2c323839d26d2058c1af80f50026015a100d3dd0f66170c10e83470371079637b86b90022009437e863f0a7d062600880030962105cad4817506be4854490417d83ca0d7c0c4904502fa3ffa0c4c18103123f920f2d091030243b20f0c4930649070600882d101dd017e00181c103ba017c190855919864b5c2c141dd80062d9a02fc1dd0382000c02f86c90d960784671843518bd078603981dd00be1b2c36481c10022000c10381e518c608342b2849303c1079600181e483bb000c5aa405f80e60804103805f0006077202fc1c1086a017a100c1c100e60804104834500be0836001843518c9017e02f81568413000c6724201838201cc28985650b161fe43ea80030f2e0804671843503b9080628985650b161fe43ea87970db220ec37f8003068a0e2c21186351696079621a8b568383000c0e08cc283c33a2c746841721ad070603981e1040e0704001818314e62d545b3855b164a2d64046844f092617dc74541e1838201cc0018ce1156633bc67282010dfe1fd428985650db2124c3fc87fb0f921f8c0ef8c5f03062fa431e83ad213e1aac5798e8e83bf000c38741dd8e1e317a0e0c15700be07740ab40738412000c03981c1141207769ea824c8383000c37e8505143600445088a0d0aca124ca12823d0fee47cc50a80030c9e51ac50b9271142503c636c8565097a141c37f86c908460b0c268883f06ea48a40f080f10fce11b4157965709f901ce104805f804a0046001805f03ba004450c86fd063e1bdc3718a1b141a141450586b90d9a284c1eb80732a4215ac5074073877e0f04b078a088023017c03981dd03be26fc37b86b9041a583c1df81e50dc626e44da831f13661bf428289c1002207044de420d80be01cc0ef81dd137e1bdc37189b9136a0f5c366831f13661bf428289c113620f04a90856b136d077e02f81df041a0c7c37b86e309ea28bc51a8a29144e1b2425e822713c20dac51894e7062e091a113c1e50419077e0ef820d80be08260ab800d01b9077e0f281de8023184400841e58dee1ae437186fd00be060caa4864704124c1411b870d0f66165c2c884610ad627420efc1dd00be077c4f786fd063e1bdc37189f113ca14144f186cd13d60f5c1e095210ad6279a0efc2090dfe07940ef420980be27720f2c1dd00be1b244ed831f1399077e31e836b03ba017c41f87db13b60c7c4e78797139907763758157001a1bac02f80dc81df000c1ec8208817b00340ab405f81de02f4001805f07b22d9202fc00d00bd03be05e805f06760d0c0068b4e817b01cc00180bd14e60c7c05e926f0dfa141400180ef16b10406092812318c502f6039831f00be003437b86cd0dfa141493780bc81ff1f4c8f987d9100a184432887150632178205ec33b14e22d2411b80bd1681017e039800302ae1bf418f86f70dc6141436680ff067e29d45b68b7316d6017ca9b83d7097a119a07fc00316b229cc077cb5f16ae2d9ca9b83d70fa61f7c2708b5a817b12f4a9b815f07ae119a039c0ff02ae083406382e7256a000c06b8175053601cc37b86e307c61bf41138595036a15fc0f280bd020203bc61e873503ba2d7c30882a90d1a2d8a0eec33f16e61844154868d16ed03be077800303ba0cfc62e8c8483bb3194638856b18cd03be001833b068a3394677856b19cd02f62bf81b501fe055c37b86e300e6089c37e859507c6083414d800301ae05d406382e7256a079406392b50006035c0ba89cf13aa54d414d8553036a15fc30882f713ba0f5c07790e71e5642240ef80e9017a4e0c32e911d058246f2077c29b0ae215bc05e8edf259603bc78582b70566077205ec0e1049602f4a658f8685ef470443d41e5aa6a09bc4e789dd13aa21741eb81e5237643a43e2856f04950b9e07f815700061bdc35e830d19850836001820d01ff))) (q (ReplayFast.packedGroup 6 0x50ac35c806d2b521f541df924f172a2cac1b381c3172d023e30e863f02b600342828b6716a20bac04785330dee50ac5ce86b92b520cb404982292546117c1e993b11511023e0068b5106762772042c221010a2eec5d2808f17323f9c5e180a3023e524c3e987df072a2f42047c221025a2e940478b3501aa2d340978a8506d202145dd86cb0a6654f45e886bb2a86113c5c4408f974a2f440a08649010a2eec0978a8502d603545a6839d06da023c9dc8b9882831b640428bbb0aca04bc542816b01aa2d341b486cb073a0db41079228825f03545a6800316c6050c06a8b4d0146047c0428bbb02822e640fd839d06da2e94a458bd08147000c5b1812f02d2028c5e78557043908860518bce82d303540b48a8500062d8c06a8b4d05d60da409786cb174a0cec4ec85332a7a299c35d8bc317624e6c261820f27022f2210ec12f01aa2d3419d8b1f13b1083e47e8bc881470354051416b81aa07ec5a6414386762762097cba5173202145dd80d5169a050c542812f16ee2f44989808e82872e645d2808517762f44108862d171104be06a8b4d071207ea096c9d9000604bc5b140d580062d8c0068b7701aa02145dd927b173200345bb812d150a08140018b63174a083c5e8412d825a4a244ec412d801a050a042c12d00062ddc5b1808506822f3a06ac33f13b102165e8800316c604b45bb836f067e276429a8bb1174a26340d4816b169a0bbcb12830d182a196c38f80848107020c06a409da5e60272108c3c1088d08360018aa483a70d8c0e942098006259a100c003191907ee0018ff8829f16ac0a7404b9fe6012a0facff30cbd07ce0518cda83d318d421c41d38c7650ba0ddc18511d105ae001812d1ff1050e5bb833f028504b609689d902d64e74607853514ce2e9435d8bc317a2061c5cc84bd034a15445c48bb10ad62f249ab82c8834b14d49ce85a10b3617ac90c885b003258520c3c54f10ae11743ca92190bd505ae006816981462f3a0b0c5350aed04b6096814380062d8a096c33b025904be19f833b16ee04b60068b4c822709fc34f847f0d4901562d882451f420152087c00310c103d60018b5d0b462d1a058c2d304c1029631d849c81170b1c5bd404b8aaa231a023c7a715e90116327823c800b011c0968003000a00345a596fd008d00168e0804503d6011c30b860d000a03d402581d32856122a025c701000607a404588bc800b470402281eb008e001430e804b0c7e14142cf84a7095e1a6c087800d046a08c4a3182ef016208843e880a5083e1bba087c113021e061a089c029002e58b411d410f86f60e0c05840f58092011eaf280450c2e187402581eb178a043c04a811316322b745748b01008e0f04108880b101e1f5c3e780f48227011430e81eb0c2e57945e2810f02262f2c5cd83c10c6a19542d281f317660844356812f0376203a097c41d09ae531c1084113808a18740f58b8a821f011430e8bd281eb18d421c95f7091e14142cf40dd8a9e166c298817c80ab181434f404f8782568a023cb191602107456e40458022000c023853103d614d431f80450d7217142e1809307a601540588afd012a068c135820c808b07ac31f80470a62013c2e285c301260f4c0228055801a50ac95140458c7e013c2e181eb008e14c492685c528a614d402286c5012a09f40ce81a303d618fc2e1924d04d60bb4b1f812f02ed013e02381eb0d8214c402793d90b56198c02a40cf85fe068a02ac047008a18fcaf880f4809f015400c804f0c7e172c028839d008a067400193da80ab011c29a804f0c7e172c11c81a2809f18fc61e80470a6a16ac0f58055000a013c2d68531264e198c022819d2de205aa023c047009600742cd854f008a07ac0678411264e069a067c047008a22ca049d0370b890126006812c808f18fc0f5804b0b36153c022855324ea011c2e1804904d633340d3830b014901263c881a6808f012c2cd81eb0a9e18fc93a80450b5a16ac2dc810f02c1011602581eb0c7e024c02280470b8a104436086b9009211749ec40478c7e0114023937d0d4a12bc91040458c7e185c02292e926fa1032022c0cf0d1e48640b480450d820c4430e80cf0d360822067c61d0126012c2cf819b0626033c9f58208819f012c049859f03360c4c0f588571ca2557c30e863f0e86172436081a30e920e8407d825d012d024e31f80930c2e4f8c2904093809607ac31f85ed0b8a10442d68049242a10041e9404b8226050c0f581fb01ba509c06280930096068a049c2010226050c30b8249019e07d40f581a50125050e1008617295a044c06781f50aba07ac31f8c13091a4d4c0a181a5178a089c10e859107ae46cc8dc824707f64fa48c9421dab7e0372100c0cf0c7e087408980dd0c7e03640fd9427046609041008822848307ec06e9427049508ce06e81fb284e044c31f869f04920806aa581a282271874067863f043a3f9c12482010d3d037631f811301ba187411986f50b3a1654352423381ba187408980cf0c7e167410e82490d3d050e24693530d41037608980dd019e157431f81570b3a050c10e86a503f2165442d414383d6185c0a141138c7e0904119861d073a07ec9a981130d4109060678c1308e60e7206ec0dd025a08ce31f94310b261a943b780cf0e550876609935307510376096861701ba0a6c124848c840f39349b9942083eb) (q (ReplayFast.packedGroup 6 0x1aec0048a670bba04749cd8c050106018402080710246293c5328a6314ae28bc2248a6080e32c1456c8afb162226e424b84c3036d010637c86bb023e4e6c2ee8c050012299c0208b15160a2b6457d8b1108922c3a020c1790d96047c37c86bb09da0efc0048a670bba04749cd838902520da40388e631cf2375c72784970c721c0c020407186d21b2c37c86bb023e4e6c0048a6700e20024533811f0df21aec2ee811d09da1b34914836d07364fac0d3408380121be435e811f061e1aec53383891c6232b437f86cb037e37a460285dd273613b45788e231b6204741df812906d2048ca348e2d092e18e4020c1e70b190026a348a67023e1be435d86fd0d7a0c3c0808009171e13b461685dd273612c42df804300822d0a021d3eb0741010618380e68013040437c86bd023e0c3c37e928d001206d40218b9d04ee2d04183818b0342069c0d294af0aa20e8410793f7003200bc020808306b9062e5c981c30c3a0212021c0090df21af408f830f0d760e242ee939b09da0efc54a818b177e2d4412c8b8d176a1b2c182812928d2021424b86390086079eaa9955103fa57aa0c5c6f90d764e6c2ee86bd061e1b3437e861d010a19440e18b4717062eac36583690c721bb2004c18b03ce040437c86bd023e0c3c37e860d0d9a1aec53c85dd273629fc5388a77001251a404241e78202018437c86bd023e0c3c35d8c0501f62d0419d89cc8317040437c811f0d762a246028b9c8203062c08086f90d7a047c1878b50820304040f385770df21af408f830f251a29c409280a3034e06840d294af0aa20e849fb93eb1d72133c34a41e78202047c093928d0146069c1ce83a112be0ae2080c101037f062c37c86bd023e0c3c5a141018202062e09380a301f74a341ce8667074203ec15c415d8eb621540f34101897a018437c86bd023e0c3c5a385070aca04044e2925d0fc61fec51f4101823e08ca030c06128d24a3411c818b020204ac55c84bd024e26b453382bf023e06840ae8509183e15ac55d4101847208740df818b00c2047c37e86f90d721af4533928d1a062adc0918101141652bc11381a70246282c6818743034a0f5c852870b074230b45894239843a06fca348061251a15dc11c8d031a1a070c5c942398aee047ca34823b043a062c030928d024e283411c8a10843b06fc0c59469023e299c9468d090256049c55e823b142506fe0c586cb28d2018437f811f0df21aec533928d180a17749cd84ed077e06fc68b8abd19f234e46968d2306d218e424b878f008506fe37c86bb023e4a349cd85dd180a062ca3480610d9a1bf45ae86cb037e346c5608cfd0232349c1b484c3241634f20dfc60d0012070c67940098ca21b2c31c84970932002492b418ba8d2018437c86bd023e0c3c37e860d0d9a1aec533928d18d631b4328818b0bba4e6c5a38c611912287a0c5d28d0df21af408f830f18c6062c0928101138a52bc94686f90d7a0c3c6328509034e01ce3a18eb880c31bf430e86f90d7a047c187928d18e21b2c68f86bb1a820904562812b06d234442ee939b09da34d4680807300c20efc10e86392aa206fc2c642418df21af408f830f251a31c435d8c05047617e4688423b8df21af4946839d0cb60e840d0820f056a03eca5780190cfa0b8c39d94d706b908e6093811f251a070c50b8233873a0db43bd81a083171be435e830f14ce1bf49468c6318ca2a746388c6b097a15dc5a385650a0e18746368651183e255c0c541018df21af408f830f251a040411981a1138908ce94686f90d7a047c1878101025606845054227972618740e18d0c843b15942af8d2a841f4a34156839c815f17ac95089ff028a4862013c555015e00541e58645028a009a0fdc00316b9079659482c716d1075e28784d08387143c01f41b98cee334c15d823c836f144c0eb41ad803e0262014c70b1525005e0148017047505d61df872482d306dc94b414382760652051c0a302ea2712051c143014600344e4836506c605a20bac14301460da41b38169935252544e1414382fa27740a189cb0c8a47f405141438146001404286ff139e050c08589cc8287028c00280850c721b64297849502861eac4ea86e30c32428a0a1c0a30a9e38ca051c9cf13a627740a1817d0aca05a437189d5007e028c4eb416982fa274c0b4808500ca543a0b4c9dd0286274c24d804513ad050e2d989d28147021431f89d30c3a019437d89dd0d7251ac2e1884f10aa0efc3ea87fd0146090c4e5850f2849028e4e989cd097a23ba036d3d5066d0196042806d00ca023c30e8505173a2dec36482010dee1ae40c195a916720efc89687db08762f32036c065011e187431f8533035a49c43d9815b0c420f2c036962f0372105c0ba8bc716ce27741eb815f208501b621a814280cb49c4001808f00ca050c31f861d011e01940b4850500da1f540e180a316ae0dbc5b541c38db2159493e88550eb62d5c19c8b6a82d32cec59e814305ca2d020a1c53305e5019630e83bd0db21594047861d0c7e141403687d500ca028e89683bf2009019630e863f0a0a2d5c4608b6b06de18044328a79091e0654032869d0d4a1674a698ff7184e4df4218408f8c3a14140069271011e159436c80a316920f5c0a085330dee2d0435c86092a41028e05181418c3a0792051c6cb011e1b642b292710c3a18fc28285330dee) (ReplayFast.packedGroup 6 0x3429a850500c6013c4e28889024a510c481404f80ba002429a8505012247fc02780c0812301e403b888510be0244475404f809e21644828870809f01e403b81272886013c44a87dd0ece1cb2060c07900ee223c433894101231cbc396406380c2238400485350a5e0034031405d80120034297853500ba018e011886a80bb00242828535001a018c02e885900e321e461e406386d6018c3b187d700e204ac26984bd004621ba038c9c52a6e23fa031c07900ee1cb40e381251389018603188e1001a0184011885c80c30184004853312aa25940ae898280c3002429988790a0a01e403e807700e21fcc3b380910182254cb69872d00c2483444940c1801214cc03c80cd01822582066c55f0986002429980710fda1f8c282807900fa5b4c1df872525222332060c9ab0739024603887ed0fc623fc47d855f04ea023e7f388cc80e301e403e941323ce254a031c99112ee018c00688790e19018e4ca84c5123e25a436d870b0012141403c807d098615ac2a685470fda21d43eb87e30a6613ec5c983d7249e05d446640618782250202ec00d0045016e03e807700f650eca26944e80af000c445405385de0332011c05700460cec0c4817900a604b45a18fe7169207c45a540538312014c004805702f2023c128405780460cec0c480571fce2d2202bc023067606245a38b4300a600242978b41097a1414370815f02f20f5c27f87e10fca1f5440295370f2e29c459f855316964eb4166812c8047008c02e80031fce2d7a011c17900b60174011806300c2015c306800304b22d645ab95370fb220142b68b6080c714bc00481de8047016c0bc81df00b60174001802316ba09645ac81c300c9018602d805d00c2000c0298a7304b205e40118b5d0a722d6439c81c3025901860bc80570006014c5398b59187a0e841ce82590d2e0db4096816316c101760bc80ee80b7000c59d4053800605e466140438066146487e40419bb617fc420402f98361dcc71e402b8dba1b845af40098dfa18740068023251a2cec004802316850026015808500c2008c00489c503862d1c02080630aba363442887e304ea2d02015c02316a10026030800914ce4a340bc823702f2057c1eb851700b6421c9d0902280471bf430e80850046010c0764023a51a0024030802f0086299c61680230dfa16eca42857705fe05545ac83d72046145c0514023808600ac030928d0046070c5ae402380c24a345068d150a52008c2b08d12805701740158043133a299c33b805d005e30b4015804300c2126c029833b1495014e1eb850f235a0dc486b833b14aa46d2021d28d0cce010c017402b805e010c038857714ce00bc616805d05fe002494680910182014c9d08151005a00ac843831b063a45e4194911a8183408c015c33b0055024694685eb008101c601786fd0b7601c4a42852480e34a3402080430bd501769468b66805f00bc946805d16cd01be250870880bb018401786cb251a01740e1806f0122018432886fd0c1a1be4366928d00e2039a048c367018215dc5f840718cee18c431d843f0e1a15445f8406fa51a1be4004802f00c20f5c32886770d961bf430686cd0d721aec037822900e203ec04880e70c66076caa18d0a81cf1bfc60c87ff209d024603081c30df21af4946836901220db40b18d2f0aee2afa048c39b04fe0d5a038c6510fb21f4c3ee88050e4e47cc3cd95d32cfa1acc1b6830907361c1caa0405d805e4a345ac402f80c201c40178ba903e22f32017c6f90d72018433b80710d9619440e1802f00ba2cb41b3863b04d90176a81806e805f299c946805d005d01c603080090df21b3435d833b012201c407380f301fa2e4c5d083d701fe03ea07ec3a127c613b41d08145244503ee284966881e71bf437c8061067601c4073860d0d9a03b4020855d1b1a214442987e310061c9c16d80fb07ae03cc2ed831d0d62140a07dc1a50aa22dfa073c6f90d76039c5df806100121bf430680a317522e7402083d70a1212f42ae82cb17d901c694686f900c2024435d865101ce2efc4a3857701da2ea45ce8a890a1201c2076c33b0145039ea148bbe812319dc0308a67251a0174048802e80bb299c37e80ed017e04249fa402f805e01748dc91a507da3d0202ec05d23260fdc792405d87d2100c797402f87c254041f180e7005e036402e8177063a420c84d83fb212d039e1f083e30062095a030ca6700c22edc37e8a670c3a2f0c5338ba309361bf4533861d178e143c115823c80e7143c26c40638df21aec946818680c31be435d806128521bf42a7806280c3018453386fd0c3a2f0a030ca6701ce18e431d8b8500c2299c94691ff17e601ccb5240e78aee01840048a67172a2f1c5d186ff01060da454040838a120b0a039c551034901860068a671691010637c86b9251a5c642cf866700861c7c2e440098df21af4533811f061e0024041804100c2334c64f946900e615dc11d8b47138a0aec07e407380121be435e811f061e299c0208061193e020c2848aa904be4a34038c1a1034e52bc039406181f6010400486f90d7a047c1878a6704be15dc31680410012299c0308da3024e28ba030c04100121be435e811f061e299c12f85770106018419d8a3d14ca084452b40418dfa18740048a67023e1be435d85dd27361af4187804119a62d1c65c8c8f24f2333a020c11f0df2)))) (q (q (ReplayFast.packedGroup 6 0x2d640328b5c819301945a140c3855e1a7a060c3c9033d02de9f585ca816b4c14abe85c880030004078405980020162045cbd101162ce2057c0c307a213aa01dc5b1007502b661880b681430f8ca8094d30be6036c064866c813354f40a3948681231bfc085408f8a660022044c00308ba02bc42b407d83862ed203dc001054101e60018b5a80ef14bc004407580060cf45ad407194720cec682406199ea0cec515405b87660eec305405788b22d3a027c0031331012e0818172800f3254557808d17c9000600188af00020d04003401f8c661ada003c8b50006003400088af067a22a2000c001009e22d2000c00700022282003c075009e01dc03d8007040a07fc464885d003e1d943c581d3000a05aa00fc07506ca01e403b801f117e1cb40e380d31151007e470854f0349001e03a836500f201dc0e2807506ca01dc03d87650f16001c114827b0c6e2342003c003115e0ce491a88a880032384000804f00f201f403b8007003e260c44f893f132a0d940258961282612fc3f987370ece07fc39681c71102244408f8289061d012e003801f132a000444f804f127e0d944c1807900fa01dc4ba84c30a961cdc3f981ff0ece22040e3811f00b5007e003807900fa015c4bb801f0ebe49ac025401f800e015c03c897700fa007c025c54d12d1007e0038057003e013c49a807900ee0d940e3811f250e2d1c3658061172658dc3f8883f0096252431a898880c325dc027893506ca01e403e807728261fcc3b3872d038e034c5a34057803e58dc02b880f0f9e0014030897d00e213d44a24061800a191c00f963700ae203c3f88061100e013c03c807d2826152c3559485125a25741b286331079015e470807900fa01ec02b8061289e18bc466800514ce25f4297941312b9018603c807d12f215344b64057a4d6013c323800500ae24e44cd83650e1a13d42a7894b12b61b243da405791c201f403d8060803f001c000807d00f6225c00f87ef101a2264a2780051135007e000889500f201f42a68892800f00040278007111a227c44a801f00ad001e027807900fa001c1b28369127e24c447a94450fde203449c88e100fa01ec31780631199001e0278089011e24fc0038910811f022403c807d2c6e023ca0c875f24d6511448183390006246a047c04f00f201f403b88f512621b2ca2287f30fe21d9c41f872d125a24e4027807d2aba18d449d926912550226027807900fa01dc044808f126251143f9876701a6071a047c08900f201f4a0c875f24d651144624089809e01e403e8077130624fc1028737098625d2003c339000d01d6000888280c7191c031407180fa01dc24a943880c708d4a3d40618c5e023a02dc54f10ae14c413992fd08aa484c2cd94570a390006470804f00c2000200fc36f00f201f4a229311102d00060008012800f000c49440018c5a000c2b9807100ee01f4000807b1f3a14741a98fb51f9a007c2ab8006803f000403e807700e23f3403d8f9d0a3a0d4c7da801f000f56fc003401f800201f403b80711f9a01ec7ce851d06a63ed40e5808900ea02b47c440078232030402d893506de247a000c001251201c403c8077084a007c17481ef0d6a10ac04c83b90b025c2407380a101e60332000c0b5000e01c403b807b003e018c0cc8fa3085201c403b800100f611ec2d88f9f03b23e0c94785850aae2e4c43a8127168d018e03880b5003e109403b8007000207bc35a842b085202441dc8487011216040e880ed06aa144437188cd23d2018c52a8a47024e4a1c64440ed80ee01ec7d28fa30e223e6205ac07100ee001c03e807b1f3a14741a98fb500ea07647c48557011202b42b98fcc815b01e403e807700f61c447e784811f92161449a894912ee26241c686350e0901d6038807700fa147403d8f9d06a63ed40d780750af202b47e68c7b08ee02247d68f89072624c42b08934800f01c403e807700f602d47ce851d06a606bc0e58fb52b7e001c056c07700fa01ec7ce90030af23f3c7e687110181001e038851d036206bc064807d00ee3e240da80ad000e05c42b98f6d1f9a2954279817f1f961d3c75340b580e210a40f7842b077216042d880a103aa58942ab96808143072cadf80e7019a03b4077407180e202d463d86430136028403c807d00f618740a181ad215a0a1493a4089ac6e01e403e8077127e260c4a789610d92504c3f7926b0f9a03ec41e843d06c20efc044891081f718d44d140b5814202d4060c99501de253a05ac07101f6028402d8977016a15ac4b4405b80fa016c06040fb80f201f44c5893b134a25f4a2285610fe22154b1c892305ea56141ae836d050a1eb40a788cc816b01e44a489891316265405a897681e701e403e807b01de016c076893b133625f494786350e0a0d8448540ef80f201f403b89a5130625d4a1d9423264103b602d80ed1275016e03e80772876016c3e3926b2c6903b603c897d124630044b740e780fa01ec49a898913162654a27880d10a618ac48f86e505ea1442066c07d129a253c060c94b2aba2512038c1c9039a1c34147807081234bec263842a80e30c4c43c4061a92a0182031cf951fb617647e24061809e01840388c3d06260c3c35e85bd0ded0186038814d027e047c61e8631279e028c45088bb11ce22fc45a83630dfe148c15e405d80462712027c061001a01c403088e10012) (q (ReplayFast.packedGroup 6 0x107406f91950852121c02d407d82ba525402c80330bfe191c02087a52b660efc0aa860d011a01f4162829305320e7c04d835127b1023608c8113024a096c07d407d8c1a10740f487c70f9e49ac410868b01fa0404b6d8144808318c40208033187d01de04286510205018e06a808d0249015e0318077001a01f406e8057021d037629a800880ef047c00293f90aa603da031c07701ba047c03b817d10ae018c9a940f787421c3407b828d053905fe08c864f01f505ee0bd83f307e23b9a0bdcedf081643a2096c10123ce04b20bbc0d3012602444b5810e82eb143c11e408f811e01f20b8cc310b6212da0b5c6110109059609780f10abe03ca05bc01d016d058e00182a282c3007404a40e7892e048a038c071028100065ab8b6700022d72019c0e7032a0152003c033000d015e0198056805f00cc017404180660102023c033008d057e01981e082bb00cc5e2415b80663832034c03300d10566019822c82af00cc1fa415580660e020a7c0330d2105360198848829700cc2104149806630320a3c03315f905160198542828700cc420414180662092097c03318f904b60198e38825300cc68e4127806632ca092c03319fd048e0198c94823b00cc6db411b8066354a08cc0331bbd044e0198dcc821f00cc543410b806631ba084c0331a1d04160198bbc820700cc5e94101806639aa07fc0331b3503f60198e8281f700cc6f140f3806638f2078c0331cdd03be0198e1681d300cc66f40d580662fe2069c0331715025e0198ba6812700cc59b409180662d3a043c03316f101ee0198b6480f300cc561407580662e6a039c0331c2501c6019942b1bb501660198bca809f00cc66f807503e5012670f85af012d00ce0018032807303a402c4027878a009a019c0390092089402488b10dd6068c038820d0066088c04240338092089403886eb041a1b3c01c86f1105a47cc41a8805105e1b1c0778005012a043c019804f0caa0f9440f8319164a1f0453940338c7e16ac2b486171cc24a8c70f80930066086402587af09e101c637580490a2a012a031c45d03f214c40d0403580e22dbc03d808700f201cc0318035172204bc7f38b9f175a0f5c308832a80f300340118063006a335403c4087810e0244039407980e6021c21780630012141403c8bb48123124c24a8e4280e701cc043c063006a058403ec00d00c901ee00e806280e7018c00e80350c5a370401a862d1b7636b41ce836d00e62ed203cc063003a29345228a531456125c0228a5080e301c401a8079067e4a24051407180e22d1203ac64f169501c619c807880c72ecc0318075001a2d12031c00315622eca030c2ef01a500d603c803506722dbc001806300c22eca031c075006b00d45a2406180c2002403d853500c60074529406180c2002403d85350a5e2ed448c807c80c3002403d85350a5e2ed403e807100f62ed40788091001214d4297807d09ea018203ec03501e2326c654809109ea322a03dc035175601ec654801d197a3f9c03e8cb880f72eac043817901aa03cc00e8fe71c3a25ec5da807b1c9503ce5da8bab1fce2e7c0e18bac81ab023c6f2801d1fce37dc03e8df2810f028c031c023006b03ec11a86472a7e00d407d80f300c6021c0588e56810f018c00e80d480c703ec11a953f05e203ec001800d010e03f40318b9081fb18e45c040878c1a1844aa58bac80c71b245da86ff01e21ffc42780fb01fa018c0438dbd19ea57446a440878d9212541e08c572aa20b14043811a81fb03cc5d940fb801a000c07d80f3176a03c45d98b2f01aa2d6c5b7863b0db60dbc19f80a301322e443648c190c9e2eba07dc0f3003a2eca079c00d00062ac2078c0f116de0d9453e40f1801a29f41b48b4481a748f40ab40cd86361302065c65b2c490326a4c80108187098c1178426816f039c0c180ee8163039c0c140a18abe0562036c33102f500960588296803b032430e863f004a056c37b800d0d72024c19b932f1c3e0074a5793db06b50076012861d0282106c064800d0dee1ae419b8e1f0c7e170c049801d07a64ec4b2680cb016e0672032c0230145009600180cb01923c3430e863f004a49c4411848f1ef251a429980a1016e4e4c7fb8c27000a01942f884f9077e034a032c677000a1874a348065019a032c31f80c924e23de406182b11fee309c1b7942101e62efa032c06516e1009630e863f200a187403680f101960324786861d000a16e4012824d0f4103c606580c924e23de42f340cb8c3a18fc352869f090249c410380c90c3a18fc34f92710d4a12041c28244803b00749518d37064249d2064c0e727aa039c32385c5046a50ac0028677000603d406486fc81630a542e985d122310156073942b01e251fc07d805519420b7a02ac0f101ce191c2e2942b00aa068c089967506ad0156a15800301ce191c078809328fe171400285b11862393407e8055070e309c05893410d450156065851900a903f661885b1000a0c8425985e7034503ee0738e6701f6094c17a814881f7191c073809328fe399c00186a728f20d5c2fa83ab020903ce002867701930334064833900cb01945b640f18d72039ca1581c08193001433b80c9168d039e30e942b0356039a077d42b034503b629b81650a79039e30e942b246a068a01ac1930182052c01a40b7a6fa02da069c111095a0852066c0050cee) (ReplayFast.packedGroup 6 0x3bd201ec005250e065c0cd81330de60bbc006800300a6010401e831d0636012c1f68efb008e3bca025c0050de64a1c099819b032e000c00682ef00a6010401e831b063a012c2d882ab008e4462025c20b01c6442201ec2ef061a4a1c028800d0006014c024803d07da012c10594210436249a025c2ef061a003400180530b6202b4155904320c64214829829f01d619dc0b84049800a00340018ecb1d7e0c647618047803a05c2020c0050de60f9c1ff80411d8e3afc1db83dd063216c47614041800a1bcc18e831b1dee3bcc017c3b70b620f72013c00d00062d9c5a98b5916ba19e45ab4021800a1bcc177800d0006014c0138ebd0376077401783e71dbe0edcb0583dd1dd212242d880211dc900be00182ef1dc2038c76f802d16be0f5c5ac402d8c320012013c3ff07da061482180e32089002e00286fd000a002c38586f90d761ae437280b5005a009c276402d800a002c37c86bd09ce0c3c032400b800a0074002870b005a00242f7802f0016139c083402f8e161afc26484c709be07b42e4402d800a18342a780090ae600bc5b8800500122db401a854f0aaa157c287801d000a0024258802d239100be00280350a9e15cc04c855700122a2c41485550082011425882e1005e124c02391c922c6143c068404785c215842af81bd0116127471d4045803a0012020c0050a9e026400480f4805f00140048a8b0ef2001400482e103ca126c05291610a1e3042016c49309363542005d429253a00540054027a742007a00ac005003a12c2005c4ed2afe0054005401f8166028a00ac193000a1be437286e30d7a002400a92e926120314618813503660d62005c00b0d72045a00ac0bf07c20f8c219816680171be40024007a456001602281a3003e00142a7817d0a6201041ce4005800a001c127801e800f002c0228005000e0242005c071028e016402280910006002c04280150d9600bc327837502ca00d200ac6cb107a49ac07980fb006a0594a8d4005801602140058143003e009c022805b000a12ac01691cf0029009e022805b0016011c3658073009e009a023c10302b21bfc3ff884f020a025c3348058804f049c0748175168d002e002801f089a50ac022809502b2011a003c36900c10016002942b0c8e187c3d9804a800b0114005800502c205640238049000e01140288e1f003e002c0b08151004e007c0248045002e001c70f92a309ba0152024c00b000a007c02480ed0f610126022800b012a056400280478122024c081809701a604140ad86cb0c7a075a003c035003e002c02480050c7e011c06095dd008a04ec0ae842b0152001a031c3d71fb9011e00f800b000a012401a8045254604ec0ae8015085602ac003c00300b205042b98165000e1d4c069400782b2011c0038063098624ba024c0450016007c54a8049077e0014072809501a9012600f863f070a1044ad480170272012202ac137043d002e00f861f00d2002c02a8663185a171a034c04525460f8430f804b809601560ae816b0c3e01dc0af80cf237e01bc8d8404b803e07d40be4045803e49ec0be403381ae4a0200fc01f011a01140a3803306d2043a019c0030d9601543ff884f003e00cc1ce810300f60db436d948300b1011617f801f008a016c0a3805700aa012c0418074808b0d9c0364041aaee01f2019c085000a025c0198091003e0214a15809306ce040c72a80550c260412019c00d003f01a41108059003e193c081401f80d200cc03a86c900b201140ab801f10360154380883f0fb60534344868707fa101c89680968067000c034803305fe063401982ff198e4f3c02c8087067204940208128810f01649e7811b16da0106601803480670104034806d06c64f3c02c8701006607cc043810a80674f3c019805b05de0c3422180bd013e04fc06380a727f101065b580ff008200d2043c09b024501a604381030dfe02dc049836300d2021c05b809306c6040c37f80750d9201543ff87f9109e07ac10489a108ca041203cc0cd0e2d015603c80e701620bfc02a40b181ce0244058807881cf039c04240efa25a13dc06f40e78c66016206fc3d70c22103a067c085092a034a030c033021d0116067943d01210106036804106c6021a020c0610c7e1b2402c87010c8a01043ff883d109e201c07380df0006011206fc4bf0d9226140d480de81cf018431f822081bf10741389277289d01e6049863700b1018e031807881ab056c0bb402d805a0bec925821b2c8e06ca04dce550f6a47cc02c862b01d101ce04d8b4680c3483404a8061187a00d49ee807500da00cc0a7800d02aa01cc1b3810502061b24381851b0ac24b72039c123194a03a40398b4680c3021c001807b06720184048409b81ce07ca046c00d012101f62cd80f90af901ce2b083c1024101b6019809280b700cc009404581f605fc08d8b17024900cea1e8091019e00d432b94950bfe00cc02d86b900b20554036947f0c1a187c3738045011a0f04039406d82aa01641df804480b7525401985ff00b617340a5866b096205542e6861f02d6474a02dd495006617fc0ae800300fa055402d40458136046408980fb00da011408e409b829210740f487c724d604b42a2812f01e203bc40980f280b708bc2d5949500b217fc258816d013651fc3068073011a0f0402d407381de01cc5c9825b0211026e2df82de80b7))) (q (ReplayFast.packedGroup 6 0x2c00a85a101e900560028009001a00440008017001e010429982010a1e02e41c890ec801f000c0b74001801200140088001001a0ce45a8836f0082000c5a18509017203d429a8c0f0dc62d240078026800300340018b3b000a00240b98509001a080401180110082000c00a80010a6a3f9c0078b5f004f0f5c8d6400186c2133400180010c662d82011c0270009005e00180168023002400280110082008c2998b6b16da12f42828045001a00a4017802b040100be004800319da00846cc402b8012000c01082cf19d500a600280090082008c006853501e9008e0028a67004500962b58034801f0024a6994ad07c647348e485b1001d008e0048023008a000c0068b7316a6080404281630ca244848e6831d063242448c081f72679008e004800d16da143c2848b6b032203d2010c0230aca1eda00fc005001214cc0058647078a17bc057801b01850076018851904c60d5a00cc009001a080200bc27916ad004e02f800916d60ce40068b40801300340328005002600bc0048505003e037400b8ba114f62ea45c7812b008a021424d80670069005e002801f002200242828019002e2e545ce803f004d005e00280190022004c01780090a0a0084a4996a1003a005c5448a81059e0212010c0050fa61f7c25e801900421b840bc8011001214140118bc707ae13fc18e8025004f00740424025897a1f4c3ef83d709f6158c2b387d50ff21f6440287bf0c22126c06f85e1082a163c1e186530071008e3ef91f30aca01e200cc00500421b8400f80dd002200242828bb700322e4c5df83d7097a134c3e991f30fbe13fc00e831b2cfa0212010c00501ba07ec00281730022004c01780090a0a007c0018b5716ce2d7c539802b0aca0f5c93296a08033015c009802f003e213200bc057005e007c042849b1099004e02283a1279e00a4026803d096200a41d093cf009a00f49be8045000601040428021002649b400280090de6003400f8131032e006400b92a30ee1006600192a9001a008c0da8269051609fc38681cb004e00dc7be8f931ede4c0c7cf4013800a4f3c01483a1009a00f4022808500424df4020801900064aa400f926f00260efc98e81110cd60092009c0050dee1ae41d08029279e013401e947f002500f6002800d003e03741094029801a019401e8045008e0e841ce8029050203dc0e681cf033a04541ae4029808e4f7c0028047003e00241ce803d005204c400c93cf01020e84141835106a6010c93a86f327b2067a014c1d90052074201ec0050742011c16b839d0012178c3a78743007a0764014c3530051011e0068065000a0374009401980320e7409e819d098a4f6a01ec7431aa900be002800d005e03745a3803d167e124c023801f16822d0c0048505003a3f9c04280ef1691011e01e800d003e466a020c00d00c900f69e78011000a0024282800d007a011c27a8b47006a012465a804117450126002849b0012141400680a10371011e002803d00121414006801d09ea32c45568ccf19ba2d1c36e8565006a018c3f087e30faa1fac3fd8169292500f600280090a0a003400f8c99193e007427a8ca3168e00fc653402f801a0172013cf031df63b2c9818ed68043126c311401f811e001200ac00d004500467f38004801b518c00f8011250e0034984813311e5003600a8005250e004400f82ef001a000c37e802109ea009a00ac0050022007c00a86f70d72583a00ac01108a611443864011800a005400f8003250e011c008802f004e066c37e402fa50e065c01e4027800a004404c9287023e00bc00f800d0006014c024804b009e009c84583f32129013e89283f3223d012e943811f003e003400180531dfe009c7684049800a004404c9287023e003400180530092012c1f88efb004e3b2a025d287023e00bc006800300a63bdc0138ec6809300140088099250e047c017800d0006014c1fc840b22324214013c31d004d0046008802f003e0bbc00680030c4a19fc051962f04de05ec77083f921c5011e002801f019100560028011003e0bbc0068003061a4a1c02880150dfa0c7ca4c95f1054e054c1ae8c15050e19ca008d289014619fc1778003001a189421a801f0166004429c404189361212017c00505de0c349438051003e0034001805328c600bc37183e301b617eca40941c805f0edc11f82ab1606036408683da8043065c312401f85de0c341188235000600340108041003e00bc13385fa80830084001803da50e01ac17783d5295e032a017c0c70521007e010867f003d00860029287023e0bbc186800d00061bcc2df802f007a189433f80a30042099201ec005181e14cc0134021801a000c0178b5305de0c3433f80a30042063c0c0839707223b0405683de805f0bbc18685bf001a000c029802f0c4a19fc051826503760104010818f1d9600f42de95f0807b028c0c7800d0006014c33f81bb05de1894024402f800a0bbc18692870de616fc006800300a6303c0cd8197007a011c025953307e6013c18e831920f200bc835404fa0a2444418d82ab0b624412025c005001a000c02982ef061a4a1c37985bf0336065c607803d008e05e4071804b20a24304888831b220a02b401d91032696445a025c2ef061a0034001831d0632410483c906b0b6230c4056803b02e212cc8309081042e0a7c0f1847501c23da2023cec5063a) (q (ReplayFast.packedGroup 4 0x4c0028505001a00f40118001001e12f400c837100621594010803f21ae34840134007800a00a402040058022001ca808003002e00640068065001e00241eb801b000a0194007801d0a12117400a401d804a46d2002c0110b26001200dc00f00120f5ca80803d0a1e159401c803b22f2446c8da83190066009c0178ce88023001c000800d002201140114011801a003c00180650032190400080370d76006c2848015008a550c04284950021006e012800907ae011404284951b1a004442895430fc6512400a40178006011400680070012005c0078019010a006c32883e307ae19ac8dc401b801a003c032850f0a1200f40448014802f00340078007002e00640158045006a19ac115801b001a01942878509007a0054a4a801e8037461c016912b0632009a008c011167e0ce45aa4017800e005c001807f04a6095400d801c802f000c003809c802b005c00a403b805600ec101402da30e0e3c8b64007805a001a011c085093600f2007c00f0045002600482a4807f00240b8403b801200ea01ec00901e900160d28004807300240b14037981e001201ac009017500c60048844805f0024a91402b801216c2014c5350009009e0048b52804700245b6401580122daa008c00916d1002e29980048003002400280410022003400080170a66) (ReplayFast.packedGroup 0 0x60014006800100160192000c045000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39273 : (runProg 6 (evenMask 217) (s39273,get4 s39273 0) p39273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h93 h94 h100 h107 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39273 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R Z7078 u80 80),(R u1 Z4 1)⟩,⟨Z771,Z4794,Z771,Z771⟩,⟨(R u36 Z1832 36),(R Z5239 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2660,Z5771,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4047 u127 127),Z7269,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R (R Z4916 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5349,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2894,(R (R Z5871 u117 117) u127 127),Z2894,Z2894⟩⟩,⟨⟨(R Z386 u80 80),(R Z4282 u109 109),Z7557,(R Z386 u80 80)⟩,⟨(R u28 Z1291 28),(R Z5034 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2214,(R Z5463 u127 127),Z2214,Z2214⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6817,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4646 u109 109) u127 127),Z7787,(R u28 Z552 28)⟩,⟨Z1585,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1585,Z1585⟩,⟨Z2459,Z5633,Z2459,Z2459⟩,⟨Z3517,(R Z6932 u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,Z7153,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5269 u109 109),Z1894,Z1894⟩,⟨Z2720,(R (R (R Z5795 u107 107) u109 109) u127 127),Z2720,Z2720⟩⟩,⟨⟨Z293,(R (R Z4123 u20 20) u84 84),(R Z7294 u80 80),Z293⟩,⟨(R u7 Z1137 7),Z4941,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,(R Z5378 u117 117),Z2054,Z2054⟩,⟨(R Z2928 u128 128),(R Z6716 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z450,Z4350,Z7623,Z450⟩,⟨Z1378,(R Z5056 u127 127),Z1378,Z1378⟩,⟨(R u36 Z2256 36),(R Z5481 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4715 u117 117),Z7812,(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5710,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3585,Z6978,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7194 u80 80),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),Z4866,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5290 u109 109),Z1951,Z1951⟩,⟨(R u126 Z2812 126),(R (R Z5819 u109 109) u117 117),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4152 u20 20) u84 84),(R Z7415 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z4963,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R (R Z5396 u109 109) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z6753,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z479,(R Z4519 u107 107),Z7672,Z479⟩,⟨(R u28 Z1401 28),(R (R Z5078 u20 20) u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2310,(R Z5507 u127 127),Z2310,Z2310⟩,⟨Z3385,Z6880,Z3385,Z3385⟩⟩,⟨⟨Z669,(R Z4750 u127 127),Z7833,Z669⟩,⟨(R u36 Z1723 36),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u114 Z2605 114),(R Z5729 u109 109),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3658,Z7017,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,Z7240,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R Z4894 u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1975,Z5316,Z1975,Z1975⟩,⟨Z2848,Z5845,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4183 u20 20) u84 84),(R Z7467 u80 80),(R u7 Z335 7)⟩,⟨(R Z1230 u84 84),Z5014,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2171,Z5432,Z2171,Z2171⟩,⟨(R u57 Z3034 57),(R Z6788 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z514,(R Z4587 u127 127),Z7723,Z514⟩,⟨(R u62 Z1513 62),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2404,Z5614,Z2404,Z2404⟩,⟨Z3452,Z6898,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),Z4773,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5204 u117 117),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2638,(R Z5751 u127 127),Z2638,Z2638⟩,⟨Z3718,Z7045,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,Z7111,(R u1 Z13 1)⟩,⟨Z779,Z4802,Z779,Z779⟩,⟨(R u36 Z1836 36),Z5244,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2664,Z5781,Z2664,Z2664⟩⟩,⟨⟨Z263,Z4059,Z7275,Z263⟩,⟨Z1114,(R (R (R Z4920 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z5364 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2902 u64 64),Z6087,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4299 u117 117),Z7600,(R u1 Z398 1)⟩,⟨Z1313,Z5039,Z1313,Z1313⟩,⟨(R u36 Z2244 36),Z5468,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6831,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4659 u117 117),Z7796,(R u28 Z558 28)⟩,⟨Z1606,(R (R Z5145 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5637 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3528,(R Z6940 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7158,(R u65 Z29 65)⟩,⟨Z864,(R Z4850 u107 107),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),Z5274,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2741,(R Z5800 u107 107),Z2741,Z2741⟩⟩,⟨⟨Z297,(R (R Z4127 u20 20) u84 84),Z7332,Z297⟩,⟨(R u7 Z1145 7),Z4947,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R (R Z5382 u107 107) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2935 57),Z6726,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z457,(R Z4367 u127 127),Z7627,Z457⟩,⟨Z1385,(R (R Z5062 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u36 Z2260 36),(R Z5486 u109 109),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3337,Z6865,Z3337,Z3337⟩⟩,⟨⟨Z599,(R (R Z4733 u20 20) u84 84),Z7817,Z599⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z5715,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z6984,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7199 u80 80),(R u65 Z65 65)⟩,⟨Z954,(R Z4874 u107 107),Z954,Z954⟩,⟨Z1955,Z5295,Z1955,Z1955⟩,⟨(R u126 Z2818 126),(R (R Z5828 u109 109) u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4163 u20 20) u84 84),(R Z7435 u80 80),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z4981,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z5401,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6758,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z483,Z4527,Z7681,Z483⟩,⟨(R u28 Z1410 28),(R (R Z5083 u20 20) u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2319 u46 46),(R Z5600 u109 109),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R Z4755 u20 20) u84 84),Z7843,Z683⟩,⟨(R u114 Z1746 114),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5734 u117 117),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3672,Z7022,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4010,Z7247,(R Z162 u20 20)⟩,⟨Z1076,(R Z4899 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5320,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,(R (R Z5849 u117 117) u127 127),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z339 7),Z4211,(R Z7472 u80 80),(R u7 Z339 7)⟩,⟨Z1235,Z5019,Z1235,Z1235⟩,⟨(R Z2183 u122 122),Z5436,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6792 u80 80),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z522,(R Z4595 u107 107),Z7727,Z522⟩,⟨(R u62 Z1519 62),(R (R Z5116 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2411,(R Z5618 u107 107),Z2411,Z2411⟩,⟨Z3469,Z6909,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4777,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),Z5209,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2645,(R Z5756 u107 107),Z2645,Z2645⟩,⟨Z3733,Z7050,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,Z7121,(R u1 Z17 1)⟩,⟨Z811,Z4806,Z811,Z811⟩,⟨(R u36 Z1840 36),(R Z5259 u107 107),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u36 Z2672 36),(R (R Z5785 u117 117) u127 127),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z269,Z4082,Z7283,Z269⟩,⟨(R Z1123 u94 94),(R Z4929 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2035 36),(R Z5369 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2911,Z6513,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),(R Z4311 u127 127),Z7605,(R u65 Z422 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5048,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2248,(R Z5472 u127 127),Z2248,Z2248⟩,⟨Z3231,Z6849,Z3231,Z3231⟩⟩,⟨⟨(R u28 Z565 28),Z4667,Z7801,(R u28 Z565 28)⟩,⟨(R u28 Z1612 28),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2481,(R Z5646 u127 127),Z2481,Z2481⟩,⟨Z3546,Z6963,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,Z7167,(R u65 Z33 65)⟩,⟨(R u114 Z899 114),(R Z4855 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1925,(R Z5278 u107 107),Z1925,Z1925⟩,⟨Z2772,(R (R Z5810 u107 107) u127 127),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4132 u20 20) u84 84),Z7349,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z4951 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u100 100),(R Z5387 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6733 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z467,(R Z4439 u109 109),Z7635,Z467⟩,⟨(R Z1389 u92 92),(R (R Z5066 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2281,Z5491,Z2281,Z2281⟩,⟨Z3355,Z6869,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z631 93),Z4740,Z7825,(R u93 Z631 93)⟩,⟨(R u65 Z1695 65),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),(R Z5720 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,Z6988,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,Z7219,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R (R Z4879 u109 109) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,Z5304,Z1961,Z1961⟩,⟨Z2830,(R (R Z5832 u109 109) u117 117),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7441 u80 80),(R u71 Z327 71)⟩,⟨Z1210,(R Z4987 u117 117),Z1210,Z1210⟩,⟨(R Z2157 u46 46),Z5410,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3020 57),Z6762,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R Z4554 u107 107),Z7702,Z487⟩,⟨(R u93 Z1484 93),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2388 126),Z5605,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z6889,Z3428,Z3428⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z4760 u20 20) u84 84) u109 109),Z7847,(R (R Z699 u80 80) u94 94)⟩,⟨(R u114 Z1758 114),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2619,(R Z5743 u117 117),Z2619,Z2619⟩,⟨Z3696,Z7027,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4019 u109 109),Z7261,(R (R Z191 u84 84) u100 100)⟩,⟨Z1082,(R (R Z4905 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5326 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5863 u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4254,(R Z7481 u80 80),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5024 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u122 122),Z5454,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3092 u64 64),Z6806,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4614 u107 107),Z7769,(R Z541 u107 107)⟩,⟨(R Z1574 u29 29),(R (R Z5120 u20 20) u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2420,(R Z5623 u107 107),Z2420,Z2420⟩,⟨Z3473,Z6913,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z742 71),(R Z4783 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1824 36),Z5215,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2649,(R Z5761 u109 109),Z2649,Z2649⟩,⟨Z3739,Z7061,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,Z7145,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5264 u117 117),Z1871,Z1871⟩,⟨(R u114 Z2694 114),(R (R Z5791 u107 107) u109 109),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z289,(R Z4107 u117 117),Z7287,Z289⟩,⟨(R Z1128 u94 94),Z4935,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,(R Z5373 u107 107),Z2045,Z2045⟩,⟨Z2920,Z6677,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z430 65),(R Z4338 u109 109),Z7613,(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),(R Z5052 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2252,(R (R Z5477 u107 107) u117 117),Z2252,Z2252⟩,⟨(R Z3235 u64 64),Z6856,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z581,(R Z4706 u127 127),Z7808,Z581⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5154 u20 20) u84 84),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2501 u128 128),(R Z5651 u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3566,Z6973,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,Z7175,(R u1 Z37 1)⟩,⟨(R u114 Z910 114),(R Z4860 u109 109),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1945 u46 46),(R Z5285 u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2786 62),(R Z5814 u107 107),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4146 u20 20) u84 84),Z7382,(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z4957 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),(R Z5392 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2955 121),Z6744,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z473,(R Z4455 u117 117),Z7665,Z473⟩,⟨(R u28 Z1395 28),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5500,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3375,Z6876,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4746,Z7829,Z654⟩,⟨(R u65 Z1703 65),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2596 114),(R (R Z5724 u107 107) u127 127),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3649,Z7011,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3975,Z7227,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,(R Z4885 u117 117),Z1023,Z1023⟩,⟨Z1971,Z5310,Z1971,Z1971⟩,⟨Z2839,(R (R Z5836 u109 109) u127 127),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4179 u20 20) u84 84),(R Z7461 u80 80),(R u71 Z331 71)⟩,⟨Z1223,Z5007,Z1223,Z1223⟩,⟨(R Z2162 u46 46),(R (R Z5414 u117 117) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3030 57),(R Z6780 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z491,Z4563,Z7713,Z491⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5093 u20 20) u84 84) u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z5609 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,Z6894,Z3445,Z3445⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4765 u20 20) u84 84),Z7851,(R (R Z704 u80 80) u94 94)⟩,⟨Z1791,Z5198,Z1791,Z1791⟩,⟨Z2632,(R Z5747 u117 117),Z2632,Z2632⟩,⟨Z3712,Z7033,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4035 u117 117),Z7265,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,(R (R Z4911 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u7 Z1997 7),(R Z5344 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2882,(R Z5867 u127 127),Z2882,Z2882⟩⟩,⟨⟨(R u71 Z364 71),Z4274,Z7508,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5029 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z5459,Z2207,Z2207⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6812,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z546,(R (R Z4635 u109 109) u117 117),Z7778,Z546⟩,⟨(R u93 Z1580 93),(R (R Z5125 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5628 u109 109) u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z749 71),Z4789,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1828 36),Z5220,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2656,(R Z5766 u109 109),Z2656,Z2656⟩,⟨Z3759,(R Z7073 u80 80),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R Z7079 u80 80),(R u1 Z5 1)⟩,⟨Z773,Z4796,Z773,Z773⟩,⟨(R u36 Z1833 36),Z5240,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2661,Z5772,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4051 u20 20) u84 84),Z7271,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R (R (R Z4917 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z5350,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,(R Z5872 u127 127),Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4283 u109 109),Z7580,Z387⟩,⟨(R u28 Z1299 28),(R (R Z5035 u109 109) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2215,(R Z5464 u107 107),Z2215,Z2215⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6824,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z553,(R (R Z4647 u109 109) u127 127),Z7788,Z553⟩,⟨(R u93 Z1590 93),(R (R Z5141 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2461,(R Z5634 u117 117),Z2461,Z2461⟩,⟨Z3519,(R Z6934 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,Z7154,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4836,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,Z5270,Z1898,Z1898⟩,⟨Z2731,(R Z5797 u107 107),Z2731,Z2731⟩⟩,⟨⟨Z294,(R (R Z4124 u20 20) u84 84),(R Z7299 u80 80),Z294⟩,⟨(R u7 Z1139 7),Z4942,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z5379,Z2058,Z2058⟩,⟨(R Z2929 u128 128),Z6718,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z452,Z4359,Z7624,Z452⟩,⟨Z1379,(R (R Z5057 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u36 Z2257 36),(R Z5483 u109 109),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3326,Z6861,Z3326,Z3326⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4719 u117 117) u127 127),Z7813,(R Z596 u92 92)⟩,⟨Z1659,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1659,Z1659⟩,⟨Z2507,Z5712,Z2507,Z2507⟩,⟨Z3586,Z6979,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R Z7195 u80 80),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R Z4867 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1952,(R (R Z5291 u109 109) u127 127),Z1952,Z1952⟩,⟨(R u126 Z2813 126),(R Z5820 u109 109),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7418 u80 80),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z4964,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5398,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z6755,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z480,(R Z4522 u109 109),Z7673,Z480⟩,⟨(R u28 Z1404 28),(R (R (R Z5079 u20 20) u84 84) u107 107),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2313,(R Z5508 u127 127),Z2313,Z2313⟩,⟨Z3386,Z6881,Z3386,Z3386⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4751 u20 20) u84 84),Z7834,(R Z675 u46 46)⟩,⟨(R u36 Z1727 36),(R (R Z5184 u20 20) u84 84),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5730 u109 109),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3668,Z7018,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,Z7241,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),Z4895,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1976,Z5317,Z1976,Z1976⟩,⟨Z2850,(R Z5846 u127 127),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4184 u20 20) u84 84),(R Z7469 u80 80),(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),Z5016,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2173,Z5433,Z2173,Z2173⟩,⟨(R u121 Z3046 121),(R Z6789 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z515,(R (R Z4590 u107 107) u109 109),Z7724,Z515⟩,⟨(R u62 Z1515 62),(R (R Z5099 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2406,Z5615,Z2406,Z2406⟩,⟨Z3454,Z6899,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),Z4774,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5205,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2642,(R Z5752 u127 127),Z2642,Z2642⟩,⟨Z3719,Z7046,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,Z7117,(R u1 Z14 1)⟩,⟨Z780,Z4803,Z780,Z780⟩,⟨(R u36 Z1837 36),Z5245,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2665,(R Z5782 u127 127),Z2665,Z2665⟩⟩,⟨⟨Z266,Z4063,Z7276,Z266⟩,⟨Z1115,Z4921,Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R Z5365 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2904 u64 64),(R Z6329 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4303,Z7602,(R u65 Z415 65)⟩,⟨Z1322,Z5040,Z1322,Z1322⟩,⟨Z2245,(R Z5469 u117 117),Z2245,Z2245⟩,⟨(R u126 Z3207 126),Z6832,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u28 Z560 28),Z4663,Z7798,(R u28 Z560 28)⟩,⟨(R u28 Z1607 28),(R (R Z5146 u20 20) u84 84),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5643 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,(R Z6941 u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z7163,(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4851 u109 109),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5275,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2743,(R (R Z5807 u107 107) u117 117),Z2743,Z2743⟩⟩,⟨⟨Z298,(R (R Z4128 u20 20) u84 84),Z7336,Z298⟩,⟨(R u7 Z1146 7),(R Z4948 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z5383 u107 107),Z2071,Z2071⟩,⟨(R u57 Z2936 57),Z6727,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z459,Z4427,Z7629,Z459⟩,⟨Z1386,(R (R Z5063 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2261,(R (R Z5487 u109 109) u127 127),Z2261,Z2261⟩,⟨Z3341,Z6866,Z3341,Z3341⟩⟩,⟨⟨(R Z620 u29 29),Z4735,Z7821,(R Z620 u29 29)⟩,⟨(R u65 Z1689 65),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5716 u127 127),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3611,Z6985,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R Z7200 u80 80),(R u65 Z66 65)⟩,⟨Z958,(R (R Z4875 u107 107) u127 127),Z958,Z958⟩,⟨Z1956,Z5296,Z1956,Z1956⟩,⟨Z2825,(R Z5829 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4170 u20 20) u84 84),(R Z7436 u80 80),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),(R Z4983 u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5402 u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6759,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z484,(R Z4539 u117 117),Z7684,Z484⟩,⟨(R u28 Z1413 28),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2320 u46 46),Z5601,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,(R Z6886 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z685,(R (R Z4757 u20 20) u84 84),Z7844,Z685⟩,⟨(R u114 Z1755 114),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z5735,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3674,Z7023,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4011,Z7257,(R Z188 u84 84)⟩,⟨Z1077,(R (R Z4900 u117 117) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5322,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z5850,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4219 u107 107),(R Z7473 u80 80),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5020 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u122 122),Z5438,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3071,Z6799,Z3071,Z3071⟩⟩,⟨⟨Z525,(R Z4602 u107 107),Z7728,Z525⟩,⟨(R u62 Z1520 62),(R (R Z5117 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2413,(R Z5620 u107 107),Z2413,Z2413⟩,⟨Z3470,Z6910,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),Z4779,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1821 36),Z5211,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2646,(R (R Z5757 u107 107) u117 117),Z2646,Z2646⟩,⟨Z3735,Z7052,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7123,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4808,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1842 36),(R Z5260 u109 109),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u36 Z2674 36),Z5786,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z270,(R Z4087 u107 107),Z7284,Z270⟩,⟨(R Z1124 u94 94),Z4930,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2041 36),Z5370,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2914,Z6515,Z2914,Z2914⟩⟩,⟨⟨(R u65 Z424 65),Z4318,Z7607,(R u65 Z424 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5049,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2249,(R (R Z5473 u107 107) u109 109),Z2249,Z2249⟩,⟨(R Z3232 u64 64),Z6853,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 Z566 28),(R Z4670 u127 127),Z7802,(R u28 Z566 28)⟩,⟨Z1614,(R (R Z5150 u20 20) u84 84),Z1614,Z1614⟩,⟨Z2482,(R Z5647 u117 117),Z2482,Z2482⟩,⟨Z3547,Z6966,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7168,(R u65 Z34 65)⟩,⟨Z907,Z4856,Z907,Z907⟩,⟨Z1928,(R (R Z5281 u107 107) u117 117),Z1928,Z1928⟩,⟨(R u62 Z2774 62),(R (R Z5811 u107 107) u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4138 u20 20) u84 84),Z7377,(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4953,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),(R Z5388 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2946 57),Z6740,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z469,Z4441,Z7636,Z469⟩,⟨(R Z1390 u92 92),(R (R Z5068 u20 20) u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2284,Z5492,Z2284,Z2284⟩,⟨Z3357,Z6872,Z3357,Z3357⟩⟩,⟨⟨(R Z647 u109 109),Z4741,Z7826,(R Z647 u109 109)⟩,⟨(R u65 Z1698 65),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R Z5721 u107 107) u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z6991,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,Z7220,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z4880 u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,(R Z5307 u117 117),Z1962,Z1962⟩,⟨Z2832,(R (R Z5833 u109 109) u117 117),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7443 u80 80),(R u71 Z328 71)⟩,⟨Z1212,Z4988,Z1212,Z1212⟩,⟨(R Z2159 u46 46),(R Z5411 u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3021 57),(R Z6764 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R Z4555 u107 107),Z7705,Z488⟩,⟨(R u93 Z1487 93),(R (R Z5089 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2390 126),Z5606,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z6890,Z3430,Z3430⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4761 u20 20) u84 84),Z7848,(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2620,Z5744,Z2620,Z2620⟩,⟨Z3707,Z7028,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4022,Z7262,(R (R Z192 u84 84) u100 100)⟩,⟨Z1088,(R (R Z4906 u20 20) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5341,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),(R Z5864 u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4262,(R Z7482 u80 80),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R (R Z5025 u107 107) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z5455 u107 107),Z2196,Z2196⟩,⟨Z3105,Z6809,Z3105,Z3105⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4618 u107 107) u127 127),Z7772,(R Z543 u107 107)⟩,⟨(R Z1576 u29 29),(R (R Z5122 u20 20) u84 84),(R Z1576 u29 29),(R Z1576 u29 29)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5624 u107 107) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3489,Z6916,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z745 71),Z4784,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1825 36),Z5217,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2651,(R Z5763 u109 109),Z2651,Z2651⟩,⟨Z3741,Z7064,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7147,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4812 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1873,Z5265,Z1873,Z1873⟩,⟨Z2697,(R (R (R Z5792 u107 107) u109 109) u117 117),Z2697,Z2697⟩⟩,⟨⟨Z290,Z4111,Z7289,Z290⟩,⟨Z1129,(R Z4936 u127 127),Z1129,Z1129⟩,⟨(R u36 Z2047 36),(R Z5374 u109 109),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2923,Z6713,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z431 65),(R Z4339 u109 109),Z7614,(R u65 Z431 65)⟩,⟨(R u28 Z1347 28),(R (R Z5053 u117 117) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2253 36),(R Z5478 u107 107),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨Z587,(R Z4711 u117 117),Z7809,Z587⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5155 u20 20) u84 84),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5652 u127 127),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3570,Z6974,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7189 u80 80),(R u1 Z38 1)⟩,⟨(R Z911 u84 84),Z4861,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1948 u46 46),(R Z5287 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2787 62),(R (R Z5815 u107 107) u127 127),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4147 u20 20) u84 84),Z7388,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z4958 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z5393 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z476,Z4459,Z7668,Z476⟩,⟨(R u28 Z1397 28),(R (R Z5073 u20 20) u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5502 u127 127),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3378,Z6877,Z3378,Z3378⟩⟩,⟨⟨Z657,(R Z4747 u117 117),Z7830,Z657⟩,⟨(R u65 Z1704 65),(R (R Z5175 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2598 114),(R Z5725 u109 109),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3651,Z7012,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3978 u20 20) u84 84),Z7231,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1044 u29 29),Z4886,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1972,(R Z5311 u127 127),Z1972,Z1972⟩,⟨Z2840,(R (R Z5837 u109 109) u127 127),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4180 u20 20) u84 84),(R Z7463 u80 80),(R u71 Z332 71)⟩,⟨Z1224,(R Z5008 u117 117),Z1224,Z1224⟩,⟨Z2164,Z5415,Z2164,Z2164⟩,⟨(R u57 Z3031 57),(R Z6784 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z492,(R Z4575 u117 117),Z7714,Z492⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2396 u109 109),Z5610,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3446,Z6895,Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z4766 u20 20) u84 84),Z705,Z705⟩,⟨Z1803,(R Z5200 u109 109),Z1803,Z1803⟩,⟨Z2634,(R Z5748 u117 117),Z2634,Z2634⟩,⟨Z3713,Z7035,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4039,Z7266,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,(R (R (R Z4912 u20 20) u84 84) u107 107),Z1101,Z1101⟩,⟨(R u71 Z2007 71),Z5345,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,(R Z5868 u127 127),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z366 71),Z4275,Z7518,(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5031 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2210,(R Z5460 u117 117),Z2210,Z2210⟩,⟨(R (R Z3121 u92 92) u122 122),Z6813,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z547,(R Z4637 u109 109),Z7779,Z547⟩,⟨(R u93 Z1581 93),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5629 u109 109),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3503,Z6926,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z751 71),(R Z4790 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1829 36),(R Z5221 u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2657,(R (R Z5767 u109 109) u127 127),Z2657,Z2657⟩,⟨Z3760,(R Z7074 u80 80),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R Z7081 u80 80),(R u1 Z6 1)⟩,⟨Z774,Z4797,Z774,Z774⟩,⟨(R u36 Z1834 36),Z5242,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2662,(R Z5779 u117 117),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,Z7273,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R (R Z4918 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5351 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),(R Z6041 u80 80),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4287,Z7597,(R u1 Z389 1)⟩,⟨(R u28 Z1300 28),Z5037,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,(R Z5465 u109 109),Z2242,Z2242⟩,⟨(R u62 Z3190 62),Z6827,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4648 u109 109) u127 127),Z7790,(R u28 Z554 28)⟩,⟨(R u93 Z1591 93),(R (R Z5143 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2463,Z5635,Z2463,Z2463⟩,⟨Z3521,(R Z6938 u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,Z7155,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4837 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),Z5272,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2735,(R (R Z5798 u107 107) u117 117),Z2735,Z2735⟩⟩,⟨⟨Z295,(R (R Z4125 u20 20) u84 84),(R Z7300 u80 80),Z295⟩,⟨(R u7 Z1141 7),(R Z4944 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,Z5380,Z2059,Z2059⟩,⟨(R Z2930 u128 128),Z6723,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z453,Z4362,Z7625,Z453⟩,⟨Z1381,(R (R Z5058 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2258,(R (R Z5484 u109 109) u117 117),Z2258,Z2258⟩,⟨Z3328,Z6862,Z3328,Z3328⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4727 u127 127),Z7814,(R (R Z597 u80 80) u92 92)⟩,⟨(R u1 Z1663 1),(R (R (R Z5162 u20 20) u84 84) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),(R Z5713 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,Z6981,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R Z7197 u80 80),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R (R Z4868 u107 107) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1953,Z5293,Z1953,Z1953⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z5821 u109 109),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4159 u20 20) u84 84) u109 109),(R Z7423 u80 80),(R u71 Z320 71)⟩,⟨Z1182,(R Z4965 u127 127),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z5399 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6756,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z481,(R Z4523 u109 109),Z7679,Z481⟩,⟨(R u28 Z1406 28),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2316 u46 46),Z5598,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3388,Z6883,Z3388,Z3388⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4752 u20 20) u84 84),Z7835,(R Z676 u46 46)⟩,⟨Z1743,(R (R Z5185 u20 20) u84 84),Z1743,Z1743⟩,⟨(R (R u114 Z2608 114) u122 122),(R (R Z5731 u109 109) u127 127),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3670,Z7019,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,Z7243,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4897 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1977,(R Z5318 u107 107),Z1977,Z1977⟩,⟨Z2851,(R Z5847 u117 117),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7470 u80 80),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R Z5017 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2177,(R Z5434 u107 107),Z2177,Z2177⟩,⟨(R u121 Z3048 121),(R Z6790 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,(R (R Z4591 u107 107) u109 109),Z7725,Z518⟩,⟨(R u62 Z1516 62),(R (R Z5100 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2407,(R Z5616 u127 127),Z2407,Z2407⟩,⟨Z3455,Z6900,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R Z4775 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),Z5206,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2643,(R (R Z5753 u107 107) u109 109),Z2643,Z2643⟩,⟨Z3721,Z7048,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,Z7119,(R u1 Z15 1)⟩,⟨Z783,(R Z4804 u107 107),Z783,Z783⟩,⟨(R u36 Z1838 36),(R Z5246 u127 127),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2666,(R Z5783 u117 117),Z2666,Z2666⟩⟩,⟨⟨Z267,Z4071,Z7277,Z267⟩,⟨Z1118,Z4922,Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z5366,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,(R Z6337 u80 80),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),Z4306,Z7603,(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5041 u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2246,Z5470,Z2246,Z2246⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6834,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u28 Z562 28),Z4665,Z7799,(R u28 Z562 28)⟩,⟨Z1609,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1609,Z1609⟩,⟨(R (R Z2478 u46 46) u64 64),Z5644,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,(R Z6942 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,Z7164,(R u65 Z31 65)⟩,⟨Z895,Z4852,Z895,Z895⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5276 u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2744,(R Z5808 u107 107),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4130 u20 20) u84 84),Z7337,(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z4949,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,(R Z5385 u107 107),Z2072,Z2072⟩,⟨(R u57 Z2939 57),Z6731,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z460,Z4431,Z7630,Z460⟩,⟨Z1387,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1387,Z1387⟩,⟨(R u36 Z2262 36),Z5489,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3351,Z6867,Z3351,Z3351⟩⟩,⟨⟨(R Z625 u29 29),Z4736,Z7823,(R Z625 u29 29)⟩,⟨(R u65 Z1692 65),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5717 u107 107) u109 109),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3613,Z6986,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R Z7201 u80 80),(R u65 Z67 65)⟩,⟨Z961,(R Z4876 u109 109),Z961,Z961⟩,⟨Z1957,(R Z5297 u127 127),Z1957,Z1957⟩,⟨Z2826,(R Z5830 u109 109),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4171 u20 20) u84 84),(R Z7437 u80 80),(R u71 Z325 71)⟩,⟨Z1206,Z4984,Z1206,Z1206⟩,⟨Z2136,(R Z5408 u117 117),Z2136,Z2136⟩,⟨Z3018,Z6760,Z3018,Z3018⟩⟩,⟨⟨Z485,Z4543,Z7700,Z485⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5085 u20 20) u84 84),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2321,Z5603,Z2321,Z2321⟩,⟨Z3425,Z6887,Z3425,Z3425⟩⟩,⟨⟨Z687,(R (R Z4758 u20 20) u84 84),Z7845,Z687⟩,⟨Z1756,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1756,Z1756⟩,⟨Z2613,Z5736,Z2613,Z2613⟩,⟨Z3675,Z7024,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4014 u107 107),Z7258,(R Z189 u100 100)⟩,⟨Z1078,(R Z4903 u127 127),Z1078,Z1078⟩,⟨(R u7 Z1987 7),Z5324,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5851 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4223 u109 109),(R Z7479 u80 80),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5021 u107 107) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u122 122),Z5440,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u28 Z3080 28),Z6801,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z531,(R (R Z4607 u107 107) u117 117),Z7729,Z531⟩,⟨Z1553,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1553,Z1553⟩,⟨Z2414,(R (R Z5621 u107 107) u117 117),Z2414,Z2414⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4781,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z5212,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2647,(R Z5759 u107 107),Z2647,Z2647⟩,⟨Z3737,Z7054,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,Z7124,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4809 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1843 36),Z5261,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u36 Z2683 36),(R Z5787 u127 127),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z287,(R Z4091 u109 109),Z7285,Z287⟩,⟨(R Z1126 u94 94),(R Z4933 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2042 36),Z5371,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2916,Z6525,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z427 65),Z4330,Z7608,(R u65 Z427 65)⟩,⟨Z1341,(R Z5050 u127 127),Z1341,Z1341⟩,⟨(R u36 Z2250 36),(R Z5474 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3233 u64 64),Z6854,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z574,(R Z4671 u127 127),Z7803,Z574⟩,⟨(R u28 Z1617 28),(R (R Z5152 u20 20) u84 84),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2485,(R Z5648 u117 117),Z2485,Z2485⟩,⟨Z3550,Z6968,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z7169,Z35⟩,⟨(R u114 Z908 114),(R Z4858 u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1931,(R Z5283 u107 107),Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R (R Z5812 u107 107) u117 117),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4139 u20 20) u84 84),Z7378,(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),Z4955,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u100 100),(R (R Z5389 u107 107) u127 127),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2947 57),Z6741,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z470,Z4443,Z7638,Z470⟩,⟨(R Z1391 u92 92),(R (R Z5070 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2287,(R Z5493 u127 127),Z2287,Z2287⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4742 u107 107),Z7827,Z652⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2589 114),(R Z5722 u107 107),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3645,Z7003,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,Z7224,(R u65 Z71 65)⟩,⟨(R Z968 u84 84),(R (R Z4882 u109 109) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,(R Z5308 u117 117),Z1963,Z1963⟩,⟨Z2836,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4177 u20 20) u84 84),(R Z7457 u80 80),(R u71 Z329 71)⟩,⟨Z1217,Z4989,Z1217,Z1217⟩,⟨Z2160,(R Z5412 u117 117),Z2160,Z2160⟩,⟨(R u57 Z3022 57),Z6766,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R Z4559 u109 109),Z7707,Z489⟩,⟨(R u93 Z1490 93),(R (R Z5091 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 Z2391 126),(R Z5607 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6892,Z3441,Z3441⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4763 u20 20) u84 84),Z7849,(R (R Z702 u80 80) u94 94)⟩,⟨Z1765,Z5195,Z1765,Z1765⟩,⟨Z2623,Z5745,Z2623,Z2623⟩,⟨Z3708,Z7029,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4023,Z7263,Z194⟩,⟨Z1090,(R (R Z4908 u20 20) u84 84),Z1090,Z1090⟩,⟨(R u7 Z1995 7),Z5342,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5865 u117 117) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,(R Z7483 u80 80),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5027 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2198,(R Z5456 u109 109),Z2198,Z2198⟩,⟨(R (R Z3118 u122 122) u128 128),Z6810,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4619 u107 107) u127 127),Z7774,(R Z544 u107 107)⟩,⟨Z1578,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1578,Z1578⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z5625 u109 109),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3498,Z6918,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),Z4786,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1826 36),(R Z5218 u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2652,(R (R Z5764 u109 109) u117 117),Z2652,Z2652⟩,⟨Z3756,(R Z7068 u80 80),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,Z7149,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4828,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5266,Z1879,Z1879⟩,⟨(R u114 Z2703 114),(R (R Z5793 u107 107) u109 109),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z291,Z4114,Z7292,Z291⟩,⟨(R u7 Z1132 7),Z4937,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2048 36),Z5375,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2925 u128 128),Z6714,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z436,Z4342,Z7615,Z436⟩,⟨(R u28 Z1349 28),Z5054,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,(R Z5479 u107 107),Z2254,Z2254⟩,⟨Z3321,Z6858,Z3321,Z3321⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4713 u117 117),Z7810,(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5156 u20 20) u84 84) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5708 u107 107),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3581,Z6976,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7191 u80 80),(R u1 Z39 1)⟩,⟨Z917,Z4863,Z917,Z917⟩,⟨(R Z1949 u46 46),(R (R Z5288 u109 109) u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z2792 62),(R (R Z5816 u107 107) u127 127),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4150 u20 20) u84 84),Z7392,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z4961,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R Z5394 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R Z6749 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z477,Z4462,Z7669,Z477⟩,⟨(R u28 Z1398 28),(R (R Z5075 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5503 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨Z658,Z4748,Z7831,Z658⟩,⟨Z1706,(R (R Z5176 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u114 Z2599 114),(R Z5727 u109 109),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3653,Z7014,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3979 u20 20) u84 84),Z7237,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z4887,Z1046,Z1046⟩,⟨Z1973,(R Z5312 u127 127),Z1973,Z1973⟩,⟨Z2842,(R Z5843 u117 117),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4181 u20 20) u84 84),(R Z7464 u80 80),(R u71 Z333 71)⟩,⟨Z1228,Z5010,Z1228,Z1228⟩,⟨Z2166,(R Z5416 u127 127),Z2166,Z2166⟩,⟨(R u57 Z3032 57),(R Z6785 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4579,Z7717,Z493⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5095 u20 20) u84 84),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2401,Z5612,Z2401,Z2401⟩,⟨Z3449,Z6896,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5201,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2635,(R (R Z5749 u117 117) u127 127),Z2635,Z2635⟩,⟨Z3715,(R Z7038 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,Z7267,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1102,Z1102⟩,⟨(R u71 Z2010 71),Z5347,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2885,(R Z5869 u117 117),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z367 71),(R Z4278 u107 107),Z7547,(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5032 u109 109) u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2212,Z5461,Z2212,Z2212⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6814,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4639 u109 109),Z7780,(R u28 Z549 28)⟩,⟨(R u93 Z1582 93),(R (R Z5138 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5630 u109 109),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3505,Z6927,Z3505,Z3505⟩⟩,⟨⟨Z762,(R Z4791 u109 109),Z762,Z762⟩,⟨(R u36 Z1830 36),Z5236,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2658,Z5769,Z2658,Z2658⟩,⟨Z3762,(R Z7075 u80 80),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,Z7107,(R u1 Z12 1)⟩,⟨Z777,(R Z4798 u127 127),Z777,Z777⟩,⟨(R u36 Z1835 36),(R Z5243 u117 117),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2663,Z5780,Z2663,Z2663⟩⟩,⟨⟨Z247,Z4058,Z7274,Z247⟩,⟨Z1109,(R (R Z4919 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2019 71),Z5363,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2900 u64 64),Z6057,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4294,Z7598,(R u1 Z392 1)⟩,⟨(R u28 Z1302 28),(R Z5038 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2243,Z5466,Z2243,Z2243⟩,⟨(R u62 Z3192 62),Z6828,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4654,Z7793,(R u28 Z556 28)⟩,⟨(R Z1604 u127 127),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2472,Z5636,Z2472,Z2472⟩,⟨Z3524,(R Z6939 u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3837,Z7157,(R u65 Z28 65)⟩,⟨Z859,Z4849,Z859,Z859⟩,⟨(R Z1920 u117 117),(R Z5273 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,(R Z5799 u107 107),Z2740,Z2740⟩⟩,⟨⟨Z296,(R (R Z4126 u20 20) u84 84),(R Z7303 u80 80),Z296⟩,⟨(R u7 Z1143 7),Z4945,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R Z5381 u127 127),Z2064,Z2064⟩,⟨(R u57 Z2933 57),Z6725,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z456,(R Z4366 u127 127),Z7626,Z456⟩,⟨Z1384,(R (R Z5060 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u36 Z2259 36),(R Z5485 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4730 u127 127),Z7816,(R (R Z598 u80 80) u92 92)⟩,⟨(R u1 Z1666 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z5714,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,Z6983,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R Z7198 u80 80),(R u65 Z64 65)⟩,⟨Z943,(R Z4869 u107 107),Z943,Z943⟩,⟨Z1954,(R Z5294 u117 117),Z1954,Z1954⟩,⟨(R u126 (R u114 Z2816 114) 126),(R (R Z5822 u109 109) u127 127),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4162 u20 20) u84 84),(R Z7433 u80 80),(R u71 Z321 71)⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5400,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6757,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z482,(R Z4524 u109 109),Z7680,Z482⟩,⟨(R u28 Z1407 28),(R (R Z5081 u20 20) u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2318 u46 46),(R Z5599 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4753 u20 20) u84 84),Z7836,(R Z677 u46 46)⟩,⟨(R u114 Z1744 114),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u114 Z2610 114) u122 122),Z5733,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3671,Z7021,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,Z7244,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u117 117),(R Z4898 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5319 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,(R Z5848 u117 117),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7471 u80 80),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),Z5018,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2180,(R Z5435 u109 109),Z2180,Z2180⟩,⟨(R u121 Z3059 121),(R Z6791 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z519,(R Z4594 u107 107),Z7726,Z519⟩,⟨(R u62 Z1518 62),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2408,(R (R Z5617 u107 107) u109 109),Z2408,Z2408⟩,⟨Z3458,Z6906,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z4776 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),(R Z5207 u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2644,(R Z5754 u107 107),Z2644,Z2644⟩,⟨Z3722,Z7049,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3808,Z7120,(R u1 Z16 1)⟩,⟨Z784,(R Z4805 u109 109),Z784,Z784⟩,⟨(R u36 Z1839 36),Z5258,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2671,(R Z5784 u117 117),Z2671,Z2671⟩⟩,⟨⟨Z268,Z4079,Z7278,Z268⟩,⟨Z1121,Z4924,Z1121,Z1121⟩,⟨Z2030,Z5368,Z2030,Z2030⟩,⟨Z2910,(R Z6341 u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z421 65),(R Z4310 u127 127),Z7604,(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5047 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),Z5471,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3228,Z6848,Z3228,Z3228⟩⟩,⟨⟨(R u28 Z563 28),Z4666,Z7800,(R u28 Z563 28)⟩,⟨(R u28 Z1611 28),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5645,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,Z6955,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7166,(R u65 Z32 65)⟩,⟨(R u114 Z897 114),Z4854,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1924,(R (R Z5277 u107 107) u109 109),Z1924,Z1924⟩,⟨Z2745,(R Z5809 u107 107),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4131 u20 20) u84 84),Z7346,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4950,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R (R Z5386 u107 107) u117 117),Z2076,Z2076⟩,⟨(R u57 Z2940 57),Z6732,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z461,(R Z4438 u109 109),Z7634,Z461⟩,⟨(R Z1388 u92 92),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2280,(R Z5490 u117 117),Z2280,Z2280⟩,⟨Z3353,Z6868,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z628 93),Z4738,Z7824,(R u93 Z628 93)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5718 u107 107),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3620,Z6987,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,Z7218,(R u65 Z68 65)⟩,⟨(R Z964 u84 84),(R Z4878 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z5303 u117 117),Z1959,Z1959⟩,⟨Z2827,(R (R Z5831 u109 109) u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4172 u20 20) u84 84),(R Z7440 u80 80),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),Z4986,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,Z5409,Z2151,Z2151⟩,⟨(R u57 Z3019 57),Z6761,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,(R Z4551 u127 127),Z7701,Z486⟩,⟨(R u28 (R Z1419 u20 20) 28),(R (R Z5086 u20 20) u84 84),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2386 126),(R Z5604 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,Z6888,Z3427,Z3427⟩⟩,⟨⟨Z696,(R (R (R Z4759 u20 20) u84 84) u107 107),Z7846,Z696⟩,⟨(R u114 Z1757 114),(R (R Z5190 u20 20) u84 84),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2614,(R Z5737 u127 127),Z2614,Z2614⟩,⟨Z3677,Z7026,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4015 u107 107),Z7260,(R (R Z190 u84 84) u100 100)⟩,⟨Z1079,(R (R Z4904 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5325,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u117 117),(R Z5852 u127 127),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4251 u127 127),(R Z7480 u80 80),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5022 u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2187 u122 122),(R Z5442 u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u28 Z3091 28),Z6802,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z540,(R Z4611 u107 107),Z7732,Z540⟩,⟨Z1560,(R (R (R Z5119 u20 20) u84 84) u109 109),Z1560,Z1560⟩,⟨Z2418,(R Z5622 u107 107),Z2418,Z2418⟩,⟨Z3472,Z6912,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),Z4782,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),(R Z5214 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2648,(R (R Z5760 u107 107) u127 127),Z2648,Z2648⟩,⟨Z3738,Z7060,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,Z7127,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1844 36),Z5263,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u114 Z2693 114),(R Z5788 u127 127),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z288,Z4095,Z7286,Z288⟩,⟨(R Z1127 u94 94),Z4934,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,(R Z5372 u127 127),Z2044,Z2044⟩,⟨Z2917,Z6527,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u107 107),Z7609,(R u65 Z428 65)⟩,⟨(R u28 Z1342 28),(R Z5051 u117 117),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u36 Z2251 36),(R Z5476 u107 107),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3234 u64 64),Z6855,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z576,Z4702,Z7806,Z576⟩,⟨(R u28 Z1623 28),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2491,(R (R Z5649 u117 117) u127 127),Z2491,Z2491⟩,⟨Z3564,Z6971,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,Z7171,(R u1 Z36 1)⟩,⟨(R u114 Z909 114),(R Z4859 u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1937,(R (R Z5284 u107 107) u127 127),Z1937,Z1937⟩,⟨(R u62 Z2781 62),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4140 u20 20) u84 84),Z7379,(R u7 Z312 7)⟩,⟨(R u71 Z1165 71),Z4956,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),(R Z5390 u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2948 57),Z6743,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z472,Z4450,Z7639,Z472⟩,⟨(R Z1392 u92 92),(R (R Z5071 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5499 u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩,⟨⟨Z653,(R Z4743 u109 109),Z7828,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2590 114),(R Z5723 u107 107),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3647,Z7009,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z87,Z3974,Z7225,Z87⟩,⟨Z969,Z4884,Z969,Z969⟩,⟨Z1965,(R (R Z5309 u117 117) u127 127),Z1965,Z1965⟩,⟨Z2838,(R Z5835 u109 109),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4178 u20 20) u84 84),(R Z7458 u80 80),(R u71 Z330 71)⟩,⟨Z1222,(R Z4990 u127 127),Z1222,Z1222⟩,⟨(R Z2161 u46 46),(R Z5413 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3029 57),Z6774,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z490,Z4562,Z7708,Z490⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5092 u20 20) u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z5608 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z6893,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4764 u20 20) u84 84) u117 117),Z7850,(R Z703 u94 94)⟩,⟨(R u36 Z1773 36),Z5197,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2625,(R Z5746 u127 127),Z2625,Z2625⟩,⟨Z3710,Z7030,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4033 u117 117),Z7264,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,(R (R Z4910 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1996 7),(R Z5343 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z5866,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),Z4271,(R Z7485 u80 80),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5028 u107 107) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z5457,Z2204,Z2204⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6811,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4623 u109 109),Z7777,(R Z545 u107 107)⟩,⟨(R Z1579 u29 29),(R (R Z5124 u20 20) u84 84),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5627 u109 109),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3500,Z6924,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z748 71),Z4788,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1827 36),Z5219,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2655,(R Z5765 u109 109),Z2655,Z2655⟩,⟨Z3758,(R Z7071 u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,Z7151,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4829 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5267 u127 127),Z1893,Z1893⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z5794 u107 107) u109 109),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z292,(R Z4119 u127 127),(R Z7293 u80 80),Z292⟩,⟨(R u7 Z1135 7),Z4939,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2049 36),Z5377,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2926 u128 128),Z6715,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z440,Z4343,Z7616,Z440⟩,⟨Z1358,(R Z5055 u127 127),Z1358,Z1358⟩,⟨Z2255,(R (R Z5480 u107 107) u127 127),Z2255,Z2255⟩,⟨Z3322,Z6859,Z3322,Z3322⟩⟩,⟨⟨(R Z594 u80 80),(R Z4714 u117 117),Z7811,(R Z594 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5709 u109 109),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3583,Z6977,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7193 u80 80),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4864 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1950 u46 46),(R Z5289 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z5818 u109 109),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4151 u20 20) u84 84),Z7396,(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z4962 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z5395 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z6751,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z478,(R Z4467 u127 127),Z7671,Z478⟩,⟨(R u28 Z1400 28),(R (R Z5077 u20 20) u84 84),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2294 u100 100),(R (R Z5505 u117 117) u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3384,Z6879,Z3384,Z3384⟩⟩,⟨⟨Z663,Z4749,Z7832,Z663⟩,⟨Z1712,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1712,Z1712⟩,⟨(R u114 Z2602 114),(R (R Z5728 u109 109) u117 117),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3656,Z7015,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3983,Z7239,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4888 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1974,Z5314,Z1974,Z1974⟩,⟨Z2843,Z5844,Z2843,Z2843⟩⟩,⟨⟨Z334,(R (R Z4182 u20 20) u84 84),(R Z7465 u80 80),Z334⟩,⟨(R Z1229 u84 84),(R Z5013 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2167,(R Z5417 u127 127),Z2167,Z2167⟩,⟨(R u57 Z3033 57),(R Z6786 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z503,Z4582,Z7719,Z503⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5097 u20 20) u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2402,(R Z5613 u117 117),Z2402,Z2402⟩,⟨Z3451,Z6897,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z4771,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),Z5203,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2637,Z5750,Z2637,Z2637⟩,⟨Z3716,Z7042,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4046 u127 127),Z7268,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z4914 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2012 71),(R Z5348 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,(R (R Z5870 u117 117) u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z370 71),(R Z4279 u107 107),Z7548,(R u71 Z370 71)⟩,⟨Z1288,(R Z5033 u109 109),Z1288,Z1288⟩,⟨Z2213,Z5462,Z2213,Z2213⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6816,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R Z4642 u109 109),Z7781,Z551⟩,⟨Z1584,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1584,Z1584⟩,⟨Z2454,(R (R Z5631 u109 109) u127 127),Z2454,Z2454⟩,⟨Z3506,Z6928,Z3506,Z3506⟩⟩,⟨⟨Z770,Z4792,Z770,Z770⟩,⟨(R u36 Z1831 36),Z5237,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2659,(R Z5770 u117 117),Z2659,Z2659⟩,⟨Z3763,(R Z7077 u80 80),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39273 ok39273)
