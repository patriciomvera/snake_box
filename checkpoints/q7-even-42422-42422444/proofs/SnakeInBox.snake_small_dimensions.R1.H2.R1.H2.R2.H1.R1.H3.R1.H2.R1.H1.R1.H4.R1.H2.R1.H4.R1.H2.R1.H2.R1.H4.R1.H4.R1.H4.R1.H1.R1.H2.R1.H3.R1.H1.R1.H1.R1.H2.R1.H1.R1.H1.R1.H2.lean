import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s18417 : Store4 := (node (node (node (node (node (lf 1204357) (lf 12819284142) (lf 958547) (lf 123157516910646)) (node (lf 117110136283269) (lf 14966972619) (lf 3440925) (lf 9150666041026793046100)) (node (lf 125905424130211) (lf 136904298930391) (lf 3383707) (lf 138003205652568)) (node (lf 8707709976289488437388) (lf 1099004218327990436) (lf 9150539916047970631720) (lf 792724804888559652))) (node (node (lf 13221798021) (lf 14295802051) (lf 958549) (lf 125358016593996)) (node (lf 729121) (lf 5839167571) (lf 3408215) (lf 137998105640972)) (node (lf 8412526037914533249156) (lf 6510321693) (lf 100066027552796) (lf 792723703497883684)) (node (lf 97318390276241) (lf 57731273498665) (lf 8412535047308448284716) (lf 972874283515314224))) (node (node (lf 1695889) (lf 15503843527) (lf 8121147497) (lf 126458870415456)) (node (lf 8117288054694580748428) (lf 117112149942421) (lf 3457381) (lf 16845684886)) (node (lf 7046766629) (lf 123710025162911) (lf 9150503880653881835548) (lf 7969849200743446724620)) (node (lf 105015642742935) (lf 7584194637) (lf 8412670155297269645356) (lf 999917871512141912))) (node (node (lf 14161191059) (lf 1663051) (lf 2105565) (lf 8486529206778466173004)) (node (lf 123156108132508) (lf 999917878962077846) (lf 3391859) (lf 16845947046)) (node (lf 11678343330) (lf 15504023779) (lf 98967321215016) (lf 104463671820350)) (node (lf 4228276251) (lf 132507192058063) (lf 136351522422836) (lf 4228276251)))) (node (node (node (lf 1597587) (lf 13624713411) (lf 811091) (lf 136351656640566)) (node (lf 954862087049461892) (lf 16040845519) (lf 3457325) (lf 9150593984532266614870)) (node (lf 99517413531813) (lf 16711950553) (lf 3506559) (lf 738667313829806092)) (node (lf 16040468655) (lf 13208400242012188368994) (lf 8486529186987256873000) (lf 8781442902787499622436))) (node (node (lf 92368641532036) (lf 125908377182403) (lf 2007253) (lf 117661971955796)) (node (lf 10470252690) (lf 14295916739) (lf 3440987) (lf 16845947016)) (node (lf 127004935774371) (lf 15101305045) (lf 116558702215196) (lf 96766150901808)) (node (lf 1080961229026328744) (lf 66528037642341) (lf 117659287601196) (lf 8191237178713918963774))) (node (node (lf 113261375897744) (lf 1035945575865442498) (lf 17181909236) (lf 131956697071716)) (node (lf 8117414157133615890572) (lf 9002984002601856041108) (lf 3424615) (lf 138002266505290)) (node (lf 97318121808009) (lf 123160269275294) (lf 8855392004271011168284) (lf 7010456383720266088468)) (node (lf 12282282134) (lf 7315497005) (lf 9150611975841031946284) (lf 12282282134))) (node (node (lf 945840594210685075) (lf 13826097355) (lf 1941693) (lf 9150621000632472748108)) (node (lf 11208532131) (lf 66526426882133) (lf 3424633) (lf 138004682555502)) (node (lf 33538124898341) (lf 15504007331) (lf 116559507521576) (lf 7010483408616565243930)) (node (lf 1548349) (lf 131957436039342) (lf 8265096207105371308084) (lf 1548349)))) (node (node (node (lf 10000343173) (lf 14161600707) (lf 2056437) (lf 8412670160794827784246)) (node (lf 118209782210711) (lf 1974477) (lf 3522875) (lf 9150612004428334268512)) (node (lf 125906229469349) (lf 1558297154291384346) (lf 92369446043676) (lf 855765302188163092)) (node (lf 12819226791) (lf 131407143297191) (lf 9150620980841263448104) (lf 8781442906086034505770))) (node (node (lf 112711552966797) (lf 14295801989) (lf 8121147479) (lf 131955623329876)) (node (lf 18143888236557) (lf 963886882651390098) (lf 3408225) (lf 16845439080)) (node (lf 127005875298467) (lf 14832803997) (lf 126454307012636) (lf 7010456379322219577356)) (node (lf 3557187605) (lf 7449698347) (lf 131952938975276) (lf 999907981678854206))) (node (node (lf 1187981) (lf 1777863) (lf 892989) (lf 136355548954736)) (node (lf 10671579287) (lf 12618104422856315822162) (lf 3441003) (lf 1130496975293464602)) (node (lf 92919873962120) (lf 1585320401457348696) (lf 9150611967044938924060) (lf 7969849205141493235732)) (node (lf 450601) (lf 15906676941) (lf 100067638165556) (lf 450601))) (node (node (lf 5704687637) (lf 12249124504285601153092) (lf 210014640652350) (lf 9150548947436481200212)) (node (lf 15235080355) (lf 8120901719) (lf 3375485) (lf 138000521297968)) (node (lf 90673421238059478307651620) (lf 107598678076773038304280644) (lf 126455112319016) (lf 972886381498662938)) (node (lf 4094074925) (lf 1657386792662171752) (lf 9150539922645040398388) (lf 4094074925)))) (node (node (node (lf 11074117765) (lf 8338874188302428700867) (lf 1859795) (lf 9150620988537844842550)) (node (lf 117659959279767) (lf 1843345) (lf 3391829) (lf 8855473108646722584676)) (node (lf 125906229436549) (lf 761933) (lf 7822194192156302082076) (lf 122055858126942)) (node (lf 62125695672361) (lf 130857387475110) (lf 7822230229749414133804) (lf 8781650071668893925418))) (node (node (lf 918828892453732493) (lf 8412670172895966150788) (lf 974903) (lf 126458199326806)) (node (lf 85837127663781805736280084) (lf 102762974726248130400518164) (lf 3539297) (lf 1130493676355878932)) (node (lf 1035927981531660455) (lf 794719) (lf 8265060165114212745244) (lf 738667311682322444)) (node (lf 134153036538004) (lf 893029) (lf 8412634126500250615852) (lf 1071961172301643838))) (node (node (lf 1319057) (lf 1613961) (lf 2056429) (lf 8855392030659290234956)) (node (lf 14966841503) (lf 122609976533143) (lf 3441009) (lf 855771897982861344)) (node (lf 368683) (lf 1859683) (lf 94569274638376) (lf 999887088273571872)) (node (lf 8120606761) (lf 7584211047) (lf 123157382692916) (lf 8120606761))) (node (node (lf 117110136283283) (lf 1695943) (lf 17249018081) (lf 9150593983432754987092)) (node (lf 55528894308389) (lf 8120967257) (lf 3473789) (lf 1071961172771455038)) (node (lf 8707709976289488486564) (lf 130307497681093) (lf 9150503887250951602216) (lf 792721502327144480)) (node (lf 12685058205) (lf 17248952559) (lf 8855473082258443518004) (lf 12685058205))))) (node (node (node (node (lf 1335429) (lf 12819284126) (lf 974947) (lf 125356540198966)) (node (lf 810733704834072708) (lf 16040714443) (lf 3490077) (lf 8412724221582542372950)) (node (lf 99517413499043) (lf 16711885015) (lf 3408255) (lf 138003608305758)) (node (lf 11879702699) (lf 9003074083391570215076) (lf 8855401018067335692328) (lf 91270471811108))) (node (node (lf 7231862348606289805445) (lf 15369543875) (lf 958517) (lf 126457528238156)) (node (lf 237595) (lf 696403) (lf 3424599) (lf 16845553800)) (node (lf 8412526040113556504708) (lf 6241820749) (lf 7527091322972686172188) (lf 96768164429872)) (node (lf 132503030833321) (lf 66528037642343) (lf 8855256905078282829868) (lf 999895881279586352))) (node (node (lf 1433759) (lf 15503909063) (lf 8121032793) (lf 131956428636256)) (node (lf 8117414157133615939732) (lf 119311307415701) (lf 3506533) (lf 138000119021610)) (node (lf 7046832169) (lf 123160269340878) (lf 8265096193911231774748) (lf 8191327223218675843084)) (node (lf 104465886920854) (lf 7584194605) (lf 9150539918246993887276) (lf 8781650096957661364312))) (node (node (lf 10403111059) (lf 630859) (lf 2105533) (lf 8855464088253328293964)) (node (lf 1008894837821505680) (lf 999917328870719638) (lf 3473779) (lf 138002266636362)) (node (lf 26941055131685) (lf 15369789635) (lf 100066832859176) (lf 1071961174986047550)) (node (lf 4228210715) (lf 132507192058031) (lf 8265060178308352278580) (lf 4228210715)))) (node (node (node (lf 1597603) (lf 14161584323) (lf 811059) (lf 8265060179407863906358)) (node (lf 954862087519248516) (lf 1843407) (lf 3522861) (lf 8855464093750886432854)) (node (lf 95119098552453) (lf 1117015867454570708) (lf 1409068) (lf 765688911594078220)) (node (lf 11745452199) (lf 1612353544764842082) (lf 8855464068462118993960) (lf 8191210142822503530532))) (node (node (lf 1155085) (lf 14295867589) (lf 2007221) (lf 123159530176596)) (node (lf 10604470418) (lf 14295916691) (lf 3473755) (lf 138002266390602)) (node (lf 100617059377319) (lf 15101305037) (lf 117658213859356) (lf 1071961174046523454)) (node (lf 1080961229026328720) (lf 62129454227497) (lf 123156845821996) (lf 8781532989073698357310))) (node (node (lf 9731940489) (lf 1630405) (lf 16712106200) (lf 136354743648356)) (node (lf 10805829787) (lf 9003002017000365523092) (lf 3457383) (lf 16845553768)) (node (lf 792726454291169416) (lf 1008928926440472734) (lf 9150539909450900865052) (lf 7969687075554907602964)) (node (lf 104465886920854) (lf 16175177957) (lf 8855473077860397006892) (lf 104465886920854))) (node (node (lf 1220629) (lf 13691871426) (lf 1810621) (lf 9150666036628746534988)) (node (lf 11476967587) (lf 5973401685) (lf 3449251) (lf 855777395541000234)) (node (lf 24741897609229) (lf 1035953273856082082) (lf 117659019165736) (lf 7969714100451206758426)) (node (lf 499765) (lf 1080995317645164718) (lf 8412670159695316156468) (lf 499765)))) (node (node (node (lf 11074084997) (lf 15235342531) (lf 2007251) (lf 9150539923744552026166)) (node (lf 100066162565266) (lf 16175079629) (lf 3547567) (lf 8855473106447699329120)) (node (lf 125905424130181) (lf 1810525) (lf 9150341751067296202780) (lf 87970997665824)) (node (lf 16040452263) (lf 130857387704518) (lf 9150666016837537234984) (lf 891817191233011754))) (node (node (lf 774704907479523460) (lf 15369543813) (lf 8121147447) (lf 136353669906516)) (node (lf 15944730714125) (lf 102762974726248130400632900) (lf 3440993) (lf 138004682309742)) (node (lf 127005875364007) (lf 14832738461) (lf 131951865233436) (lf 7969687071156861091852)) (node (lf 93091568025196665124454420) (lf 1630363545496207434) (lf 136350985551916) (lf 1071965575716913214))) (node (node (lf 10805715081) (lf 1630345) (lf 761917) (lf 8265096220299510841420)) (node (lf 12819095707) (lf 119311441748119) (lf 3457387) (lf 138001998102554)) (node (lf 96768366002312) (lf 12986944728738600517664) (lf 9150620974244193681436) (lf 972858890352525332)) (node (lf 8120623145) (lf 15906676909) (lf 112162266251316) (lf 8120623145))) (node (node (lf 46732801187861) (lf 13758931085) (lf 210014640521278) (lf 8412724220483030745172)) (node (lf 1017906985415508131) (lf 66526963769429) (lf 3391869) (lf 138001998397502)) (node (lf 90673421238057828838834188) (lf 107598678076773038304280612) (lf 131952670539816) (lf 8191327230915257237530)) (node (lf 4094074909) (lf 13577312605488510992432) (lf 8265105214304626065460) (lf 4094074909)))) (node (node (node (lf 13221601413) (lf 1613893) (lf 137455329886418) (lf 9150666024534118629430)) (node (lf 963870386419851410) (lf 1974417) (lf 3424597) (lf 9150621013826612281444)) (node (lf 6641602578041397330052) (lf 761885) (lf 8412490002516081475612) (lf 10067443816)) (node (lf 97318524526761) (lf 1071983720075411622) (lf 8486313016404165951532) (lf 855780693203468336))) (node (node (lf 918828892453707908) (lf 14430036163) (lf 7986798679) (lf 131955757547606)) (node (lf 85837127663781805736230924) (lf 121510599237843) (lf 3375461) (lf 137999045279770)) (node (lf 1035927981531652258) (lf 6510338135) (lf 8412634117704157593628) (lf 765688909446594572)) (node (lf 134152566636692) (lf 893005) (lf 8855355984270085161004) (lf 1071964470836527172))) (node (node (lf 1450129) (lf 14564237449) (lf 2056413) (lf 9150539935839179931724)) (node (lf 1318945) (lf 999917878962176198) (lf 3457393) (lf 999887086058979360)) (node (lf 95669055742114) (lf 6913040483) (lf 7527046293573482151976) (lf 118758397100120)) (node (lf 991285) (lf 925807) (lf 125356405981236) (lf 991285))) (node (node (lf 99516339626117) (lf 1827023) (lf 17248952545) (lf 9150611997831264501844)) (node (lf 55528894341157) (lf 123709622509781) (lf 3506557) (lf 1130534361105285182)) (node (lf 8707655931444491223180) (lf 125909316706469) (lf 7896161319033439420456) (lf 8781505950983259668512)) (node (lf 12684992669) (lf 16175194289) (lf 112162400469046) (lf 12684992669))))) (node (node (node (node (lf 1597573) (lf 12819218590) (lf 974931) (lf 126456051843126)) (node (lf 954848892909928580) (lf 14966972615) (lf 3522845) (lf 8486511197877514797142)) (node (lf 125905692565667) (lf 15101272277) (lf 3441023) (lf 1071978764957499486)) (node (lf 11879702695) (lf 1099008066820014244) (lf 9150548923247225389096) (lf 765702103586127908))) (node (node (lf 11342520453) (lf 117111747289283) (lf 2040053) (lf 131955086458956)) (node (lf 86871888846994) (lf 712787) (lf 3490135) (lf 138000118906922)) (node (lf 8412526040113757855876) (lf 6241820701) (lf 8264961085922410414108) (lf 11141185640)) (node (lf 132503030800529) (lf 62129454243881) (lf 112161729380396) (lf 1071953475720249392))) (node (node (lf 1695903) (lf 127008023044291) (lf 13872496543863466164312) (lf 136354475212896)) (node (lf 8117414157133615939724) (lf 9003002018649834406084) (lf 3359079) (lf 138000521674800)) (node (lf 97318121824421) (lf 1008928926440472734) (lf 8412670146501176623132) (lf 855766402505097236)) (node (lf 12752183462) (lf 7315693645) (lf 9150593961442522431532) (lf 1071975465952804952))) (node (node (lf 14161207443) (lf 113813212455107) (lf 2007229) (lf 9150611993433217990732)) (node (lf 123156108132496) (lf 1777753) (lf 3375481) (lf 138003608813662)) (node (lf 33538393350187) (lf 15369789603) (lf 7822239234749645635624) (lf 999917874599149656)) (node (lf 1414164371881738282) (lf 131957436235982) (lf 8855355988668131672116) (lf 1414164371881738282)))) (node (node (node (lf 106663500726404) (lf 15235326147) (lf 679987) (lf 7896161326730020814902)) (node (lf 100615985488019) (lf 1974479) (lf 3424565) (lf 9150621006130030886998)) (node (lf 125905692598437) (lf 6375956507) (lf 1490998) (lf 792710509358350348)) (node (lf 12819226795) (lf 131407143526567) (lf 9150611973642008690728) (lf 96768164167728))) (node (node (lf 42334217805837) (lf 15369609413) (lf 991351) (lf 125358553464916)) (node (lf 1286173) (lf 14430134467) (lf 3539291) (lf 138003205914712)) (node (lf 127005338443943) (lf 15101304989) (lf 123155772080156) (lf 7010429357724455305228)) (node (lf 1080961228892078224) (lf 66527500738601) (lf 125355869110316) (lf 909835989131280446))) (node (node (lf 10805715085) (lf 14564253893) (lf 140754200461528) (lf 131956831289446)) (node (lf 10805829783) (lf 9003002018649834291348) (lf 3359083) (lf 138004682424430)) (node (lf 96768366002340) (lf 122609909481630) (lf 8412724189696705167388) (lf 7010483405318030360596)) (node (lf 450613) (lf 16175177933) (lf 9150620983040286703660) (lf 450613))) (node (node (lf 3557007381) (lf 13826089154) (lf 9445858999802391134396) (lf 8265105231896812109908)) (node (lf 15235063971) (lf 66526963769431) (lf 3473785) (lf 1130507971483648042)) (node (lf 33538393350181) (lf 1876069) (lf 123156577386536) (lf 792718203792261146)) (node (lf 499757) (lf 131407076245678) (lf 8486457135990288580660) (lf 499757)))) (node (node (node (lf 13221568645) (lf 14161633475) (lf 2056419) (lf 9150548930943806783542)) (node (lf 117658348609682) (lf 15101173905) (lf 3375437) (lf 9150621011627589025888)) (node (lf 99517413499013) (lf 794717) (lf 6641602571436743295004) (lf 104463672082494)) (node (lf 16040583343) (lf 130857387704486) (lf 98967589650476) (lf 8781505956480817807402))) (node (node (lf 918820095555379332) (lf 125908377247941) (lf 974951) (lf 123159664394326)) (node (lf 18143888187405) (lf 102762974726248130400632852) (lf 3490145) (lf 137998776762380)) (node (lf 819750800968704162) (lf 1826911) (lf 136349911810076) (lf 7010483400919983849484)) (node (lf 103915996881045) (lf 1630363545496207402) (lf 7822338316140471222316) (lf 8781623061066245931070))) (node (node (lf 11879456905) (lf 14564253833) (lf 1711431637323710524) (lf 8412670172889455689804)) (node (lf 12819095703) (lf 122609976631447) (lf 3375473) (lf 1130514567479771162)) (node (lf 96768365985928) (lf 1585320401323098144) (lf 9150666010240467468316) (lf 972862191974416410)) (node (lf 991287) (lf 15906480301) (lf 116560312827956) (lf 991287))) (node (node (lf 99516339626131) (lf 8707854107422429315212) (lf 210014103650366) (lf 8486511196778003169364)) (node (lf 1351717) (lf 6510288981) (lf 3416479) (lf 1130514569895690302)) (node (lf 90673421238059478307602444) (lf 107598678076771388835266596) (lf 136350717116456) (lf 6272631663363885400096)) (node (lf 4094009373) (lf 1657386792527921200) (lf 9150548929844295155764) (lf 4094009373)))) (node (node (node (lf 11074183301) (lf 55531042086981) (lf 991349) (lf 116561923440716)) (node (lf 270357) (lf 1080987069697327248) (lf 3490133) (lf 9150666049822886068324)) (node (lf 8412526040113757855906) (lf 6510321749) (lf 9150359765465805717532) (lf 855771899257929760)) (node (lf 132503030849709) (lf 62129454243941) (lf 8855247897879028072492) (lf 8781532981377116962864))) (node (node (lf 1302673) (lf 15503777987) (lf 7986667575) (lf 136353804124246)) (node (lf 88521223348365) (lf 119311307530437) (lf 3391845) (lf 137999447932960)) (node (lf 1384489) (lf 778327) (lf 8486421093999130017820) (lf 792710507210866700)) (node (lf 1098981675319459988) (lf 892973) (lf 9150503889449974857772) (lf 999917877820375128))) (node (node (lf 10134659219) (lf 1777801) (lf 2056381) (lf 8412724216084984234060)) (node (lf 6509830173) (lf 999917878962176150) (lf 3482023) (lf 1130496975964553252)) (node (lf 11678351531) (lf 827491) (lf 8855211866882985787432) (lf 972881983183716414)) (node (lf 991273) (lf 7584211047) (lf 126455917625396) (lf 991273))) (node (node (lf 117108525670533) (lf 1958095) (lf 141303889133792) (lf 8855473099850629562452)) (node (lf 95119098552483) (lf 14564384981) (lf 3539325) (lf 138004682817646)) (node (lf 8707709976289488486540) (lf 1099008066820260036) (lf 8265096200508301541416) (lf 8191327234213792120864)) (node (lf 1564735) (lf 1153054011731837104) (lf 116560447045686) (lf 1564735))))) (node (node (node (node (lf 1335443) (lf 13356277955) (lf 974899) (lf 131953610063926)) (node (lf 954862087519248530) (lf 16040714439) (lf 3391789) (lf 8855446079352376918102)) (node (lf 125906229436579) (lf 16711885013) (lf 3473791) (lf 138004682096744)) (node (lf 12819243183) (lf 13208400242012188368994) (lf 9150593959243499175976) (lf 792723701350400036))) (node (node (lf 11342585993) (lf 125907840311491) (lf 2007269) (lf 136353133035596)) (node (lf 10604478619) (lf 14430150867) (lf 3359067) (lf 138000521560112)) (node (lf 100616656707747) (lf 6241755165) (lf 112160655638556) (lf 792727002032767018)) (node (lf 797232803100295312) (lf 66527500754985) (lf 116559775957036) (lf 891820491110121534))) (node (node (lf 1695919) (lf 127008023109831) (lf 140754200461528) (lf 126459138850916)) (node (lf 8117414155484147122316) (lf 9003002018649834406036) (lf 3408231) (lf 16845947030)) (node (lf 92919941079177) (lf 123160269340830) (lf 8486457122796149047324) (lf 999881590581215252)) (node (lf 12752183446) (lf 7315693613) (lf 8855464070661142249516) (lf 12752183446))) (node (node (lf 14161240211) (lf 113263389532354) (lf 1941725) (lf 8855473095452583051340)) (node (lf 123156108116112) (lf 53332287348821) (lf 3408249) (lf 16845684840)) (node (lf 26941055131661) (lf 15504007363) (lf 112161460944936) (lf 118757322981464)) (node (lf 1414164371881738266) (lf 131957436235950) (lf 7896161325630509187124) (lf 1414164371881738266)))) (node (node (node (lf 9463472261) (lf 13624729795) (lf 13651122103079349665842) (lf 8265096208204882935862)) (node (lf 118209782145171) (lf 1843405) (lf 3359035) (lf 9150666042126304673878)) (node (lf 99517145063557) (lf 1558297154291384394) (lf 2031736) (lf 82473305309204)) (node (lf 16040452267) (lf 127008828350631) (lf 8855473075661373751336) (lf 792726999885283370))) (node (node (lf 95118293049477) (lf 15369674949) (lf 8121147495) (lf 126458065109076)) (node (lf 18143888236565) (lf 14430134419) (lf 3375457) (lf 138003608567902)) (node (lf 127005875314855) (lf 14832804045) (lf 125354795368476) (lf 7969660049559096819724)) (node (lf 450611) (lf 66528037642281) (lf 126455380754476) (lf 972886383914582078))) (node (node (lf 11879456909) (lf 13356277897) (lf 893021) (lf 136354877866086)) (node (lf 12819112095) (lf 12618104422856315822162) (lf 3391851) (lf 137999850618906)) (node (lf 792726454291169416) (lf 1843297) (lf 9150593952646429409308) (lf 7969714097152671875092)) (node (lf 8120623157) (lf 16175177901) (lf 9150666019036560490540) (lf 8120623157))) (node (node (lf 5704491029) (lf 42336231399437) (lf 210014640652382) (lf 8855401042256591503444)) (node (lf 11476983971) (lf 6510288983) (lf 3506553) (lf 138001998233642)) (node (lf 26941055082509) (lf 57731139018789) (lf 125355600674856) (lf 7969849208440028119066)) (node (lf 499741) (lf 62129856913457) (lf 8855392017465150701620) (lf 499741)))) (node (node (node (lf 10000375941) (lf 15235375299) (lf 2056403) (lf 9150611981338590085174)) (node (lf 117659959222418) (lf 1974497) (lf 3375445) (lf 9150666047623862812768)) (node (lf 125906229502117) (lf 761941) (lf 94568469331996) (lf 118757323243608)) (node (lf 1450033) (lf 127008761233574) (lf 7527082324569524437036) (lf 8191327239711350259754))) (node (node (lf 918828891648401540) (lf 125908377182341) (lf 974935) (lf 125358687682646)) (node (lf 33537319477269) (lf 102762974726246480931749908) (lf 3514795) (lf 720652914045222924)) (node (lf 1035923583082487970) (lf 6510338135) (lf 7822338307344378200092) (lf 7969714092754625363980)) (node (lf 134153036538020) (lf 925805) (lf 8265060173910305767468) (lf 8781650082664010203198))) (node (node (lf 1187977) (lf 1777861) (lf 2105595) (lf 8486457149184428113996)) (node (lf 14966579351) (lf 118211661586583) (lf 3408241) (lf 1130534358689366042)) (node (lf 1400875) (lf 9445746397716005191840) (lf 6715389554328785485864) (lf 855771900197453856)) (node (lf 434217) (lf 1957999) (lf 117659824472116) (lf 434217))) (node (node (lf 117108525670547) (lf 1695947) (lf 17249018097) (lf 8855446078252865290324)) (node (lf 55528357437477) (lf 8120901717) (lf 3441021) (lf 999903578733396030)) (node (lf 6936768500368374268044) (lf 107598678076773038304034852) (lf 8855355982071061905448) (lf 765699904562872352)) (node (lf 12685058221) (lf 16175194349) (lf 9150593965840568942644) (lf 12685058221)))) (node (node (node (lf 13221666949) (lf 13758931139) (lf 958565) (lf 123158993305676)) (node (lf 729109) (lf 1728595) (lf 3359063) (lf 9150666050922397696102)) (node (lf 8412490009117514285188) (lf 6510321741) (lf 98966515908636) (lf 765702105733611556)) (node (lf 132503030849705) (lf 66527500755045) (lf 100067101294636) (lf 8781560002974881234992))) (node (node (lf 1433745) (lf 14430101703) (lf 2039929) (lf 125359358771296)) (node (lf 6936696433977169445004) (lf 119311307530389) (lf 3424613) (lf 137999716368420)) (node (lf 3288670245) (lf 123710025162959) (lf 8855355975473992138780) (lf 8781442889593360089100)) (node (lf 4228309043) (lf 7584194661) (lf 8265096202707324796972) (lf 8191327257303536304202))) (node (node (lf 10403094675) (lf 118760544960648) (lf 2105581) (lf 9150593979034708475980)) (node (lf 88521290514576) (lf 972895731106496662) (lf 3359091) (lf 138000119152682)) (node (lf 11544125602) (lf 843875) (lf 9150359772062875484200) (lf 999903580947988542)) (node (lf 4228358195) (lf 909415) (lf 131953475846196) (lf 4228358195))) (node (node (lf 117110136348821) (lf 13893198023) (lf 3482023) (lf 9150621005030519259220)) (node (lf 99517145063587) (lf 15101272279) (lf 3359103) (lf 134704670769240)) (node (lf 8707709974640019669132) (lf 1099008066820260004) (lf 8855392010868080934952) (lf 972865487422292000)) (node (lf 516151) (lf 974965) (lf 117659958689846) (lf 516151))))))
set_option maxRecDepth 524288 in
private def p18417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6aa108c2130422106a364c1f9036d123624681b28d8f035402446c381ae024a360c00100511afe0db808a8d770bf4153880a8137017404d450181aa1aea27ec7eb023d13ee03a80ff001913e63f5812282f709e4124417782f611a40bb44f58fde0dd2279c0070372048a275c0510d7d1376106820b0835132623b87e480a7014c2854309884a0c221bac41f06e906ce21181b28573108415c42b788420ada15ac42105690ace21082b286ef107c1bb4371883e0dc21b9c41f06e5111e2128446897f13ac26444a389d6128a25bc4eb097d124e27a84f2890f13d4243449189261242245c493091512162498484896b12dc25a44a5896e129224ec4b70939120e25b848289a7137426944cb89ba132a260c4dd0981133628084cc898b1404262445589fa115227bc4fb08a913ce279845489e313c422a44e389f21152225c4f708a9103e271840e8097012c417437f884e0dfa0ddc42b03750b1e21482c686fb109c1be4385884e0e121c0c42707010e0e2138382859b10a416642c988520b22162c42905890b2e21482ca837b10ac0de41b7885606da209c1f908250fbe212844a84c309841f746bb832a20f2060c0cd103d02fe060846b017d111e181844687df0c34100830d030e1aea186c30d0e061b2418686c10e06211c36383ef0d851b4600482388d830c3438186c08d9f004c3f9430d861a211c36786d107de1b4a101c01304051b3e18688470d9e1bd437686e307de1bca367c30d0d9e078c37246ef81d2047a372c253108e1bba371c3b10df51b8612182de8d9f211c42e43ef850e2152186c6cf0dc60fbc18680d70d810fbe371830d0dc20fbc360430d861a1b9242ec1e30d491b3602d827900911b0e36683b10d85216e028803290b3006c01a48558326215242bc01900751bee37486fa8daf09dc136418f831e0582368c6d10dad138627a84e1081d21561c883ec90a703540e24851803a03a408d484f807a069a426c0d3104520a61f084151051212e0c281a69093117422c818102fe060c0b04821838e07240698820908f03bc0c58160908b115427384f509e5210e01e850a90830f5c1cd483f84860b8a224c185089113a627584e8903b129425b8508893313d424c4819825e0712407c437067611ca373c6e704091c0e06888188dcf06540c386bc8dab065410241e7835e07fc0f346bf84e600da27fc50109fe200a09ec197101e1c0c374813d07b61afc2ae46d18da20ec436a413d832e1c0c09e81430dcd1c0e0ca8205032a203c20b804501aa03641f6881d07220b8c2ac85a9067a050c381480f8402203c0cb86bd032a1aee35d81c8907b09f4024483b85120d22407c1970d7a0804097880e907300443ed4831809620c23edc05700511aa6355827f0d51123e280848e89bf103c22a87db09bd20de239883588aa1f6c27f46df8f9e12ea35ec13d0d7a1b7c0c6815d02c203f40a646bd8d7a1ba409e83b104fe1b8a1f7c28507dd20c600780328d97117422d800f0022031a35ec13d0dc1172e1ed85ca8d77035410246b5831a05821f7c2d9069904f609e80eb024a0fbc10081c10d850fbe09e80eb0322117422d83ef0d96080410281c101a6031435a81670d7a1aec05885168d970644362c0cf0409142e008802887df08040e086c4827b142c0c886e908b2115c418882101aa080409e812f07fa1b1436583ef10670f7c326413d827a115c22c83fd07b615ca35fc45908ae0ff209ec0190d8a04f401481430d61142e0c8820501aa142c35f482f801e00a2285c0d50d8a0644417883308ba11640bc81630a1520ce06a86c2906300f4102482f81de0582416c0d3040920ae0c68204905309041c94827904603ae22e845902fa06040c680ea902700f440940eb81d60582412c0cf1047061c10248218322081240fc05d012520760e482008dd31b3410081c10dd1206e0c881c8899f13d42674125831a057208ec11d0006049240cc0630155205e00b8032889303a409a441188ae104422448158322136e074813688ff11fc26d4813807e0812408c42d08e21f463e884448407014c01442018406010c100480f832a0fb40228204901b09f41f6480b885208ac19782c4901303c420d4807884a0c1c2234805864203741a940b9814602e2401c42d08e506e621581b890030364102804706951ffe3f5800c8fdb10e4239448d88aa1fb424644818902126e275849a8ffb109422444a78a02129a24bc2cf092e127e280849e8ff713ac24647f9800e00241b5443d887a0bbc16847f788de0fc427f850109a91fd61a884e909d612ca3f9c055029200a213fc27f041e09b2333c05d010519863308667073a0ea433446678cd60e7c33346618cca198c1d186608fe3107c1bb87ef88aa12fc3f6c4eb09ed1fae076841a8fd30a0413647e780c20ac2226c41905b9039e02e808481c3039c01e80e086130c2422647e5884a11321a3c42b02220e121a1c347008a0d0a13dc27b06911f8e08c810700191f8619981fb08d91f7e199846c8fbb0c6413183bb061e115425387db8a0213c23ecc18f02b9056e077815a8faf139c25ec4f50979122622a848909ba13e2195c32b08d9104e209807b03711f56030806701851f4e145829900911f4627287cf8a0213fa3e6c1f50b611f2e15482ab00191f2618a8337054a0c3a3e3c56b05da15b2222c41d0889) (ReplayFast.packedGroup 6 0xef41db85ce923b0eec1de85bc91a30cec176891d11a1262e0978361072926261dd83bd0b49261e18383ee930b0f741d183f0930719140e78600930308bc4ab490b87a2242a4bfc3d1046a0df23e8c33b05da1f424bec19307d125ee19d880492f303744534977841209aa4bac09305c525ce1e5838492e311dc403496f830a0ff24b6c319062a197a4b5c3150c8925a60f885b292cf0da420d4965867a0ce434445e38632178a30fc3150632187a4b1c37312c31f5c222495f862a18fa296c3150a59257619e868292b7086c165495592aa19124acc36502020dfa4abc3cb1171146e1dc83bd0a35250e1dc89428ba307542e84955864214d24a9c9530a820c7c2a74953864e0c8432f465d8cba0c7c190853a92a3254430f83270a59254618f83210a4d197632e83270a99253e18a860e8feb1fd445d494d834606024a5c3c70925228e45184c281f303ec07c8558927324e428f493f83e624fa49ec325127906ce03581b292930f7c21a846e928f0874431494583e203ec4914943877a16b213bc27704d10ae615c84c292830cec237474988421d22447c421111e13da49fc1f10a2d24f618e852c911f12744474217834a067c0244215842a085a49dc4e309a624ea2a1c3b90a8524ee1af83df076524e60fa8594926f12dc39b4543877a0eec2dc45398c560c8429445378a7224dc29b831f0a8524de19083270ca514e6191831d064a14e2499c317126524d62a583270cb524ce30e83270a51246631989190ba924c60d1810d02f124be1ef85dc925b014401a492b91ca24a63eb88ba8573127415c49278ba2074c2b0486790ce0ae2492c33b114d248e1ae83b912431fbc1b9491f86b20df248ec87106a1246e06e852e9233073c2fe4917855a003248ac3db07e1244e097839891ef07ac47b4911893a130a487c3a31185243620c82da921708b445c4483890602ea3a6c35b073a0efc3a64909821a0e12483c43507ba11ba349c3db07be1a4a33ec3db07be19f22fcc3db07be17e245bc2a3116d2416157841a8d0b0cf43424903855e023c17144ef893a13bc45d481187b620422f8c41d084217c2480c3dd111923fe06580de91fb124c27388ba91f713441b948f989ce111247bc1ef0a3d236e1288398881f0a8420744fb821e13ea279c05d09e521d61ce8874918310d446d473787721cda05cc1ef0171227618b889c916b10a4460482f865220ba443c0cd0129220e1dc888290ef0edc45a4479873a221a184c31d10ed0c0623c8308815302a400480a7008a09b4069830c831711e4180415b8316056a140c28104d1223e038888e91eb0bf416248f3877e0dc2224c14508911dbe14480d906911dae0f7852a8e6f087444140b381661dba057c0af0e6e1daa478c329058d23be04f870e91db0d841c948af8cfe08743344377877e0ddc45783f291d7004407340b9863602e2474c41b09ba23261b4800c8fa310b43e8846e8d5707dc464432d865a07ec23d86aa87cf03a409d43e587ca011c1f3487586b6221c1ee887491cf0bac17782f10cf123961e2837091c70c5c15182b28e6721fc1aa40b58562106a057c0b5015e1cca470c33110a9237e1be88dd88320b2a46dc3dd070d1aae1e7846c84c30984355489b862e226a46cc35d07720dca46bc36106fd235620c82de8fbf10ac3ef48d3865e2152468c42d08dd233e07d83c706ed23361e5837c91970c5441b48c585420aca21ec8c508791f7e0fc87de9193045c0db48c786c20e5a462c49f095d085e10b841a8957134c25548c3885e1112460c2a7083505ee0bd825e917f0c1c40548bd86ba0dc245dc42d0889141618e850491730d841be48b7862a0ce418748b587b20d7c1d948b3844608cc00646d180021b42458c01b007522be25b84d8915b127c16848ab863a10840d781ff0e6122a61ad841f09bd229e43f835286030c043f248a58f9e11c2451c49d05651f2613187c891430ca417d8854913f0d741b9489d85ea226e15182b4911f0a8417582b48ed3138c23f83f08e9b138c26083708e8305641af86f58dea0ed239ac83508e11cc60f6888e8e5b1cb439840b38ea202cc3a0472d8e5a1d3405987348e631cc43b44899893a0ad244bc47f09c51fae3f5844a8e93219c15946ed883a1bb2398c749016a1cc2396c0af01621cb239bc0b30e6d03be0c580ef026d22561de83df1127124c448c5031119223e1de815909e2123c0f2488d886a11c2445c0cf00912226004887b0f960212392c72902861c92443c3bf10f113fe27f84e4910b08ec00646e3865a0bec15386e291070d741ba4881803a022243fc4b509ed21f6010800c90f70d9c20d41ad83f206e20d4c1ad007e06a243cc35b06e521de15082e7056921d61c48873898a12ea282c2a10a0921c625a85088a0b0b9c40782b509361412437c32908d9029619482c4811711dc3fe405f80be0292043c08b0002021a436c3db08e121ae162841906f9134625b84d090d3014401b4867893a13da432c339062a0d4a431c499097a0dc420482b290c308bc42fc2a70591217611782cc90ab0a9c163483d866a200a417c30505891fce11a83828907120c27b47eb89360ad2381c21b06e11bee1b2836300191bd626684f08de704440db46ed908a1112372c07f03791b8e03f82c68237000408d440f8712132c20746d381a2018c0524213830e)) (q (ReplayFast.packedGroup 6 0x29fe1d287a2946328c4104830c94fb228419482fb003e0b124eac9d5118929ee0ff81af03c929e61448a7494ef0f441c247f786620b2a3c6c39d07ba10d43fb4783885606e422e841a8f03259c52e800c8e9f07fc302474b8e96050c0a087808e971e0c09f878c8e5f04bc0a64699865e0b322c7c05906ad163621083250925162e1d489dc8b131cbc3a580b10e9d0e962c483a50b1a164c1ce85908b131a642c7858b074616222c7c39f0752163a34cc3a7075a0ebc34c43a594ee1a741d2869a94ef0e841d5869e94eb06541f4499781421c5a387c30511e109ee04e870e81a3035c13d40c3932e0334061406380c60342044c011011129ce19d8a7181ba14aa1c5c39f071529be02e809694db17ec0e785d294d7090c1cd4a698222299e0db8a6588c61ff2531c24f029d2986088836114bf06dc234837e94bb0d9c122839694b70ea41df8a59883e1bb4201892094af01fc0d645c58b860bd42e245bf85f20bdc2df487b885621ea52ac7cb0589269e23582c68997223426585068dbf240436f847882af0d7426084d302ae0dca3f4c7e9134d294e06e81ef0e65294618f8350949f08bc4664157876a03d40ab8178949b12644624a4b845e22e24e0c391143124fe0fb81b890eb10d443a43b387720eca1dac3b9076924f60fc89c08a7324f429c4939927e24e2524c3d3121122f61dc88bc8fe70f443f940cb87a6032a443c05d110d1bf637e86e904fe0c32444c00b1111252e20f894a948f0d444388472948b10c41788444948707dc520c109036d28fe1be89591165247e0fb846c89030c6c151806f056a120405c41b18896126c15a87490362086c48f84de947b0edc1dd866a89ff13fc45d4041807e01041f44a3b808601141f44a39811e235251bc12f13cf023c0e44995828e07222f1c3150bc508a61b1822906f9260e4c185d88ba3279c4ca85d0904b20941864a35840a0712082c0d90409032e1b2810506fd02ae06580aa94170d9451a48b7855a08620cec17f030206740b0480f944e282a350c1dd0ac707542b144a9895222da0b8c15902e1187618b83190c3904f6353813d0d41197e1eb833508e917d640785f48cb7197c33c831f0cb5197e18e83230cbd28d61e5837e9467118c1fe484f8b4e0c742d5415d83060572068c0d10129069e021884e830f204c0c381a6827b049409e81670d49024e06880630125046e003811a946309b41864a2f83920714507c0d501292746213841b084e24144e847ed88e61fb450745f1884617c250fc1f9143d28b61588061037128ae0fc88d503720b6c06b8075012528a60c88136944f076c0ee8560943f287c3f146c7838a1b1c0e44a2583fe158a0ecc5d703b215aa4d1c9a30ba9288e0e48a2180ca106a50fc075037128761bf836306ca06f4372c075001913ae0fc86e48037006c2754a1b85a6106a50cc193026d285e20282b28c1307fc3044a0d8672283250ac3df0c0927fe50089fe94270cc43e5800d00ee0b1a1a4c76f03860d22508c475111a0ce434a4a0f886a1862506c33d0cd9282e2f081d70ae9282630481d10ae91c960ff85fc8e471c940a18722940f018420d4439885a10e243fc42110fd02fe07280be8387035c0e14a058682280e04882e2934b0cf42eb4927934a249a500c2f705e218a240ec2a3062e20724ffc63305d618f2361c2df0d860b6a4fec1db0ba10ece1ae83b293f7076c2ca49f983b6174a4fbc24305fe097a4fac1db0ba9270e4f281b68c0f0754303481d938613c2237c437103a11ba21cc437087218524f9c835120127c618b83190cb527be23c864e93db0a8c152867082cb0e741ec81648d070bc434149eb83b6176a4f4c41b11930d9c464496786d204a41cb48ad92ce003240ec81d05a1139645684e493cf26542f047d787721f5a42ac2fd10a9279607f810f001924de0978367047a0e5a491c21d05721cda44fc2ad10f505a60ea860282cb0f1c20f8165092613c449184d7099a0fcc0b183b482cb059426b84bd099e227c0b483b49223107c49b47d7888a1f5c44f44a389460b42452c9110e6d135645284d493c70d641ba48fb83a215b20b6c335106d05961ae83f302ca05b447d83b493c30edc1de83b90b8d0ed61ae83b493bf07c42d645cb87be172a4eec7ef117912ae25583b293b70adc48888bc84e3098c1384937926e112a43bc4cd10ed251620f894493b3107c491428585ba0b7c142834893af030c062801701112756150849693a70edc1de85b093a30ab43f149cf83a6167a4e6c1dd0acd10f621e8350938b12744e249cb82220e024e4c2ad0835271e24d89c5937e0ad24e1c4a70621270603d8119037926fe03581b8895312a424d88e2937b0cec48349bb84360e124dcc30307dd11de23b8446936f124c281846e90ff0c7443f835093670d844d949b586c20e024d9c243072526c61e588d6935f090c1cb4653862e194a2dac3bb077a16d2026c0c3018e013401b4653862a0c6432949ad880a1d224d5c42706c2106a2dbc3bb077a16da4d4c113070925a64b485e0934f09fc16d49a583b2073c2b149a383b215a24d0c35f07b20ed24cfc397072604b41f4499d819e030a4cdc36501e5266621984310bfd265e06180c7009a03924cac1db039a182236bc6d704e9264e0e6860091eb0a9c19888f493230a9c47a498f87760ef41db85ba931b) (ReplayFast.packedGroup 6 0x15ca30ac05d10860252309c6e906190b0616087e68c1b19442f9c1db0bbd04960ad8125038916f623183fd00b6212a2a0c33d0be5147e49a83250646150228cc5c90b9e1b7c2e6450f8a1e0bac17b86148a1f183417886128973106c0dc806110f90ae6191821d05722a62256c4ad0cca0f242e444ad878e0f142de446587720ef42e4417788c611a40d1817707f9111e12c815480e701cc23184470a1d0c4606e82f509010b6620f89dc82ef07ec234810d1212032c0bb40b995ce139a039c1db062207dc03982d90bb20be406e80b9090a12e4432431183ee07ec28f42d983f607dc16c809f0a3e027418881f715da0b6616c831188d601ac42a42d983f601b20bbc05102ed033e1a0851880e7117423281f703f601cc06788a10dfa241404140cf91421bf40fd81f70cce0b641728a7d15d501ce16c82e500e611ac231835703f607dc06f80cd019e062c0e385d080e70b640fd81f7066a01cc2ea818b03b618ca039c2e508c62ba4151831701460c44256848503160bdc03980a1017103f607e810b00191d5640d81c68b1f07fc29042d98b1e0bfc47f83410eaa0b640fd80a701461dc23aac1fb11fe0d04053858f05fe1d52576c4810ba923fe0fd858f05fe23fc235846306ae037c066875581461d52575c2a70149163e17f81fb03ee118c57440df8b1e037c1ab4ae98fca2b7a573c499113523fe0fd846b08c6163c47f835695cb01a44644ae38842108c2ea4ae18d2e0bd43404adf8a3e076c29a4add95b60efc4cb4adb8ae6075c2ef4ad987721922559c25714fb092c46a4a1d88c6111a4cbc5db03ae15ba4a3c9eb0c950b3e152833d059d05be1e2894680b301640b74589862e1622244c4350911250621b894082e30ef40b8438b885e0e2a3c6c3bf0f19218604089968cf307dc33c413d80b62aca075c0eb0279200e17e88608dfb0a9c53e4273882a0f941cb828704fe29d4186405180a209ca354c4150726094c1ca86a90dfa211c1d886a48fdb07e450e434990061fb20cec3cf03390a26144834892230f1448848fd883a23f2491c323124513ce00084f292630f4c49847ff803a1ffa56bc07d00ee2322431c31f043a0bcc43143f5832e0fd2523c33b148d2b5610d88e488930ff4224824b073113561ee84d495a704c40794ad188421faa272c4e508892b3e14483e8959b043439349478646251a338c4210ce10b6e12182a705b505be13e816e90df10a44374acb836a021a34fc3db07be1a7a40fc0d50382207a244c35f07be0e220bac1f5005a0c9c2448174831f0da40b04177831e05da564c29706152b1e11688cc89ab13541f84979865e0b12404c2df00ba1b0a270c32112f106460e381c903222022246c1af09c101c6211831d05ea01c45638423063a01c42464ac7881a1faa159c2e7056501b603680710a51221616e82db011e2212562c1ed0a2d219e21088669587000c0038084958301ec03a88c893b70f6c1da49a182b2268248bc21d13b522b6030891690f721ec456492d802e24b255fc00b02bd2af617986ec947f001c000811e86570f3423d832a90df11ec437494d879e042c4a649a9947e256437d88b313512aee0fb81bc95730e1423481bc9533087447249978832046411b81bd08d20e0a473c1b7038e0454047800c8e7b090c489473b880a0c943f5473986ce09141c946898486231a338c32500de1faa336c8e70ce20bdc17c866c82cf0bdc54c416382ce1cf439c81630e7519c6473868911ce0bd433846b7808604da241c6b709051ba653c86e88e27265c389491f8856247a4d0c3b713411a66115869883cb05640d781ff03da079255bc331058e095c3fb42b38542087419182b28cf3045404081bc8a9f153c19283210cf12ad618b83150cf123be230845f10b609d240ec4211039222e1e9810d11ad1e16477871682df0654445416782ce1e3c0b5878682cf05bc0b38784956706241fd81aa956303a443e4809901204da557c38f083521f626e887c81af035c04a41a5834a015c0aa4aad836e06e4555c01d01092aa62e981db0c4d2846238842d14212a9e0f581ed0b292a761e781a315392a9631f82f30c5917160ff860287cf07fc2cf413987ce04e22dfc6c9010a06ea1c5c35b07150f9e1f3815480e718cc29a80730bc116662df85c48a33024416e45158b32146403885148b3301b403785989383035c0e34391850e27041c8800b04911a6e457869a9547008411c4a778ada0374288485d8ac203e42b7427b84f61c4a32bc325064e195a3f0c24b06f91c9e1168a7683630a840d84589854601bc15a40af815e1622390c22f13211c7e194830510b912ae10d8990861f098c1dd84ab061d1c361ea87e08e1704bc0a947098e161c7c38481630e191c7e0b3816b0e411c2e385871f02de1c9a550c3d106f92376197823511ba1fca4b0c9611179153e2a5831d0a9d2a7e190831d0a8914b618d852c809f05fc0278034953b07dc0848178953707d4190849290b3033c0e3427384e621624eec3b913b92a6617c8674952f064c0a9419f833e04ac0a94a9587b20fc21a2c0d90689055e0cb8156952703dc46c4a91885207140e480d5144622d404a417183da05c2431c86311f12a3e00b803a951b0f4c08b88d695170434544c3d306fd2a1e482800c950b05642d7459b82b2166a541c46708d605f2540c33114a9))) (q (q (ReplayFast.packedGroup 6 0x91c1c9404983b6150201ac049015a00d402c8243054e0bf416f829701a1016614b8342806b1c2c024817f015a0aec148829b006a020403c807f125a00a44648059031a0b6c12f849f072214040e4418d8852094415f839308360fec0754059810201e4464822104962bcc3e64035815a0aec14d82910e1601240bf80350a6602b414880490e160aec0bf829b006a19e420c825104ba0e4c02c850104f500d612b824b046200d4163839702621f2a01ac23104ae0da41a288c9031a0b4c3ff803508d62a0c20942c78852106c22d82c685a7208c42680d50ccd0aee056870b009205fc14b8291051a0b4c1fc83f70cca0bf41c682e5085209a4186841b053e0aec48f846d0a8607a4216841d0c3e124c25081dd15e21dc42b6438d85a60e340e24665815a0b4c1f18289051a0a443858049085209a4186866508360aa435486c70f991aa6024870b015a0a3414882d304d20c341f182890cca1aa4363c13115211aa602484290e1602b4146829105a609a418683e30512199420d87cb046214ce29982cc8ccb10a420c836906ce0e343e681cb0592023411888e885a71c2c02482d3026219941288257072610641b387cd0cf314cc1654665815a012438582d3026205fc24f839306ce1ffc3e6853388d606e224fc2d302660a2409886a9047a092c1c787cd05620b3433c81a70cc90b4e1ca839908320da41b387cd05a5098613080ea868b106456b8ab685a7236c12582c8856310a43e5841a85130a3424f41c3949a140a0c7c23d05622aba0c6c18d031d0126056828d15f20a240e1813305a602b414d834513820122144c1c302660b4c056829b0092024406c81c683870b4c57c8289068a070c1a54289815a090c1cc83e30512127a169c0ad051a0b4a209ca3f03790b4e38580ad05360a4457c843f05a60c2c336817f08261b1c3f38391146a14cc215841b0f0620e435645338562001429947e788560b4c056817f0d520e4c20d823d15fe1f9c49f4aff8b7a28b2299c20b0a651b1e20980ad05360e541f186c688271c2c056829b05222be421f82d3061605fc1b4836715f60e3c1c68a351192104c2de81b90dca2ab257dc1c503920354280882311fe28ce2348a32946b000436885338052097a209c1f7022a06f400b819c85a702b41468a35015a090c3858afb071a04c42158af9026614cc20b884315fe0b4c1eb8903083a0a443298413038e2ab40fe81e903ee150c27887cf088211c257fc24305c2024424f4a35815a090c1cc839707c610645018a3495f704cc1218393083214ca444c00511112be614b80ac95eb23fc0e44af18ad60eb431b48ff812a01740dc47ff88320d9c16387cd81022be22dec4690b791c2e0bf8a268d0f1b940d6466588ce11841fe42d788320b5c1cb44fb8ffe0b2a10bc73d09f60f8c33282890092085c57d428986820a22332c73d07c62bb420c812f09f6090c299ca03093d13ee1f082410731127e14d804882ff02b4071c12f0392071406a8823040a1c2c1f18af4815b02b457883a9073e1932056caf1075210fc33286d315e20e7c1d4864d0a662bc41d4863b025e02b407181c50392035404a805d00ca1c3a071c1db09f62bc41d485df148627843e68631054205fa056caf1073e0ea43268af111fe2bc41d4849f0d0e02b40ed80e30bbd1a1e27d853391fe2bc227dcaf109f60ea429944fb89f62bc41d485f2893f0be41788686829f090c097893715da1cf44b38a39121a003456780250312097c010814e859f10c424f82ce95fb0f240ba4af980f20032578c64915f22bc2338c2a10ce12bee013870a95f30ebc2b78af7825e07140e480d5040a208c0ca870b15eb094c4894af382620e5a27dc1f9035a13440db812f09f607140e48a5d141d1b4e097873d038a09f453a40e3926e04bc52181c50392204c36980d501c6081441181950e160534489883104aa2794057c05d015d2bc61d1864695df288c5174aed825e26ba575c12701fe05422a6ca9f064a1532574c4670589276e15689e8933b0bec575494b83ea252a465c1ed1295079e19c88ca8147028c18d81e692f305644ed415787b6055a0f3c4f1091e079a241c02d0905133615f87e4876b12ec26683b491f30a9c4f448f3837206ec08780ff08d61f2c16341a18336068402440c7819a0262055c0ab018d00c60fd80308187018c06148a3824e0032069c0d313390f561ea815690c70ea4229821d02de100c20288a311e51d26191821d10c6100c20288a311c905be0b788f882ff0bdc338403187aa00c40bf415788fe0efc0ab83f2819307a43a440ab81560322112c22512f11b9603d86e495cf04c41ca4ae580ba025254cca2101292a1e1508ad0891b0a842464a7d85ee01bc15c49dd83f600c41ea818090c70f14431491f879e247a46fc3b7152914761ad839d06e10f460f681ef0a39019e1e88235065e237a026c067009921ae11783070fca117c230886a93930d94074837e89a300240d684fb036d0ece26883b28a830ce42a049358c860cdc31d47db875615d20a3c013028e1f6a46ac2df11aa105c4214659883e108433d45498cb2152247fc43f07521992432c30506520b32425c7cb0595210e4e48a86903717fc31e81d30ad51dc619c82d08dd3144429081d30a69199e20c8ae48cb30c5c1938658824303a4377893f024119963248651075a) (ReplayFast.packedGroup 6 0x72c1584365845e0d92158c035008208dc11782b106fb04441424365860a20bc16e82a905560322120c31f106a250211bc1db008201a401a8365074608dc1208a610c5d090614385ec846f0d9401a804105ee09040888a430d920aec1db82368483076c1b283a3048217721b2c069006a01041588111148606ec36486f308d20d1c00f808500ba071c0e48813025606ac22342b180d217ca143c98b025e231c1438a7503890a261dd8624848301040348035025e262c463828714ea20640204237822206ec379806b062e11a44dd886683970e8c2ee419f85ee0be433b411386c22bb2064c11302020032020c035008203240e5819f0e3e08bc182882f05ba0aa40bd81470c2a07220cfc03500d2010406481cb06c208dc22c819f1356218412082b0833f00d403480c90082072c11b83d308b21c7c11789b510a2067a11bca4b0069072e19487210069032603480c9039608da064ca27008201a401a80c908b211a44d5837f033e0a2411e8a2c851304cc476828b07d103261c283af0ad201a401a8041144e235c08c81070cea0dfc1c283af06ca0d841be82230b7a242c5468289143e0c5c458826b131e0324186882501d5032610d810706c2109c4d584b9053e03221c2c03500d201041bf836106fa086c0ee842d0afe0d942c18317067a27521bfc24311da231c145897c848304c40cfc361084e231c1ca8241033d0d9617b82f10af50a2614482570d590a2601a8361084e106c503806504f50106034804103960a2216ec381070a1064574429d837211ac425428980d2010411bc2370ae50a161c08ab904f30d8c1b287cc80cf2a840338191882a1064213819100ba025402180d50c4108de1d18570845322cc1c241cb875e0e9c326403f807e011c14e419f947629d454c81ca808300d4114836100d210fc485819f08b20a74020805711da2b9c121823d04a2092c1c08a270fc60464158861e845309e413e88ec833f0d843f088ed118e09f409983e880d30a5c0344117800208dc29e8229084e0df420c841509f502fe15382fb019d01a601a83cb022e25644d4800100d208bc3e580bf030301dc3fb40bf80d200d41e58117135200044ac87cb045e02fc1a385af0592023412e819f051102fe0348035022e0f2c4d48009130208bc00089590f96071c057837f05ca10b40fe834712120a4449c843f15be2aa40248327082611ca057c2fd050a0b72034c0350796045c034890903460434223406980d200d408b83cb1352000414880af0302018c02e808d053621a405f4181822e00d41e58959135200240348687015e10fc1a1830b0cda01243b240af806a045c1e589a9011e071c0008755055e25641028105140609444424069822e00d41e5806900a324240d18177021a01440c04069888600d41e58117135210fc0708069061602bc1a38111037601740cec2590e2502be034819d006a0f2c08b89a9052202ba236c501146502be21f830b000200ec070800908da02bc56f446d927210fc185853715be2aa41bf821b03b6175423683c90b2911b6037886686ff25cc4ca817a80d300d408b83cb1352023c034834702222acc1bf4069806a0f2c08b89a9011e021c157882100d1104e20e85030a12124c25a85b706720d420cec0350796045c1b0812f0fc2231a08bc0350796104c0ce8a4f06ca08bc1148a270f9a25cc08c8117100611b2058c7430ee602c43be419d806a289c1e5819d0232041c33a8009143e289c01a819d022e046421f82910076104c070849f06160f2c08386750afa14cc27080af80c602ba24fc0350796289c0ce8119020e19d4209849e833b289c01a83cb070a08cc3f68291141614bc55d81f7125a0672297c0350826289c31c83cb070a08cc505837f08db0f2c297846c8c7300d420986388ceb22cc37d837c8c730f2c24f86388ccf023c0c84665826e28644b7463987960e1450588b28afb0bdc17c857c850b0364142462186ca04dc0e2457d8cea0e9c2be4413887e00d41e588b91362289c11187e30b7a0a344c084130616187e33686ad1356019438b44138486104c47689030ede28c21f1c3e302660e522dec24f028e231a2d7c05d0106007429ec38506fe08dc37d453383ba1442297c6fb00ba06e429781c510262bea297ca190b7913861e5846c893f023c236c1c9038e2724514441386c2109c4d5890515620b5e16b81c887ef1fe450343e183b61772056c3230a7900d6056829700690e4610e8866871b0eec131893a868b051c12f431183da16b2167c1ed0b5d063655687f9120900d601a863f062200d40c683450c6e0b3c0ed8a570bb50b3e19d82f90a5e201416784ae868b0d14198885500fe27aa1a2c6bb0c420c7c17c841d0a5e076c2ed8a430b5a0f245294311806a2a9401a863f006a063420e862d03b60c742ed8a430b5a07b418881ad00d60a8c4a187ea862318b4188852e858f088450942bf83fa20f201ac39f006a190416382be85a70f1c54d42c7873e063401a841d05f20b1c31c833b03b617745218a570b5e14c415d83c709c10b1e17c841d0d76188c1e2831f03b6177452b8a530a610afe1cf803502ce0e7c0c68035083a18bc18e83110a62076c2ee8a43035a16bc03583c703da0a8c3f5418d806a063432383a70add0aee0f78ac4848f002c002811e831b0e7c1d6857082ff0c9c32a405987c2)) (q (ReplayFast.packedGroup 6 0x7140e480d50dce03cc4f0842b00b20fc42198441012a2bbc02e8359037603d420e86ed09c610c426083730d1510ce0ae83e887e30fa409781c50392035437380f313c20164548836902ba23fc04a846b000201743ff884b03760b9410d80f50dda1fc4218868a87d303cc3034395825e0724215808f113e27921bec1f903790dc61ac836706d20dc43e6895a84ef1f344f281bc81e72bdc079415d825e07140e480d50daa1cf2079c0f313c2016421f815d04ee143c1be83e710210df602c8999087e143c22284e7099e25e4301427780b2280413b415d81e605740ea837c82bb03cc4f08059083a124c09a84d705fe0a3c0ae437d862e17f21bbc159109d0a2e18b894e84ef10cc22284ed08fe2452132c2a50c510576121815d13ee0a2c1f883e907ae20240c081ba82bb090c368828b07d21b0a09ac41d0926139c02c81d506fa22ea079ca5701e504a6132899e81e704d4079882f10ca106415582a9010200344f282c881e7065c1b480ff025205740794197846208843e687cb0e1d04d64f0842b00b2107409a812f04ee07140e482fd01aa23fc3738a99012a11ac20c807903760b2c07a821b0456096c12681531226065c1eb837707e6197444b413580b204d44f08385133214b437642db9192009a09ac2e504ee04d2164c12901e61f641ca4277825e07140e480d50dce2a441b4827711fe11ac3ff42778e7a29e416d413593c204d41b480ff004d04d61728517026a086c10c82c9059a043c3e5421980f202043e687cb119208f413b8218859b0b3423581bc8a430c4c16284fb0599146e12182a71012217a09ac2e50a2e04d41c284a8826b10740ea81350b15145e405869909f70aa43e641838ac207c42ac404d88ce116420d8a070099009e094814d02a203cc0c18027035505763ec815d14c60e621d7c9df0bb50e8e0f585de82d304b451d8acf12e9016627d803503aa01641d18605006a01641d7856314c200d402c83a902d112a617c8682893f05642d1449184ae0d5a238c09714de0aac478405980b200d43034385854e0bf41c2824308d620240dc444985fa0b6a220c2f105ee19ba1bec2f9088102b61be86570159110e24f8548814707bc05143e98832267a13ec27d07d10d2e3e681b880b30d2c02c84fb074f068c0848a9d108e05320e9c33912b906061298147073105fe0fd802f129904e609c8152822f0c5c18c8654814f029c0bf405983a60e9c02c83cb0662293c11781170832060437d4059852e0e9c0e983cb00b224f43f681070cea002450f444185ee183a0e7c3390d0901665538441006a0164329841d039e0e345364441874e074c01a8727158e0d8c50f89fc873f059c1cf8aa488270e7c3a741d3852e074a1d6c2f70c5d05fe0bf854486fb195c2a341d383a60eb41d3822f06fa13ea1d3c059006a0e9c1cf8168874f00d40ea860483a7016401a81d3074e158a206c4130a21073e30281cf0bb9074e2b881d30c090eb61488537006a01641d681d50576016401a8989083a28543a0859e875b14dc15d86230776107422a84910926140c216874f08e228545428a7a82eb0964075405980b205d452b84fa870b090c17e82a7101221520bac2970522194c0ba437f8d9203fc3434175852e05d21a5c0350d41079600482ad0d8505d62218175052207944ab89b10436044421f80351232260c53682630951079601a81e503aa069a0f2c1e500b20a442a1841d09e21f3c22084fb02ea00d41a580ff0d0e0d9c11e839307ae11c40ff85ff128218021a5c0350695079602c84fb048605d44b381e507ae1074148854309c6130427887cf088200d41a580f508e2171401a872503aa1cdc2fd41e583f21ce40f2434b8a8607e40de81d500d6180c2fd83910bf905d602c837f03f205d44ab89b10446287a0bac3ad02e9079637281b8834f07b42cf417582ea074c2b4856d115615620bac035083a14f429785570e6207b4225840d0886271a02cc29700b20a444a841358a460c84193860a8163075429083250bf9029e19283230a75016627d81e51362044401a843f0dd2016420981f5139d016609a841d03ca260448589570436110c27d89b1022200d421f8059103605d428186e9133203d405383d708e20e140a180b0826b079409a84fa82eb126424988c50b6902c620e8a2507ce074c1de81750bf5029e01a84fb03ca26c4088843f0dd2110c02c828d1216255c458821b13020f2c14b84490696118c05381b90616038403589890162219c50641359362044401a843f00b2206c4ab81070086069c09a82970a2e0f5c12c88d10e4615b228bc3cb06c21f841cc448f83aa14820f2c2bb0aca146c01a841d0a2e1484278848f03c9159614b8443006a10740ea894314a618022abc3bd077216821d6c035075a2892292c1b7037228fc55543ad875a1712291c523063e14922a6c7ef110514fe54f854d0ce514f601a85a1075a155a297c0350c220eb42b24051879e0142214c42911f113ee01a89fc89c305642d644b983da16c224fc325064614fa02cc9b1020e255c1b0842700b20804518841b055e21f2209c1f50ab10e16512847086ff00d4493405b80b606aa0bbc1771261089e1138aa08563288c49b80c8850f281c042423785ca097a0e5c065038d01a601281508083059c1d1819e806b00d40348041046e076c117837d050e) (q (ReplayFast.packedGroup 6 0x27fc3ad425584ee01040c2834901ea04441b7839f01520aec172848107ce051c12a84930a0614ec1eb83990aaa240434685530ce219fa2aac68f0d0219c42aa44f389e6025a240c18501ea04441a4827706de0804240453b88721cd21f3c1d50bf6181a1cfc111073d0dbe15d858f07ce171430483c713fe0dbc221c3250e490dbe52d85b6869309dc0c2811101ea010417f80e70a760dbc1a4828f0885152628683e50d3e1d8a1a4c2ff0a7602a415d839f04021c5424985030a920cd41a4454985fe180a1cfc28f0b150dbe05482bb07ce1714304874f08260f1c43c84c10162138a0c2c2770a920094020815502a216b40c287d282db03842dd4041808226e40db827707de022c0dc8109040204441728a6f02da0b8612e871482db14e415d89e10b1e0f9c2e2894b096207fc2dc404186de06dc08482bb0402010408882770152183c240814701ce1d84308875b0cda0e7c2a785a1086a094c14882e1095a05b2308c20104ee06dc084811106de183c12e848181ce1c52019c0330b8d0dbe0db80e104ee0dbc073853b0e2619b40a3875a86df06dc08482bb022209dc05482e50616090c1b78147072e0e6407384190a1a0f5c41f854f0c120cd42408475077220d2301c25305c1166624780dd81ba1912020c1b702120aec100811104ee02a41b781470c060974073860f0ec21d6c2cc80410afe153c2d089f315c1183e304872505ee0aec2c783e70b8a18242098725078e182e192860580de0fc2301c1b7028e09dc12e80e70a7619b43ad45fb94b6180a2f6c0430b5a04e21b7c2770402039c1b745c78e5a123a2ddc41f091a1b622dcc5ff0ce225ec30745b78c7619c43184481891a120213bc1b701fe043c13b82198f96086213bc1b70b7203fc08781b904ee1f2c2db4277836e16e407f81b900f209dc15385ba8827171420986088b830d6c2d745b780f2025c10087cd04420b1423087e50a1a18242db45bd812e1c4a2ddc23b101116e612e82fd037229bc183820106df1434304871481470d0c100850d0a8618244b287610dee1ea43c5836f014516de1a189650ebd16d634a833b0d1916c628686088b5f107c49045ad808600f40d5448f891e14d22d5c2a315a1169e249850310d9169634f83f28b07160c49a414982920c32221c0a708861b7c05641538616054c42544d5886a13522d1c57f01522ad4508850303da124a0a4c3e50d7a0524358415384b6054a1a2c23d09ba0d141cb4169915a1e040b487388b4319fc17a86948b3f0874340458b8b160f0c1e083bf0b71162e2c585c70792198a2c5c3c5078e16ea2c1c339039e0e744ae457f87860f1c34e457d8b9e1a5c30d88ab0d01154610882de871f1b240818686814715440518616850f10ac14380e7071d030606081b889031544240867a8af724144ed800c83230d840c845658f7e1f0c1d887968ac708241a545578012001404245498d7e06f21d9c3b311b1151e00f8021037915160ac85c08a7b05642e140e7836e06e400e80e68a77090c16f81b703720abc555438f871e0722297c33b07ba11ba15cc39d06b60ae2293c3190636149a294c31b0a5114ae18b862c87e30fc437642ed88620bb4376452385f20bdc31544e983d615820b9c0f502e50a5614a8032888313a4220451d83360bcc28e42658546099228ec1ed0b550a06140830c8a3701f403b86fa81f303e442e80f70b290fd61fa89dc8a2f243c276847f152914360ea850c87ef0fdc042450f8b4e18c44d0862e89d707b42d244d182221c9a09dc1850275133e1e5834684f31fcc13c88dc891b246c31f445385e61d22160c1f909a1089e1df851c8417082c16040ab86c6089a054c41d0cb1003e36580010152117422d800f002202aa220c41f089510ce0fb88e687ff0f1448b43f187fe1cea1b8c31d15790c3e215887a859b106451541f586320c3a0d3c323122104d600b86d681c7038c21f81351486069c0fa82e505760b340f68598859b01fc47041f59486038c22981e900b207d452b819b0de606dc0dc831101ea01ac46c87d70986101444c41a7948604d407181a703ea1b8c17b819a83eb290c15d80e2834f290c09a80e308a607a402c82bb0dc6066c0d380f502220c4446c87d7098610144e241a781c607a40db419b83da169a09ac0e303d20164521813482c30bc42d481f50a5504d615d819b026a05820cdc12f037207140e48075141d058615d845313321114273849902c20c441b081111396086c27581ed0b4e23142d441619332111427381a705761f5c1ae80f509d607b420e85a7091a16a209ac43f026a295c4ff413585e21daa018c03113ba066c0b040f383360532071ca4314c204d407180f285930aac15489e503750a2e2e283c707cd08660cb882e82bb10ac15388a10dfa01e44f44135826a0a5c0794135826a05740ea828a826b05741f8843f154a16641e3813482bb057452b852c82bb05740798059083a0fc417284a906e20a4427184c111b222f407a821b059a020403c821911920b220aec15d07e3250c1f4c05911f90576079815d06e30a442a1415d85ca016420e84e303aa130430188bd0436146a079c3e9025e07140e480d501e6278421580590dce0fc40ae809515de001c02e806506b206ec07a8371088210b44b1864886e30c4c3ff82e5085a111427384bd06e219221f8c3e9025e) (ReplayFast.packedGroup 6 0x7e40f4809b019a14341f2898d0d3e182437c80aa819b026c00281f901c200cc10081f703d208ac117858b016614341f2869f0b321dea059c4130c1225442e2844103aa22ec17c860081370014234809b0222235a04dc09b000a07e4286854f03ee15f44c682010066086c2d8845d03d210ac05481ab09ee112c249849d096e140c13b824312ce02cc06681e50376279407a89e312090336286854f05ca18cc50b886c8167007c04288ad1012017412d8714813700cc002820103ee07e40f4822b045e0e142c5850d0c12254c0b682770ca1009e0dd80270f9900ce0028a65006500fe3ab809d0e8900ce0028469068e08040fb81f908d607a401f80330a1a0f944f0869f0c121be4147809b0a3e06bc221409b8a1a18241008305132211c42a44033807e00142348347040207dc0fc846b08ba07a4215850d13c2182404d8041015204a407f810f006620c40a3828f0a3e124c28180cd01660b9412a40cd85fe090c2bd8169073100ce0028129021e07dc04d850d007e07e44fb8609040204b40498099007a033401941298376026e002850d0c1207dc234834713c200fc0fc846b03d206d409480a901360094475828f010a147c03084930a060d240bcc2ff0dc1026e2868609040227dc0aa85ad01361c52094c305025102ce4ff848f0eba024c059412d84021c5202dc15102aa04b42d687d2807f00142348347040207dc0fc846b03d2016c28683e513c21a7c30486f901562644020850d0c12080403c803e81571434304854f0016124c44880aa8213163c392828b07ce104c1f8860880b70014234834703ee07e4235845d03d210ac02d850d13c21824020857d0152153c249850304ee090c084825f12ce00940dd857b030205a632f890c821300140fc805b03ee0424087825d0a1a182410080e110b61c54049872d0a6904260dd805b800a11a41a381f703f211ac0f481b50a1a27843048109025202a42a784930a06016c01288eb010a0184370866d04a904a6040807905b60302084c00503ee06d412e805b82aa0544096805a8183020452a40bd842a003203fc0930b8d010616482ca80631534221400b833619fc44a85c2800b001414b804106fe143400283010c12080400583e50d3e0024018803f812e1d8a018c50d000a0c04304820100160f9434f82ff0f6a152405080c10ef5002e002830100821b2452181b900fe002c53084f30062290c02086c9001600141808a6109e61434304820105c100c64ff82010ece1d7430485c50752181a005c0410d9206e407f810f00ea0dfc1228168800b01041bf8031074e00c4005808b0009002e11184ce800b0804002800b02be02f401f8209040e04243d683b10f25042610087b2807f010400280310a1a295c10080bd0016057c0848291040209fc0c981ab0cb604a401f813987be02aa094c7ab0f2a22bc29e8435043a13ac39a410980121ce411e83990d92051c04b8714817b0104018850d14ae18243928a69052213244dc828b05ca05e436481b901ea01ac24082e50ca62a1a055c5cd0d2a22ac30c403f87be19fa018c03f043e001401f8041001600c410081bf027202ac286869f13720ccc0048109025209443f2845f04ea06e405e82530b7904261a187b1126a0f640e740ab815608043dc81090b060d0c3db4109815614344dc8108837f010452b803f001600c405589e1027214343048725137205e417581bf041e04f44df8a86837f010452b8725000a00fc28686090272002c01880ab137205e4150874f0876171420f835b13c22afc0db80f5037e0d6c1c3887306e506fe1ce84b913c2160c1a18799093e0ddc0df84de827b19f418e869282131a7c52b86c901ea07fa018c109006104e6002823d030900fe520813d0506094c2f6803f0d9a04e2141c23d0279083e25c83d9059d04f6521813d050609641074283827a08340028392827b010452b80050d9204440c2813d07de290c002818504ba083e01f805b027106161b38392827b143434f86090152196c10087ab14861b2434d857d030a03d436f400580820dfc020800502520804186842b042104a6107837e800b0804020800502520c3409e83cd07f21f7a0d5c6170b9219ec45586908327113c1dc844282530014148804106fe04a41f24005800a022c09ec13d0081062612b83ee827b1b240dc810f00ea04f40c4839707c906260c9827c827b23241f24005948604f412c8041000a0a0c52b81890cda0b3445b837e8313080428686090f5d04f6020800504020a0c1868a570856097c2a3813d02aa044426e8238816306240d5400580820dfc52182e507ae010428c8a57000a096c26780a90d9206e4286891d01ea01ac304865b09021cd4202840715a202c2002c519000a0a3409e8a9707d914661f28005800a00241008283061a01042158a5713b60c2a240c3110336248c275427f883e09fa141c28304d107fe2d1851882f307fc2ff404f809e05e2221c50d0c1206121f3c4430b1d0e7e18b831b0a950dbe18b8528835f143420f869f0c1213c43e7888d035d09fe21085450dd504a61b3827f025104ee0aa813b02a109de21c85a6835f143432741858c2e06bc39885c881631cc42e1404180820c045218041052e0614020827701620a3c28f434993fe09562aa843910d906160c28111069213cc13b80f506de080412a8715028e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c23c866b0e6e1a020a4c96d007500e605480390ca1038e0718650815b03844a983d101590516293803a82730e74327403b8ca2192c01d864e815b02b42d940398c9600e431940e38c9627fc3278627057218ca056c5350c4e016c241407f948601fc3798469068e01fc088850d0376007c36480ad010a01740e381c902561b1412b819c815b08bc03fc0e300fd029e40981c4814710ac22d846b031901fe03f82910a1a029c52b80a3054e01fc2a182bb052e02b41728117024a00d40a2813906262644019c03304b22baa09cc41d09c6130409c414581c212342708776827300d42158139036e03d44ec4139854e1174235841b132203061ac870281671b9c18640ad94ae00d407082fd0efe123421688fd12c20c4c25540a380fe0a5c28680a7015a0b9452b82bb0a8600d425480a306b602cc07a80ff021e16bc29087cb0066045a059c50d036e117405381bb00f202b451782e50a1a049c0dd81b708d60372056c07f052e14340538a570576150c01a895111f9029e28680c101ea029c0d6806b00fe0a5c01a8148814f143406080f50a8600d403f82bb052e029c29b8144814f04e405380b30159026e234812b101a026a0a4c5430ca6052428e81448293150c240813982721bb20a2c1670b822a9209cc403085e16bc32340c18a86143401a807f036e1b240f4841d052e14dc47e84f102ce2a94262838a816b2b0c1fb855700020dac05a40a583722ab40738129038e041412882e2813705141fe40938d920724429809280ff038c286807f014a026c17280c105ca0a9c08b81b501fe01e401a842b0f9a04e42b1814910f904e615382e508562674162845b116a154410880d11219030615381b708ba11ac45a82c5041a04241b540a58182043c07f809b00fe0b943e58117006601fc060810f01fe1f2c04d82e50a1a045c3e682250b1603d452b8161006a029429084a90b5e0d6c0514117934e06e2060c50d0182042609381390299030604d82e500fe06ec0db846b0066030206ec079010210ac00684dd018101fe071807e812707140dd882301b901fe286809b140201fc0d686c900f603d407f80930212045a0b4c875059d045e1478aa48213143404d8a0100fe06b436480ff00f603d40498109051e067a084c50d013601fc36480f5140206b407f807b012621d41478166812700d40498311041e13ac13183b281270b9401a89e10212045c4568093066a2212084c61d02d101fe28680350136278408480f500fe0aec1b781698b5e0d6c1d641098a1a026c50082e5085606ec0db8ac30aae118c22e846b06d6106c291813b05aa04220a5c105038d04ee06f83570122216209cc5ad10460712049c58b083a124c1d68503120e024a096c2d501bd04a60008061011e2214084c1c70eaa041206ec1c911d6052a04dc50d0136295c15d803513c2037447e828f0a59037615d80350a4e278447e40ab92520dca04dc0e313c2143404d86c901ea00d4055852b0fae10bc18b862e815700d405584e71186111432382cf080616ba055c4bd015612e41888479059d026e07189e10a1a0aec1b78035083a124c27388c30896126c04d40cd86b60e22059c42f0fad02ae20e849281470be4320409b8c5e1624298409385ee18c203fc2f70c5901be15382250f9a234a02dc0dd0a6900ee0b285b28073193c313821d0e9900ce11087cc804f15fc2e783bf0b91002e0f685b2800b009c019800b05220012018c711013a1c72005c11103750016013800503f200e4019803b0da2002c18084770992038404b825b04f5002e0138297007600140fc803103ee07a4005403b804e25c4002803303f20a5c2d880e1007207dc458820100dd00e60138291011600ec01384cf006600c400281f703f207a401c82970402016c070806f80fe00fa01cc857034a00e202dc58f0e4a182417b806f021100ee019800508d60102019c031000a11a40da803b00b62564019405b800a07e401d81b50062016c561803280b700ec12c800503d207e40fb8031007629941158027052e024c07082c30402092c02d87ae81270a2c059405b81421c7201dc027052e00140fc803b158606d40138973006207dc0f4813b00b6002e286860f0152153c0c9800b027202aa02dc25d099100ee0138297000a06d4013897303ee07e42358991052225c402d4031804e0a5c04d800508c61ff40fb81f903d200ec10d850d0a9e024c07a81110152064c0184093837600ec002809b004e07e400f855714c20a4411c403b800a07e407084630ffa026c013820103ee07a426780a9014614340c986090356153c01f844b012612dc0dd80f5021e0a44286803b0c4e1cb439b854a8147026c00284630ffa009c26781f703f207a40da850d0356033401288eb010a0a4403080a90a1a064c2a781ab00d6189c05186e105ca0e4431940cd8a1a1824100871514de090c14886270c6608743d3409b800a118c3fe8027040207dc0fc81e913020e142868609052e05b404d81930456254c249850308722594239409b800a11ac020800508c607dc013838513021ff40fc81b50522016e53780a28067096409d4027804e00cc04d82590602080428683e50d3e18243954027800a00cc04d825903ee1174215802700b603fc088887d051e1b42013c033000a07dc110819706d203fc013409b800a2994002820103ee) (ReplayFast.packedGroup 6 0x25cc0be8a4901be0f84217805906462a9c376404d8a1a037c21f804d07a603fc172880f046626a454480cb083228040478a39110a071c11f824f01b206840aa40ff8436037c02c89f507c210bc22284e70932238a026c0df083a262407f8aa7046627d421f8aa90646124c281850d101e0b940278a0102da049423483790292013207fc10f0436037c02c8aa701fd043e06f8989154e0a5c329852307d103fe21f89f51552043c1918166819f033c3e9404f809e03fc06f843f15be2aa4193880f00b210b4088817d00a22622087c1db021d044647b86ec809f037c088817d009e24cc02c8a0111ee23f2088c0df02d20144027805902220582027c16900e6037c2868a2707a62924119813d009d05f61db828882cf107424984e7135a11120b0c16702c105a606f89f505ee05a20b6c9a912b20004157808f110a0afc0e3416981be016449c8169131e27d421f860b15bd05a606f893900b210fc14b85371552148c21683bb0dd90586499816082cf268c17481d882c3268c0ec84ef11890136213804d1165054e20c851b0fed04f642380cb02790526093899a828b211c09ec6b5038904ee2f785e7137a17a209ac3d311ad043e087859d07921792088c21b12e5043e1e083c30b2d03fe172810881bf1aac36481dd000a03fc02c80df05ee15a206fc2bb000a22ec27380df0ad2163428840ff845e0a12071c2ef12f5026e04d857481bf0ef42ac40d588621392062ca1b0391028e0ac80a2817b15a42b7856714fa144205ac2f10b5102b6002842b09f902a602586cf02f902963508a088137026c32840a3876a236204dc1990b65024e3ed8650808f07dc0db81030695009e013855d079215da01dc2990051009e1e183c10ab5001600280470076009c09781c503920244373808f072a024c03fc0810851011e013803b000a04bc0e281c901221b9c1ca81ba8077009c01d87fd08c6001409781c90372010602e8a2e807700ec013807f000a0d0c4b2812f0392071451780d51046001c000800900ba2bd4102882b08d6011c0ca826d02a623cc33685648077009c002812f038a072406a8a2f15ea0b04231846b040a011c0ca834d11b6037a019c1ef0a69009e01383ef004e0c0c0138a69006607e40028a4314ae022c0d681b700d601d407a8301145e056c4f083ef07ca0b9401d82650082026c05184b9126a21fc32140a3868605a456883770f3221d40e7409b8622257c56840418c5a2834318878d0c5d00ee4f0820f027a16ac33e4033800a00ec019802714d210ac3fe8457016900ce0138a43006610ac03c8081145e049c3fe83ef08ae0b0c052403b804e00e653281b8804f00cc148807f0072009c0fc8a430de618cc18b803a8073295c013c0a9148601fc01c8027008200e4019842b036e11a422e846b0aae026c1fb801f026900e601980a300fe290c14780388147044413c4041808201fc52181bb004f044401380f50576028a020c03304560102054c2910065029605e88ee80830cbc02040a38152192c1cf86510fde27ba04dc4d1006500e64aa803a806700e41f7803303f2001452181ad00f601d401c8303145e04ac3fe846110d201840e38063110e0312030c82d0d8a031201cc005148600cc0fc81b701fe06b403d806b0de6150c52b807f001602a401c80610cb613dc24e809b06fe22b411d888501a20b7a04dc2e5113618ca030c00b01ea150c14b8060807300cc52b81f90de601fc52181ad00d600e4336809a807301fc01981f90de6295c0d682970071026e005854313e216ac319406193e2058201cc06b01c500ce01c89b9000a00e404d8033158605140958061000a00e4019809b028a04ac0a480a300fe290c2568a8f00d606dc23180ad05fe04ec1a087d280c3043c0da808500c202920a4c09b0066001401c81110de6024c2348959068e04ac4d4808f0252071c12681051205026e019807f0a3e001401c8a43057610ac0dc81bb08c6117407a80ff0222043c256864b10860d640b385af02da0a6c04d81c9038a02442808823146505160028093039206d40734033800a00e421582a705fa045c03c8081006626444ce845b08d606dc4e180ff0aa20344442403385fa00141538033022d042611782dc807310ac0a2803914d204243fe845708c60fdc0008aac8213261c01cca430576042401c811100fe147c48e814501ea01ac0b08557052e2b241468965068619b412487bc807301fc084851f1486247415d81490c9602a401c829712ca124c27b8503093a25240c0403980fe290c0848039029300140db8469021201fc521814513520d1c02e81c70126204c095810502920a5c4b282590e3105261098446821301fc521891d028a2a3c0358081032e051403f8a43123a2a3c035819b000a0514040807f148606740a48109043106760db846900f226a20a2c1b908c61ff452181bb0222150c07a82bb00fe05140cf80a90a3e0a5c4b2819d09261a6c281894882cf150c15d8166833f06ec0a2807f148604442a1810f01fe03d415d829d04360a5c0cec95302cf192c20f854c828b01fc52181bb022205120b0c0a909c61304325816102cd00e615d851f0071066e14b80ac832f03fc10c80ac8327107c27a418d8c4e069c31941818d1a19fc33482b30d2905b634d8661073a167a0b3c4f709c61274260837508120d6c15b867e82c3)) (q (ReplayFast.packedGroup 6 0x14cc01284e71176077417c856c804b107c0ee855905a615b200ac007000a00d452b81ad00d6148c45d84e70932077444d8568800f008c01a836d0092021c00a806d000e27ec14783c713ea10fc49c802d155203d410e87f0800f1bf44508083000e048c012406d887e2b7c193832515521aec4fa4015887e021c56f80231272012401a89fb078e027c00a89f513fe01b407f85d6802b008c4fd83c7127200d420f80ab08961fec25b8015017d02ae01189fb078e24e401a80bd0bae10c4376409f887e021c18d8ade808301040e44087810e27d417b808713ea012401a843f085a02da043c087004610fc35d8aa9063202aa043c02313f600d421f809f010e27d44ff80bd0bae0a844d280d4810f027c024843f101e02d417281690462021a05fc2f10bad02d601189fb006a02f42eb8a451196139a04fc09f062e27d204fc049087e203c0b4822b06322aa2024c023006a10fc0608049016a24e456f832113f60f1c04f89f50a46181204fc02313f6030421f8adf064200d405f8945013d02fe01189fb078e10fc56f8321127200d452c80f5004902d60608023016a27d4291831d154e008c4fd83c7006a23f205ac0b50092008c055caa7015502f61e381f101f502d602480c1087e0c7c35d8aa8815700d447a821b05b101260608035016a02ac02487f481570c5406040a9862e059a025c36d01f1008e02580ab052e008c0fb81b7085a02a402580f5000a00d405e87d703ba0eb443a85728157008c21680a903ee06dc07a8035087e0692054c04b004601f60fb81b7020624fc00e821880ef1ac40a280a88097008c0fb81b701ea00d40d08023000a07dc0db810301ea24fc02580d102c1012e21680350fad009635d802c804710fc4078023004a012c14b806985fe053a025c025051e0f840c78025087e203c14b85f300460bfc153887501ea03cc0674025804610fc4078025025e24dc57681c9011e232407e8068804b030401a843f07c200944fa845305e62aa414885f3006a0efc28b4023887e01dc01a82970be6008c4fa8a0101560efc191804a804710fc407817d00ee0c1403e802302d901f603e8077087e203c49b817d025e0c14147802d021603f43e581c900ba23c203ec42d00ee10fc01a807d13ea280405bc16f01570a3c554407d87c201f403b8305087e203c011808782fa05b203ec077052e17cc1df835b006a0a3c01680f510f212f403e4077806a030405a80ab087e203c09780bf0be60efc03b830b13ea1bfc38084531552021c23e870c810f03044fa831d016a10fc18580e115be021c093877f0ea602dc17640bf887e203c0d1814d01ea10b43eb4077887e203c0558077016a00d405f4077926e05f409781fb0662008c00681c900ee030a093c0e114e21dfa055c0c1006a10fc01289f508a62aa414880c113ea0c7405a843f061610b42f98181077e038456f80870dda1dfc05b8752804b02d421f880f0336068c14883e1006a02d446184e7097a0d6c21f880f15520f1447280ab043603d40a68155005a049c012825d1501066e1f08035118613b423f88df0be503ce09580f2817f23dc0cd406f879e07dc0db8103127e1b8c05f82fb133a21bc037892d0ac6209c18640bd85fe090c0fb81b7020610ac08a893f115a086446a8885017a023c19f8ac1051e0c3c134819d1082184a0d2c9ff0fad068621685230fad067e0fb81b7020624fc2ab80e7086620540e440d185fa0a9c0db801d08560d2c442823b01a223520cec8ad11aa221440f8280817b01cc0db8103022a24fc4568243006a2ab42ab80e7120610cc370833503fa02f20a5c08f0296240a0cdc41f1176065c2968844832f0db41df8ad8831f00d421f89f507c22aa410e835b05ee24aa0c0c43f085a27d42f983e1140205bc1df844506b602ac55484ed01ea11fc1fa407d898e2302036c06d03e60fc2017c44509da11fc46f4023805e042c012823100fa008a0bec007024e28ba0b6c2c7150105a64178865082e106415582a900fa228c5484167862a18aa025c863009502f617284fe805b013401680bd000a04f60ee856e817b01344f5802d805a07a40db80bc80b30cf402c40bd91ee00b601680bd000a273205ec02d13f102e605c88ba805b00b44a8802d078a143401a80bd000a06dc22e846b11fa0f1420e844b096e0b9401a8523027a05860ee87c6827b0a9c45a82c506b22b52060c1db0bb102f61e2850d006a23f401680b583b6027e17c85d8805b04f4002802d064e14ca016c50d006a0f1409e81b708ba02f420e844b096e030422a848511fa07dc00280b503ba1444016809e8183267406088b4817b04f400281dd0a1a00d4026835d0179052610e82b6827b149c2868035078a107424984d7122a0a5c2f9413589ae261205dc35b097e0e2204fc0a1013e02ea07dc0fb14b1012e10e8166802b03ec46785af0436102c0d9886480270bdc47e400f86d22b4a001c029001e012c00980031092117400881bd08b6105c00a82cb0d7214540af81590db9019e11a80668223090c0c740af854e02ba087c3c1152903fe175867081b302b427c40cb886e291a058c32307fd016615281f4809b013409a8055809a143406f843f101e013e4d8872f025e262c0a8805501610136026804f00b2054c1c04059845e013602680df05ee27d2026c04d01be10fc40789f51552) (ReplayFast.packedGroup 6 0xe3c07283a507561ce452e889f0b0e28ec41d814706721aba072c42b0d920e3c08180f503f2295c072889f08b201da072c3e50d3e1c1c38684dd0f7621d4457409381ea0db4377811f01da024c4d783a48127072404881c50352026c04980d78daa29aa049c6f114361e8457088750b4102260258023000e024c02180f9011224fc0fb81b702060344072407f80f201fa044c023000e012c0d4809b021d011e0db8041028e10ac3e6834312ca1abc44440438086012c01180fa808703e4025800701fa022407c8043127e01040fb81b7028e24fc21586b11112011c07240bb92aa2762044c04b0046001c022405f87ca0472022c6510aea02ec32740438096008c003809b0352010c011836d147e038451781470dde007402281c104f501160258007038e035c4b287a28087008c0d480070096026c07c8043037606dc22e80410856222409887cd061619b43d0404381f206ec01181a9000e012c04d80431026205c022808100bd01160d4836d0136200453f85b507a2153c02281fd01de058c2e5808880bf00a439440438046012c00380f9037606a404d804302b601163a5857480871e6c3c781e30eda017c021804507d6047634f87a4821f038402d877881d700dc075410b8b422b4433f40fd94ae021e336830b010d03ee003809281f3012c011880e81a70c74069404b8602012a066c0cd127e02f60fb802d020606da025c04b015202f2025c0bd01f2012c49f81f7036e007408187cb14ae22fc4a840f981f2008c05540f987de02f418e8023060e03562b481d70ba902ee1df80ba817b012c0118987017a24fc0fb81b70206022c07d89b9005a03f406a80f881fb02f402581f7130e008c49f81b7020626e401680f301ce071c0fe808b01f601ac07e80f90756141431d40fd817a012c0fb81b7127e261c0118103137200b404580fb0c620eac07c40fb804602f4025893f03ee06dc081806b130e26e401680f301f615b2079c7fd08ae26e4045893f084a03ca07dc0230ad2039c0e381fd0a0a15aa07cc7fd08ae26e404581f7127e109407280f395820e3c577823d026609f40c240e5836e039c0e481470e3503561d58642817b261c01180ab017a17541f789b905ca175c069c2a1086e0cec069809d092e0c22069c2a106a6128c25940cf924a027454340bb875610d41ee80bb09b20fcc09f8874817b075c011808b06da2b742b489b90ad613a4447407183ae1772025c04b130e022c0388023017903360248063037602fe51f8095945e205426d81c70086025205ec3ef06da0c0c0248a650a49012636481ad00f601d40244071804602ac1b6811d03522b6c03880b9075606643c34071830615642b08569078e01c205cc1d70b2902ae2b681d70bb1020e1aa8a7306a1012e07a802314ce012a031cac3005b00b45148040805b071c0e286b715c9008e0038005005a008c0458062804700b400280070046018e0f585e080470c0401680b9000a0e8c47b81e9004607f440981eb017e02f43fe8461130e26e404180631002034c2a080e5015502fe0f4839d1202141c3fe845f02ad008e002881903d6261c4dc8023000a0e8c05e83dd086a0e741ad8451083e13542eb81df081d02f600285dc817300b40028aa68113107c1b684651125020e097800501062204044815081571d1c04e8758810f0d0c4b287c0805b00b44dc802d060200b4045898707de0b94054841f032e021c3218635015618aa043c4f7093a124c281808706720f6c4538941013a227431440878926128431d8935086e0a9416840738c6a18ac44785d880c7018c00280c30106221c4eb4069914a0522016c02d000e021c31980b9052e00140038069062e01ca05cc0b9052e00b204fc3dd013d02e604380070ca20efc31e8633083e02ae1ed809f886e0cf418b89b6810f00b414b802d010e267410d80070ca2027c32780ab086a0f7411384bb098a033204fc09f010f021c003863d005a0a5c1dc8437083e19441ed833d136d021e016800506360c6456f8aa9045605a2016c007010e00b455a864f0c8a107c21a83b907be0ce44db40738772107c24984d709c6193c32880ab02ca0f6408785b3155201cc1ea40b585460ce421a841f03ce20740f088a8805b00b40038005010e193c05a841f0d760e34554402d805a0a4400380050c7a02d4322841f15520f1427884a70f9102de1488aa8805b001c043864f083e19441df80ab12d600b205ac00712d502ae09c8650810f04bc04382170da6021a04fc12f0e7a112453c81c4810f0014003841f077220640fe80ab103207f40028007013e0ee420f808712ca20dc14884050fba2aa204fc005000e107c32883bf103207f404f80ab956a13c43e780ab0bea17da055c633111e18f204fc08709e225943e783db08e9021e49b817d0626021c3e5800d01060b2c115896c810f04bc0008a2e81070174009406d83862502016c3dd0ed1005621d83dd002900961ee8240804707ac2ea4015867626da009c12f0391001e0118035000e0014012853303ba156420683c7002a15a41928012802b008c0038005004a07742068533002a00d4036899d043600b2036c023000e00140ee8559078e00942068533085a00d42b582f106361bb2024c6ef145d00b618d82d8804b001c002803514ae06b403581dd0ad20bdc05c4015800e00140118035002a))) (q (q (ReplayFast.packedGroup 6 0xd4c21084af0c5e1f3c09d402188461cca003c08b00060ebc4f080071372000c31b881903a6257c21b81fd106e108c2ed40079372000c04586490c7e27841d78987000e257c31b80150c8d007e212801f00420d841f787fd08be115c46b88b90086046c55880c515dd010e3fe845f1172235c22b8361084a04bc4638a23040e0322010c9b90042190c49c89870a720edc039403b81721562011c11b15622bba010c9b91272274c1f782e5130e14e40108a7114e62b8c21b84f7094a099416840218e66108420084230c5e179c29785ee803f24e44f089b900060fbc172863f062a1234070834303a61b6c453401987ca1084211867d0bce17a419d8704801f06441c1400b884a0af420d40078842108c2f54003801603e4011836d0006003c00381ad158200641c782ad048a28143e98133038a06541cd4019835a2b0403d86c90dde07240e2809101ad001e0078003001603e4003893f03ee06dc08a8103115a01f40738178800f003c001800b01f2012c2158023000e0db401d852503d211a4231845d08d6227c00f80f51596010c00c802100b5010e215812101b201dc0e4401f800e008c02580f906da002c001800f007614942d9842b08ba227c235846903d206ec0218017003e15d436b80f70319010e00180f900460db4005800f00760494021403b82ba0a9c37e82fb08ba00ec0db82470dde1fa40e28261052a215a007c00b01f2012c003800f14ae1b240d680f500d627b4147863313e20112007c003001603e40258023000e003c49f81f7008206dc0a3804701ce15d43518007009618cc07c81f701ce24fc2ab81b7022a03d4020814700d60db4143805d1546189c11b892280bb07dc215832b0ca20eac38d404781f2003c0fb81b7022a000c49f804102620864005400f8096001c005802306da16cc1e88465001e00cc07b8633051e011a02dc6330dae011e0d38626808b01a431340338066144a021c0f90376008c003804b0b6616fc02e81c71026061c014805a801f03e4011836d001e06e40db804101021bba007c00b0046000c07c842b06da1174092800f036a28fc5178ab110c9003e21581bb001e22243e64003801603e4025842b0046001c0218a570d9207e40d6807b01ea01ac023810300be02ec022847b065a0f3c33286b1038a204c001405f8b22160443a83170546164c03482930af1011e07c804b0856008c003836d008e1bbc0e28575017618cc02f8813030e0a4c01480ea80bf0db406c832b053e02c43134043804603e4005804300be067c0374077883210ac0488a1b025901be1b680070046012c14b8047874a011a02fc02301f2002c021804b000e017c037804480bf002c02182fb0dfa0a9c450802301f20db402f81b7048e02b437787e9038a00ec409881704c1017e0038023009603e400580430b660bec37e88a1065211740da803b116a037409280f1038a204c0c3805b902e1c22021c00b0096008c003804301de03e401180bd000e008c0258297008f026c0d4805e8087002c07c804b0046001c0dd893f01ea16cc1e38043008e2a4c25e84d7052e194404d85a4808f16441ef80a280870db414b83a48067161407f8580801703e400581f7036e040c08a893f008e22b4021804b0856008c00380870066016c03a86e513d21ce452e81470aea050c1fd86a680b7016c07c8047001607dc0db8115010e24fc04280e70eaa090c0a5403381f2011c021800b079e07dc0db81150856040c043893f115a008c019807500ee27a2019c05b01f2002c0fb81b701ea012c003854f00662762043c0f9001607dc0db893f01ea01ac021804b0046001c02d80870176161c2c082f512460a442bc408791b2130c24e8633113a191202dc0f9001607dc0db8103127e0344023c05b01f2002c0fb81b7020624fc025842b000e01040a38047061619b435680870dca2b041a2408781c2039c389404794ae011a02dc05b0096001c04380f9001607dc0db80f50096001c52b88d9098612d4322863d01c614d202dc0070046012c077400b808603e40258023000e0db402d82470112024c52b81ad0dca03b407481c50392024400583e30409002e0e28ab5001602d440981870a161c8a049c09300b6012c00383d101ea008c2d983c7083e255422a848b01fa15d2044c02301f20db4024808881df15d405dc3a10c9d016e0038023009616cc049804301f2107c1b681b703761b240f4845d00b603940ad80bb00fe11942a78455091603bc07d80fd828605c207dc0e114ee05643ba40ef828215d205dc02301f2012c0218007036e1b2402d80e508d61174231846903d206ec05d8ac30cc903960db81c50392204c0c3846c8177008c049804b06da001c45a86bb13220d644a984ad043615d40a08192816b161c2af85810b220f1c05a4093809603e4003809314ae1b2407a8ab500162762049c04b000e024c07a83d10175024e025800707a2024c07c8023036e06ec22e80e500fe153c2ba85b301ee2762072c0f9037601ac025800707a2008c072854f0aea16cc1e380f70b5e10241ad810a81cb012c00380f9036e11741e8809300460db445a835908ca15d42d980f712aa16ba049c04b01f2001c07e80898096001c02dc3d1083e16cc1e386450c7a016c4aa82ef1249010e07c804b0856008c003836d08fa010c0448a570d9206b400e86510126) (ReplayFast.packedGroup 6 0x7c45c88b3002a1b140828490803f00040dd842b03721174003801906c22bbc0a384630ffa1e0c08c81070f9611a418588b9116601943c240198002006400380050092000c07980128033000c00080050026003c03580190c5a0c0429f83ef05ca0a8c15a84990962020c31f4019800e0004020813100060014009842b0f9a222422b8806801f000c00080050072004a004c27d11d9001e0008005000e1b240d680750129001e0008007001e002408380050059003e0048001000e003c0028062801f06dc2348005045e003a004c0250002001c0dd8119020e0064004802f052e06ec3558005004e0a3c4ff81dd003d009e07a828f004d00be3e5811680130094000800700320b9400440278b66026c313863308422bf429a401f8576009c017803280131aac15d81bb000a025400f800906f60a3c42b826b052e06a41f2898f005e026c34f86270f3e1e74137873e805f00d429988fd064e2732012c001000e0064012830b037604640028095003e00241bd817b005700a40a380a6803f00140dd809503721174215801e804b06ec08c8107045e0a7200cc00700020064002886b00c5007e57788150029006601c8000800f00040028003000e004e09e864a800f001421580cd000e00b403c8095145e06dc078846308ba133420d4007800a06ec49f80be8003000400380368017007c4594001800e203c4dc800100260f4c003880f0156010c00c836111720fbc10d87fd05ca115c00580d5049a0c740154019800e02ac407808b15b6010c009802507de0b9419d89bd0a1212d4528803b00ce035418e8018805723b41eb806c8043109c20c841506c6199c006401f811e279c3aa81368027001c0018996800f000400981a3000e00840bf801f021a2a2c52486fb02aa096c1278a38804300040098051003f004c045802a80270004009802f0041004e00f80070316183400080070042007c1e9888b0316004c1ee804515520bfc1b289a90c662a2c047835f089a0a8c19a81f4808b00045668021800e007c0c5802a803f000400f802f0042007e0008007003e222c02289b9149219443228013155228f410d831f04e2098c43b8494808b0004566801f8006192c4dc8007800e000400f802f821a00ba00fc021000f007c0038001034604340a6884702ed007e003808b003d00be393804c800f00040038301005e04344458acd009a2a2c1ac80130c1a2aa431e83d900b100be00383010057000c4a340158396106a009c3e10c9d001e0008007021a222c0098015009a29241178a8b06b227b4554863d0ca2191432783d9066e07d200ac001159a001a009c001000e062452440078006257c001863f0c6e0bbc324833b0196001c0fe88190c8d00060008297002a10fc407800313d6004c01583e1006a00042f983dd05fe0d944fa83e505ee1f12009c001052e005400189eb0002011421f842d101e00d42f98013005e0f82022c43f101e0d945004015802a00dc00040438ad6075c2eb403b8ace075c2e940378602203a012c0710ae1005600a8025006e00ae015804e806f000400a830112d20d942f886330c9e0a3c55483230719009601282970001009600a8427004a04bc4c5804f06c209cc158402580020c0431e864f0b6619441e180250c6617c44b4809e804b00541b28000802b000400183010c95004e21380248003004c000880e802700540608015006a010c01d83cb002600dc4d4808f038e07f41f0848907be132a009c015008600ec02383cb1352004c01a85d7125e1f42009c009084e0a34485812f06c2004c1338a23011a02ca01dc04b008600ec00a8313063a1c844fa403b802a10b40258043006a00ec4e98aa711fa0dc417280550c62011431740558e42200c0848467020204a44d4404b802a010c023803b006a17cc1f083dd0fa2175a023c1db0029011620e80448077109c49b890b025e0d844c5803b00a90116249813480870054010c00313d5005600a80010c8900560218015000200841e580371352023c0e381fd008a02bc2f8404592d216cc32780451129010e00085e1002a000401089690796108c31e85b3086e010c4ab864f077a0f7c12080b6808718f4211822d045e2aa43368633156a0f240d84015802a00042f04015802a000400f81130085011618987211569010e00086510b66193c1af83dd03e20f0c2118159062a1bd200ac001002a178201dc013019209cc5104015884600840008969084e18f432885b3078600543278025825e0d844c5827315dd0056012801515520c8455a822d15be054c4bf4037936200ae0978a5d146e0322011c76f12050086000801f8006192a00cc33b000f0d444388906800310940018001132e26e43fe845f08ae001c1b088b90046235a003c0030002265c4dc87fd08ae117c553846308c20fbc172886b01162b6c01d83c30156007c2128021145e02544e48228800326e4045801f000e261c1f782e50ffa118c230845f0086104421289a900022a9c4e980210c82190c1ee8435008a07240e3812b03fa200440980611202006401580370a061cd43938487109e0ddc0b9404588c61184061808d15c90086054802101b61f5420d8359008a15042fc80470842100423785e6808f26dc37a84350b35011621180450c62033c31d40458846138c269850f019e0f6c37a81590b5100860108541114e)) (q (ReplayFast.packedGroup 4 0xb9c19d82a108dd0006000842b000e002c0018417082a11743c181b7003a002408384591216090c34489b3117225dc0ce88b3061a0bfc01140038016001c000800306c2274452f4003800e0004215800b113e00140018013002a003c03f801d036a005c081838f001a15ec14383031471005e00080050016001c0078015003a02b437782d6802b000400180050026001c50e81b6801700040038009002a1aac0028017082a117409281b7003a041c01580190016233200cc3e50d4a1acc54283dd1065005e00080090d56001c0028019036e005c2348463141619940724019802a001400e8018802f000400380090d5600140d48015036e1b2406f846908d6006c2d9809b0e422b0c005838302be1a7c1f280210f121e4400b816b0e7d006e4dc80068033041c01089d0802b001421581bb0372041c08c845d0042210a004c0070002001400189b90025001e0008005000e002400c86ab12ae00544148a31030e006c0ba4015800e00641b08001085600244d88957020e0f8c4d5887d041601945118015028e1b1413d4009803e000400280190d5606a400383610082297c0a3800908ae1ac435387fd004900261b0842b026204cc4d58a0709f604440044025806a026a00fc001037211ac22e846308d200640dd8107000e0d842158aef0266) (q (ReplayFast.packedGroup 3 0x14c101837d01c1004e38a800f80020014007400980260024063803080271c54101803e802329bc0dd400f944a07440074003800e022c00781cd0bbe0f6c008800f039a001c4dc85d70676004c00a846f00060a7c45f85d4802b003c0e68007002a26e42eb40158022003c0e6834f0bc60cec15282ef0879004e17283ef000d004600680011326004400685d880230014007800d11f5003e00680010c02003c00383ef05de000406983070bf9003e0038001137217fa006c301000f001c002800c8017002c006c0010149002e06d80010142027402b8029002200fc3a883030013026404b803d0d81001e00085d08007) (ReplayFast.packedGroup 1 0x30002001c4dc82010016003c0028a6f00120042005c00f001a0014009800b0eae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18417 : (runProg 6 (evenMask 217) (s18417,get4 s18417 0) p18417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h64 h69 h76 h89 h93 h96 h100 h104 h109 h116 h117 h123 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u12 := (R (R (R (R u3 Z3997 3) u32 32) u76 76) u96 96)
  have u29 := (R (R (R (R u3 Z4369 3) u32 32) u93 93) u96 96)
  have u45 := (R (R (R (R u3 Z4437 3) u32 32) u96 96) u109 109)
  have u53 := (R (R (R (R u3 Z4453 3) u32 32) u96 96) u117 117)
  have u63 := (R (R (R (R u3 Z4465 3) u32 32) u96 96) u127 127)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s18417 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1601 u93 93) u96 96) u127 127),(R u57 Z2936 57),(R (R Z5436 u32 32) u96 96)⟩,⟨Z486,(R u71 Z2018 71),Z3454,Z5786⟩,⟨Z894,Z2274,Z3881,(R Z6696 u116 116)⟩,⟨Z1128,(R Z2610 u116 116),Z5155,(R Z7490 u19 19)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1740 100),(R u62 (R u57 Z2971 57) 62),(R (R Z5602 u32 32) u96 96)⟩,⟨(R u28 (R u12 Z565 12) 28),(R u57 Z2086 57),Z3718,(R Z5956 u4 4)⟩,⟨Z914,(R u62 Z2364 62),(R (R Z4953 u32 32) u96 96),(R Z6795 u4 4)⟩,⟨Z1220,Z2670,Z5216,(R Z7728 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1797 100),(R u28 Z3080 28),(R (R Z5633 u32 32) u96 96)⟩,⟨Z700,Z2171,Z3780,(R (R Z6184 u11 11) u19 19)⟩,⟨(R u28 Z985 28),Z2434,Z5010,Z7005⟩,⟨Z1384,(R u62 Z2786 62),Z5271,(R Z7849 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z1871,(R u126 Z3202 126),Z5738⟩,⟨(R (R Z807 u76 76) u96 96),(R Z2240 u123 123),Z3835,(R (R Z6424 u19 19) u35 35)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u121 Z2535 121),(R (R Z5075 u32 32) u96 96),(R (R Z7263 u11 11) u116 116)⟩,⟨(R u29 Z1459 29),Z2857,(R (R Z5350 u32 32) u96 96),(R u29 Z1459 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1692 65),(R u57 Z2945 57),(R (R Z5441 u32 32) u96 96)⟩,⟨(R Z490 u76 76),(R u71 Z2023 71),Z3531,Z5800⟩,⟨Z901,(R u100 Z2285 100),Z3885,(R Z6717 u4 4)⟩,⟨(R u71 Z1165 71),(R Z2635 u19 19),Z5178,Z7521⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1746,(R u126 (R u121 Z2997 121) 126),(R (R Z5608 u32 32) u96 96)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u121 Z2117 121),Z3737,(R (R Z6004 u4 4) u35 35)⟩,⟨Z947,(R u126 Z2386 126),(R (R Z4981 u32 32) u96 96),(R (R Z6837 u4 4) u116 116)⟩,⟨(R Z1230 u96 96),Z2677,(R (R Z5238 u32 32) u96 96),Z7773⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z1817 u67 67),(R (R (R Z3119 u92 92) u116 116) u123 123),(R (R Z5640 u32 32) u96 96)⟩,⟨Z704,Z2186,Z3787,(R Z6212 u11 11)⟩,⟨Z1008,(R (R Z2451 u109 109) u127 127),Z5018,Z7059⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u62 Z2792 62),Z5301,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 Z3208 126),Z5745⟩,⟨(R u65 Z840 65),Z2245,Z3860,(R Z6448 u19 19)⟩,⟨Z1081,(R u121 Z2548 121),(R (R Z5117 u32 32) u96 96),Z7298⟩,⟨Z1500,(R (R Z2875 u117 117) u127 127),Z5375,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u65 Z1700 65),(R u121 Z2950 121),Z5467⟩,⟨Z538,(R u104 (R u100 Z2068 100) 104),Z3596,Z5841⟩,⟨Z905,(R (R u45 Z2318 45) u61 61),(R (R Z4908 u32 32) u96 96),(R Z6739 u4 4)⟩,⟨(R u71 Z1172 71),Z2658,Z5185,Z7642⟩⟩,⟨⟨Z293,(R u100 Z1753 100),(R u57 Z3021 57),(R (R Z5614 u32 32) u96 96)⟩,⟨Z654,(R Z2131 u109 109),Z3759,(R (R Z6024 u4 4) u116 116)⟩,⟨Z958,(R u126 Z2393 126),(R (R Z4986 u32 32) u96 96),Z6923⟩,⟨(R u28 Z1291 28),(R u53 Z2735 53),(R (R Z5244 u32 32) u96 96),(R Z7779 u35 35)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R u104 (R u100 Z1849 100) 104),(R u62 Z3192 62),(R (R Z5650 u32 32) u96 96)⟩,⟨(R u71 Z742 71),(R Z2212 u11 11),Z3805,Z6248⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z2475 u40 40) u64 64),Z5045,Z7141⟩,⟨(R u28 (R u12 Z1402 12) 28),(R u126 Z2815 126),(R (R Z5314 u32 32) u96 96),(R u28 (R u12 Z1402 12) 28)⟩⟩,⟨⟨(R u12 Z456 12),(R Z1945 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5759⟩,⟨(R u65 Z853 65),(R u12 Z2252 12),Z3873,(R Z6528 u116 116)⟩,⟨Z1098,Z2581,(R (R Z5122 u32 32) u96 96),(R Z7379 u35 35)⟩,⟨(R u62 Z1518 62),(R (R Z2899 u40 40) u64 64),Z5380,(R u62 Z1518 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1706,(R u121 Z2961 121),Z5501⟩,⟨(R (R Z544 u67 67) u76 76),(R u104 (R u100 Z2074 100) 104),Z3708,Z5854⟩,⟨Z910,(R u62 (R u45 Z2356 45) 62),Z4927,(R (R Z6761 u4 4) u11 11)⟩,⟨Z1195,(R (R Z2664 u116 116) u123 123),Z5198,Z7686⟩⟩,⟨⟨(R Z297 u69 69),Z1763,(R u63 (R u57 Z3031 57) 63),(R (R Z5620 u32 32) u96 96)⟩,⟨Z675,Z2162,Z3764,Z6116⟩,⟨(R Z968 u67 67),(R u63 (R u45 Z2404 45) 63),Z5005,(R Z6957 u116 116)⟩,⟨(R (R Z1337 u89 89) u92 92),(R u62 (R u53 Z2777 53) 62),Z5262,(R Z7796 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R u104 (R u100 Z1857 100) 104),(R u126 Z3197 126),Z5714⟩,⟨(R u71 Z751 71),Z2233,Z3828,Z6313⟩,⟨(R u53 (R u29 Z1032 29) 53),Z2507,(R (R Z5060 u32 32) u96 96),(R Z7199 u11 11)⟩,⟨(R u28 Z1409 28),(R u53 Z2826 53),(R (R Z5345 u32 32) u96 96),(R u28 Z1409 28)⟩⟩,⟨⟨Z476,(R u104 (R u71 Z2010 71) 104),(R u126 Z3302 126),Z5772⟩,⟨Z879,(R u12 Z2261 12),Z3877,Z6597⟩,⟨Z1124,Z2592,Z5146,(R Z7442 u116 116)⟩,⟨(R u126 Z1545 126),(R u104 Z2912 104),Z5409,(R u126 Z1545 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1602 u93 93) u96 96) u127 127),(R u57 Z2939 57),(R (R Z5437 u32 32) u96 96)⟩,⟨(R Z487 u76 76),(R u71 Z2019 71),Z3456,Z5796⟩,⟨Z895,(R u100 Z2276 100),Z3882,(R Z6704 u116 116)⟩,⟨(R u71 Z1158 71),Z2611,Z5162,(R (R Z7499 u19 19) u116 116)⟩⟩,⟨⟨Z87,(R u100 Z1741 100),(R u62 (R u57 Z2972 57) 62),(R (R Z5603 u32 32) u96 96)⟩,⟨(R u45 (R u29 Z609 29) 45),(R u57 (R u45 Z2089 45) 57),Z3719,(R (R Z5964 u4 4) u11 11)⟩,⟨Z915,(R u62 Z2365 62),Z4955,(R (R Z6807 u4 4) u19 19)⟩,⟨Z1221,Z2671,Z5219,(R Z7730 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1799 100),(R u28 Z3091 28),(R (R Z5635 u32 32) u96 96)⟩,⟨Z701,Z2177,Z3782,(R Z6188 u11 11)⟩,⟨(R u28 Z988 28),(R (R Z2448 u109 109) u127 127),Z5014,Z7031⟩,⟨(R (R Z1388 u89 89) u92 92),(R u62 Z2787 62),Z5275,Z7850⟩⟩,⟨⟨(R u65 Z424 65),(R u53 (R u45 Z1879 45) 53),(R u126 Z3203 126),Z5740⟩,⟨(R Z808 u96 96),(R Z2241 u123 123),Z3839,(R Z6428 u19 19)⟩,⟨Z1077,(R u121 Z2541 121),(R (R Z5089 u32 32) u96 96),(R Z7264 u11 11)⟩,⟨(R u29 Z1461 29),Z2858,Z5366,(R u29 Z1461 29)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1694 65),(R u57 Z2946 57),Z5457⟩,⟨(R Z492 u76 76),(R u104 (R u100 Z2061 100) 104),Z3534,Z5804⟩,⟨Z902,(R Z2291 u76 76),(R (R (R u3 Z4201 3) u32 32) u96 96),(R Z6719 u4 4)⟩,⟨(R u71 Z1167 71),(R (R Z2637 u19 19) u35 35),Z5180,Z7536⟩⟩,⟨⟨Z247,(R u100 Z1749 100),(R u126 (R u121 Z2998 121) 126),(R (R Z5610 u32 32) u96 96)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u121 Z2119 121),Z3738,(R Z6008 u4 4)⟩,⟨Z948,(R u126 Z2388 126),(R (R Z4982 u32 32) u96 96),(R Z6855 u4 4)⟩,⟨(R Z1232 u96 96),Z2679,(R (R Z5240 u32 32) u96 96),Z7775⟩⟩,⟨⟨(R u71 Z361 71),(R u104 (R u100 Z1845 100) 104),(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R Z5641 u32 32) u96 96)⟩,⟨(R u71 Z733 71),Z2187,Z3789,(R (R Z6228 u11 11) u116 116)⟩,⟨(R Z1017 u92 92),(R Z2452 u127 127),Z5019,Z7064⟩,⟨(R (R Z1393 u89 89) u123 123),(R u126 Z2809 126),Z5304,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z440,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u126 Z3209 126),Z5750⟩,⟨(R u65 Z843 65),(R u12 Z2246 12),Z3861,Z6457⟩,⟨Z1082,(R Z2556 u117 117),(R (R Z5118 u32 32) u96 96),Z7303⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z2876 u127 127),Z5376,(R u62 (R u29 Z1507 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u65 Z1701 65),(R u121 Z2952 121),Z5471⟩,⟨(R (R Z540 u67 67) u76 76),(R u104 Z2070 104),Z3620,Z5844⟩,⟨Z906,Z2348,Z4919,(R (R Z6749 u4 4) u11 11)⟩,⟨(R u71 Z1174 71),(R (R Z2660 u116 116) u123 123),Z5190,(R Z7653 u35 35)⟩⟩,⟨⟨(R Z294 u69 69),(R u100 Z1754 100),(R u57 Z3022 57),(R (R Z5615 u32 32) u96 96)⟩,⟨Z657,Z2157,Z3760,(R Z6028 u4 4)⟩,⟨Z961,(R u126 Z2394 126),(R (R Z4988 u32 32) u96 96),Z6928⟩,⟨Z1313,(R (R u53 Z2740 53) u61 61),(R (R Z5245 u32 32) u96 96),(R Z7781 u35 35)⟩⟩,⟨⟨(R u71 Z365 71),(R u104 (R u100 Z1851 100) 104),(R u62 Z3193 62),Z5710⟩,⟨(R u71 Z745 71),Z2219,Z3806,(R Z6268 u35 35)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2477 u64 64),Z5049,(R Z7168 u116 116)⟩,⟨(R u28 Z1403 28),(R u126 Z2816 126),(R (R Z5341 u32 32) u96 96),(R u28 Z1403 28)⟩⟩,⟨⟨Z459,(R u104 Z1963 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5768⟩,⟨(R Z859 u89 89),Z2254,Z3874,(R Z6576 u35 35)⟩,⟨Z1101,Z2582,(R (R Z5124 u32 32) u96 96),Z7392⟩,⟨(R u62 Z1519 62),(R Z2900 u64 64),Z5383,(R u62 Z1519 62)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1712,(R (R u121 (R Z2964 u89 89) 121) u123 123),Z5506⟩,⟨(R Z545 u67 67),(R u104 (R u100 Z2075 100) 104),Z3710,Z5855⟩,⟨Z911,(R u62 (R u45 Z2358 45) 62),Z4931,(R (R (R Z6762 u4 4) u11 11) u116 116)⟩,⟨Z1209,(R Z2665 u123 123),Z5203,(R Z7703 u116 116)⟩⟩,⟨⟨(R Z298 u69 69),(R u100 Z1793 100),(R u57 Z3032 57),(R (R Z5622 u32 32) u96 96)⟩,⟨Z678,Z2163,Z3775,(R Z6172 u11 11)⟩,⟨(R Z969 u67 67),(R u63 Z2407 63),Z5006,(R Z6980 u116 116)⟩,⟨(R (R Z1338 u89 89) u92 92),(R u62 (R u53 Z2780 53) 62),Z5265,(R Z7817 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R u100 Z1859 100),(R u126 Z3198 126),Z5715⟩,⟨Z758,(R Z2236 u123 123),Z3829,Z6337⟩,⟨(R (R Z1070 u69 69) u93 93),(R u57 Z2509 57),Z5062,(R (R Z7223 u11 11) u19 19)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R u63 (R u53 Z2827 53) 63),(R (R Z5346 u32 32) u96 96),(R u28 (R u12 Z1410 12) 28)⟩⟩,⟨⟨Z483,(R u104 (R u71 Z2012 71) 104),(R u126 Z3304 126),Z5777⟩,⟨Z882,Z2269,Z3878,Z6600⟩,⟨Z1125,Z2596,Z5148,Z7460⟩,⟨(R u126 Z1546 126),(R u104 Z2914 104),(R (R Z5432 u32 32) u96 96),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1603 u93 93) u96 96) u127 127),(R u57 Z2940 57),(R (R Z5438 u32 32) u96 96)⟩,⟨(R Z488 u76 76),(R u71 Z2021 71),Z3458,Z5797⟩,⟨Z897,(R u100 Z2279 100),Z3883,Z6705⟩,⟨(R u71 Z1161 71),(R Z2612 u116 116),Z5163,(R Z7510 u116 116)⟩⟩,⟨⟨(R u100 Z183 100),Z1743,(R u126 (R u121 Z2992 121) 126),(R (R Z5605 u32 32) u96 96)⟩,⟨(R (R Z646 u69 69) u93 93),(R u57 (R u45 Z2095 45) 57),Z3722,(R Z5984 u4 4)⟩,⟨Z916,(R u62 Z2367 62),Z4959,(R (R (R Z6816 u4 4) u19 19) u116 116)⟩,⟨Z1227,Z2673,(R (R Z5236 u32 32) u96 96),(R Z7732 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z1805,(R Z3092 u64 64),(R (R Z5636 u32 32) u96 96)⟩,⟨Z702,Z2183,Z3784,(R Z6192 u11 11)⟩,⟨Z997,(R Z2449 u109 109),Z5015,(R Z7044 u11 11)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u62 Z2789 62),Z5296,(R Z7851 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z1898,(R u126 Z3206 126),Z5741⟩,⟨(R (R Z809 u76 76) u96 96),Z2242,Z3858,(R Z6440 u19 19)⟩,⟨Z1078,(R u121 Z2542 121),Z5092,(R Z7287 u11 11)⟩,⟨(R (R u29 Z1469 29) u61 61),(R (R Z2872 u117 117) u127 127),Z5370,(R (R u29 Z1469 29) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u65 Z1695 65),(R u57 Z2947 57),Z5464⟩,⟨Z531,(R u104 (R u100 Z2062 100) 104),Z3566,Z5809⟩,⟨Z903,(R u45 Z2310 45),(R (R (R u3 Z4317 3) u32 32) u96 96),(R Z6720 u4 4)⟩,⟨(R u71 Z1169 71),Z2652,Z5181,(R (R Z7586 u19 19) u116 116)⟩⟩,⟨⟨Z267,(R u100 Z1750 100),(R u63 (R u57 Z3019 57) 63),(R (R Z5611 u32 32) u96 96)⟩,⟨Z652,(R u121 Z2123 121),Z3741,(R Z6016 u4 4)⟩,⟨Z950,(R u126 Z2390 126),(R (R Z4984 u32 32) u96 96),Z6892⟩,⟨(R Z1234 u96 96),Z2681,(R (R Z5241 u32 32) u96 96),(R Z7776 u35 35)⟩⟩,⟨⟨(R u71 Z362 71),(R u100 Z1846 100),(R (R Z3123 u92 92) u116 116),(R (R Z5644 u32 32) u96 96)⟩,⟨(R u71 Z736 71),Z2188,Z3801,(R Z6232 u11 11)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z2453 u109 109) u127 127),Z5036,Z7073⟩,⟨(R u28 (R u12 Z1397 12) 28),(R u126 Z2812 126),Z5305,(R u28 (R u12 Z1397 12) 28)⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 Z3210 126),Z5754⟩,⟨(R u65 Z847 65),Z2248,Z3862,Z6460⟩,⟨Z1087,Z2560,(R (R Z5120 u32 32) u96 96),(R Z7351 u116 116)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z2877 u117 117) u127 127),Z5377,(R u62 (R u29 Z1509 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u65 Z1703 65),(R u121 Z2958 121),Z5479⟩,⟨(R (R Z541 u67 67) u76 76),(R u104 Z2071 104),Z3671,Z5845⟩,⟨Z907,(R u62 (R u45 Z2351 45) 62),Z4921,(R (R Z6755 u4 4) u11 11)⟩,⟨(R u71 Z1175 71),(R (R Z2661 u116 116) u123 123),(R (R Z5195 u32 32) u96 96),Z7659⟩⟩,⟨⟨(R Z295 u69 69),Z1755,(R u63 (R u57 Z3029 57) 63),(R (R Z5618 u32 32) u96 96)⟩,⟨Z663,Z2159,Z3762,(R Z6036 u11 11)⟩,⟨(R Z964 u67 67),Z2401,(R (R Z4989 u32 32) u96 96),Z6937⟩,⟨Z1331,(R (R u53 Z2741 53) u61 61),Z5258,Z7793⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1853 100),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5711⟩,⟨(R u71 Z748 71),Z2228,Z3826,Z6272⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z2480 u40 40) u64 64),Z5054,(R Z7184 u11 11)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R u126 Z2818 126),(R (R Z5342 u32 32) u96 96),(R u28 (R u12 Z1404 12) 28)⟩⟩,⟨⟨Z472,Z1975,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5769⟩,⟨Z864,(R u12 Z2255 12),Z3875,Z6580⟩,⟨Z1102,Z2585,(R (R Z5125 u32 32) u96 96),Z7399⟩,⟨(R u62 Z1520 62),(R (R Z2904 u40 40) u64 64),Z5388,(R u62 Z1520 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1729,(R u62 (R u57 Z2966 57) 62),(R (R Z5598 u32 32) u96 96)⟩,⟨(R u28 (R u12 Z558 12) 28),(R u104 Z2080 104),Z3713,Z5860⟩,⟨Z912,(R u62 Z2360 62),Z4935,(R Z6784 u4 4)⟩,⟨Z1212,Z2667,Z5205,Z7711⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1794 100),(R u57 Z3034 57),(R (R Z5623 u32 32) u96 96)⟩,⟨Z689,Z2164,Z3776,(R Z6176 u11 11)⟩,⟨Z970,(R u63 (R u45 Z2413 45) 63),Z5007,(R Z6990 u116 116)⟩,⟨(R Z1340 u92 92),(R u62 (R u53 Z2781 53) 62),Z5266,(R Z7827 u35 35)⟩⟩,⟨⟨(R u65 Z415 65),(R u104 (R u100 Z1862 100) 104),(R u126 Z3199 126),Z5732⟩,⟨(R u12 Z771 12),(R Z2238 u123 123),Z3830,Z6356⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R u57 (R u53 Z2512 53) 57),Z5070,(R Z7261 u11 11)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R u63 Z2830 63),(R (R Z5347 u32 32) u96 96),(R u28 (R u12 Z1414 12) 28)⟩⟩,⟨⟨Z484,(R u104 (R u71 Z2013 71) 104),(R (R Z3315 u96 96) u127 127),Z5780⟩,⟨Z891,(R u100 Z2270 100),Z3879,(R Z6652 u35 35)⟩,⟨Z1126,(R Z2607 u116 116),Z5150,Z7483⟩,⟨Z1553,(R Z2926 u116 116),(R (R Z5433 u32 32) u96 96),Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u65 Z1689 65),(R u57 Z2941 57),(R (R Z5440 u32 32) u96 96)⟩,⟨(R Z489 u76 76),(R u71 Z2022 71),Z3528,Z5799⟩,⟨Z899,(R u100 Z2282 100),Z3884,(R Z6712 u116 116)⟩,⟨(R u71 Z1163 71),(R Z2634 u35 35),Z5176,(R Z7520 u116 116)⟩⟩,⟨⟨(R u100 Z186 100),Z1744,(R u126 (R u121 Z2996 121) 126),(R (R Z5606 u32 32) u96 96)⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R u121 Z2112 121),Z3733,(R Z5988 u4 4)⟩,⟨Z945,(R u62 Z2368 62),(R (R Z4980 u32 32) u96 96),(R Z6818 u4 4)⟩,⟨(R Z1229 u96 96),Z2675,(R (R Z5237 u32 32) u96 96),(R Z7769 u35 35)⟩⟩,⟨⟨(R u71 Z332 71),Z1808,(R (R Z3118 u116 116) u123 123),(R (R Z5638 u32 32) u96 96)⟩,⟨Z703,Z2185,Z3786,(R (R Z6208 u11 11) u35 35)⟩,⟨Z999,(R (R Z2450 u109 109) u127 127),Z5016,(R Z7050 u11 11)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u62 Z2790 62),Z5300,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z1920 u69 69) u117 117),(R u126 Z3207 126),Z5744⟩,⟨(R (R Z810 u76 76) u96 96),Z2243,Z3859,(R (R Z6444 u19 19) u116 116)⟩,⟨Z1079,(R u121 Z2547 121),(R (R Z5116 u32 32) u96 96),(R (R Z7288 u11 11) u116 116)⟩,⟨(R (R u29 Z1470 29) u61 61),(R (R Z2873 u117 117) u127 127),Z5373,(R (R u29 Z1470 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u65 Z1698 65),(R (R u57 Z2948 57) u61 61),Z5466⟩,⟨Z535,(R u104 (R u100 Z2067 100) 104),Z3589,Z5814⟩,⟨Z904,(R (R u45 Z2316 45) u61 61),(R (R (R u3 Z4461 3) u32 32) u96 96),(R (R Z6731 u4 4) u11 11)⟩,⟨(R u71 Z1171 71),Z2655,Z5184,(R Z7641 u116 116)⟩⟩,⟨⟨Z290,(R u100 Z1752 100),(R u57 Z3020 57),(R (R Z5612 u32 32) u96 96)⟩,⟨Z653,(R u121 Z2125 121),Z3758,(R Z6020 u4 4)⟩,⟨Z952,(R u126 Z2391 126),(R (R Z4985 u32 32) u96 96),Z6897⟩,⟨(R u57 (R u29 Z1248 29) 57),Z2684,(R (R Z5242 u32 32) u96 96),(R Z7778 u35 35)⟩⟩,⟨⟨(R u71 Z363 71),(R u100 Z1848 100),(R u62 Z3191 62),(R (R Z5645 u32 32) u96 96)⟩,⟨(R u71 Z739 71),(R Z2210 u35 35),Z3803,(R Z6244 u19 19)⟩,⟨(R Z1019 u116 116),Z2454,Z5040,Z7078⟩,⟨(R u28 Z1398 28),(R u126 Z2813 126),Z5310,(R u28 Z1398 28)⟩⟩,⟨⟨(R u12 Z453 12),Z1931,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5758⟩,⟨(R u65 Z849 65),(R u12 Z2249 12),Z3863,(R Z6468 u35 35)⟩,⟨Z1088,Z2576,(R (R Z5121 u32 32) u96 96),Z7366⟩,⟨(R u62 (R u29 Z1510 29) 62),Z2885,Z5379,(R u62 (R u29 Z1510 29) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u65 Z1704 65),(R u121 Z2959 121),Z5497⟩,⟨(R (R Z543 u67 67) u76 76),(R u104 (R u100 Z2073 100) 104),Z3707,Z5850⟩,⟨Z908,(R u62 (R u45 Z2354 45) 62),(R (R Z4924 u32 32) u96 96),(R (R Z6760 u4 4) u11 11)⟩,⟨Z1182,(R (R Z2663 u116 116) u123 123),Z5197,Z7682⟩⟩,⟨⟨(R Z296 u69 69),Z1758,(R u63 (R u57 Z3030 57) 63),(R (R Z5619 u32 32) u96 96)⟩,⟨Z664,Z2161,Z3763,Z6041⟩,⟨(R Z966 u67 67),(R u45 Z2402 45),Z5002,Z6942⟩,⟨(R (R Z1336 u89 89) u92 92),(R u62 (R u53 Z2774 53) 62),Z5261,Z7795⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R u104 (R u100 Z1855 100) 104),(R u126 Z3195 126),Z5712⟩,⟨(R u71 Z749 71),Z2230,Z3827,Z6292⟩,⟨Z1023,Z2503,Z5058,(R Z7193 u11 11)⟩,⟨(R u28 (R u12 Z1408 12) 28),Z2825,(R (R Z5343 u32 32) u96 96),(R u28 (R u12 Z1408 12) 28)⟩⟩,⟨⟨Z473,(R u104 (R u71 Z2007 71) 104),(R u126 Z3301 126),Z5771⟩,⟨Z877,(R u12 Z2258 12),Z3876,Z6589⟩,⟨Z1123,Z2586,Z5145,(R Z7432 u116 116)⟩,⟨(R u126 Z1544 126),(R u104 Z2907 104),Z5401,(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z1739 100),(R u62 (R u57 Z2970 57) 62),(R (R Z5601 u32 32) u96 96)⟩,⟨(R u28 (R u12 Z562 12) 28),Z2083,Z3716,Z5866⟩,⟨Z913,(R u62 Z2362 62),(R (R Z4939 u32 32) u96 96),(R Z6794 u4 4)⟩,⟨Z1215,Z2668,(R (R Z5209 u32 32) u96 96),Z7722⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z1796 100),Z3071,(R (R Z5632 u32 32) u96 96)⟩,⟨Z699,Z2166,Z3778,(R Z6180 u11 11)⟩,⟨(R u28 Z981 28),Z2432,Z5009,Z6991⟩,⟨(R u28 Z1342 28),(R u62 Z2783 62),Z5270,Z7837⟩⟩,⟨⟨(R u65 Z418 65),(R (R u100 Z1868 100) u116 116),(R u126 Z3201 126),Z5736⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2239 u123 123),Z3833,(R Z6404 u19 19)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u57 (R u53 Z2518 53) 57),Z5071,(R Z7262 u11 11)⟩,⟨(R u29 Z1448 29),(R u63 (R u53 Z2836 53) 63),(R (R Z5349 u32 32) u96 96),(R u29 Z1448 29)⟩⟩,⟨⟨Z485,(R u71 Z2016 71),Z3335,Z5781⟩,⟨Z892,(R u100 Z2273 100),Z3880,(R Z6694 u116 116)⟩,⟨Z1127,(R Z2608 u116 116),Z5154,(R Z7484 u116 116)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R u57 Z2933 57),(R (R Z5434 u32 32) u96 96),(R u63 (R u29 Z1566 29) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18417 ok18417)
