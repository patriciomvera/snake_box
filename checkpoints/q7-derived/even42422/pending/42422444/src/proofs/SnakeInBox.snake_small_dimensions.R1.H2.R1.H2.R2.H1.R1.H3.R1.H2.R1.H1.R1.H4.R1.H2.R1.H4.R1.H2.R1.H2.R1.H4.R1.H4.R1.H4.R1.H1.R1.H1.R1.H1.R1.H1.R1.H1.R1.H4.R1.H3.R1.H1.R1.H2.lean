import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s38075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 56628003282983) (lf 9150449846254446313516) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535388921869) (lf 8412724216084984234060) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 138001058709546) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 13422362635) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 954873077803057204) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308438262711230546) (lf 15435874390) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056379) (lf 5534689831825006821388) (lf 2056379) (lf 2056379))) (node (node (lf 46732801187861) (lf 85769020932124) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259559) (lf 900822186095870010) (lf 12819259559) (lf 12819259559)) (node (lf 14832803997) (lf 1103473177297993736) (lf 14832803997) (lf 14832803997)) (node (lf 3211543) (lf 118759604551712) (lf 3211543) (lf 3211543))) (node (node (lf 990878240020267148) (lf 1116987273641295912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 1116998268758081600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1103509462121775126) (lf 16040927463) (lf 16040927463)) (lf 3490125))) (node (node (node (lf 1335443) (lf 10469212171) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 112161729380396) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1117004866230616140) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 1103509463866605616) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 704523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 112158642372660) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 15435874394) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 1237139) (lf 109961632350236) (lf 1237139) (lf 1237139)) (node (lf 34638576050203) (lf 1008908577555529786) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966964382) (lf 1130484879725854732) (lf 14966964382) (lf 14966964382)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 13422362664) (lf 10671579287) (lf 10671579287)) (node (lf 125358554317000) (lf 116561655005256) (lf 125358554317000) (lf 125358554317000)) (node (lf 57731273269289) (lf 1130534358689366042) (lf 57731273269289) (lf 57731273269289)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 11543429164) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1130534361105285182) (lf 958549) (lf 958549))) (node (node (lf 5435957261) (lf 868363) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 8456421428) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101272265) (lf 1117015861346893920) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 7969759128750899150860) (lf 3187075) (lf 3187075))) (node (node (lf 118759605059720) (lf 954848890023739420) (lf 118759605059720) (lf 118759605059720)) (node (lf 12685107357) (lf 102263037968442) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764496) (lf 1103509461450686476) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391789) (lf 1071957878195994672) (lf 3391789) (lf 3391789))) (node (node (lf 1335331) (lf 136347495612456) (lf 1335331) (lf 1335331)) (node (lf 1712329) (lf 1008916276150272072) (lf 1712329) (lf 1712329)) (node (lf 61030211084331) (lf 138004682096672) (lf 61030211084331) (lf 61030211084331)) (lf 3375461))) (node (node (node (lf 106507) (lf 102261695397895) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 1026915281496997932) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322191048) (lf 123151745499222) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1693419988264583272) (lf 1103512766159634536) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 774704901304713244) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 126452293746740) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 137997837049864) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 765693303332274196) (lf 3293449) (lf 3293449))) (node (node (lf 837756402579759242) (lf 1008892086894460956) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (node (lf 13134604255219359170596) (lf 1130525562193559572) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391803) (lf 8191327260602071187536) (lf 3391803) (lf 3391803))) (node (node (lf 29139809902627) (lf 900814488306352172) (lf 29139809902627) (lf 29139809902627)) (node (lf 50033081294923) (lf 9150539935839179931724) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676941) (lf 1103509463061299236) (lf 15906676941) (lf 15906676941)) (lf 3342703)))) (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 10847144907794660253702) (lf 8265042159511796252716) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12249124504285802504204) (lf 1008918475173527628) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1007735) (lf 1130522265135022122) (lf 1007735) (lf 1007735))) (node (node (lf 7527046280383705464964) (lf 112159514902604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 109958276907060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308438262711230484) (lf 8456585302) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1711434936395595868) (lf 6124985642184786214924) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14295408787) (lf 8486340029205837201436) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287270054) (lf 918836584605384762) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 69825498701915) (lf 1130500272620437512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 828755800930730020) (lf 3326231) (lf 3326231))) (node (node (lf 990895282651824268) (lf 426024) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5570650179) (lf 1116998269160849472) (lf 5570650179) (lf 5570650179)) (node (lf 15638257831) (lf 1103472078994309146) (lf 15638257831) (lf 15638257831)) (lf 3260753))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 954857685043019820) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449731147) (lf 1035944469373567060) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 138002266783818) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 737287) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1035944469373550644) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 16643981402) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975227999) (lf 8191048000041778364428) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14563860629) (lf 8265060165114212745244) (lf 14563860629) (lf 14563860629)) (node (lf 11585104751532957843482) (lf 1026922976333479994) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 1103472078054785036) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 1044936279760633894) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 112157300195368) (lf 14966579351) (lf 14966579351)) (node (lf 15503843529) (lf 109958277021768) (lf 15503843529) (lf 15503843529)) (node (lf 66527500509225) (lf 138000118136864) (lf 66527500509225) (lf 66527500509225)) (lf 3473755))) (node (node (node (lf 188423) (lf 116553870114827) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 1026915279752085548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 101553310987325458780586000) (lf 1026937270387376212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1103509465611436106) (lf 2007253) (lf 2007253))) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 737332) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189259) (lf 125352782151780) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 828759097855049740) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 85767947468828) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 900825484362317888) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 1130488178797658132) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3178801) (lf 999903583229689918) (lf 3178801) (lf 3178801))) (node (node (lf 3422904355) (lf 737320) (lf 3422904355) (lf 3422904355)) (node (lf 14564335817) (lf 13422641224) (lf 14564335817) (lf 14564335817)) (node (lf 58830516477995) (lf 1103478676735262756) (lf 58830516477995) (lf 58830516477995)) (lf 3506533))) (node (node (node (lf 1155211) (lf 12483387450) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 11543593004) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 136347495645270) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303956185273) (lf 828752500516749320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 8264916049926136627228) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 16643981364) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 138000521404464) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8191120062033862934548) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 10469851164) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1116998268757917760) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 1130488178931875862) (lf 15906676963) (lf 15906676963)) (lf 3277119)) (node (node (lf 55528894308389) (lf 1008900880973856812) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 1026932871938097228) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 1103478676869480486) (lf 1957999) (lf 1957999)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 9150485875051465343020) (lf 15503581351) (lf 15503581351)) (node (lf 14832771277) (lf 126457528238156) (lf 14832771277) (lf 14832771277)) (node (lf 1007715) (lf 1130534359763107882) (lf 1007715) (lf 1007715))) (node (node (lf 385041) (lf 1117004867103031372) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 954875276826345524) (lf 3288719399) (lf 3288719399)) (node (lf 14564368533) (lf 1026943867054456922) (lf 14564368533) (lf 14564368533)) (node (lf 2056381) (lf 7010429357724455305228) (lf 2056381) (lf 2056381))) (node (node (lf 14295408773) (lf 7822284264148849655836) (lf 14295408773) (lf 14295408773)) (node (lf 1107989973884518550) (lf 9150503897146556252218) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451415) (lf 1130517864806744072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 13758963845) (lf 8265060189303468556360) (lf 13758963845) (lf 13758963845)) (node (lf 16040911015) (lf 1130500273828397082) (lf 16040911015) (lf 16040911015)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 327687) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 116556688965716) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 134705745166440) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 9329164378) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 116556688949300) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 125359358771296) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529118) (lf 828752500785184780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416360585) (lf 112160655638556) (lf 12416360585) (lf 12416360585)) (node (lf 105015911211163) (lf 1008908578226700346) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600452128) (lf 1130500272888872972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 7453277332776530870314) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793629) (lf 116554273030184) (lf 53328528793629) (lf 53328528793629)) (node (lf 15436726472) (lf 1008916274136957000) (lf 15436726472) (lf 15436726472)) (node (lf 136904835915977) (lf 138001460477984) (lf 136904835915977) (lf 136904835915977)) (lf 3277151))) (node (node (node (lf 9740061023700435124228) (lf 1138740) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1417261) (lf 94566456442924) (lf 1417261) (lf 1417261)) (node (lf 12396644407632368042000) (lf 126458065109076) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800679) (lf 1130525566220091472) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 85765396955164) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 15033172020) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905947) (lf 126452293779558) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 1044936278015803404) (lf 3416479) (lf 3416479))) (node (node (lf 85231410240267290920763402) (lf 85769021210652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 9150485886046581620800) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181492323) (lf 1130494775867523092) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 999917876880851032) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 15638012041) (lf 13422805064) (lf 15638012041) (lf 15638012041)) (node (lf 109412288167125515646877738) (lf 138001058660388) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309929))) (node (node (node (lf 1155085) (lf 105560230330379) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 11543756844) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107603027) (lf 123152416637014) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812229816) (lf 828755799051681800) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 7822284280641524072506) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241820749) (lf 138004682154094) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 828747003898052630) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 837764092583575592) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 12885639232) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130496975025029142) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 125905692565637) (lf 7084387488397454164012) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 112158642454604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438291535) (lf 1130507971215212582) (lf 69826438291535) (lf 69826438291535)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 918828888023990316) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738445) (lf 1117004865827848268) (lf 14832738445) (lf 14832738445)) (node (lf 811059) (lf 1130517867491098672) (lf 811059) (lf 811059))) (node (node (lf 647179) (lf 14228217940) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 1026932871938015284) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315822162) (lf 123153758814298) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2105533) (lf 8191020978444014092300) (lf 2105533) (lf 2105533))) (node (node (lf 1252017190627065862) (lf 9150449837458353291292) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16711688377) (lf 954865382698156090) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 1103509461182251016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490077) (lf 828755801064947750) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 12885426216) (lf 6375596059) (lf 6375596059)) (node (lf 15369674957) (lf 954873077937373256) (lf 15369674957) (lf 15369674957)) (node (lf 57731273498697) (lf 1130517866014703642) (lf 57731273498697) (lf 57731273498697)) (lf 3539285))) (node (node (node (lf 1122437) (lf 900814492802809900) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1008900880974135340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 116555346821204) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 1130517868430622782) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 126450683002932) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 1117015860944126048) (lf 136903762026697) (lf 136903762026697)) (node (lf 17249018081) (lf 7453232280287582666764) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165137297544) (lf 954848888949997596) (lf 101165137297544) (lf 101165137297544)) (node (lf 9224218816401005428890) (lf 125356808634426) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490649) (lf 1130514566540247052) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195179) (lf 8560289142783976652842) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 123151745466408) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852041) (lf 8412724213885960978504) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093896) (lf 138003205521440) (lf 136355080093896) (lf 136355080093896)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 954865384912748602) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964965) (lf 1008900882987483180) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085556937) (lf 116556689129556) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040055) (lf 1103509466550960216) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 85767947091996) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 15301640244) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 16643981418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 8560262104693537964044) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 10469720092) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575611) (lf 112163071557696) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 1130507970007253012) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 1071984267011932264) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 136347495776296) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 8412670172889455689804) (lf 14564270217) (lf 14564270217)) (node (lf 7315742765) (lf 1103496268921569316) (lf 7315742765) (lf 7315742765)) (lf 3506539))) (node (node (node (lf 81000834017446539126980612) (lf 109957203165195) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1116994970222805044) (lf 130304007577765) (lf 130304007577765)) (node (lf 14228807826) (lf 1035953265466703958) (lf 14228807826) (lf 14228807826)) (node (lf 1040507) (lf 999900281473581064) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 85767678754844) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 105565599039546) (lf 12819308695) (lf 12819308695)) (node (lf 15101305045) (lf 1130488177992351752) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 101165404782618) (lf 3326223) (lf 3326223))) (node (node (lf 10478164982626875768844) (lf 1008900880973791272) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115557171377) (lf 1026926275271098432) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012188368994) (lf 1130514567211335702) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3547567)) (node (node (lf 125355399856260) (lf 9150422824656682041388) (lf 125355399856260) (lf 125355399856260)) (node (lf 13826089098) (lf 112157300310092) (lf 13826089098) (lf 13826089098)) (node (lf 16040902862) (lf 1103509463195516966) (lf 16040902862) (lf 16040902862)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 10846892702916925472774) (lf 864785694911365164) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 59928820162573) (lf 1008918473831350348) (lf 59928820162573) (lf 59928820162573)) (node (lf 974965) (lf 1130507971483648042) (lf 974965) (lf 974965))) (node (node (lf 112711552966797) (lf 13422911560) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 109956934729780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 126452293746774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007725) (lf 5682263784414951669772) (lf 1007725) (lf 1007725))) (node (node (lf 10182836931262867980292) (lf 7527109337371195686940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12013854871) (lf 8265042167208377647162) (lf 12013854871) (lf 12013854871)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 122058139484192) (lf 3227927) (lf 3227927))) (node (node (lf 990895282651873428) (lf 94566456066088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151792) (lf 105561572851776) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777063) (lf 1130531059885998102) (lf 131407277777063) (lf 131407277777063)) (lf 3178833))) (node (node (node (lf 89070240874628) (lf 10470121500) (lf 89070240874628) (lf 89070240874628)) (node (lf 57727649128485) (lf 9150503889449974857772) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 116554273046612) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130531061630828592) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 8456421387) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 116554004594740) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 868442) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941693) (lf 828747003226963980) (lf 1941693) (lf 1941693))) (node (node (lf 1302679) (lf 7822338307344378200092) (lf 1302679) (lf 1302679)) (node (lf 32439015923739) (lf 12482953274) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1130485979237498892) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 936849888703545382) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 954875276826345512) (lf 12819095707) (lf 12819095707)) (node (lf 116561924391044) (lf 9150539933640156676168) (lf 116561924391044) (lf 116561924391044)) (node (lf 66527500738633) (lf 134701180551200) (lf 66527500738633) (lf 66527500738633)) (lf 3359067))) (node (node (node (lf 1220741) (lf 1116987274916986924) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 1116987273641639980) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 123159530176596) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 1130517869235929162) (lf 958517) (lf 958517))) (node (node (lf 2214731785) (lf 1138794) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 123151745499188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950553) (lf 126459138850916) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 8191120057635816423436) (lf 3195139) (lf 3195139))) (node (node (lf 118759605043336) (lf 116558702215196) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559213) (lf 136351925076026) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 1044912087619141644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440941) (lf 8560262124484747264048) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 8456421416) (lf 2617548835) (lf 2617548835)) (node (lf 1777865) (lf 1026930673317609544) (lf 1777865) (lf 1777865)) (node (lf 59930564976683) (lf 1103473179177041956) (lf 59930564976683) (lf 59930564976683)) (lf 3391845))) (node (node (node (lf 221195) (lf 102261695397899) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 126455380754476) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8265082710607389065360) (lf 125351037190230) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1693419988264583256) (lf 1130534363923857512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 7527046286976412385308) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 868404) (lf 1466515) (lf 1466515)) (node (lf 6510321755) (lf 137998105485324) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 101165002129428) (lf 3326217) (lf 3326217))) (node (node (lf 837755303000948874) (lf 125354795368476) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819325103) (lf 1008911876090413120) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426148) (lf 1103509461987557396) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506491) (lf 8781695136252470034526) (lf 3506491) (lf 3506491))) (node (node (lf 55528894275619) (lf 918828887084269612) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 954875279644983372) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676909) (lf 1044925281758674980) (lf 15906676909) (lf 15906676909)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 8412616112101741101100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027432139) (lf 1026932872340865100) (lf 14027432139) (lf 14027432139)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 7527046286980976582794) (lf 1008918476045942860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 13422362676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564368595) (lf 16643981398) (lf 14564368595) (lf 14564368595)) (node (lf 2105595) (lf 6272559594774731063308) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 837755299711893532) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287270038) (lf 8265060181606887161914) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701911) (lf 138001058430984) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 7969759141945038684196) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 136347495333928) (lf 1302559) (lf 1302559)) (node (lf 6644392003) (lf 7822338331533634011208) (lf 6644392003) (lf 6644392003)) (node (lf 16040911075) (lf 1130493676758532122) (lf 16040911075) (lf 16040911075)) (lf 3293521))) (node (node (node (lf 2483101701) (lf 102263909990440) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 8265096202707324796972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449862223) (lf 116555346788436) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 138002669437008) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 737291) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 116555346772020) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1032282) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975227967) (lf 8781343810401557757964) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416376969) (lf 8412634117704157593628) (lf 12416376969) (lf 12416376969)) (node (lf 11585104749883086422042) (lf 102261695660090) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287299617) (lf 1130493675819008012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 1071957877524906022) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 13690830888) (lf 14966841503) (lf 14966841503)) (node (lf 1687752) (lf 13422477384) (lf 1687752) (lf 1687752)) (node (lf 13282196222757367775272) (lf 138000520839200) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3490139))) (node (node (node (lf 319495) (lf 5771788299) (lf 319495) (lf 319495)) (node (lf 837765199746654346) (lf 94565114265644) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12396576851988690042896) (lf 125358553464916) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 1130531063375659082) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 16644137080) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 136347495645236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189211) (lf 136354743648356) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 7969786150348663422988) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 1008892084881113116) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 8265042170506912530496) (lf 69823350956091) (lf 69823350956091)) (node (lf 1859683) (lf 137998641659924) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 1044946176573243466) (lf 3211569) (lf 3211569))) (node (node (lf 6644129827) (lf 8456454184) (lf 6644129827) (lf 6644129827)) (node (lf 15638077641) (lf 1117002666804592712) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609034) (lf 792723702625468452) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539301))) (node (node (node (lf 1269899) (lf 102263910547514) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1116987273641803820) (lf 103915728511147) (lf 103915728511147)) (node (lf 1008921229187940496) (lf 8456454230) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136904835801273) (lf 7969732104954111623176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 8412490002516081475612) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 1032244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321749) (lf 138001460928574) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 936849887495585812) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 85770363551772) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 105561572687936) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638241445) (lf 137998775877654) (lf 15638241445) (lf 15638241445)) (lf 3309887)) (node (node (lf 55528894341157) (lf 94565113954348) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 112157300277324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 1130500274633703462) (lf 69826438324327) (lf 69826438324327)) (lf 3506547)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 900814491930394668) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906513101) (lf 9150621000632472748108) (lf 15906513101) (lf 15906513101)) (node (lf 1007699) (lf 138001058758704) (lf 1007699) (lf 1007699))) (node (node (lf 647185) (lf 116554004594699) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 112155958018100) (lf 4228259887) (lf 4228259887)) (node (lf 14832803989) (lf 123152416637018) (lf 14832803989) (lf 14832803989)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670533) (lf 864776896402423836) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581241) (lf 954865381355978810) (lf 1581241) (lf 1581241)) (node (lf 69825364451407) (lf 1103500665089097736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 8560081973902582349860) (lf 3293467) (lf 3293467))) (node (node (lf 6375612447) (lf 1116994970222805032) (lf 6375612447) (lf 6375612447)) (node (lf 15369674953) (lf 918844282260521032) (lf 15369674953) (lf 15369674953)) (node (lf 9076870068535266394278) (lf 138001058578458) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 327691) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 9150539918246993887276) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 1008922871206723668) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 138004280049768) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 6040502324) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1026943868799320160) (lf 66526963769417) (lf 66526963769417)) (node (lf 14093884496544902529086) (lf 7969732107153134878732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14563844233) (lf 9150503880653881835548) (lf 14563844233) (lf 14563844233)) (node (lf 9224227824150620029098) (lf 123157785346106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944727638820388896) (lf 134702523580428) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326247) (lf 7969786166841337839658) (lf 3326247) (lf 3326247))) (node (node (lf 35736342732817) (lf 1008922871206674472) (lf 35736342732817) (lf 35736342732817)) (node (lf 1884366) (lf 109958277054536) (lf 1884366) (lf 1884366)) (node (lf 136904835899593) (lf 138002265882656) (lf 136904835899593) (lf 136904835899593)) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 900822184887795723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1008900881645305900) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 1035944470984310868) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 1103509466014089296) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 918820090991149084) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 1117015860944044084) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 136354877866086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 10469687324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 918839882871832640) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 1130496974890811412) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 1044953873154637912) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 1117018059967332392) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 954875276960628812) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1130507971080994852) (lf 1941613) (lf 1941613)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 12885426187) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1116987274044571692) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 15033172054) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 828759097586614280) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 774704906270769180) (lf 12013723795) (lf 12013723795)) (node (lf 12819308723) (lf 864793388808405050) (lf 12819308723) (lf 12819308723)) (node (lf 6241820701) (lf 1130480481410842632) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521685) (lf 954857684640038952) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421873) (lf 105561572720704) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 1130500273559961622) (lf 61029942616103) (lf 61029942616103)) (lf 3440961)) (node (node (lf 94569074278532) (lf 837764094731173932) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263389532298) (lf 1008918473160212556) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503516619794991923246) (lf 1130514568285077542) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 900805696709787676) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 8265060173910305767468) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906480269) (lf 112158642618444) (lf 15906480269) (lf 15906480269)) (node (lf 679987) (lf 1103500667773452336) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 116556688949259) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 112157300195380) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 125351439925338) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 8559955859918876213260) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 7527172387765978988572) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 15034212558) (lf 1130531058946473992) (lf 15034212558) (lf 15034212558)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 954873077803057192) (lf 4228112407) (lf 4228112407)) (node (lf 14295867525) (lf 954873078205808712) (lf 14295867525) (lf 14295867525)) (node (lf 57731273498665) (lf 1130522264061280282) (lf 57731273498665) (lf 57731273498665)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 94564040146951) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1026915279752052780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 14227816532) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 1130522266477199422) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 7114244148) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564368585) (lf 123153758896224) (lf 14564368585) (lf 14564368585)) (node (lf 17249018049) (lf 828755799320117260) (lf 17249018049) (lf 17249018049))) (node (node (lf 118757323341960) (lf 8265096193911231774748) (lf 118757323341960) (lf 118757323341960)) (node (lf 9224227823600260169882) (lf 126456320278586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 1130517865075179532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244331) (lf 909828291610361904) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164884652048) (lf 125351037157416) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874249) (lf 1008916274808094792) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 138003608223776) (lf 136355080077512) (lf 136355080077512)) (lf 3490145))) (node (node (node (lf 13490069641) (lf 102260353220619) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 1026915280154820652) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724066449) (lf 136353669906516) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023655) (lf 1044953869060997208) (lf 2023655) (lf 2023655))) (node (node (lf 936845489248239752) (lf 1008892084880736284) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187619) (lf 1117018059967332404) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357895706) (lf 1032298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 8781325800401094754324) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 85770363420700) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 918839885556187200) (lf 106115691405487) (lf 106115691405487)) (node (lf 59930162520101) (lf 1130514567077117972) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506485) (lf 8191291228506517274698) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 8456585256) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 8486457149184428113996) (lf 15638012041) (lf 15638012041)) (node (lf 7315693645) (lf 1130517866685792292) (lf 7315693645) (lf 7315693645)) (lf 3162479))) (node (node (node (lf 95118293082253) (lf 109960491647048) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 105560230330420) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 125351439925334) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 1044936277747367944) (lf 1007723) (lf 1007723))) (node (node (lf 7748434236364146507923) (lf 85767947190300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577454265) (lf 9150449853951027707962) (lf 16577454265) (lf 16577454265)) (node (lf 15101305037) (lf 137997836353544) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 828753601236353050) (lf 3195157) (lf 3195157))) (node (node (lf 86322065875085) (lf 1035922479140667432) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 125357211287616) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400238713586335782) (lf 1130517865746268182) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 864785692495446060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 13690945612) (lf 1679437) (lf 1679437)) (node (lf 16040902830) (lf 1130531060959739942) (lf 16040902830) (lf 16040902830)) (lf 3539321))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 7822320301741961707564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285802504266) (lf 123158993305676) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 958563) (lf 1130514568553513002) (lf 958563) (lf 958563))) (node (node (lf 6346382602072256233604) (lf 954875280517398604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 109957203165236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486623764) (lf 868438) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007709) (lf 666609712812425228) (lf 1007709) (lf 1007709))) (node (node (lf 10182981046450943836164) (lf 837755298638151708) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819161239) (lf 900822187169611834) (lf 12819161239) (lf 12819161239)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 990895282651873420) (lf 5771788328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231119024) (lf 136352327729216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577798375) (lf 1130534358420930582) (lf 16577798375) (lf 16577798375)) (lf 3211601))) (node (node (node (lf 1089541) (lf 94560953106439) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 918828890439909420) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1008922871206690900) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 1130534360165761072) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 123154631229530) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 116554273030196) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 136347495776346) (lf 66526426882133) (lf 66526426882133)) (node (lf 1810621) (lf 7010456379322219577356) (lf 1810621) (lf 1810621))) (node (node (lf 10134659209) (lf 918820091662532636) (lf 10134659209) (lf 10134659209)) (node (lf 11585104751532957909034) (lf 1116994970223034426) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326241) (lf 972878685722574886) (lf 3326241) (lf 3326241))) (node (node (lf 14966579355) (lf 112156226453544) (lf 14966579355) (lf 14966579355)) (node (lf 125358017413252) (lf 109957203279944) (lf 125358017413252) (lf 125358017413252)) (node (lf 66527500738601) (lf 137999715434528) (lf 66527500738601) (lf 66527500738601)) (lf 3391835))) (node (node (node (lf 1351813) (lf 102263909990452) (lf 1351813) (lf 1351813)) (node (lf 102816082649251) (lf 94566456410156) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750395977) (lf 9150593983432754987092) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 1130522267282505802) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 136348770959466) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 125351037190196) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885001) (lf 15301689444) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 8560054939110678544396) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 12483280954) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 1130534357749841932) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 8781623053369664536624) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 123151745499176) (lf 2885984291) (lf 2885984291)) (node (lf 1908937) (lf 125357748158536) (lf 1908937) (lf 1908937)) (node (lf 61030076801067) (lf 1130494776941264932) (lf 61030076801067) (lf 61030076801067)) (lf 3424613))) (node (node (node (lf 352267) (lf 102263910383674) (lf 352267) (lf 352267)) (node (lf 11068532857727317475340) (lf 9150620983040286703660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 941365585509941392) (lf 7114276950) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988130267224) (lf 5460866824533992112136) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3422740499) (lf 7822194192156302082076) (lf 3422740499) (lf 3422740499)) (node (lf 12550824099) (lf 136347495776308) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 137998776573974) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765))) (node (node (lf 837756402512576650) (lf 126454307012636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325087) (lf 105560230510656) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418583777316) (lf 1130531059751780372) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3522875)) (node (node (lf 29140078370853) (lf 94563771777068) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 112156226535500) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 1130534359360454692) (lf 15906480301) (lf 15906480301)) (lf 3359091)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 900814490588217388) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 125358016593996) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 1103509463463952426) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1117002666804314164) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1032278) (lf 14832804051) (lf 14832804051)) (node (lf 2056429) (lf 6493920523659648335884) (lf 2056429) (lf 2056429))) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675349635222) (lf 918836585679126586) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825498701903) (lf 1130507969201946632) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195163) (lf 8560054952304818077732) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 102260621656104) (lf 2214846491) (lf 2214846491)) (node (lf 14295867593) (lf 918844280918343752) (lf 14295867593) (lf 14295867593)) (node (lf 15504007335) (lf 1130494776270176282) (lf 15504007335) (lf 15504007335)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 126453166161960) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8486457131592242069548) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 14227783764) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 138003206307928) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1138778) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 14227767348) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 136347898544218) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975096895) (lf 765688905285763084) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14563860617) (lf 8486421093999130017820) (lf 14563860617) (lf 14563860617)) (node (lf 105016045559979) (lf 12482986042) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738600517712) (lf 1130494775330652172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 8560262118987189125158) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 1117004865827602472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15436726472) (lf 1117002666804428872) (lf 15436726472) (lf 15436726472)) (node (lf 136904835916005) (lf 16443179040) (lf 136904835916005) (lf 136904835916005)) (lf 3539291))) (node (node (node (lf 1122313) (lf 6040223755) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 11543461932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502292496) (lf 1026937271729553492) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 1071967769841221706) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1032203) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 8456454196) (lf 105564995961004) (lf 105564995961004)) (node (lf 51133398212635) (lf 15301853284) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 8560081960708442816524) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 1026906483659030556) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956079) (lf 900825485704495168) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913040483) (lf 1103472078591655956) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 999913478834339920) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 123152416636968) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 109959619362888) (lf 14027399305) (lf 14027399305)) (node (lf 109412288176133265261609002) (lf 1130500274499485732) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359079))) (node (node (node (lf 1400971) (lf 105558888153099) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 94566456573996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1026943867054456918) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 828753600028393480) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 8486276978811053899804) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 136347898544180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 138002266234954) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8781505944386189901844) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521691) (lf 136349911810076) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926223028272) (lf 1008911876090445888) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 1130493676490096662) (lf 15906676901) (lf 15906676901)) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 11543150636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 13690912844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 134702523793446) (lf 61030076833871) (lf 61030076833871)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 7822338316140471222316) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432077) (lf 1035940072937799756) (lf 14027432077) (lf 14027432077)) (node (lf 1007667) (lf 1130507971886301232) (lf 1007667) (lf 1007667))) (node (node (lf 253963) (lf 116554273030155) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 112156226453556) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 15033172058) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105581) (lf 7674512144379207122956) (lf 2105581) (lf 2105581))) (node (node (lf 954848892909928580) (lf 864776897476165660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 954865381624414266) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 1130522262853320712) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 999900283352629284) (lf 3375389) (lf 3375389))) (node (node (lf 2080595991) (lf 102263037575208) (lf 2080595991) (lf 2080595991)) (node (lf 14295834757) (lf 112163608428616) (lf 14295834757) (lf 14295834757)) (node (lf 1908841) (lf 1130507970409906202) (lf 1908841) (lf 1908841)) (lf 3473749))) (node (node (node (lf 10000343173) (lf 1138728) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 954857687458938924) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695947) (lf 1026937269984641108) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 15033524320) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 123151745466420) (lf 16040583343) (lf 16040583343)) (node (lf 123709622493385) (lf 126458870415456) (lf 123709622493385) (lf 123709622493385)) (node (lf 14093884496544902398014) (lf 8560027917512914272268) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14564139157) (lf 918820094346887196) (lf 14564139157) (lf 14564139157)) (node (lf 9224227824150620029082) (lf 1008908579568877626) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025212121) (lf 138001058463756) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408169) (lf 8560081977201117233194) (lf 3408169) (lf 3408169))) (node (node (lf 53328528777233) (lf 14227767336) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 13422510152) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 138002668584992) (lf 136355080093924) (lf 136355080093924)) (lf 3375457))) (node (node (node (lf 79791760605864921497911300) (lf 900822189384204346) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 14227947604) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 1130534362313244752) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 954848888546983964) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 123153758814260) (lf 105564995944592) (lf 105564995944592)) (node (lf 50033349713947) (lf 15436071014) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 8191264172823892541452) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 1026906483659063324) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732696719620923834398) (lf 8265060184905422045248) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15369789603) (lf 134702523645972) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 1071975470918910040) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 15435874344) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 954875277229064268) (lf 14027399305) (lf 14027399305)) (node (lf 7315742821) (lf 1103492970386636836) (lf 7315742821) (lf 7315742821)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 105561572507659) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 102261695397940) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 1117015860944044118) (lf 5839151171) (lf 5839151171)) (node (lf 9445854496202495295672) (lf 7969786148149640167432) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161207443) (lf 918820090991247388) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 864793389076840506) (lf 12416606375) (lf 12416606375)) (node (lf 6241755165) (lf 1130484879457419272) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 999900282413105174) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875818004) (lf 94563771711528) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365607) (lf 138001058545686) (lf 61029808365607) (lf 61029808365607)) (lf 3506497)) (node (node (lf 125355869642914) (lf 837764095804915756) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263389532298) (lf 1026932871938129996) (lf 113263389532298) (lf 113263389532298)) (node (lf 13503584176538449985582) (lf 1130517866820010022) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 85767946993675) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 8412634126500250615852) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132620) (lf 136353133035596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111830139851395718072385586) (lf 1130522265537675312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647199) (lf 6040502283) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 13690830900) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856315822102) (lf 15301640282) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 2007261) (lf 8781316788803793485836) (lf 2007261) (lf 2007261))) (node (node (lf 1252047977422446598) (lf 900805693421453340) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 34638576115755) (lf 9150539925943575281722) (lf 34638576115755) (lf 34638576115755)) (node (lf 15034212510) (lf 1130534357481406472) (lf 15034212510) (lf 15034212510)) (node (lf 3178785) (lf 7969786164642314584102) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 109956934729768) (lf 6375596055) (lf 6375596055)) (node (lf 15369609349) (lf 8265096218100487585864) (lf 15369609349) (lf 15369609349)) (node (lf 66527500755017) (lf 1130525562596212762) (lf 66527500755017) (lf 66527500755017)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 94567328858156) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 1035922479141011500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1117009263874228308) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 1130525565012131902) (lf 991349) (lf 991349))) (node (node (lf 2214731789) (lf 15435874315) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 704564) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 136354475212896) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 7010528436916257636364) (lf 17248821441) (lf 17248821441))) (node (node (lf 118759605059732) (lf 8412670146501176623132) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953559227) (lf 12483117114) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 1103500665357533196) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260715) (lf 972878686393663536) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919820304) (lf 7114244136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 123158724870216) (lf 57730333745161) (lf 57730333745161)) (node (lf 61030211084387) (lf 134705744511008) (lf 61030211084387) (lf 61030211084387)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 102260621656075) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416805) (lf 125355869110316) (lf 59926672416805) (lf 59926672416805)) (node (lf 123709085556881) (lf 14228111444) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 1130534362850115672) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1026906483658653724) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 125352782102580) (lf 3557187603) (lf 3557187603)) (node (lf 104576584816600607743361050) (lf 136347898544234) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 6272586620770541846548) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 8412724189696705167388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 954868680159297600) (lf 106115691405471) (lf 106115691405471)) (node (lf 13134604257418583777378) (lf 1130517865612050452) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522869) (lf 8560262138778398425162) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 16643981352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 954875278302806092) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693613) (lf 1103500666968145956) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 112710479126669) (lf 109960491778120) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 12885426228) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 15301640278) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007707) (lf 1071957875511640072) (lf 1007707) (lf 1007707))) (node (node (lf 1220629) (lf 1008892084880834588) (lf 1220629) (lf 1220629)) (node (lf 12416508055) (lf 864793391492759610) (lf 12416508055) (lf 12416508055)) (node (lf 15101304989) (lf 1103472077786349576) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 999900282681540634) (lf 3227925) (lf 3227925))) (node (node (lf 103914386137229) (lf 94565113888808) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 126456722931776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257891) (lf 1130522263792844822) (lf 15638257891) (lf 15638257891)) (lf 3195211)) (node (node (lf 125355869642884) (lf 864785693569187884) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140427) (lf 1117004865827717196) (lf 51132727140427) (lf 51132727140427)) (node (lf 131407076245678) (lf 1130534359494672422) (lf 131407076245678) (lf 131407076245678)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 10847144904496058220550) (lf 900814489246040108) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601153036) (lf 9150593979034708475980) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 958547) (lf 1130517867088445482) (lf 958547) (lf 958547))) (node (node (lf 7526974222789667537028) (lf 112156226453515) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 1008916274136809524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12544308438262509879316) (lf 136347495776342) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 893021) (lf 6051198665889813790732) (lf 893021) (lf 893021))) (node (node (lf 10537312403) (lf 8264979100320919928860) (lf 10537312403) (lf 10537312403)) (node (lf 855785096216887446) (lf 109963645616186) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690034775) (lf 1103478674856214536) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463))) (node (node (lf 8117414155484147122316) (lf 123151745187880) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620096901296) (lf 12885934144) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805324288167) (lf 137999044313114) (lf 135805324288167) (lf 135805324288167)) (lf 3244369))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 954857684774584364) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1026937269984608340) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 138001461477438) (lf 2056439) (lf 2056439))) (node (node (lf 1433745) (lf 9329000538) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1008922871206674484) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 8456585306) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445858999802391134396) (lf 7453178237092054122508) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12416376981) (lf 918820091930968092) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751532957909018) (lf 1008908577555562554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 137998104789004) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 1008918473160097832) (lf 12819095703) (lf 12819095703)) (node (lf 125358554284164) (lf 1008916274136924232) (lf 125358554284164) (lf 125358554284164)) (node (lf 57731139051561) (lf 137999849668640) (lf 57731139051561) (lf 57731139051561)) (lf 3440987))) (node (node (node (lf 73735) (lf 109955995041803) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1008900880974168108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750363153) (lf 1008922873220038740) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 1130525565817438282) (lf 2007269) (lf 2007269))) (node (node (lf 5435957257) (lf 9329164394) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 7114276916) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 1117018059967381604) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 8781415867995595816972) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 954848891365916700) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 1116994970625966138) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 1130485979774369812) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522861) (lf 972881985465417790) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 7114276904) (lf 2886000675) (lf 2886000675)) (node (lf 1646729) (lf 126457259802696) (lf 1646729) (lf 1646729)) (node (lf 61030076604459) (lf 1130496975964553252) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 614411) (lf 12482723851) (lf 614411) (lf 614411)) (node (lf 11068532859376786243596) (lf 1035922480751755308) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322190992) (lf 737366) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185305) (lf 936823494652723208) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570224147) (lf 774704903854850076) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 8456585268) (lf 12550824083) (lf 12550824083)) (node (lf 6241869901) (lf 137999716098084) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 828753600833699860) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1035913684658733084) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 12885606464) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15638241507) (lf 1130534358286712852) (lf 15638241507) (lf 15638241507)) (lf 3244351)) (node (node (lf 55528357437477) (lf 94564040212524) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 1008918473160179788) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307430383788) (lf 1130496976098770982) (lf 130307430383788) (lf 130307430383788)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 109962706092076) (lf 15503515811) (lf 15503515811)) (node (lf 13758980237) (lf 1026932873683042380) (lf 13758980237) (lf 13758980237)) (node (lf 974899) (lf 1130531061228175402) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 13691347020) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 109959619084340) (lf 3288719403) (lf 3288719403)) (node (lf 14295916693) (lf 136347898544214) (lf 14295916693) (lf 14295916693)) (node (lf 2056413) (lf 828743704692031500) (lf 2056413) (lf 2056413))) (node (node (lf 14295474325) (lf 837755301054070812) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287171734) (lf 112162668904506) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701855) (lf 1130514566271811592) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244315) (lf 828759099465662500) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 102261695397928) (lf 2214846487) (lf 2214846487)) (node (lf 15369609417) (lf 918844281186779208) (lf 15369609417) (lf 15369609417)) (node (lf 16577847527) (lf 1130496975293464602) (lf 16577847527) (lf 16577847527)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 9329000488) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 954857686116761644) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712335) (lf 1117009263874195540) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 138003608961118) (lf 2056419) (lf 2056419))) (node (node (lf 1695883) (lf 8456454155) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1117009263874179124) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1026943867457142880) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 101164465258508) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14564139159) (lf 918820093004709916) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276715) (lf 102263037837370) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738600517664) (lf 1130496974353940492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260711) (lf 828759099868315690) (lf 3260711) (lf 3260711))) (node (node (lf 35736342749213) (lf 116554004594728) (lf 35736342749213) (lf 35736342749213)) (node (lf 1884360) (lf 109959619199048) (lf 1884360) (lf 1884360)) (node (lf 128108608659657) (lf 16845832224) (lf 128108608659657) (lf 128108608659657)) (lf 3178845))) (node (node (node (lf 40134926016521) (lf 425995) (lf 40134926016521) (lf 40134926016521)) (node (lf 837765199679471754) (lf 1116987273641672748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396644407632502259728) (lf 1035944469642133588) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 1130534361910591562) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 774704900767809564) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 123152416636980) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905995) (lf 15435907174) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 999900281742016524) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 1035913683047989276) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705567) (lf 109964048269376) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 1130493676355878932) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 1044949475108126800) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 14564270217) (lf 136352864600136) (lf 14564270217) (lf 14564270217)) (node (lf 109412288176133265261412394) (lf 134702523777060) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457383))) (node (node (node (lf 1663115) (lf 105560230330375) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 5839167571) (lf 1035951066443415638) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360888) (lf 7969741112153366380552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 774704904928591900) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 7527136375461634375738) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321693) (lf 138003608412254) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 7969930269934786052116) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 10470015004) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 105560230543424) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074085041039229092) (lf 1130494776001740822) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375425)) (node (node (lf 125905692565667) (lf 1116987273641361452) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 1117004865827684428) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 138001058676774) (lf 69826438324303) (lf 69826438324303)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 918828887755554860) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 13691076684) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 1130514568956166192) (lf 811091) (lf 811091))) (node (node (lf 385035) (lf 116557561413716) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1008918473160097844) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 1117015860944044122) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105565) (lf 7969660049559096819724) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (node (lf 2039993) (lf 8265096210403906191418) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 1130525561388253192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 1044936279626416164) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 105559156588584) (lf 4228112411) (lf 4228112411)) (node (lf 15369576581) (lf 918844283602698312) (lf 15369576581) (lf 15369576581)) (node (lf 66527500755045) (lf 1130514567479771162) (lf 66527500755045) (lf 66527500755045)) (lf 3490133))) (node (node (node (lf 11074084997) (lf 136348770959400) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 94564040491052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1035944469373599828) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1130514569895690302) (lf 1859763) (lf 1859763))) (node (node (lf 927837191354318986) (lf 123153758814219) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 8781505959783715651750) (lf 125351037157428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 15033253984) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 828753600296828940) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139145) (lf 954848888681562140) (lf 14564139145) (lf 14564139145)) (node (lf 9224227824150619963546) (lf 1026922976736215098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179345) (lf 1130507969470382092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457321) (lf 1044936280029069354) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293661) (lf 116556688949288) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333810761) (lf 109959619231816) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 134704670638112) (lf 128108541542600) (lf 128108541542600)) (lf 3408225))) (node (node (node (lf 9740205152083120300038) (lf 954865381221548043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 1117009263874359380) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 1103503968992739416) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 85767678656540) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 125351439925300) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 1117019159881777254) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 8781559983183671934988) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 85769021243420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732696719070832476190) (lf 918839884214009920) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007331) (lf 138001058529300) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 1044957171689521246) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 868392) (lf 15235080355) (lf 15235080355)) (node (lf 15638143177) (lf 8265096220299510841420) (lf 15638143177) (lf 15638143177)) (node (lf 7315742797) (lf 1130514568150859812) (lf 7315742797) (lf 7315742797)) (lf 3457387))) (node (node (node (lf 81000833945388945089052676) (lf 918844284475113544) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 12482723892) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 123153758814294) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 909828288926007304) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 954848888547082268) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 864793390150582330) (lf 12819308711) (lf 12819308711)) (node (lf 105180088500219139439820828) (lf 1130485978969063432) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3293455) (lf 765696601867157530) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875817996) (lf 94564040146984) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744817) (lf 9150593972437638709312) (lf 141300197744817) (lf 141300197744817)) (node (lf 65428391780391) (lf 1130507970141470742) (lf 65428391780391) (lf 65428391780391)) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 102266124582956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13691871370) (lf 1035940071327088716) (lf 13691871370) (lf 13691871370)) (node (lf 13503584176538181550126) (lf 1130525563401519142) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)))) (node (node (node (node (lf 1335435) (lf 85771235835932) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 918828889097732140) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 13691240524) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 1130525564072607792) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 123154631229526) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1117004865827602484) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 125352782102618) (lf 1777753) (lf 1777753)) (node (lf 2007229) (lf 7453160222693544607756) (lf 2007229) (lf 2007229))) (node (node (lf 10256777031044682629126) (lf 900805694495195164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115739) (lf 102260621885498) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 1103463281961631756) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211553) (lf 855785095410728998) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 1008916274136809512) (lf 6375858207) (lf 6375858207)) (node (lf 15369674885) (lf 954873079279550536) (lf 15369674885) (lf 15369674885)) (node (lf 66527500754985) (lf 1130531060154433562) (lf 66527500754985) (lf 66527500754985)) (lf 3424599))) (node (node (node (lf 1155205) (lf 11543085067) (lf 1155205) (lf 1155205)) (node (lf 96218878664867) (lf 94565114232876) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040845519) (lf 116556688998484) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 1130531062570352702) (lf 958565) (lf 958565))) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 136347495612468) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930377) (lf 15033417824) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303889002688) (lf 7453250294686092181516) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 972878684649324680) (lf 8486457122796149047324) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107373) (lf 1116994970223198266) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191888) (lf 1130525561656688652) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309867) (lf 1044936280431722544) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225552) (lf 704552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1477237858288402505) (lf 9150593976835685220424) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 61030211084363) (lf 138004279394336) (lf 61030211084363) (lf 61030211084363)) (lf 3539297))) (node (node (node (lf 1138699) (lf 102263910252602) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 9150611975841031946284) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 1117009264277127252) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872496543863466164312) (lf 1130534363252768862) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 10469310492) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 15435874356) (lf 1532083) (lf 1532083)) (node (lf 104576584825607806998102042) (lf 16644030584) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 828747003763834900) (lf 3260681) (lf 3260681))) (node (node (lf 711654513434574986) (lf 123155772080156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575599) (lf 954868681233039424) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 1103500665894404116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8560289160376162697290) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1032232) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1130525563267301412) (lf 7315497005) (lf 7315497005)) (lf 3309935))) (node (node (node (lf 112711552868493) (lf 13422362631) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 918844280247222324) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133264076821) (lf 125352782102614) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 8560262102494514708488) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465171) (lf 1026906483658752028) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405095) (lf 7822320309438543102010) (lf 16577405095) (lf 16577405095)) (node (lf 14832804045) (lf 1130493675550572552) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 101166210138144) (lf 3162391) (lf 3162391))) (node (node (lf 846763051944411276) (lf 11543085096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545776) (lf 12885770304) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608643239) (lf 1130525562327777302) (lf 128108608643239) (lf 128108608643239)) (lf 3457357)) (node (node (lf 1368103) (lf 105564659515436) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 112158642487372) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040706222) (lf 1130500274902138922) (lf 16040706222) (lf 16040706222)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p38075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36846c28dfd01c6071c819474f808e0324816828f00ca1d3c0d581a70346397c6c28da11426410607180a1207f1bbc37886f30d821b14363871d0e1a1c0c0dd81530a0e046a3a7c28f0d020d9c17b83690e9e37f281ec03d00d21a4434780cf03e602140108131030640ee0d18cf08e9f086c064902d03721c8c364874f0589404e05380ad105238440de82a71c4a094c6f282551a8a00f404282b11bfa071c14680b105f2404c6c250398096080c39486c10db203148169033000a0142809c03d03e600846788da1032a038c809903302623472819c04b0436046410190198e0a1f7439750138d221a3c0c1483d8232014441dc6ff0df71ff436c43f78e3e1ffc37d41bd907638d41ba8e25037a0fdc0fa8de5042a0bdc6fe483b90761a0441e83669077404c41d483d837a0fdc15882a71bfa389410a81f51bc920ee41e883b205e20a470880a50356069c0d18e5f1b0a3684071901912e940c61fd83eaa02706ac0d18e5f1b423ede269897492e30dd471a48298d0220960369030881b10341fa47d581ba038c80945a180de3eda11ac6cd0e6106f64c18977037a06ac2d08e5e837b25f43408971105240cc7088233046a0fdc52e85d50a9e20944138977130640bc1a481bd06ce0ac41538dfd1c4a080c39686c70de61f540509037819237023eac67714260f9c35b85cb1026147e40287d4837b38d41b4897d0d0225c441490331c2208cc412882712ee40bc1ba8dc11c4a406c0648e552042107c50983e7037a397c727851f08ba0fd281ac73101421b3437b50238d02408a819c68120630ab412541f583ea006c0fe502f9b8240b60c58681031a063c6d08d85205701ac8115029838e080a813c51f1cbd40962908e5ea01340246c2502381e20592810c2bf203f02843a4901d8ffa1bba80dc0cd057e1d2436086ef014210844ba41bd8d02032415f87490e9e1b0436486ef0e4602845098e5f0a3e148c0de8167202e05846d050199b42370480b8a1300c61a44347868109a6292c4f9823311ce054c0c281830e1a00ec04486c50de2028406584151ca9405e0b3816902d6359c6a2901580760212509c42712eb3f3c72745a18a2225d21fbc3f70d16189c31085a1062e19ba2d0c3f7142619ac71a43f787ee1684537500d8d221a2c340805d026e0294532c0a701aa210e1c383668b430d2433b8a13093e1654538864b0d663dc432f43f78b42210c507884114d229341c783f71441210e73185a912fd16863178e630c4e210c50889810b422994805859294271a34345862f0c4e188472e8a13201a40542b7866d1cc6011450883b7077a39547cb8d1ca02b4054509900d0b5a0eba80aca1314dd404e6788da0a01b40342d98a6ea023194435986d7901e1b5c807c8010d11403634586270c4219b4421c38f14d6293c4218a2307ef0fdc1f28e4e942740245094cf18d0228f603581649427402c72e862f0c4e0d246c28a131cc6164c51e84971cbe06ac533c43b0a4128f651e859f12e9284e67886770b2a3dcc536900d142616bc53385510c9a19843e6c7ef0dae1f342bc500d9cba12ac5224f738c963dca805c2f71c69402617c8e349fe302cc1b341d79fe21d7a0eac1d503ae18ea7efc3451fbd1b5636a87f8a00f052c0ba50058c963fd27f3cfe70ebd400e3f89001900a1d527ffc2b906d93ff632c86450d760c543384ffb8dae1dba7fcc52d0f2220143db4ff7821e060a7fac6790d693fce4078ff190221d4a7f7c2ed1f7b1a247de87569fdb18f433147e98fd218723c9c7f50f251e8e3d188110e293fae3c78fe990221e8a7f3c8110fdd3f963c7879b90221e6a7f1c7171fc31fd43ab4fdf8a0601f40c24fdd868a1a9a7edc2ad048d3f6615582489faf14b4235c7f30fea1ee2230c461015211aa7eac641094611bc2404fd380320e8a0e8c1d1039e3f227e8c3351f9201b40e782ad049109c60e78271048d3f3e037843507f119d635c86749f9b0b047e5c7290ffa1d2219cc681067e0ce27e4c68106713f1e1a186a69f8b1f743824585875a15f62be85850c753f0e05780229f8318fc2b28fbf8d121f147dec7f5100d3eee21a83aa9f7301bc68b8fb7886e0fe27dac66d0cae0eca7d9ca6f067e2d0a7d8c43f016d3ebe07784789f5b13ec20e4fab8d7619d27d4c6570ce53e9e210844c9f4b0f7402e4fa381aa01727d0c3db00b93e7e3fe878287e701bc21a83f29f3b1a2c34785489f3710c423480a50a3d3e6668784d31a2d3e4e0378f928a3b10bc1e083ac8a371474059851a9ecb10bc7b24f9781ae0f5402e4f95885e0f341d64f93881610b41f94f91885e0f341d54f65879a11a2369c68906da200c40287708da3201c369875710061b443f88f649f1f140c1a386a69f1b140c3534f8b89ce19f41f285d709ae3e2634487a31f0f204440045cf8cfa175c1f285ce9f0b18f4330855f1f071fc43e1c8050f853e0633e84e70bbe3dfe13186890e8a1f8c40446258c6218942f28f7d89f61a9a7bdc67d09ce0f9426e4f7989c613627bbc0ef1eeb03e40c14f738cc21acc7b8c7ef1edf20444074f6d81f2057a7b5cf6b188612946394f6b895212bc6164f698c7a16a425986649ecf11dc0114f658cc6183c1754b698bb2275a5a5c4e30cfa141c23984d696932d2425484ab16952d265a484b316c52d465b48b77094e2d4232fc63d0cbd) (ReplayFast.packedGroup 6 0x35b46a78065038e037c36485f083fb20a40fe806500c240f469741fd904e085410e909304660be4148804b105207f46b8906302321c143ee86f5014210a486841fd806e1a3c0988827042a08748498a7104660be4148804b0d221a040e3903d03fa07cc0c4801f0042058c2f887dd0e0a436c2b58d82a1b7046407180df1a9117c602586f50e5e02842f8820aa12702e485880cd019236fc6da90651b49209e53882330522012c4be88270bde3f3c8509093019243662e38db2a1af08e486ac0a120921ce2869c42921891b160258233052a019405086f10d8a1ce40e382390b8e4312868cfcf1c09409e0258295204d38d603682ad0d02093c0e08e34a19f1fb439650cd823235c2865c215043633fa864c721218f1fb436e50c59f9e343a853c04b0436429a363c2f9201641dc8628d6f0d8e063c6d350778d02017c03180651b1a379c0d19076a18b03246d346c7a01635bc0248233217e0a5405086f30d8e1c0c85990c380920462860c5c71be542fe21490bd9f9e37ca85dc049023f028482c811ea167037407190b2a173033405050b785d6075c19350b590221d7a859d03b1b1942c606480c519f542a631786270b2642a46df50af8c860bac856d0030cc1424e4149092a157063c0ca8d868e971ce43a582c0a15315cc66750a780520142852c75505d5428e3ff86e6a143407c1604f878c3a1a247c387e4a13f1b5c35a509d8c7a1b5c802509b94ce394284cc0d3212f00f4042509580ce424c02581a714ce382c0cc9091a1220282849c0c91b51424637986c70e5a0822847c7ff0e714236025907ca11737cc687907d018a3f32844c6ef0ffa1b92843c06900660212842c6910d1e1be60928182885b1a443478033006a061a206c42d08191b3e05086cf0df1420e37980a0a1030704127507f85f238ba83ec1c704091036034840ca0f718cc313830ca0f31a0403180651b2237fc83bccf1055a41d6010824ea0e70ab41275023831a063c6c890231ae541c6214906f9f9e385a82ac06b2045402e82a904f10520bdc8058e00a0db1c0c08c506381ba038c81d8d8ea01708cc17b82b10d221a2c340806520c60e1c1b38305031606ac0d1900aa0d73f3c6cb506993ae08c44c8506780a2001408c5065806e3e923a5c7ff0e95418e17b8e12a0b701bc21680b6a0ab0bdc158823320aa062c0d581a70346416a830d0590141417e82b80a0a0bb1fb4381505b80d21b048288e1320170a546ba8daf1b26012407180c90232402c82cc7030fda1bca82bc6c90de9415615886910d161a04421475181421bdc16186cd8d9a1d42829c5c71af1414603180651b1d410601e81f2a07f363c0ca8d70a0731ff437f503783d227b2817c049208140b6028901d8142407436c500b9aea38bc024842b01413f2e17b8e008e231f74388497b92fa260c2f5897a8d831a040e9824e8467402c03f41bd86d206e203fc6c11bca08cc03f8dfd037a085c10c8d1d1cc600cc7d041bda05e06f272ec369057d06f63608de51bfa070c025823300d201fc0de8e5d1c4a0a9c1368e1100ca0a5c7e5902d04061cb43f686f3016e107c050502d837a08cc1368e11052e019402581ab1cbe284c813c0a10de64026363872d20513f2e1198dc10186032c68e8e5500663e5a364c6c90e0a046272ec6c11bca37f40e1823300d206f4348868d0d020ae414182ad049e008481d8da100c6397481b8e349cbb0ab4119806900fe107c50980b70356397a71ac2910fab012c394c0a10de61b1c39682028d8308cc0de827304ee38447128065051e1b040c581ab034e068c72f8d851b42370450980490192028437986c70e5a402c6fe90290192086c68e8e350faa40fa360c233037a09dc348868b0d021b04158836705ee0e1a360cdc10d823f2c68e46fb8df61ca2360c6c102ce40cc6d08e350fab04c46e081691acd1c2e0ca81188d83370411981bd04ee389481680c90e1602d41588dfd0096402468e8e3505f204dc6c28e5d0faa046437f86c10e3a06ec2918527204d402638582b11f9737f411981bd04ee389410d82731c22071c147903920110afe15f8fcb040525c63fe87288e1708cc0de82770d221a2c34083670e030c4c1c34233846602ac4b842339a8a370405e80610d221a3c3858e1112e206ac0d381a31cbe36146d0818502d6038c0248a13205a40fc05081190dfe1c0436086c50e3a1c340dd815302a21424119896a92e306f482782a70d0225c41b3470b9a8a06f48278dc1017a40b4153806104a21a04134824f1bca0084017903b1b4205ac03a86e50d821c2c8288367016606ac0d383f91cbe361472780e309a6054a828c1bd12e2413e348868d0d020a1c145806d055a406a03fc1bd0d221a3434080a3014a029c1b382c900fe0a1c826c28b2037073c127407f837a1a0405280a706ce0b2471283690152028c12886910d1601fc06980cf07ea39546e083871a3a393c81682f7008e019c6fe82910436406a825c4370a4141263ff86f0837b06f471a50478d82411638e81baa07f038c024903e94cb1a44345868114c9410e0dc80a1203a1c72819c681202f01ac0b05013a02e05ac0348d44837b1a0480981bd1c4a0dd41b380a505951d3e36086d900a106f64148e11037a094c6f282551a8a00f4034828f20261a046e0902d207a34743a78167010a02940b082f905ee)) (q (ReplayFast.packedGroup 6 0xdc406f887115ee0cac19390db053244523abc1af009a418c18b831320aa275c3408b4117062b9c66e864305b244743ab82ed05d603f4110822502760dc424f87770cca1de43fd4757a23a19dc4eb81af009a418c3408b4106262e0c573831719ba3fec16c864320aa1a44346875d0ea61d5c3bc88110fea1fec3af877306560dc411682b9044e0af43329101093e0a1c874813aa23b19dc4eb81af009a418c3408b4106262e0c573831719ba3fec82a86330c4e447418881ff05b2190c653806b0c4218bc346836b22620bac3ae87590ef21f8c3cc8737045216542d4859f0b4a2f346688cc9041e15bc022839318b2008c23884e501d6449424051318cee275c0d7804d20c61a045a0831317062b9c18b8cdd1ff641543198627223a0c4416c86910d1a077c11281e5220244c4408875f06560b0e11682830512034416151318c861d4c3f782ed0cca03f4892c49f02753fee16c897b064e08847fd511d8cee0d2417b81a312f61b141108217054e37aa831d0550c66189c09c9063061543ee2ff8dc0a1b706740cd9005064e366e4098d49900a1d825bac0470186063c0dc8119120341743904631814a0b4a0d7c1af1a9218c45ba8cf88c63275c0d78d491202361c6c882270436364c6cf8d8d062604d409382f71ad23654318836b16c92dd60988d9296bf1a3c345851b0a42115c2a44b318d1e1a2c88e4901920243f448086330c4e2cc4189830a966324040d791231a91245606891308ddb1e343b686ec920324040d78d49026a364a480c915120125ae21783aa922b366c347868b0d020a9c6c38367034e06ac6b48d9d0a864492480c1af1a9218cc3138d9512020b0c184812721fd24066cd868f0d161a0406c8d991b0e15242958b3119760d2c5ba473d9b161b060688277059518c66cd868f0d16125c6ce851b087616242a4845187960ec2161c2a505a506be6c98d87035e064441382f91b2906be0d78d910d221a3c07e81831b260c4c1619093212e362c06880690c62365439e82fd054a35a436082cb0092436c6c7905104a21c1414c81c50fba114239ecd9313ae363487f8217025633e2318c1af1b221a4434780fd0306364c18982c32126425c6c580d105ee0be41538d8d1ad20b2c02581c321b6094413687051b1e41443ee829708a31cf411c42c38cee1a04480891512d6242c16c834b21f506be348868f01fa060c6c38d930626275c33b8681035e240448a890b06d625ec6ca821505ee36320d7cd8701921a4434780fd0306364c18989d70c4218c48498069058612545af836b036e06bc6ca82f705f236346b4813b0096085410e90db0066033c6c58d9f0dfe017404390650ffa0ed41fd8d990f0611425afcb5f14f50b0e07e90931b0e03246c989d7025e04dc6b4882719f2012486d822104361bfc6c58d8d0ffa00f417b81cd0e9236540f9829306d609441614b5f82022d7a84bc06901a209dc84b5137a2221dca367c6cf0f1944d60e982ab049d44ce291851a8d971cfc00a87b30d9544c613b82cea25f1984896c6890fe22014401512b8fc61cda894c0190066449e0c48162a24b125c2938c70a2471a443458127070144862ff8d848dab1b543cb511f88d614ba86ac2151ba542a63258660a0f315ac8545023a0f2408c6ff90711a1208e406190d4a23701ac340816502c21a443478021003203ac88d81f2a23b149c24b85050a8631c288dc277031144663638deaa22f204c3d2c8050f49445611c81192227417439d51118fea1fca887c6f7014144366ca90551aed442e82a8d92a2131e843de8816a20f20143c851058c860b641765103849e380a880c68113ea29b41a589fca1ff18cc3138310a1fb0dd46c950fb864e3fee1b68ffb0ebd43e611e873b0fda1cb483e90f78ae217e235ac6530a161ad287ac2d905d543ce7e78e36a1e338dc2148e40a1df01ac340824d049600840588cf0a1db070412646d18da21a2282ac1a120a943a6035868121d143ae0358681004e00a469b8d5921d303ac0bd8162a1cf0ad4872c4330bfd437e408880f200907f60fe897e9087363c2e38d9683fb0ae4421900b03fa37bc10a821b043a37446858e3321be29960528a64a1bf00dc7d0484383fa0ae4348868b0d020ad486f88429f333e6467c50e3829a14546ce50e1887e17fa86fc2b503fa02cc0d386010b2241ea86ec0e32175434e14782911bcd42f621390bca16f08846e250ab856a17fa831c0eb207507f615c81fd20c61b1a80ac0a501564052849d093215634840b48d24a15705c40b58d48a127352c6c3816f1a4d1b1634086c492f7190c4bd41fd83fa418e15a86810d8a0ad481ec0b30bfd25f620f85fe8d8b0c4c1b341fd83fa1b1481e818b20aa25f411988290d92171c7e78d839b66063c6bc497d8d8a07f40c58681149625f44fa8215029a360c81ec12b104d360e34089f5069219dc6788021003207cc67389eb12f70b6485b46c583fa062c34086c5149625f44fa821b043a432c0a68d1b19f233c401080190ad607da362c1fd031608cc14881ff009620a436485c705f2209c6788021003207cc86586c4904f42ac6b4818d1ad51b260c58da9031a063c6c790551ae11b164bd85710be33f3c84541fd904e087410d8215046620a484981fd1a0a434c36241fd904e085410e909314e208cc17c8291009620a409881fd1b8e) (q (ReplayFast.packedGroup 6 0x2c402381bd045e03940508299053617fc72040e5a296068c82a818b008e18cc31386ef0de61bd43fe87ed0fba1b6438e870300a2014c08c811d01be03948ac91430376142c1858317159a32b432182ed20063da28accd2721d2352a117c14502c202cc05880c3018e36d4693840d22b236ca0dec167167e05140b0818b008e01c405d86e704a208bc12b80a10dde1ff438e81bd039a218c0f946e78176068c0c580b3008e01d458286e7076a1ffc37880a105320a6c7208591076145a659f914b034a068c0c580a5016202ac02386811c7a36ec70580c300ca0a648b480a10dde1bcc3fe87ed0dca1c74381913902320da41b580dd000a037c70f81631ac20b2c0b390e904a201d469f5169834a459e8b191659f9e391a8b1c0b3016210a48a88e5ea2c3171c723515f8bfe37f26a8c027005234b48748d50a2bb10ac2ff8a12a2b70a8470851598b8e43ea8abc36b0589455605980ab07f2375a8a5d055034a35fc89d81a31aee452c6b78b3f1ae20a646b580c30316011c03280a10dea1f743b491531b0a1abc1aa836b229a35ca8a9c0b3016245462c88600a29f14a4227514d8316029405886af06aa0da4169514b83464154319862703fe0c428a4c0c3216236aa840c0b101561a048148203210236a241ec04720ce1ecc3988203001e001c41e5067808e1b843839066a28f10ac50951459f9e36ca8a1c7230e0a062c05580470d02046408e80dd0a0e058c0b381baa2831f743b4513f9b522cdc6d25139831602ac0238681023206e406e9138a27b436c691513b884e3f3c6bc513982ce058a89ac427014106f60c580a501621a4434682891b4a06f4165513181c60654032832102a241263c8905d0e1d406e00a80a120921b0a39fc7b30e7d37363408dcd1bfe01b480d5125a24a368259bc1cf166d36fe29484231b7d449e3c1844ea24b0c847084713832e018c389511d839e0a1a88dc2a31bcd445614680d121b6379c14c8df122270dd416950db80d21a04136824aa153107c85f8dfd214b0aa42ff471386a205443b587b30e2541e684480a0a04700f41398ffb839e07ca7cfc6f1014136fe050844f1f3e1bba5c0cdff0642385259fc06d16dd2cde340806d04d2093258cd0c903712c1602380bb00ea014c3f9d0c70dd11e4607181188eaf0c8411b475589c611cc28384d88e6f1a04362c1a3054e0d9a331c5ff1c490b0e058863083c3019411b4161809a18cc31389d7035e41540f0875717020b0c83183130d8a1cdc33183110346446c0b0821f1bd5198e4eb81e10eae06bc5c08b370586013483183130d8a1cdc43181f90c9618f482a806b03fe2cfc2d487550cc6127c09d80eb00451d563f887f3100a1fd43aa87910ee63fec1b6868106962cac53a8b0505d60bc41c9861b01fa2c6409d84e5093e120259fcd4f045244ac3fb47378c7a089c10d8dfb1a9e36fc17b87f11c7e20141b587551ff51b160f08757058618f434085951a9e1fc4402875515c643d459e4161835e2e044318b3713ae01343ab8b3f20c607e4161863d04a2415403580470d221a3c31986270cee1a040b08cf1223603ac0c482730e6e0c441a486c51ee60a3415a9119043641e46ff81c720451cde59f8b8113ae06bc0f087570d2201ac34081610d1e33c4075818904e60374026906306260b0c31e8d4f0fe220143aa8ffb0fee1f8c39b825120aa011c0ff82f70452031415d90a51ad636a46d8806503360d2c08c9113047542966a787ef1022203c31e867706d644347018f73200a063c08c8065085641827fdc68115ee43d453d4d4f8c7a42a25c0c1e119ce06bc82a8d6d167e1d5c03589d7008e013434886330c4e1a3416190631b4a192c061818f17020c440ff8b6f05120a0c87482b90276353c24f802901be198c08c87f70dfe1f8c3fe87370db208a42d4805297031a4434681a30d8a0ab41538282967f1d5c0f081af13ae013459f82c320c60c4c5c082f703461b146e282a7043637325c0d0ef1b8e339c82a86330c4e1a041888dd322022de46e68227057a42a457b8a7b0fe20c7440290a496f301ac348868f0d020a9416580a501a205845a6ccf101d6062259fc1af10c607cc59bd0550c66189c01081cd20760c42438c2bd06e1218e03586910d1e1a0400c8041007a449a3dcc2bd16fd07863ab82c30c7a275c1128221035e013434090a90fe61fd43b981e120c60c4c53a8a7b0ebf0d2c1b643d78546093a161c1af009a0b0c831831715c90b0e3ab81af009a418c18b831313ae19dc3408b81167e0d2c7fd41e193ae0794112822103be06bc02690630626190c3ab905500d61a4431986270d1a1a0485481e10fe60b6417487f515ee27d43b9836d06920c445b782c3051243a46a941e193ae089432181af009a418c3ab90a90fe61fd43dc87730fde204440787f70fc61dec3f888050ec21d5432581e903ca078411081df0626011c82a806b0c4218cc31786270cee1a3434082ed01fa04ec24f875f018621c41b6834903220d341a5910106222cac4318b370ade0f5c58282c3169a028437987ed0e062dbc6b880df21992dbe3409134969b144c3588425077d0b0e3468691058521c624f86210c5e19dc346868110e22dbc57b8b7906560c9c2b78299047206441eb8739169a1ffc378871f014206e40df851309d2110c296475f835e415433b86811ad6) (ReplayFast.packedGroup 6 0x1abc10d836b10ea41da89dc11d034e1b1c21580e50316019489d8d8d1b2a361c6c8821b06d641da363c42b1ad2039405980ab0d8e05846c6913d07f2210a89ec0e5031602cc05880ab008e1a0412790db166e07046928d8b00c2009c10b8d2b81422e0689086ef0ae21ff436c90808d8f10ac6b4818b008e018c05086ef0ffa1b6489d86c71b4e440c89f46c7885635a40c5804700c6028489d91310dea1f743d886ef0ffa1b64372811d034e039405880ab0d0244f469586af0d8e134c702824b21b609445c08d389a57018c05880ab0d02380c12590db04a22e0469b46c79ad2062c05980a50a32148c29385291a5638243638e069a57039405886910d1e436c59b818512b605ac8818d2aa27b1a443478df11be6379c35784d321b60614696816b12b544ee2158d690316011c03180a10dea1f743b486f10ffe1df439c870d023a069c05980ab07f244ce031842b031619dc3408ce521f637c46e38ceb1c6e134c2e38b2b0472329c1f783f106461aa489950fb8d5e0c841ab4ce58d0233946d84d6f8b8e2caa6b4c11d034e445407280b10d02030c06280bb018e361c6d88dbb1b8236ac6938db521b610346d48ce59b660c842e384d31655047688a811d01ca062c05880ab008e1a046b48d6f1afe018c87d913b19ca35c412781cf1ada085c8368d85053e450c89080c5017644f46b95143816644e62b883b2a24340d41024ce5823a02cc0589121023a35bc14b91151afe44ec87d80e51ad2018c672818b008e19dc34091311af2134c2e38ca716561aa41918d6b0186028437887ff0e1a1ce43be823907de0fc4899c5df00220e241c58f8702da054a898c0b301560fe288ac6330c4e06ac889c1a9062143ee05880ab0d0207040e3824f1ae104763198627022e34d408e42078852451208ec11d040e36c2875c5c71c0541de14f8047018a028437787fd0e920b12103c11d040e03946c39077014a02c410d8daf222636aa859c1ab1b6142061d683b500a941ee40287e70c3941de103811d016602c483b829f21f541de023818b21021cc43d987070f2134d61a483108dff094411b46c7879211a2103c11d1b4d06f62888af2823b081c08e90eb037a06ac6fb90bd216641dc0728d8d0186062c05980b1008e1e445ba870502d61f7469686f521b602846f3829b22bd081e875811d037a045c05980b11bd641ec2ff86c6837b03940c5870f037a36446c98375040d06f60c5870f0186011c03180e30f222dd437f870502ce05ac3fe87dd040e1b6437a872f220606f41ba8d34a207011c10b802b00a134d669a90971ba143ae08b90fea1530c841a8506d8166418605885fe8e7b038c031873d02a1371e05880ab0d0207040e391029a630ed405983aa8e7b1c343ff871f0dcf44cc0dd411d86d2030c072818b014a02c4023811d040e363403187910dfe1c143fe87dd0dca1b6437a873d014234c46e2802b00a208846f58def0596445412886e71a5934c606180a50156011c6988051004a009c6969097010a37ac13990d29a6303946c6806306d2030c05280b1057637ac84b82cb1a5a09445c0c0270dcd1cf685e8df7035637c41b590a91bd5081e072818b014a02c4387820705a63642103c18b0e1e081c061804700c61e4437f87050ffa1f7436c86f50e5e0b0c69881bd004e085c028470f8186086c148883c8dcf05ac03a422f9c222cdc6f242078186062c05280b1008e08bc03187910dfe1c143fe87dd0db21bd439782070436085c16981bd831602cc0588dcd038e0a5c050820b20e215c43008e24823b0da407286910d1e061408e822f00c61a4434780e5030a011c0c5822f0f221bfc3fe86d90e0a1f743978207042e086c38187ed0e1e038c0b380b1037a054c0a884d30dce373470f822d03562e02373c0b121b61b046ef8dc7035644c46e942078186062c05980b1008e20f40288291052e0a7c003802b1b9a081c86d85710c023842117c0c301ca062c058822f107a0a4414b8d9121b6363a117c0e50162086c10b86e6837b03940c58047037a1f74382879120d506f606186df037a08ba373c73d1b2106f639786910d1e03940c280b3015606f401580070162375c830821b0dcd4186061818b016602c4023883d040e0a7414f85711c6e180403f422f8d221a3c07281850162011c028821b042e08bc6eb86e78d82385a117c0b3015606f208ec6910d1e03940c28167022e062c05980ab008e363403180e30f221c0c3f6870f02a604746f981bd881e0fd208ec6330c4e134c6fb81ab06210396319862720aa068c18880b301622cfc8b4811d22ba039208ec06500ce4342072cb3f2296068c0c58047023a380c6d480c3037a028437980e50fda001483641bd967e02cc05882a10bfe3842072d14b167e36a406181a31c0645a40c580a5016202ac02386810dde1bcc3fe87ed0dca1c743818119227203741b4836b02c637fc0b382cb01ca094403a411d837a452c0d1818b008e047400290eb02320a64830411d837a452c0d1818b016202ac0238681023a058c01080dd02321c143ee86f501420a6414d82130b2239020dec0bb045d047602681bd2292068c0de8f6902ce45a48a5814502c2062c02380a10dde1bcc37a80e50ffa1fb43ee86e70e3a1c0c3b48255046204746d58e150376142c1ab4f6985320a3c70a41bd82ce45a40d1818b0166)))) (q (q (ReplayFast.packedGroup 6 0xfac35783fb0a32148c29485271c0e38241e484629f6f062c05280ab02ce33bc6b08fb71b623f3c0b4816b1c6e356469b85c700760fbc1fd80869f6f1a041908b2f16563f3c6b6c6af22c135866e08e4120260c841288157001e08da677ce031b5235b47058e110d5e14640db912316e51bfe27483210cee1a042e384d309aa0fa45a0823b047a0fb467786ab20d11b766bf84d31af10f867db8e5e840f04740c580b3016235840d581a907c21b9c36e86ff1f9e45448788321202a1cf410350159b0a10a46bc46ff967e45446a346e78dce0a6414d91511c811b9e59f8e0322a2452236ec3e11ac206a4072811d167e41440c580b30162011c05086f10ffe1c3439c8fcf22a2198c36e8151001e038c11e90531b091b766b083e10cc61bbc3fe871d0356062c19086e71b61198e37987ed0e06456a1f0c6ff20da0f84103c2071b810f8608e8b3f1a8e027c0a581670cc6039482880b3008e05a40b583e108523f3c6ad8d39212e40546eb82510056071411b873b0fda1b748aac05322a70ed41d543e182d6052c34089751a8a10841f383e11caa40be20a8b0c9a8f43442148e108dff35840d5811d167e454c37f8d23a292455237fcd610352454c0a5816701ca047459f905103160294055804701421bc437987ff0fda1c3439c877d0e0637947e786ff1b8242cc6d983e90b8e0fb411d83fb00e609440458d268dff052c0b381a90cc6039408e8b3f20a2062c023816902d61e446a38d23212e1bfa6f2c0e5023a2cfc828818b008e028437987ed0e0645626b0c0e5023a2cfc828818b008e45bc8b3916b035a454c119829b01421bcc3f687031ac21e446bf4d619ac2047459f916f01ca45ac0d6915304660a6c8b390510316134c7e78db3205e35e26b0c0e5023a2cfc82891670316011c8b7916b035a454c119829b01421bc43ff873902ce052c6b0814b02ce039408e8b3f20a2198c8b3818b008e45bc8b581ad22a608cc14d80a10de21ffc39c84d31f9e36cc0b4816b1ab634e484b901504a237928a9d153023945ae08e9167167e45bc07290510316011c0d3917106420a6405091730de21ffc386873920da05440078237047a09448b58e5f1f9e45828b5c0e5023a2cfc828818b008e028437a87dd0ed2198c05280b109a625d4357916b06a5459e05980b10bfe451c8b3517382ce047459f916f034e45c414c832101ca41440c5804701421bc437a87ff0fba1ce43b4906d22e6397c6b0cdbb1f9e05a40b58e471ac234fc2e3901504a208ea8b9d17105320c8426989750d5e0d4c8b98fcf19c945ce347868b0d0205a40db8b350a8604bc0948d56a2e338f47e784d31c6d45be86884d31c154556701829b1c813796072811d167e414411b823b038a37942e391549adb36a40b48d528dff35c46918d6d202a071437f516d814a02c4167516b86d20b2a8b4c11d167e03948afc16122bb210c6d043f18b8e0fc28adc0e5023a2cfc6c7818b008e06a48acc7911ae1452e35784d312b5452614c915aa287102c1fa475185ee38ba331c11d016602c43a886631c2a454480546638ea202cc058914320e2198a8a1c11d167e1d446ff829901ca36441908ce920a2062c05980b1008e19dc34080a10de21ffc38687390efa3f3c70b83e922a238942e38b41165608f411d83ed0d56133426a9069839607242ef8f8687d30a6419080110026055c1f4823c8ea302cc05885ff0ea204748058db120d2047459f900b0ea20394348868b0d0237046c38da907060c848a18af6a28b028437a87dd0ed20d42834c7511b82011c072811d0ea2402c59f8e231b6241a46d491438b8e02cc05583f91b65445637a87dd0ed20d5a834d051035e36a40c5832120d21ce43ff86f1040e0282834c68104760af44c747518d161a4408e80b3016217fc8058383167e0394340875120d22e1c5b88af916fe08c47088d8f1c061abc0a7814b1c1606a45ba8d70a0d32cfc340836b057a41a47014751823a2cfc05980b10bfe402c711868b0d220e0c072818b008e445482886810ea22e1c57c8b7f0bde4494720511586d6390488a842921e544561b580e51b2a047459f90510316011c05086f3222a1fb46bb87030f2144f637780a0a2770dac19089f0a22b0bf47134e239ed20a4c701411d816602c42ff811c9ad3109c8354d2b8b02388a509c321164d1b1e21390f2823b04740d386c70e531ca414f82a11be11ca66fe829d1c811b1e6b4811d034e4454072818b016202ac02386810d8e37f46d08dc11c82397c509806301421bbc3fe86d90e52384412781cf22063792394c0e51b42018c0c580471426028437887ff0e721c3405980a501560c840e3823704a2404c0aa84d307f2393a363cd69023a069c88a80e50d8e37dc71e8d9d0e52382c1908d2b20ef10a48b24d2b8e52382c0e380e51b3a018c0c580b30156011c05086f10ffe1ce411e85c707f2391a394c0e51b3a018c0c580b3016202ac0238681049e07040e783f91bbe391c10b802b085234aa363cd69023a069c348868b0d8e0e0c89d907722621ca46d38df11be637ac357913ca27f0dac5b94729816244fc394821b042e373289fc68b0d22069c1c180b101561a040e081c31b8e093c6e686af1b52381489ec36b09a62dca394c42b0316011c0318728a0ef1a2c348811d034e0e0c21580e5031636346ca8d871b22) (ReplayFast.packedGroup 6 0x397c2148063032e011c15080a1002a387c10d806d0542028437987ed0e5a1a048508251049a0704101401580da1bc43ff86c30dde1ff4372831f00c6011c34082a321b6092c1278d3f04a20704013835300ea0f8c0a480148d9744646f745f5846639022bbc06f016a0fe218fcfcf063d0d4e0138078863f134c0a791470332018c7278353063e38143658e3705620a9c2fa85768d97053c2698e4f063e38141a9828d228e066403180470d96132e35783210332445218fc14f228e018c0cc8353051a011c26982a31c2e03140568b6f1be6393c1568e370d5e02d418f84cb0ae215cc2288e4a8997028437b87b30fbe17da1a9c31f029e134c72791470332018c07280470996381414d835310d638dc2fa80a10de61bd43f687dd0e061cb43b4902f20d121ae702868106421abc43580b701b236921a9c14f09a6393c2658e050536451c0cc8063008e0d4c365c0a10beb030c6d94353829e134c72784cb1c0a0a6c0cc80e5008e1a0437987ed0e061cb41a98e3706ce41248178df286a71bd43ee87691c9e0a6c0cc83210d5e0d4c1b484d11c2e0dac6d944d181520b4a265c14f09a6393c8a3819900c6132c3658b808997031405d8e1721b634e218fc14f09a6393c26584d1228e06640318e43018e3edc18f8e051f9638dc15882a70aef37cc70b85758436409a18fd14700c6066472180c7008e0a3405086f70f661f7c0568e4f19da19dc34082ad16de0a8c71b8df31c2e1abc10d85f5168a17dc850831f0aee15d42ec8f869f6f134c72180c7029e393c8a3819900c6011c8298b811c0a0a6c05086f30dea1fb43ee87030e5a1da48348fb7205e38da59ace430d1e1a2c34085451b6614a459a5069853603943408df320d238dc8248366a0d30a6c0cc90fa9703011c340806d16de093c6f981c1039e0a7c6eb80a1042e00ac5c0505389a6390c063814f1c9e451c0cc806301ca011c34086cb1c0a0a6c05086f30fda1cb47e5917106ce41246f982f71c5141260239029043638a41ba8e169f97134c7dbce4f06421abc3408b448d9702bc0a784d31c9e451c0cc8063008e1a045b7824f1be6073c14f8dd70142085c015874f0ddd053e3658fb7029e018c0238e47209210cc829828d05520acc15a82af1c3e37dc71e8e0b018a071c10d81971f960f9c87c4fcb8866011c7e55053a1ca41267db8e4700c6011c72880c7084235dc05a828d05520acc15a82af1c3e37dc71e8e0b0436071c0cb8fcaa0830dd4717502f860a1e4436e4207808e1a045b7824f1bee073c14e82071bbd3ede7db8d77016a02b42698199029e018c8a182af05660aa414680b5008e381470b8df3018a086c0e386810bf215c4890851316893ede6bb82b305520a3405a80ad09a606640318fb707f240ba08ec11d014140be0238e431c2e37cc0638423038e086c7e5d0f722413ede6bb82af09a643426d2ce171c0a0d24348868b0d1a1a040698db3070634e4143825522753586348868d0d0201b4125824f016e073c6b04d77887a17fa698c00500a5053e0a6814b029e35dc6988fb7056a369471e4fb79afe03943408da51c7a0d9c1b48b751b7534c63658d309bcb094c0fe4d319a62134c6bb814f0296039434086dd1c6e0ad41b3836916ea36ca6bbc14d1aee369483f8e3c9b4b018c34083211c1601b45b782af0cc6093c6fb8e470382073c14e8ddf042e36948728e509b4b011c0638421224215c421e86009aef134c69886cb1c6e0be47144d3189a605340318681064245bc0368b6f055e093c0e081cf0cc643946984d6181a60a2a331c06d0cc534c60238e431be6375c21e80c708460a7410b86010ae24482672c4330e7b0abc2ff46cb80de198e21c83f8840f028410b802b023b1bcc863805481cb02c405980e5040e02ec063811d1a4a366420685ff22d1047610380c3023a198c17b8dae8cc7081c06180bb1a4e031c6da840d1b66047459f8da920da37042e386811b62198c1908b2b07c640ba331c207018602ec69380c71b6a10346d9811d167e36a48368dc10b8e03146d5809101ca41446d88ce5064236ec0d48d6b01c6198c6d281cd04ee4102331c04700560714365823c840f047405980b1040e3f3c8a89168840f081c072811d167e41440c580b30162011c3408fb7035606a4373906d1a623f3c3318d610e1a1ffc37880a1202a43c41908b2f16561cf42f78dc09ac3054c0aa80e3064235da331c0b1016604740d586e701ca2cfc828818b008e351c33180a09a6341b47db81a90356081c072811d167e41440c580471bca34c47e7901521e2038c190904902ad34c66f2906d016202cc08e8fb703561b9c0d4820701ca2cfc828818b014a011c05086ef0de21ff43ff86d90e1a1ce43be8d611f9e3f2c0718157064238dc69883f1202700240294fcb9aee35e41f483f09bcb41b405880b3023a3edc0d586e703522cfc6a38de49f6f047459f8fb720da02c405986e704660a6c7e54fb7a0da04748b3820701ca2cfc828818b008e02847db82f70466404c7e780e5023a2cfc828818b008e028437887ff0efa1bbc3fe86d9040e414c1f88e28a0a702cc023800922a9404e08e8b3f1c013ede37a87dd0f621bc43ff877d0e721c34828818b016602940d68fb702aa054c0088463064239047e783f11c6d118e37a87dd0f621bc43ff877d1c0643446d48e0b1c22)) (q (ReplayFast.packedGroup 6 0x35d2354c901037d0ffe3408b2f164e142c58f438b871610ec103438b82922cfc21e8d23002a018c02386770d02028437887ff0efa41a46758e030bea3f3c21d8e371c7a0e262e390f91656329c1f7838907160c8c35483fd07fe3e1a834c149167e10f46918063008e028437a87dd0f620054340906920ee438c1908b2ca1c710ec7055077967e1a046b6c6af165e146419085291b51081e0cb81991c79052607282070292107c6b690a50466451c214909b1f26299c7234d6d883e14848294149840e00546b68149214a08cc34082a701ca0d9c1ba8e2b1f9e036471480b700da229c2e38e00829335b410380e5002a1a3c34584410a4215140a48da71bee1b0e2948c948293052415383490d86404e2ff85f49adb35b41038681054e03941b38375085e38aa6b6c0e51ada299c0a44d6d840e10f41198681054e03941b383751bde039453386c39b5e0394153868106ce0da46b686c29b5f0394153868106ce0dd46d74d6d80c6011c14f80a10dde1ff438e822f8a5206fa0a4c1990291081e1178207083e4294233cfcf21e1081e103822f1c720394233886b1c79119e103822f1c7203646758df1002a018c07280470cee1a040cc8467214a1ca42fa80a10de21ffc38687390efa3f3c71b8b81016e0a8c70181c70b8e0fc45958ca704720fbc008838907160c8c35485df02a613d47c34b8180da43ac4534467840e08bc1f5c42f1c7108be072822f083e14841f5914720ee397a1f5c41f214908be3a88207002a039434090e3214a08bc6fb8df51bfa1abc06c8b2f116202dc190911a845f065c0318047040e438c852872901421bd43ee87b10de21ffc3be86ef0ffa1b6400a86811f9e08bc1f58321165635b459743eb9f9e065c03180e508ce0fac86882a31701119e7288e0b01b2436a1f5c197002a039435788b10a32148c88c80b70546381c1f583b508d10fae291801500c6404c1f583fb08cd44660a286910d1e03640688ce71b6a06141f4c16b229508be0cb8063008e028437887ff0efa1ce438680150d023954117897501b20c840e383e907d6217c0aa823707f601cc0b3825101163512871c197040e005403180470d0210f439480a10dde1ff436c842f1ca237d472a86af165e0c847038b372206376a698c7ff0ef9081e10380e51a62148286dc06d054602da1fac06f07e934c621d8207888200540318047040e414c6988e3d1be206647e78e37214a1ca42fa80a10dde1bc43fe87ff0db21c343be90f922a6436a829c42308424592698c207214a1ca40318197008e02848a986f10ffe1c3437787fd0db2065c00a8063008e414c87183211a62055a871cfcf0de21ffc3be801500c608bc83f90e2a22b034405b50fb808e028437787fd0db201540039120840f005403180470cee02bc05a841f040e38f467581991f9e10f471b87290bea028437786f10ffa1ffc372870d0e721df487c80090022004c1c4838b02ae43ec70183230b8e329c11c83ef0d52177c1fe8f86a1f71a040a7824b1a6e09442008078a1f30fc41f58e030802053c69b50db9f9e005403180470d1e1a34004801100aa054c10f821702ce38fc6e983c50ad6011484b841d0749081e20f801500c6011c3408197087a1ca405086f10dea1ffc3ee877d0f623f3c103906921b643e419083f1165e1abc72350f988821a3c34690e30d5e146422283eb17fe43440a7841ca1c7391c70583eb029e100469f50db808e005421e841f00c6065c39480a10dea1f743d890db040e0ed437987ed0e5a004c1d78571041541a637887ff0e721c340cb806312ea08bc1f49068a1b7065c20f8df71bfa1abc28c85291b4d081e7e786f10ffe1df400a905320d2081c83fc6af1955081e0cb841f016a02bc00a8063040d41a637887ff0efa1c340cb841f015202bc00a806312ea08bc1f5832107f610040aa8d4502ce00fc0434207840e391c1f88e0aa0a71bbc3fe86d92025284e220868b0d1e151400a86811cbe370411785291425404e0239012a09334dc0a78e02a08318cc313812f061140be21880b6a04f42ac2fa4fcb828a063441383051b613ede14a829f1bd5393e15280b69a5736a40a78d2699cf34ec0a78e0699c70c842e38b3c83931c3439c877d03910fe603783f896830dac57b46ab854a17fa11dc0470ae2448410d821f1a55072e05480b5059d07261908299032e018c33b868109aa13341f485c707da08f4432823b16820fec2ef800f038a072c0e482510d5605440b380731f0e338c673803d0119392e21f8e41856617fa6efc43f21493696218843f1ca933b60728520931f02d4290486b8862148200ac0150ea30394533422f8dde1ff436c8e1100da2dbc6fe9103045d1bfe149829d1bd50f8e072831f887e148200acfcf063e00540618dba829f0a8c86d4015829e0c7c72f8e470852005471e83e31c16171c37f87511bed1bfe0a7831f1cbe0f8c7058063028a1a043618e1f0436276c81390e3131d1b0e0728681054e41041b343e380c6011c340806d16de0ab46fb824f053e07040e78ddf042e080c39887b30dee02840a4c18d1b7500560a7831f1cbe10a40318047032e0a8405086f10ffe1c3439c877d002a2cfc70585c706421bfc11e800f02a100560a7831f1cbe10a40318197008e0a8405086f10ffe1ce46fb80151c16171c19081c70479005618f8df7029e) (q (ReplayFast.packedGroup 6 0xad44808063008e086c81487310f661bdc05081991ade17fa1f8c97512020fbc15a90e7057f0394340836706d2011c703806d16de20a41278df504a2070410d8291057d0fbe4ba89010292005403180471b8a147459f8e2301421bc43ff870d0e721df43a886e7116238e42fa8fcf1c6e2e042e383f107de004400983fb02a608e40b3825104aa34dc069808a91630c8445846e78ea2240428e8b3f002a03947088e0321d61b9a3a8c9011b8a018c02389750292147459f8e2301421bc43ff87390e1a2c7c67487511c7133a61598901002a018c340832110be055c0aa800f01c2059c11b825104aa094c8728d5d1a76376c72080410152021258fcb3f1c0e1d462198e408a3b24046e2897500c6011c674872901421bbc37886f30ffa1ffc3f686d90e1a1cb43a88b1f1c7237c410d907d0ae2147258fc0150d020c845958fcf163e43046fe4b1f9b8a018c00a832102ae0014023821b00a11d464808dc500c6011c674872912ea052400a80e50ea238e41f58df11c063f3c6b0821b1c6e029c28e80a10de21ffc3be862f0c4e15c42c99121079637323a8cce9002a2c7c6fe875122a92c7e6e28063008e33a43948975043635d458f9091016a15c44ba821b00c6011c05086ef0ffa1b6483b90809af70ed41d84d7599d225d40a480150d221a2c70887510d561abc1c1913f1b512c7e03689750d022c7c1274ce99b8a0524031843d19d23da46bd8d7521ee37c26bac063008e028437887ff0e721c3421e897502920054340832110be055c0aa800f02ce08dc128825504a6434c6ba4d7b92023714031814919d23da421e90f71be933a621e8ce90e7a380a674cce91b8a10f44ba82930e7a43446f38d7b076a018c02380a10de21ffc3be843d029200542ff85f9014e08ec6e6c465002640c26e2c197031a36c26bacd2d21323712674c97512021a046fa8e071c720a7403682af049e065c58fc1c1229525d64808149002a03943408e1919d225d458f8e25201637ac837842f1ada37fc2e38b2b194e271c191821f042e384c18b8ac7194a0bac32590ac9adb0ab46b04b1f92ea0d2448081491c3217a4219902692eb24040a48e1921f210bc70a8e25002a448a480c901084a108482983e312e924060a480151f6e24048058b1f13921b2e10d86ca963f05247db8901201601fc3c8806301ca011c6f58b1f01420664691ca671c3d2c7e02386810de61fb43968b1f1bfe01b4156824f1b9a070410b8202963f3f3c70b80151ad924067db801501ca348c4808b3f1aea2c7c373d07f0dcd2c7e7db8901167e00546ba8145163d240669180e512023edc394913b002a018c0238681224a17d46f88d75114e086c03685712142448412890eca24b3edc3948063008e028437787fd0e9244ec00a8681224a41fc6558b2d06960b1410d87511bed44967db872900c6011c05086ef0ffa1b6489d8d231bfa086c83b915300a941de003914a9a473edc00a9125167e348c6ba819720ed35d62fa8e031f9e35d283bc063008e028437a87dd0f622cfc7db8015028a10ec3559077163d449621d8207002a3edc89d8fcf0e5202d40578063008e1a0489285f51be238dc10d8ca32142171c128824b1c05449600a8fb7087602d40578681224a093c0e0914b1bfa455683f8df6a297018c02380a10de61fb4396821b040544967db8015028a1aac83f8b1fa24a2c7a89dc1491f6e005470a8e252276448e6769122a2871abc2fb513b8292005421d9123a0fe387a7dbcfb7223710f48554fb79f6e446621e8e409f6f039421e890121f210f40a480631f6e37c439e829121ee380a7dbd0f905263edc87c843d0bf217fc1578d7b0b020eec70750f98292018c70a8197087a1cf47208dff1bd61bfc87bc1c721a708ec2fc4fb786422c7a6bdc0631bce086c87b90fa9aeb38dc6b6c5c719452c7e00a88b18d022cb2453ccab194617ac65047918e523edc03f4389a1a60a5c6f54149802a03940a48b3f054a0e2420f87910bfe2c7c2fa84291426036405b88b10bde229a58fd147002a039453386aa94270fe47214791883e10942108e4112e90e260a48d6d071205241528b3f002a018c0a280e5008e1a44347868114260d9c1b48305163e17fc1198d750536028437987ed0e061e4406c8f93016e01a445381850b8e207c6d9816b1a7135d60728e071b5235c406c80e3016e2dd4034816b1a5d2c7e03180471f96404c14d80a10de61fb4381842f0f23011c3c88d7a94270e240a482a5167e005407290eb0bfe2c7c5098d7521f12c7e71c85f501b23e4c58f80b69aeb1a046ba50f99c22380c70386af01b222c405b50eb887610f47e5901307d61aac834c68106421abc5975013887a10bc72a4fcb885e381a6bac321165e217c35780b701b239526b7c43f086639421c4c149071235b60cb8fca92031484103438b8a5222921c4c38902920a9418282f706920e2c59f890120250e261c5814901ca0e247208a1314ce38f258fcb811c6d284e59f801501ca1b9e29086ab8d02382c72f8fcf064235bc723438980c6011c1c58149054a1b9c05086f10ffe1df459f80150cee1a043558a1319d6380c2fa8fcf071238da509c6f50fba1ec42828149167e00543408d6d14251aae1c586ab02910e2e0a48b3f07160d2417b8fcb060a10f4119890180c6011c700829b01421bcc3f687030f22) (ReplayFast.packedGroup 6 0xfc600a8161167e011c37987ed0e060fc42e390cc87e31bbc3fe86d9008e359c014805100a6089c1da8e6307cf16241d742bf802a039450983ff04761ca44ba83e320aa0afc580906e857f08ec39483ff12ea01ac82a83e30d0203940b2802101ba0afc00a81610d8e08b423383f108520f9c3654467a1de0944033868100d603940b280dd2066059c1f19055008e028437786f30ffa1fb437286d90e06265c2338d5100ea34b40288273216d119e0338466932f011c08c8d728d8f265c67686c692eb00540728da110be36446cb8d8d00ce10a44ba8a1394ce013a4bac0c5008e028437787fd0db21d2410d80c500da1a044ba8021049a0944160497580da0054023910300a2362c01281cf00451d3e1b581b88e6325d46c244cf9c2e37fc2e38e2488cf094410d804721410afe34080b5049e0afa11dc43d1c8210f4509843d01ca14841ff843d099e0f8c2ff82af0dfe011c11d8deb1bce35446fb8065076642f42c080a11bf61bbc113874e84770ffc21e84cf20aa0f8c2ff82af0dfe119c10d8b1f076608ec41e8d788477071c03280470ae208ec83e84270e6235fc3d9906688cf0ffc70b806708ce0eca58fc83d1ae1119e6ff8467038e08ea267c6ff002a03946cb8d8d0a42005439e8d8f038e019c6c880c5009e36746b490d28993133c2648f86960337cc6bc821b1079284e00a80e50a42013a421c68100d603940b280eb1bfe354c8538de68def3da47118dfe87ff00540b088b10dee17d41ff85c721e50ffe37b83ff0546380a37bc8b101ca1bdc4218b3f054a17c41fc885e90873f3c45886330c4e210c50949978d0201ac072816501ba415400a8161008e019c21485c71ae2046438287dd0dea02840618da88d8f0054027868100d603940b280dd20aa011c7088e5f132e01948a387050fba1bd436380a0942700540728da11b1a217c59b8a671b16367410b86af13bd17c6348868f0d0217c242fc01522bd1bde00a81610dee217c59f90131f96171c7e7842f1c85272e6b88b751b51217e00a86f71396013c05a80af116203943408729142641540b2802101ba093c7e782bf085e217a509c42f1b31272e05a80af002a058407286810862369421b8d991c8605942e38021049e381a421d05506211bde05a80af1162005407286810876013c4e58b3f2292210c0b2802101d6084c2b88b3f2292005402780c7083e058402385890752284c03280a10dde1bdc3fe87b30db21f7c58085c722864592580c0c7008e359c73180290776014a509ce111c16383c35783bb17a1272e00a843b009e22c439480c7016a02bc0728681108641540b2802101ba093c7e782bf883e00540b08047057e019405086f30fda1c0c4cb85c7023235e24cbc0470232361215fc41f016a02bc02382bf00ce028482c90cc9087031c20f80b5015e00540b080470d0236847e788431b2e2cdc0a7824b00ce362c6928251014200ac200908900f1263682a90fe92fb066c6c28d7912eb171c6b84901853a379a2f8c06b2066059407585f1016d22c61548d7690bf030c0638db48be303440c4451d886642921ffc01501ca1a046ca8e03029301ac0a442bf802a03943408d971c0a052683a8164809f066c0cf8d7f20aa367200ac149018603146d580150292030c6d74015829203140618dab029200540618db0802b039400a8149018a02ec06382bf0a3a22c47c985f101721a041908b2b10be393c218804f20d24582027c0e5002a052406280bb018e0afc28e80b911621a0442f8e4f0862397c4c68149002a1a040278b0108ae0ffa458c5f1002a052406280bb018e0afc28e88b11a6e17d46f8840d1c6e171c4e385f1057e17d400a8149018a02ec063851d1a6e103471b85c7009e087c5d983cb1c7d22c62f880150292030c340832116563f3c86c8681002a17c419082bf1bfa263400a8149018a02ec06382bf0a3a1a04027821f16020f2c73146c7818637022f8c149018a030c6d581490176030c695451d8d02386471c8e5519ce0c848348b2b1ca2171c721843714250afe15f8433214a05241f1c0c5018636aa15fc149018e02ec06280b9002a03943408e191c7234ec67382a9064201a405b843f1ade26340a480150d1e1a2c340804f16020ffc260853e829300540728149057e107c04f83e30d8e08cc80583f10be242fc6b68d4704361472363c3e3057e107c85544679c2e109c70f43e3857e052400a86910d161a041f186c707e2119c1908b2b165e17bc1c18dc10f230dac57a4467857e119c363c2bf0d8e1b9e159897c8d8f0afc20f80e50dce1b1c3a8c5211c791b9e0728a670ea21a0400a83e306421b9c6fb821b13191d4615f86e7217a086c1f183210d0200544c646e782920afc072906f084e348a1f1c2bf0292005407283e3228e0fc4365842914ce4592365c6910d1617d4708806d16de37f41c18dc104360dac4cb45f1857e240472a84291f9e390a1f8d0711c490f8e15f83ef21a2109c1f18e0a87df107c39e42bf829200544ba83ef07e208cc8058791057e1b2c28ec047009a1a044c689cb138e17ac11885c70be10afe0a483ef07e2402c3c8823312ea240400a8063028a039402382bf0a3a35b46f3821b1396271c2f590d1212a40fc848451d87de24044ba842f057f381c15682be87e30fbc15a890107e2439488c8df487e325d41f8828f07de))))) (q (q (q (ReplayFast.packedGroup 6 0x361a11dc01519f210047cb8d98835b00440c580b10156005431786270d02018c1f08d0d1be2012c6e386ad0e5217d487881ad1c06412459b824f1ba617b42c98e3f1f2a15cc10c8e39018244820d6c3e10d5a43c42fa8729002237c46e38e37002a34340c580a50b8e0fa40d690b307e20f3411d804b002a34340318d37017a028437887ff0e72017411c803704ae374a1f8c01107c238dc35685f50b8e0fa431381ad2166005468680b3014a18bc1f880331f42164c1e383ac87e338e471b86910d1e1a3469b841d030a10040b5892e87d302940d482be87c318cc313831107c200541f88d0e87c318cc31383110d5a004405880ab0d0206a436386c9079a42141f4801b0066093c1f043e9814a01721f0c68107d20c841f086ab20d224141ff8dc087c31a0426983e11b7634fc2e3816b12150fa67088d2f1b520fa470546c9802a1a443478d1d1f32345c67d90691a0a053c0c283e919e51b1e00881a90d5a029405886910d161b1c095838105a50f8e269906907c51b1e345868f0a8a005468e8f991a2e344467d86af0a523262356d06d002117c62a4851a8a3313042a4442d8d0234fc6dd8e5102d61004481431d8d161a3c2a280150d023e6468b8d1119f614a459342078262060a008c6330c4e0c44008801519f204ac6c94011885a1a04008806d0546093c00d8015040e34342fa80d5016e299c28c9171114d081e031842d0d02004403682a3049609440a78b370c66189c0cb84cb063a081a2f6c0d500363e8228cc0d507520172103c015040e343a265c0d9085e02da103c0151a3a10a4681804b040d13262398f8a88c70364817431d863a0c42216c011087a0a8c2ff4389a1fe0c76319862702560c22103c0151a06344467f8cf3053a00bc20080c1009f41e403c40118022013c0d78a67040d013e18e8d951bbe013a18ecddf040d0afe00a8d0d22e20e2c1e6805d006a00cc216909312ad08ee019805c802318cc313801106210726356831d0991004600888b1035e299c15f823b039238dc6d891710bea171c1c583cd210a0e244ab816b1a6d0e2e71e8db10d1e1a2c2a28e390a52324a0e4ca67035e41441908463039237cc6d991650096451c3578b3509960f340508389017a34e20e4c32114ce1a0421485c710c22cac26981c91b761ffc37880a1017a032c69f838b2135118e1908a670d0237041f083e3079a42141c4890507ff05ac6a243e39cbe1a3c345854507c639520d7d15d035d0fc60958e2887c71a041909069164e14a46e042bf802a1a046868d0f1a3a0c842e38b2b14ce3e62072c01519f6032c68840119c0a0afc70884291bce012c00a8d051b1e08ec8288da901ca004405080bd019634bc703838b879a0e260198fa28023148437a87dd0f621bc43ff870d1c2210a400a8d0501aa382c2698cef02a6004423140e59b52381470884291bce012c11d80e50142032c7e540e59c22438c37a87dd0f6236a42148e030d5e134c28c852701c90afe28e8e070552005468280d51b1e3814347868b1b5210f418f80b70a8a382c269838a847708ec14c82971be108ee4808e0282c3134c71740e5a082382200ac68101ca08ec1c4801505620d9c1b4830502c20afc41383ff086e17c215fc161002a0afc11d416184760f8c00acfcf0476039434083f100d60594010907307e2415411d85ed04660e2400a81610d92171c6c145ed8476039434082b506ce0da418f83ff8d0201ac072816501ba40cc0b3905507120ffc5ba819d1b750ffe6b581931afd0fc61f88389011e026c11d801501ca011c3408d8d1b22086c1ff806d10520ab4127825106ce070472e43ff8476446c42f42bf857e402a1c4cfcf04760e241f1c2b105ee2cfc1f1804d20c50f8e6bb885e871308ec319862707120ffc82a83e30aeb1cdc1ba830c87ff030c00a8d86871308ec07286330c4e1a041ff828d06ce0da42ba806b20aa40cc0b2830d02ce008406e8375049e0e244e545758d0208ec072828d06ce00546c6829121fa36421ffc23b01ca1a041ff806b02ca0084839857507e208ec00a8161008e013434086c70466133c21490bf0bda17bc868821b132a08c484546c78aea107c855823a8aeb0ffc11d86c7055a15d403280671c0915d600a816107e208ec1ff86c7055a0ad42678233008e028437787fd0db2210c2e385751be51b1e340806b01ca059406e80212066059c82a823b008e0d9c12783691396019405086ef0de61ff43f6871d0e0606e408c8d6a87ff0fc411d8349002a36446cb8d8d07fe107c214902687ff086c00a8d9700ce08ec02380a11c6a1bcc8048d8e87e308ec00a80e50c66189c34082a706ce0dd4885830c847708ec8798015047644346ca868100d603940b280dd07fe0f8c0b0806707e237c459f8e030dee171c2fa86e708ce06747258e3c88cf011c23380a087e3005411d910d07e2063c6d843f187fe08ec70a80151b2a1a0403580e502ca03ac6ac83e3214e1b643fe86ef0522019c02380a1083e109c3a842bf8872390211dcfcf002a058411d82bf167e217c82a897d04760afc59f885f0d0201ac072816501ba0ffc1f190552292011c1f88d791c0a019423380a1083e451c2908e4688cf011c82b43f184760afc59f885f0d0201ac072816501d603741ff83e320aa00540b084cf2292011c03383f10142107c21384292049) (ReplayFast.packedGroup 6 0xdac0e483eb223240520e4cb3f10de446439840a180ce415400a8d09216233dc67d804903360dac0e48cf501be02840d28d17084e417a050c01520aa33dc02480672066059c0dc87230fba1bd4050841f084e148468b41c9802a34146848ce10d2219dc346868121d203ac679828719e2095488089fb034a280c4f885c30b92072468b411f892e047a0aac0c900ce055429590470ddd0fc603383ff014238640648db487d741546b58d73032203241b580a10dde1ff438e81bf037235f429381671afe069481943e381be0462009c2070026389c00a8d0d01aa0a941c5401380224154319862700260c2a1f0c28901a20b4a009c207054a004c06a838a87af10b47054013840e0a9400880151a1e446468e801301b20e2e18982d28027005459f8d050b8e10a414c905519ee012467d819100ce0a9468880e501421bc43ff87390efa0e2c5bc82510472004c0e283ed19fe10043608cf287171bd43ee87690532005467d819106d20d543578d17034a299a1c4c68107ad0c7600a8d0a840f263400841bd806a01ac348868f0d0244a20a8c1e91f0900460088b3f02a244640d741ad854a160c2fd415182a238dc0088b3f1c0644642fa85c7002a3434348868f0d022cf4651814b1c4e081c4b441518d161a440a8838300222cfc34081ad1c2e36cc702836b07e106b600881510d161a441c181ad1f2206f215bc1cd03f108be21084291ca906f600881510d161a441c181ad167e06f401c822f056e0afe05280a90a410ade59f868b0d220e0c117868f00ba17c4260851a845f0f841f183211c3e36ec1b585ec837b446400841ad967e005468481ad1c9606f20a8c011002a05441178d0c82a3004400a8151045e343a0a8c15100220adc117c0d5054a08ba15bc0151a3a005459f838882a3054400882a521c105460088b3f002a05446868e371c06035488c85f50b8e0afa0a8c011054a00540a882b71a1d054600882a502a20adc364415180220a9459f851d02a20ade06a822f85a61a44345816d86260e020a8c0151a0a0c8418e4011802218cc31383110352299a008c01102a236546c686ff1b22361c0648d9700ce06440258d9d1ad2028437787fd0e921c741b5816d22ae005467c80d7042a08746c590651b3d05b66ce8d87019208bc6cc415182a2004471b80631b6206340b690f1056e38546d880c91be2012c14885f50d161a441c18681071601b41f5824b049e09440e790d521410fae058898e87170324025829101421bc43ff87391c06071c2e382390f72275a15bc5f51c6e00546868e3d09a62e041c582b707d617d431786270b26229a1f5c0d70d221a3434083dd20ca017400d80330516093215bc0151a1a38dc71e84d30716035c22085f5170236c40c680631c2a03246f8804b052243c405086f50fba1da437887ff0efa1ce43868e03056e44cc1f580b6871738f46d8868f0d1638e42a286c282db37c41c5816c899b0abc30043fd806e01721c5c43f20c214820b6cdb1031a018c71e842709a605b46728e150192012c14880a10de61fb43968e03002a343406b84331c2a0a4402586910d1a1a042fc8b2d194615c4118907d149a0a0c10e90651c7d05b66d8818d00c63854064804b052238f421380a10dea1f743d886ef0ffa1ebc26985e90d1633ac34786770d0238e42a2838b0a522c9c64c85170ca61acc40788131022201440087610fce05b419282d9158505b62e185c906461a2430e816d07fa11bc27b43ef89aa13347c343898d02338c6824151871218cc3139113002200540a883ee8bdb1a0457a8af709a610b62e38e5e87e30c8457c438980220fc453381518d161a44008838302a20e2400a8d1d19f63e6468b836b0d5e2dca1f8c01507df0e24684423780da1a443468681209a092a0dec0150d0234746828cfb0b8e0c845a0415182a21a04157806d049e073c125825100221bfc0cb8063037a37cc70b8dd71b66012c10a836b01920fbc81041bd80220544157903d0d1a1a4403682af0d02092c12781cf0516094437f819700c600541f781bd087e02dc06782371a1106f6345869107061bfc0cb8063037a08dc067831f887a02da11bc0151a0633ec85890cb00960dac81041bd802a1a3c34586811a1236ac70f80cf09a602dc21985451c3214a45b68b27069632620a8d06d0022054470283211c2e1a4434583831b660dac18f868115ea2bf40de8e4682a305442198521046d08ee37a80a0846f1a2c348801107060e240d6c0150d0234146848cfb1f320c843c8415182a2379c19080111bd61a4434586810706369c1b58af509a60c7c6fb4155884242e20a8c011035a1bfc348868b070608ec18f80cf0096065c03183e10642071c21686f10ffe1c3439c823704a2421c1f8816702aa054407186dc885b0ffc70c8db51ca2032489a43ff8842028406680cb1b550fc606786910d1e0fa637c908687c31a2c34785451bfe36a47058e0706d6134c2948b6c84771a2c348801107061a3c346841d030a0c7c348868d050e1a3c34586810a8a08ec190842d09a624145848b2715ea27cc03981b71a4d08ee345868f0a8a37fc6978da91c16381c200836b0a522d520d6c0151a0a0c8418f831c80231a0400880ab0162062c0d68d951b2e3634033804b053a41b40d78da1166e053c125824f0852362c6928251003600bc11d804f017a)) (q (ReplayFast.packedGroup 6 0x9fc13e86a68fa70a442b98fcd04091f463aa90448f9f03141dc844a8f8f1b644b88202850b0ad418f4281850a1a8c14047c5878a0e9a3dec0750dd2431c02847bb81a6105404447b98d121d1c1b747b3807a09fc20d80888f63014441d86b48897109422547af8db21eae81c90c28e970a3c12981c50e9608e239dc4e70d9518b636e87310a590c3e39d905d0d690c1e183862d061d013e030804e8f43012c890479f809642423cbc679213d047e025811e8eaf01943ab47918846453a3c6c29322ad1e0633c909c8eff0184582477d8cf23dca3bdc6451f691de63408fd08eef2d245a843e3831e0f8a387c18f0e1d0d4e03083528edb19fc4bd476b802a3e6202ac04700a90146023805080a7011c0294057808e015a2e8c67b0ba1173633d85cc8b9719ec2e544df8cfa137a26dc67d09b5135e33e84d68ac318fc2b045638c7e158a101c04b040501e603080788473019411c415380c6054a0abc06302ad01d6030807487db019c1f6420b8096082a102c04b0409082602582088237012408d407780c201da177c64305dd0bb632182ec85e3190c17844858c821212244c6410911121e32084868907190424142eb8c860baa11ec0650479198631e86608d6319e435843258cfe0c9226ec67d09b9136633e84d88ed319f47bc432b8cfe0caa194c67f06510c9e33f83268ccb18f433244818c821202359c6790d651ade33c86b68acb18fc2b2455d8c7e15722afc63f0abd1d963fa87e88ec31fd43cf475d8fea1f12365c8050d951d0640287408e4f1fb439346fd8fda1bf23aac7fd22791d463fe87da8e8f1de43bb47458ef21d9239cc7790eb91cde3bc87468e371de438d47318f7a1eea396c7bd0f551ca63de87a08e471ef43cb47198f7a1e02386c7bd0e311c2e3f187d68e0b1f8c3e747038fc61dfa37fc7e30ef51be63f187c68d87204436146f790221f4a37ac76d0fc11bce3b6878c8de31ecc3ef46ef8f661f42373c7dd0e451a2640686888dbb202c34446cb90061a22364c8090d111b1e40386888c3b1fac30e46c38fca18720c0c0c3008e0602360c321032e0a641a846b581c6012438546ad8a023fda355c64321e919de33e87548ceb19e435a467380da3f62338c06d1fb519be32286748cdb19147d4427180da09c2318c6451f55189e06b8f64811b01a4046408980d202222b7c6470add093e036824e848f01b4123424980da0922125c06d04950936036824c866b1a0419a45f18c8a19b224ac6490929021e0348086810b01a4042408b80d2022a2f6c6450cdd172632286728b871914338433b8d020cea19bc681066d0cce34083328b0701ac7b6415f80d6057a0aec06b02b9004e1ef8012871301b41c44575802a431228ec0371f45145e06b906489ef005468e44d5802a345a267c0151a2910b600a8d1087ff005468743f1802a34221f5c0151a090fa600a8d0287af005467f4385802a33ea1bec01519ed081e00a8cf28393005467c41bd802a346a0d7c5e10d4d060658c805082ff1f8c3a2416583021a940bf41638bca0a0a0b0d067029f1ecc3b540a1853a012c0cb90a9014240a208fc29d032e0c84814835701431cb43f6876680ff0e1434c837c802700443198627002641542ba401380221a4434786330c4e004c18681a70142035403f806d029e0e240c2801b024a0174849812d16be25640b08d9280ff0284313863300260c3408f807f0d221a3c0c28125212625a208fc0d50c4e18cc18686910d1e0fa403480330c6618bc13b81dd02330484011407f8022189c3198013061a069c53386910d1e061405086270c66004c186868b0d1a01fc6c38d9d035e349428e841d1b3215142948401023e24a203fc01101420a9c313863300260c3403f86910d1e061408c84d3103e047e0929092823302bc2ff83d680ff0044313863300260c340d382a70142035405b8e010b8e10f403f40a1863a004e0088681054e0dd431883668023004400986330c4e41541854013802600440a28015040e2cfc37b80a1221a343471b8db11c2a01240c7813100ce03246ac80df026e38ec08c81a51c7a058c08f4119802205148868db10026385471b80151a1a06f40c78049167e1bdc819816702aa3e5c71c40a18d161a4400983830022415400a868f0142343c70b8db31af204c4064836b026e391408c81a51c8e150c24b852716c5046672290551af2356c06f80151a1e01240de8db31b061a44347903302ce06240dc80cf0e4201743f687030236125c5af8e468143004c1038b3f0dee1a2c3488383002202840de8131026e0724024819b02ca02940d2805d02c604646a58db91b76037c24b84ce82331a2c347854303362cfc05083eb01920dac08c4163884e458a08cc04900ce01ac340811902c6059c82143eb8d02387470f84970a4e2d8c590834b18ed046602480dd02321c143ee86f5079a0fc20b2c01100261a2c3488383167e1bdc05081c9033601240de806b0d1e1a04819816503120374067805d07fe0fac21684cf82361c143ee86f51f2e0fc2216cdb9092e2d7c6dd43ff883e02dc15983cd045d0fae008903302ce004c345869107062cfc37b80a10392066c024806707d603241b5904287d700440de86910d1e40cc0c480cf00ba004c59f8e1d2232133c5988b5f1c3d07260338013167e1bdc34586910706004482a8d6b1ae6) (q (ReplayFast.packedGroup 6 0x1c7e3588f711fd914f6016871e8a77070c7e8432d8a7614f2138c32d04e114f629e86a6a033441c240501588f218ea809c40b08c940460b880bd00ed1c7e0b8871e8fd300b405e87e88d9f096c03c437b8fee19921bcc37b06f11136367844c8dab1b54332500b8e720bc2804c64f1fd93f96330900305d93f7e0e387a09fb70a5c846485f842e217a7eccd671a9d3f4610a8ee09bcb37941f54fcd80260ffa7e5c4e51b8937d66fa91049f8f183c1764fbd8a9e17542af4fb78aa615ba7dac29d10793ec680082f08fd305c43f44fab8c961ac27d4c34b20093e960ca90dc9f471fc47ccd00105d537f66fe86649f2f1f0c7cac1eb0bba15923f4c0770fd204127c6d1070f6e3e0e275852e9c1317747044e178cb20c5470b4f798bc61a9a7b9c46f090139d610a82171ce93db66f882ea9a3b34743da4f698e8e2062692c3471a493d9680082ec9def126c7f284809dc7086c10b8f0e9b5f1a7c6d74a038322280a770c2910f413b7e31a863903b93b7616f8ead867e0cd272fc1c3053e081272ecfc30759395621e83ac9ca30d047c6415789a6055a723c049033a443a722c2970415390e067805c9c831c2c3d44d2b867a34aa71fc213003e02da3d1c7f10f8615720bbc7a302ed38f6340833d0d4d38ee35e8fc69c73153c2ae4db98c1a183c6dc4e3789fa151271ac64b0cbd38a630b85629a1b13ac68644098d921c0c2044e2789c6142426b4e25868e179404182869c470e5c011408d807e023270fc6431bb5387678c8f210b8e3caa70cc6571c2f1aec2f64e158d7612f42e14e1380d201ac0b246fb8df60152708c79b0935383e26185c29c17096c75d4e0983ce15926a9cd530a5d381e39184809c0b13c459b4e0387ca2d2a700c503083937fe7718edf02d63a3a6fec7f1200244126fdc10f030d37de1768df58e721fec7f64df38abe37c637c87589bd70d146c84de781fa061a6efcfe10d5522ee41a85a51175376e7de86aa9baf1fc46e9d0010d5537362a7855e9b5301b46d48dcd02d605bc7704dcd9b5201a40368e8b02d23ab26e3c3e509ad371623884829b8313b43634dbb87ca17426dcc4831b6b0bb46d9c7390f3136c600b801f03e536be4fd82889b571b2437c855c9b5301a4036806b1d423bdc0b88edc9b4f0a1c05680a305a5369600b801f03f136865b185cc9b3f19fc3654d9d91861764420427984f20b3a6c3c7391b0d3666234841c9b2f0b647f74d958a1213626c9c02700a61fcc1a94d9180d201ac27e81849b1f1b542414845820221123b2c7651029363605680a3059d339e67386c69b1733ec2404d878ff619826c2c2ab03a6084a6c1c2a51aed35fe01f80889afb182c30b849884c3190c80086cb04c20bc26bcc6790bb217ac80841d983b2076c31d4d77839a084a6bacd03068e021a6b9c2271e5135c614e819f210535be068826d011135b632886b29ad70a8c1674d69885e1192123c2a304d2073c12343238cfe0c8c83d4d67a1be1fba6b0cf830cc135762a785629ab7445c26c474b8b8e1d2a6acc027080201da6a9c7310db9354603682ad016d352e06f80e31d05351e02280229a8b196c31d4d3f8152029c2ff4d3b816a02a4109801b00b934e619886709a6f1734697c349045a0cca696c60b0d610b560688088859b0b5405382cc8ee73f843b94d2b86b2349e16f83328bdf144c2f786b09a4b140c04181889a472ba44c485a515b1200e40183869a3b3dbc3584d1b86920e02401c8030a91345e2a6855e9a2b11bc25084829a1b11bc6864d118a5e343e39888169a1b128433a84830f262052685c4fd0a85342635d86a69a0b03ac0ae4d0381a6022267fc03f081e0e8a67dc7230db933e6271852e89bf144426f4cf78a1612a42974cf58d921c2c2e84cf38c6a1ffc2b74ce9894a33a42414cef86920cd2676d1070a1633ae3db852c89b7142426d4ce98e461fe47f64ce78f26120a672c64b1fd9338e156836699c315540114b3589de2cd25c0c4410a592de6257848096eb0cfc3534b0589ca2c125b7c10f09292db62528b3696c71c2c3644b5f8d1218247f64b55a25a197a5a8c7030f512d2616c832a9683073c1244b3f80ce019458c4b37a25a3fb259ac06300c206dc0bb4b318cee1e9c58fd1111fd92c662a785d0960b11c426e4b01803207ca57ec5031fbe0d1405b806903092bde1e183aa95eb00fc0434a13808207e2372c02d009202f403a83e320721b9203ac17100e9280e149836b06a127ee32381f893970a4c1b59144932f13f40c4498f834203c40ae4547898215062a386970a81263615382ce92fb03544bdc0391f4125d60cd90c28b1f0b3c05a84648b17162c2c7863a9203140435346fb8df60812458d0192185229e3b287a709ad21be23884d690c3141c0dd485f83861f1c881484381b20b4a413c3c50759207e2118754902315ac2dd437986f21a9a407c7f300ed2036379844e900f0d9c1a088068fab0a5c0e380650fa9202e27186c685970aa4165480989fe1a9a403c2df1f9120161ba82a705a50d761ae80b690070a9c0d58462900306ac3f547ff808a0e8a3fec57107591c7e0dd807721461c7a3fac43b07651fb614885730be51fae15a8fb08fd31bf437447e788760eaa3f2c02700a11f8e16c83248fc3035c7d247df89fe12523eec3c507551f6e2c083b28faf046c80c820a84ff) (ReplayFast.packedGroup 6 0x33ba8dac2bd0da546ce61b84e717b546c661f84e717c546be322868105be196431d51ad862641028d5c6430d9546a67eb8e34a34f2d2c61751a585be0cea8d1c6dd0e5a2d2c6184d618baa358471c51a188e630ba8cfcb4b154546762ee86caa16f139485b519b9c72381e70387c8a33311bc634519789ca13c45fa51959f7e38e28c9c4e522c51b468c98641194e2b9c5368cdd197619f42ee81eb095e1b428bfc73922fd464e27284eb192546462ed8d8aa31f12b42404e518d0239428c6c4e509e22ffa8c5c5d90db9462640b91878bd61944358518588e2362a8c1c51118d946060f38f8485d30ba46ae517f8c1e0baa8bec4e509e213ac5f9517b89ca13ac64c5179894a31da8bbc145066d45d62578ce6a2e707ac8944b19845a2c626dacdb5091145c608084f3228e35728b7c2df1a560d6432c83150ce60c228b5c50b0d611f362ce84ab0f99436623790d88f9b1f347f645798e0a15e28b4c5510bd615e28b3c56f073a33827ffc3491ffd45966f882f0a2c719e43259134936f16944db51618e463dca7c1c50b1f05362e3208d8aa2bf2b4c55f867515d945761a48796a2b73fb43f891598f863572605c673208128b633d8a15145a175c605500ba0161a22605c6c90e16172a50ec5d51439172e2a885eb0b95278e2ec85d713c5296e19e82df06b20cd250fca5b0bba176c50f4a5b94b6177c6054a1d8bb2175c50e5157895e455608090dc927745548ab892309da24ea8abc4ef09ea2f5a8aac4f109d613cc494514f928a13d45f0514b836e1ee28a3c7c90f961ce4391914705dd452625790dd9b7243728a3c61b090d45162eb85d51801450e2638f24a27f01c4145513d8eb61ce439186890c26121a89dc10120ee121a89ac643166d3e362858f8d1a29354e2858d52a2670d94199512d8ca61e5a894c67b0a9e1754892cfbf0abd2dd63408b74a247324c890c4a918c9446e85e8feca22f144426b51138b462a2a886c6530a221e5a687cd0f0a5911ae297846b0cbd442e2858c62963f192c58f4d0986863422880c63d0c7e2b6a638c4b3095631c2831c64f20c543fe151824e8aef00842bb824ea1fb035c02e4b49828a2d225bcc4af16f2199222dc45b016d43e632286b90d4d2c662ea8b18a1ef03f40a28186a1eb05640c24b798fe2441c5bc504788de319a0ebc1d70fc5400e33f8d978c86365a7f3c34b1a9e3f9c3f14e418e461f22303d1052006353a302d0470c0a181c2e88e4109b9411e8078cf51fd2411a879c1db039e15ba84cd099102943c625284b1175143b62528c70a1d712942588baaa1cf12c45de50e3861643860d090df81e2057a86ecfed20f31fc4800910720f143666d984829f473e8c332508d8cf242327e3c6cb0d8e1fc47f08fc70cc1435630b8cf4a1a72d2c64650d1836e05e267dccfb090d43361b2830aa19717ac65a50c58bd63142860c5090a16308a85fc5eb15bd2e6625484b3173142f67d887f0a17311c471350b788e22c147f58480a16704044ab50b18a123f62856c04503f105462d28150a13f11bc84f47b59fd21ed2674c46f19d134263228d08a1530d2c59150a78a1614ba852ce350cbe193c5604f838cea343c7c14533894204040db85331a29427e0808ce98c9e33a284ec73905d9426e5738675157542668888d4ea12b25b40808c5aa1273f8417650918c7a1904557508d8d961fc46a7508b8942321a67ac67b19e9422618983068edb0d2c3b650878cf21b2c3f88e3487b304f41ec8138a0eb18fc83a5085836e05d2840c1d30556093a83fc0eb02292eb625684af09422eb283ec5d5196141d633d85d520e941e624190778c360bb283ac54f19e941ce33c90718c962cda837d12d0cc929d633f867b14e941ae25784a1157d41a625684af1519419633c867b15cd418e2548b368a7b02f429e4daf8d3636ba162c0cd058935c60258d70a0c3030c0dd47d3843a1f4a3f5c0690fd51b3e01786ce82af06640ab50598baa38e26b4c0d91ad101d6016807489bf11cc26f44db89c6136a3abc2990ead1e4606587908f1b03243c6477f804e1dfa3bec63d0ef923ae02288eaa0af06940af5011805a40426aec5d51ab9385618c8e149a2b13ac68a4d7581a635d21f1c04907c5414e06a8fa086a702ec1a94fb9802a3ee2828c06300ce41aa826c681202e02cc1fc81a30021233e0d288ce84e30ab41384e438066390a824c4e309da221a823c61709b9213e0318065169120fe460883f109d22e621f82af016d20fe32188b90cf6174c41f86c900c201940bf826503ca20ca59fc43b15ed22e633d85d30bc622e45b18b3ea08b0ae41c1504383d60992820c2df061140fe31585c2a06720ec0294e45838e39127acc4e520653cde7a58f590b8e3cda81ed03d198a176c60b503d8bae1754606503389e613c4493503189f2125266bc6550c9e194c66b502981b21502264c5110991401e06a82d291ff040468647bd804e1ef23f5c0cf0fd523ae134856b03ef073c0fb404f8182109402748e189d2401a46ec63b0aae008a468c5811ca919ce0e986728f7b02ec3de48cf81f228f22fdc5fb119e23840f488ea919f07940f388fe8bf7233c46e81eb11a117e62fc80b50bf5409e01f8084a04b176c2ae50218a060622393c6d900a107b6374872703d940662728471090114ce88387b70a653f4627284712031)))) (q (q (ReplayFast.packedGroup 6 0xd0493083e52346190c1a091caa4c30b7c33e864318b2192c28486dd0f2e1cb41a48335028a19dc615517d88122f7a675c40918852f5e8be8bd6880b11c4222840520320f94883926119d549f62568405888a120420287030f2943561f28405080e149412b90d509ad49ee25691849faf3f5c7f65279a4f2177c2eb8a2ea4f32f742ec8a14a4ef3e24939527593c6461254dc6a10305278e4f18a9b13d549ce2388768a4e311c47bd526f80360e8a936c67d0cf6324a5ebcbd709da138c5ea4bd797ae139c6194d458c1a362a3bcd0690ef215ba5cec6470aa635125c5cb8b09da2e726f3c67b1bcd2d7e5af873905d618543078b369b2b11c46ca526ba4d6175c2ec8a1aa4d7300c2ef8a52a49715549255269a46e1b2a0e8c34120d217842b781d12495499e62a85d91461499633e867b18711b562728c94890b1b5424250698c6e15548eb4d9986820cd45d182e524952a3615e836c95032a045468ad3095a2aba540cd9920d212cc5404d99950e12c45534bbf80d201bc05180af1b312eb62378d8a974701ac9274b99977e2eb45cc8ba28ec3008423c8760a1cf0b9c1994c2583ba091405b4bbf984a439c5df52638bc2498c1c7839d06820b7c6958c2f0ce646b432d924b0b7243ca612cc25188a12ac5ce52638d7e4852617c06b003e475a5dfcbbf094631d25d1cc2f094e2e8a914c50b0a12319a204c39907261184204851b24522b42930cae70a122b1a92fc63d0d95497692e84b3094e2afa92eca8d150712a4541525b8a0e2afa914d25b1f9e2a745648ae315160f94914525ba4b22b342838ac0a4b3142c2848ab2a4af41dc54e8ac915c62e5c5755255957a19d45755253931216a4545506f8c7a41ba54dc5df1535494627684e31529493e19a833700da0b9a926c06b00da0cda925c34105ce4926011815b23ad491e527867714850b9e17282e7004549160358069030d490e2aa81dc9fdf190c7f7523f8cfa403c7f4867709ba2d4c1f28b64a47b19f433d8ca4a403141c7c54b5f8ff62d7a7fbc0d308d1329e151824887ef04141fb81ba97ff403c7f48f7a972f0f948e547618c8e1a0417285550c7510263b084090b97336c2ec8a7088131d842e586430a020d041cc839323a62e5c6538bff176e19ec222840900e2489a5cbc6431fee480433e839307321b24381923d0a0e11cc2538f8b172d48061c98bcd094e32227fbc6430cfa0e4c36486dd0e061cc49008ff7247b48fc1cc8bf0a4030e4c1cc8c1b247a48027fbc67d201e3fa428083411fed490633e900f1fd214047fbc677028a3fda91fc3e5080a11145e8523b895212cc5d7520581fa424a900d2010a591d861cc876120ef48142eb85d914411d862e5864320ee1d841c9923b18ce129c5da523ba47613b433c86dd0e620e4c91f852d0a16319a91fc445176948ee1cc8bfa8ec3190c271867906821b1c8e5876107ca48ec1c98399172a129c1cc8beca47714241cc8bed0ca611cc24c50778732172c8f78ca3072619e4321850106821424344900f0e723fa491d923d081201c40c28189028a03f483b84d8a47b11145e4523b8732305a91cc5510bd634dc6b6523799461764526523599b217645375233a466175c2ec8a22a46729ac2ef8c18a463484c33a5177845a45da917c5ad0b9148b690285d717f548ae2548be4a45311147ad5227821e0622912c2d705d5488e0a283348b97172c64a51ad86b246b22e5c5cb196d48860f282ea8b970e6452a8c0507ca139c2e5521f8bb2295290ec5111f55486e2c99219887a0eaa90bc4e717cd485632385e11ca1484e1a491e6a397138c33d900f1fd21b24385850909b6389c0a286170c1a17443cb822d2395434e8698caaa22f11cc88b45cb8cf6190c2ec900f1fd21b243858647192a32fc2e58cb50aa61a0416f865b0c7631cc2369116a3cf196416f834123cd48462888c729bcf19e433e8ca682ff190c36386c91fc205fc177826500e2379a907c4c50cd9461633e9184a41b1dc41b8520b836e47ac0bc4f8d89423e328f3c3330ce6479a904c4eb09c630e27e0c1eb1f81302e69583591815481e12d82f0a40b305c2ef8a68a4071424900c507191147fe66285a3179147f60a28a5aa3f733142ee8a68a3f3193c89a5093a126182430a8df6a3ef353c8facf850fe218647cc51f38c1e3db2042c03b010947c639685db0db947be27684e317f147b630c8562a3d7190c38b871b1fc21a2430a82eca10b13bc8424ba9895212cc5d4510b8a12442a8f4c4ed09c62fd28f3c3172081479602e8140a3c7478c27384e3180d478e64b84ed17f947862849186a3bf196c2ab863aa3bb07ac0f48980a3b714442848c7495872a5c2738ac2a3b319cc19951d79f920cd4156824891fb475c47e84e91585475e27184ef11f5424e31e9092a3a7474c27184ed17fd475631e8b36a3a730242738c98a3a3111429651cf9802139c6484c6b8c9631aa8e4c5d50a9e4722635c64f18d547361168cf496ab18f45aa51cb86920cda8e4c64b238f05444e251c58eba158a849d1350d8e183c84950bd9fda077c85e4c158c96193460a51c3895631b28e0d1651ab937ce6f982f0a37f0b7c1b18332a37b032429d51bba37613b4277892a91b713d446d51bb980213d44ae48dd8cb623728dcc5d717d146de8db8a9709ea23f28dbc4ed09de23d2677d005028a) (q (ReplayFast.packedGroup 6 0xd0432282df0cb20c5c8f38a8f069212f456385c90b2a38e43e08f6f24a93e567ca8aea9ff3043c25e84949f2b0d04281864505be196418b8fc9151e08b408784bd030e1724038859504ca29c27b8c4e319553db62718c9c9e8b44b463e4ac79bce2b1c84d84e30dad37368fd85d914b9366618b85c29a6f17548fd4ced8cf64652132c1eb1f2a099439b87ca99d713ac6754b3183d607a44bf4b19895a406254dcf6d1b99116e33e867b1935114e229845a8f2b0f9480c90b70f2a05143858b191f91287e2399200943b287450f4a8f8d02475c7e4802108f20762544c63f225129fe33d864114fb3efc6ae49e18cf6462a36acfed1ee21aca204c64f1661101631e907283a3074436a8ad083a307441c786d508122ab41a0864124ad074654d86d5081234dc0e885ad0daa102420292150cce2b445568aeb15c60b342fc90bf151612b47a289ed14fa0af44c441d18daa2b4436a8409155a10146f386d5159213ac23889e1095a12043c78fe914fe36540a281d094ff172c8c249e189d6190436a89e1151e2a240e885d90a12051493b4405880a1b5453f8a9698c33fa426c4a7f8812101436a8a91080a1b5454a840917ae101436a8a7f095a49d253fc6d514fd101636a840906821012542c4ad19da3f52202cad107f6278c5eb8de7150a0fec5eb8aad07f6278c2028c6115112a165528a850c8212b436e9161156534de35d921515a22a744f18bd71a6e2a2c5568405895a101269bcbd7159a2a945428445095a2acc92c8ff91fa931861f2864108e2472c93e8a8e986f11142568ff920311de63d3879320311b5654d87790daa385a318c4c5063218c236aca9b0ef21b5420486bb242a2f5c2d985ad068241dc3218de70d96204c61b8c610c86366469b8bb5172e2f4269bc4ad1a6d366662e8b97187534de22286430d121ce436587b70a5a34dc8c28d8b149a272430d92209a6f430462e4c6198aa2f2493d8ca2986f305c60f8bfb23c23042516c4ad09422eaa3bcd0690ef128561f290d28ef328b436a864315361de46f3907708122f5c80786f70dba1cb4365881306820b7c6308145142a298e65592391941285684591cb0a1236541f2918717b51de62f08a2d142a1b5454d840906820b7c3bc814514c60d0416f8c2f073a379c2048c371b3230fc2758d369b33138c62e91850cb2366261bc3410bc20b7c3bc8145185e0e746f38643081245f48cf900f0dee30dc69bd24b0cb246bc2368d991b1530de5148d37186d467e204918989d630ea8bec34105be30bc27185090dba1cb492584d908da46ba845c67717e249c46184a2d942a1b545168a9aa0d32a6c2a98409068246bc630815b08f13cf618b85ec988b0bdc1994a2d881248246f386430682311483b8c610dba05145164c4586820b7c2f08779028a19642049209188a499c2e592371b2a1e9c3c990191b33127c65cc3170b9131169048de70dba28b63968c551946365466d4a15881232e45eb8c45153616b436a864306820b7c79e867b20ee1b743968a15145a307c9388caa945b422c51a4a158cf61b743968a15233e468a50ad08b145a28541f28a2899732a6c90a86690cce31142d685b30daa10241a082df197205148348d98997332e4531c68724ce172c91b85d91b2a1424531872d231132e633d864322fa13ac36e872d197229c48d1c4eb1b2a293265cc643059a467c5c389df19722f428cfc67b09d6403c37b86dd0e5a34dc6ca8ca0a2fb190c6758a312117317433d900f0dee34dc6284ceb89c630ea622cceb20ee1b54321840918aa311479ec145068241a454d84091b3133ae36a8409153648543348c550cce16cc6754d9986820b7c8eb91af1af3008423c4ceb859a29a45bf89d7179232e615e84ad1e7931166f384eb0dba1cb466d84eb1b2a328a36accbf0daa32dc2048c451885318616f86590ec2475a622c643192a301423892111f151b5665f83410bc2311436a82df0ef11b561ce8a9b188a190c36a8cb70cf6487c36588130b5a432c6cc83491ada32d20e8c5030bc20e3c1ce8bbf03a1311636a8ceb196e190c936921f0dba1cb40a28c95197e11c490884d88dab1b546754c3389da13ac5484aab8d96204c3584437886e0fd254dd26308122f5c54d909113c62aac5658409154a41945b68ab29557102454d8aab155e498c54f8ad3212211c4572925b1f152aae9318a9b08124244619906508122f5c5558d7913c62a441f286dd0e5a467a555c4091af22aaa619c40917ae2a9c4f1906516da2ad254dd263153632a42048bd71866311463084710c8632e4250923d24661b743968bef07ca42e46474cb9980e33048ed8f8a98c3422c65c49d994d60b7c19a83491fea183c4ec82ea988b30cc2048bd7246646124ecc1e513b130ce2048bd7247a190c91986dd0e5a311462b8be107ca469a54dd263153610245eb922d18663184257922d0c8610245eb8ca30cf6351459b50ed839e329a630c409187530ce93684091866190c5b68c609537498c8be8a9b1af310245eb9077095e46125b6c64f16d92a6e16f840917ae19f4321926b0dba1cb48768471068235e41f28f7b028a3f241168cf50c1618641a086430d8e44443308fef0b2a03f454d87789af330248b184a517cd34de6bc85eb0aa234da876ccbb08122f5c93590ed22c545f68be8ceb081249e433e864317ae) (ReplayFast.packedGroup 6 0x175425984a90c7e0d044ec8a07071a2e5c50b4ab18c96175433e863f14ff07ac3cb86c70dba0d247f0872d066a0bac0a28a7d8c3613622e6c5d502fe27ac25984a9093e1c644db84e30cfa18fc2e68a7d0a0219f41a08a07021e0e343568495142e05142368bfe94fb1754535c63f13fb07ac53e49eb93d61c644db817f03a227f2513c5dd0ded27f6271867d13fa28fc3e091f893fb18fc2ee8c1a93d71c644db817f13d61754271916293d71c644db817f0baa138c33e89fd0baa27aa4fed1f9148927ae31f8c1a93cb11c44f0c7f10fde1e947b78cef09b11d764ed86768da3153c2ea86d08e3305fc4f584a913ca2aec0bf89eb136e09944fe854f0baa12a4271867d0c7e49741c689e10d8e2a4c38c872d0eba43542b149fd82fe27ac13289fc93d726dc0bf863f144e27ac2ee84e30cfa41c45734a27936e05fc53585d50c7e0d0451385d509c618fc9208ac094d717544db817f0c7e1734513c4e320e5287e1bd855e902b19d458f881493fb12a48358aa2936f05fc5648cab0c9627f452585d50a9e26da4fec9fd02fe287c2768a27146f12a4259922b071a2e92513cac903d632ac0bf864b1fda1fc43f790010f360bac30d8c670c96142c24c4a1f959207ac2ee8cab0cf205fc31f86c70eba458c6ae912293fb05fc655864b0cf22b2450f89fd149628a42ea84eb226927f650f918913f9287e25484af184527f62ee8b3693b312a42578a26936f05444bb47699c221fba37bc63f03d61b1c1f7c75d1fc247b4175417f8dee138c33e81db0a020994696863f06820fbc363900f1fd226dc2848a1f045a05fc0a292470ed207ac30b91c482ff18fc33e86cb10260d0419a8349221a3fd4521860f02fd26de13286f706820fbc271867d03b634b44db814504ca0d041f784e30cfa34b431f86c7201e1d747f48677248e27f464349b78a0218fc1a08fc914e608b43448737208601c46fd43ef89c619f4696863f15ca27bc55f854f13c21cb45a583ef15d9102625484088def099465446d18b4a46022e6c1db0c7a09946f38a370b9a1b442ea86c90df230fc52889fd1599173651b863d146a316455889b722e5076e13281d11996099465e82651a5a18fc91e834103b629cc5358a4f0a9e472c1f78a4283b70b7c1328d2d0c7e48f468e84eb201e3fa434487390d96204c1a081db19ba2b9465285091b2a05144ec41db8c7e099491e8d2d1a3a13ac80786f71fd21b2c409834119be48e453f8dcd17fa2a7c60985cd1b2a287c8b9865b0bd2051433985950b26076c8eb4dcd84ca34746968cdf0c7e48f4275900f0d921be47f48dcd028a36544fe8aca9b9b099468e8cdf1a5a48f46e64a7f89d618fc5cb8a7f03d62b2a6e6c63f09d60d047e4822d0d96204c19a83490cea140c63485090f2e183c0bf915e9a5b17742ea8a6a9a3b099462d4d1183a232c264fc265199530fe25784eb2309306e0f58b5e86f71be41bd4b83819a0a548504b73a2b611fc8e04b6b84ca32f259bc63f166d2d966d98486958f31843a945d1845a1742132c26503a232c41328ac7196d2d6e1a48adc96af0b7c8ec904096a745ec6234add8ca611cc2888d5b1fe92b1e13291e70692325465f8ad114aa07ac63986530a223fd4550d15910252a6664a84e5188527164d384e7138929ee8658cbe84cb45bc13246b78a021ada51bc4eb09c630fa50ac5071919276e0a28182937b34447fa46b79c2a18ac7fc426583a2099435b91e9143a379c4ed8a15221626f451b864315b128de1a086cb172e204c9188c7a937b28745f48a990ca626f250acc0f199231fc56e84730a0e190c7c549db993e318c8858653158a26f63218a368d6f07441328ac709c618fc50e8de706821adc53d89db172e1a2480787371fd2285455d82df143e08b44de8a3f03d62a8250ac4e30c7e1b2c409923093b7138c31f8de7201e3fa44ed8a6d1c0629124edc4e30c7e379c8078fe90d121cdc50a8ae7191207ac33b814505be3f244ed822d15430af41314a7b943a138c53d863f1bce2874365881315410fbe271900f1fd21b2c40986530cea19dc5ad83ee954348c45f64a7b89c618fc6f386c90df22a8460d8a2513fb07ac6ae46b78c7e379c1a086b716a629ec5cb89fc94f7138c31f8341172e1b2c344900f14f62d9440987391fd207ac33a867706920514912833496a71424271863f16ae2d4c2a7865308e61e5c91f8f8716b70d240a282d706692b1e0e88265195628745634a1f8a12138c1998fc9069205143cb860d0ed11ade5ad8b6b16e6287c5c1426583a21f0413245cd8a12190436585cd102634b22e6c50909c61b2c80788131fd21bdc35b8d950b9a0d248bb47c1a3f617642ea8a5c84cb09940a28de703a21f0468e910b193a31f432986770e5a205c69bd2131fe9347663f8c9f0cee138c39686dd0c862b723e0c265028a140c6f3863f0f8248a456384e31f12138c33b8d950ed230b42368ff8958f29345648ca318ce07ac2a791e7069219d440987c30ac52a3e68e852e946f45748f347c184ca18fc0a28f711bce403c7f48cab0cee3232132c1d104ca37340e88265199a2b64321910b23ce0d247b68f4484cb074469b83410a0619147ca8ac705be196418b91e71f922a3c1a4822d021e12f40c385c900e216541328a690c7e38e467687c109c63dbc33a8a3682ff07ac0bf4ac78c7e))) (q (ReplayFast.packedGroup 6 0x94c12d8ec09a233acc12a8f0a99a30d2c1934b4d87e2004466883d690531a9c5a6818483fb20a40fe825507d52c060108b00960706140c4806b198e03ac021802295ff2bfc58184b1162d2bfe2578afe99df18f48434cdd855a093a668c8251bc908e62e38238998f008451e903b0166325e1fc801098d3476c634850b192d32ee7c58cd0994b190c8484c9f861204bc1884c9b8562084a641c34b06dd31867f986aa987f2a343b986aa985f3d1c7a886af1ea9306e4db9199187930660ad81829827196c519863a972f2e5c7348ee31e092bfe2598afe980707943554bff861a03d431d4bfd814e02941b34bad94660c2252bc4c70285281650484af140928ce1708bfc8f7700fc3dd4a119422295c2568a3294b3048409d4a5194b229442838a44972f2eb45cb4bfd85c6008a5e6c2b304251b5632586d48e3f192c38f432986963fd46cd8328977313ac2768be2975b088410a8e6c973f39ec79f821b1e51042e2808f670046042c24a4b9b81063802192c34b06492e5e78d8ee31ce52dce27e90f896d703b4077863a95632ac478d821f1ce52d4e73f877f1db12cde6eb8d4e9663139c8864ad58c9a320a558c21d044e39b2550c63d094a38121aed0991f550d6e1ad835c949f46348d84a1f957a12ac54542e9991a12ac5e841d182fe074424f82e906822ac2503c64b1ac11b460f58df285d31f040e882df0c7e0d041748a1f0da231542528c848da3379c56a42e983a20ba43688a31094a2902368c6d1094a293c2728a071579293e2528c668da32b5c36889b485d31f0450f867b05be0d0462d8ca909ca0ba466f4a1f83a2127c0bf86b90cb236623d1c5a11f591e565e684ab1911179e8788b9f095630aa2d1c5a3096212945d245a3984612ac5cd42e98c7e2a820e8c79502fe13f40e88639166e2dba0e8c1d10bce1e8c3e082e90a9e2cc450f42e983a21e8c3e08a4f0bcd07462f38795166e1e8c3e0863f02fe0d042d18de716a640c456b846d05d2305c6428ca303a2336a174cde70a9e18fc7f68b6b0fe21f0c174907a96a703f45a9864b16d7424c88d81eb149a139c5104b53a40a307c2738caa95af192c3278c8c8b47179c3ca87a3071a168c8ff47a38f82179c3ca8ae30f4618fc5758ac9157a132454e47a395c60e34889854f0f464292527ca4f15ad27f60f591f68b47168c5a989fd17a12d4e2d18a0e949f07ac5344a1784b61ef22f3c2df0bce1f0431f834116a6293c16f8b530bce48f43e0863f06822ba450b8d5d0df21b2465484e718392d4e3ca8341166e05fc558c4fd021e060c0c4841502b2299c2a045e782fe0d0427e868121f2179c35c8b3723ce0d945588542949f48f46528cdd190e074460c4a178c7e285c0f58a43149e07445394a17942e288a59bc795096e05fa4c3c653130d2c7e2d185a513412bb6238904695cf05fc572c6bd06820d640b64acd869241123cac2df0f2a0d043e08de715ce2b945668ae319b6464c6514ae594e2192c5724acd8c7e2b340f58b5f09ca31ac5b94acd8c7e2bac5648acd15792b9e62e8c55146227f45564ae593da2934272913495af3e8c30c8a1e9577196c2c94a7f9876139c5ef4a3f8b4a26623cac2df0f29285e0f389ac939b29bc0f58ae88f2b29fc50e89cd247a0d0462d8a6b142e26dc91e863f15761e5451f4abb98422b345f741d189ce074253fca7f15752b5662b8c8719ba2b346524acf98c2403a566c4e503a12aee66f923d1a5a18fc1a08c5b19521394550c1d1191529fe53f8abb09ca31542728c5d146230b42888acd1542079c4da4acd985a194c69b4abb994632ac0bf83410d7230bc5268c670ca6479c1b183650692117471b85051fea2a840f58ac8897f195c25f4ab18a4211542a44a7f8f8229fc8c28ab0897f1ae425f85b10be12ac633e83410c7e31740e88c2c8d63194c28884731ab61ac253fc7c11876379c5d68c6694d729ac27284e717c129ae61e84f117f9294e65484e518b528fe6c58c56942f2eb463449cd868205fc27e86810bce43e228cc4590a3126de23891a088bb117422a80b684cb31b4255826483a314444db417f82fe07446884265871a2ee20e8c17f04ca07444e68cc7147e285c2718c9a947f12a463d4a1783a205fc4e68c7b03a209940bf89cd198e193c56b845b0f8244d24e6c1d10f82273433d817f1eda31f44f4c63d20c527360e88c9f02ff0b7c0bf47138542038438941db89ce300a0bfc17f03b632da4bcc67b09ce2ffa38cd1f30abd076e4e6871902fe17542a789e90c9605444bc85d5139a153c38c89e90c9605440bf91c91372192c38c81eb0baa47dc2d1854f02a205fc0ed863f08e614447c589a7071a2ef24fec1eb0c96456a4f4c17f197d27360bf8b6a936f11cc36e910d0e5a0d2491184d883b71c640bf89b714a607ac2ee81db1976192c8fb85a5139926de2a785d503b61c640bf89b70c9605444f489fd09ca25e4503c5d50cf629aa4fec5d50a9e471a4f4c151136526de2ea867b0c7e29645a989fc930f1e6c7b784730a22126c7fa81171a691c660bf8acf02fe27a438c89b70c961b444c349eb8a2227824dbc17f15a91c660bf826515a51736884849a82ff0d040bf89b709c61c644f584a90b9a281c2848a3f0c9619f431f85dd14fd281e2e6817f13d612a464445cd82fe27ac38c89b709c60d042e685091562) (q (ReplayFast.packedGroup 6 0x22d619c81a30665223e5588b9e9117196479e488581aa219601c805c9083006c1d3482389e613d45ed44b98bae25e2140c4b9117622b433e84b90c7a02b4051806f00d201b455082811b3a22141fd84e71132230c420847107ca222c43291d910463afc428888f04b63cc41688e131bd603f48ba88b4911f0a045508885115a230c1f2888b10d2139c6ce867d097218f46ed488b908222640378069003a005c4458851022a208c03991fe91170d046c8817e910b223c1c7888a850312e445f888b154222b433e863d015a028c034806d05a60a048f9838f03be221444788c30bae1b1c7f088510d5621a245fc88b154222b42ca88bf07860c4c05780ab00de007403583c708f236a4290876b02820c0c5ce4da98cb6154c05780ad0bfe164a45fc4b9106a167c45f4aa18726222e441888b0971231e3278aa0914b19e433d88c690cb21048ec8865111d225e118886580de01a4036806b00e63afc75083e502962192445c5a91069222644b888b09c6222244bc4e709da2292442ce73112e139c442462d8a0e18b23bdc01d08f112e646580af09720eca318c06900da1a5434c82888be30a644e544b9815e0eac2ca86310be2165425c8657197117c63bd8657015a028c034801700da007c2ca84c50be21a5434b869905a60a1c0f991e7240206246d48822a40301a400e801700d6061408a477b8b2a47dc0578699098a1dea8ffc1011d253e3e2f28f8ea29713bc8a551fb88e613628fcc5e1071e2efa8fbc2df1a6d47d6036806b05be0ce28f9c06900da178c19f8286a3df05ac0dd51ed89220e9a19bc33d066d479e034806d0502476642088c3046221a28e5c2d30501459e2f09166a39319ec2eb84f50d95427682c8d610f96183c84e51c78d0e45ee2d2917a993313bc275893c92b7256c2778c989927043c692490789da13d448341dba3de076c64951c58512034404351c189de1b2a3f9c6470c921f121a9c7f306a546c63e18f999f3218642b051a79c9e164a406c053101a1b8a8d1c045074d468630c82eaa33f191c32285ba8bf705c42fd47198bba1c628cec41515e946661e28d1899db1754676519580720e9a8c9c6470c920e9a8c6c69d0d26117c2a442c5819a0b128c5c65b062146260f48b36a30b19241a389008e3307ac38c518184860ce28bec01b074945ee0f48718a2ef178c2b748dd946623728b9c6910d1a0a0c5a6516f803e006c1a090e693fb192c2ee89fc9f5714247d545cd8ca617347fa515f88de194c33a850b094217321fbc0df031e0fda8aec4fd02bd3ace0198eb2a1531e6c24c4dc788e6371a4c5c43f215505be854816f131542a60b8898a9df30a741044eaf81760152751c64109e61b2a42ccb6721523232422c84510b1262e75781691d4505be0b78ef88b4f165c2d389dc9303274c4c581eb13012b6e0f281e715b5165e8ae89d10b2e27528aec59f0b4a330a2d3cccb0b36334a0f6c5a7199502fe017825b03da02fa89ac02b2269456e1138056a2b300ac029514d868a06128a4c0dd02bd07ee2b581faa26b0884028512da09a0722894c3c112d5448e0138052a22702940598464a21312dc1898142a20313e425b8548a03f01940318ea0858b0a5480f82c48d53063c35490c2a1e73e442a450f182d600bc03b50dd8d72152286ac5530b5a15ba869c435076514b621584250a591c66869860b0e31434e8fa8660a197040427990dc99f3141c67c41fb808a07ea860c20f03e542e634a856e902b12a440a47658eca3fd2852c36100fd426e189807ea133011468e5093894a3e8c6725091a49e03c4011508b89a63bea843c9d720f7175c4d5411d808e0472839c589104d40be06b81ab205d41c61e087e68a4f149c0c99060a0d3065408d5063a20a417e6d98d14a08f031402a503389d63dca1f1c0c307c600a4819504589d645227f9cff322093da67b48c82a08711bc24c8f950f3940c627686caa04b0d0419a4b6f8a022dba7fcc14b0ced3f8e16c83269f7f13b42ed89e89f5b3efc812448989e61222361c67f05b21b0a6c7cd8f0cbd3e8e3f88f95a20e3dca5e6c59117990b1614a82c49f1314047fc47eb8d7a38da367c1ab0fd502fe05f86ce9ad30f2c6b44075817a01d2702c5e31c092cbe33c8b2e9f0f190c8804cc78d02331a707c6590d720c5c7074f71854245324e5c04920bd09860c889ca84bf3dc4341825f04c248327b8c6cb0d8e1dc47f0920706e13db631f919c9eab0b2416380b69e8f139c3634f4582024412799c4f11fa93c2e02183a291c323847f191049e1312dc8184ee3896e150a76cc1b709de14ba765ccd90bae30726b3cd671c693b061458289058e093a542c4eb15092e8e090830c900f0d04035806d015602b44038ba29d67033c0444ac3a4a22b0a739c4e509e2222271cc345132d3856238848697172e2c27584f11721384627689e89c1711dc51e4e058aaa07bc2b74dfba1e6093a6f9c0b307ea004266bc02302b6493a56accd715a93796285862c9b9b043c25b854302ca233c24a47798ef242e2131c23104c507f61f881fd040d357616c8cd0987f079461f4b2f8cfa19fc5974b279aba2c9c2738b0a9abb138c2768b089ab7183c7fa4d3780d601b47e44d358d320622696c34b151930267978e0b1e112ee65dc8c4709e2302268ec06f004534466888f331d96095c7884d119a22) (ReplayFast.packedGroup 6 0x3240e18205046a2cfc74c84231c8e019c78b432f8186014a11cc29b04710866048828d052a492c746418b84320874743851d1d1902460c58e6501220ed40528864831702441978e950166053e1dc925881230cbc74a820101223a240a7842508463a7474c818b1cca163410f8ddb1d35062e1978e95029e1084749818b1d2e069e1e78fba83170cbc74a814f08463a640d58e9103523a0474281a51a960804295897b0d51053e1978e9503163a140a78e91034e068c0d58e811a963a641fe8e97092e046c3ee870887fb0ff493a414f865e3a54100814f07fa39943eb8e8501223a24025818b053a08ec37387ed1d0206a474c8529037e25ee05280b106d20dac1698e8c8fdb0244744804b065e3a5410087d703160a7484190cf0416003c4e547d7865e3a5410080911d1202cc03180971d0606840d181a51d023a4474c87d7092e0eac1e78e9687fb3a141978e950402024474483fd1d36087c2c68e9900ae1b8c3eec6f30f210ff605987dc8403032c742414f8ae2053c73283c701660ec20a7c5710166053c1fe83b0829f0244744829d04023a446bb814e87fb15c40488e8901660f0c74b88271d36087c4bd80030fd90cbe1fe832ea02704dc74b43fd87fa3a6c7b8c3d312d50ff61fe8ee181863a126bbc83b00ad0ff67c98e9300ce0ff4059925912f70244744821f0b1a3a641de80570db2431c81c8d711d22069c0d18e811d06125c6a590688fdb0244744804b031640b40318e83034239ea1fec0911d12087c05980a50126163474c84271d260ff41da901287fb024c1fe86d900ad16360488e89031606a40d58e811f6a3a421fec971013e024474483fd0ae208221fec09301223a240c5858d1d220ff474c81a91f6a3a022c6c1ab1d320ff62139256823b0eec08e43c9818a44d20a7c1a70346479c7404091a3fe02440a7438b8b12084a048d02f01210476211811c81233a14048813d05ee0c4c748838b1d1a0dac4cc4091812202941e480a512f50f2674d838b1d1a088c74382ff878e0ff2048c0b11cca02446bb8e872446053e7408e8f05ee053a048c0910b123a6a0a7c14f1d090a16150926281233a3c17e82f71d0202447424161884a10a474a8e9307923eea0a7c0911d3602cc8394091812241b474e40919cca030c748818b01220a1474181a51d321abc0a781611d19053e73280c3050a3a0c0d280ab1a42347c0a782251d0e3a3c0e68d8305fe0bd42c6863b06ab03e46a3414f9d223a64061818b20ce053c7b8416181860dac113816106a9119e13482ce850b02447328285084a3a5405983c107550a1607180630316119a048ce6501220a6c15082951d163a4474681a703463a0474182851d0e00ac11287b0850b0d94123408f850202dc6a8828d05620a9c7458e891d1a01940e38285040a03147708733011e1bd41dd87ed1d2a171c93bcf931d25143e14f821f083e10ec21784350bee3a6474a8e930776031c79e850f089d49d68178e64a4c747cc748526185260a847468e9d01b210cc727438b81aa0a941c58e8ea4bb0f4474d4285850215cc1428e9c8faf066c02487d7210642ec867800f04151f5e005800d0fad1b061b587550e3a443c0a782fd14061b04740831b1d06272c6c980dd2459496e0c78e8103220c14748525995ee3a5a92bd0d31d2549560c98e84a4a30ae4220805b01b5493e1da80b91d2a035c1e58e6522b63a6a180c331119e348468f8d850cb60c042c6863aa497035405b52479d0a2eb4023804d0172050c17e831305f23a24748829d03221d5442f80651d0e4906745923f84d20b32918c31b245b059c0ae4ef980ca0a648414bad975a3be4915c12f1d1d2eb65d692259f223a525d6c12b084210947498e9d00de434c7dd92250cb6164402c8bac9df3107c732814305fa3a2477c9129043e3a5474d84250fb63a7277cce650126107c74b814305f23a448948e950772015c1d986d90ae225c477c5225883e01bc21184251d323a741d5805b1001488e10b92139d1e0bf47445211a26a01447438025241b0734011520981520f1c1d55207818e0152902c0cd089d48060c88e84a3ff0bf474751f385ee3a3a8f3c6b51d0547661e388649fbf01947ef472784121e7c4b880030e4d464e0648e84a05f04dc7474f318192064c138453b8a763a2c7ed87330dea3cc42f9453b83560cc4742818f20563a02047c08f0ae608747ed87330dea14ec798c5c71a733f3c74947d3831a3a1229dc573043a0a0414887ed084a10ac74a8e990a76071c74582ad205e399479882088a7715cc10e8291040a3cc4197cf911cc909c62b9821d04e20194031800d1d163a0c3e98331055a094412542718522012c3d0853b214207040e38e8704a23a2c1388d390ce20cbc8eb51759ed6277237dc003001a1bea79ec067084243ea798c9710db2456a78bcfbb1d253a8602b8e649cf720f47404e739d220c147404e698f223a126ffc12b1d1d376e1e288d080f70d1c03d81889b532a343b992209a0b12545b78d04944b17742ed8a2482df05bc6ff4d93818606e245ac33f11690ade32382b697b7037c4e545f180ca17c25cfc0bb1b252a8601d811490c3010c08a4153832a3f1438886e7023621840a94979818e0ee440648c39b0a360c14448bf807e464a45dc8bb1e2e3ca410b8e7a917722ec10f82191cd122ee78282251cd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa04047874d219e081472f81c1023f3a1c01b80228143055474d82810432024406a90db24963a2c1538e911fb61cbc8a0808f012202840ab811f06360d5a0abc3691fb61cac84781c70696055a050c08f012202841a8831b9d060c6c51e409981323a140c782910096055474d9193076e36fc74c81a7878e1f9a04cc29102aa3a6c0338099001a3a4c21a81a71d2e0edc9028787219e44e410241a780ce069c749415587a2180474786c11d120f4478b897d1d1a17c474a8dff1d023a140aa90128d830f442c486a99a760ec2300c7e71d3117c601c87e087173a348c9843d086a3a747498213039a074c7438e8b04461d2a02ac7f51d32108c1008d831d0e00ac08e8e9b0776089402a86e30de6113c2928e9707860eba08ec11d0715118e04884631c9d161674785851d1a0a9492d80c301220bf41f38e811d2a18042f88d4b00d6132a300c0d9054a024420f8ef91c9e065c74e4585853208b4032925b0186011c04882b90302089c7478e9b0d82107c8394181a4b63a348c9808f012247cc748836b0c02161474782fd1d0248440c087ae8c033a44745806b1d064694190882a8b0b464c047831b14061d9c863921088c7036421fce9508673a3c1f3c2fd05ee3a041f38e9087f3086c8c990c700ad0a16740819b1cf5080e74d84330fb5078623284fb08d1065e047801f002e0a0474d8581079639720abc1e104a20b32095d0351c89001e003902c81e702a41d5409380b6035c3f38e9508463a62047c09308763a640478e81083e06742178e950402037414284351d26019c4e5409387560ed40ab8fc50dbe0f1c73280931d1203cc746919322b641cc74d40f38042024407982a50255024e1e38e6502ae3f1436f8707046a0ed41428203032e3a3404980f2832f0ed41428197043e0eb61e28e9a832f065c02a420384361aa40cbc0070405055e0478e8102ae063c7424157811e3a0406e90c281ef087c37d879e81e7023c7408049050a037407b82a9054a0a9c1518e9d1d123a44745819b00ca03cc84182011d2a0eac1e58e9b0ae6391411a870712e903de0478e81050a037400e80911a42347c05b84cb249602e474a8e651d0a063c86189cb1f8a018c00186df1d06014c07b80f9076a0eec2c28e9a82573be474e8591042503ce86791391c89023e0478e9d0bf2023c74e80f501e6348468f858a811f04ac07a80f31a42347c0478e8d05460a947458e89032e1cac0ab85711fb637fc732821f0afa3a6a0abc1970256023c74682a51d12012c0788e8302ae018c1428d391f3e37fc11ecee11cc9065e0788e830256023c74682a71d220a8c7458321054a3a240e380b5050a423c11e85c707f1023e909812b014e0064047821b043a39947d08e9a811f464c0ab812b016a03c47418063050a023c74c842b032e399421f85710ae649741d6443f9d0a012c8c9910f0d9a3f7c74582ad0f1a3a42047c08f084a41c474a408f8096464c0ab812b01e23a0c03180f501e60a1488786cd011e3a443c68e84832f055c0788e8300c60a1409580b507660eac2b883b521f5023e05a80a71bfe023c732415781e21f4c741408f8122348468f808f1d3615f41d9412b82563a4417c8e8e825703c474180f301ba00841a4812b032e1c44231843f0872055c74c4463825603d40798d211a3e162c23143f987f23a4a2fec091043a087c746924b1cc9118e300812a82af3a4c0ab83210ead065e0958fa501e23a0c0cb91ff1d12012c03180f501e60a146908d1f0476118c2108e930b16434a231c0f301ea04ac36f80f11d06065c031828523fe3a240258fa504760074048841f016e395474c872f0692008474a846301ae3a34732821b0bfa15c47ed87569cab348468f84231d2a03642c58e55249e3a327d2c01d012202e410080b708663a52095c01d012204ac05c8201016e34fe2178e948eaf34fc745412b9d3a1d5c8ff8e89025615cc74d8f71878a0eba69cc42924ad1d5e74e8571025703c47418197069247fc744804b01e60a140108d3f1d16071c1908d390eae08f474782510b8e04ac7498e651ee23f7c10b8b011d0d3dc600e8091083e10941fa8e9508a625aa69cc063050a423c7cf84291a7134fe1278ead04910a1669f8f71050a3a727b8c43d1a7e0a348a84e739d5a19cc19d4d3f851a00740488e89053e3a747398d3f016d39ce744829f087a3a72399c19f05f23a4208ec3b321a617e41d7843b1d263a7403387331d120f140e98e8b053607347438e9904023a6c1e38e65044a00ac08e819d033e39ca399c06708763a641da820100960a7c74286f5832636fa287c573053e087c10287330de61bd428742798bd2070400d8d211a3e15c42ab82e123be196c10785931d12414c14f820b1cca25c436c8f711d2a08048818e870ad60f148be83a707563eec24680b5015209e420e4ef9884a10a474a8e9300de132a0c0c18f01ba00146a5922d030135de0cd90c70092080477c8e8b0db2002c3aa829d1d1216446c243e783360124100897b07ce1b6486390392186002c3f691191d390f9e1008053076a0eec1f38e9a92f7066c02482010006001401590c31d0e41746c185911d3a1fb621282a121051f5e9008e908d53086c823458d887a0244154924b002e0a048298e9a82ab125c02580670326108c1008091052205547d290bb02ce452474143fd8522) (ReplayFast.packedGroup 6 0x3a5406c8e851d1a1ad41b582611d0648c46c9406f8126001c220820501b5003e0128e811d22066c00380b90152024c73280471f6a217c10f821b1d0e3a6c74680552106272c867800f041615c4413405580ca23ac7454025a4562eb400380b90152024c73280251d2a036474281431d1a0bf417c8e891d220ecc10d8291032215c439340259d2e2eb400380b90152024c73283b9004a3a7402a8e8d1d0a050c1f382f91d123a441d9829d032215c42c080f71d35009601280551d1900960498e651d2e0ee40478007017202a4051924707661b6413c8023004a014a02ac0930882001c15c80da800f001c02a843b24aa3a6202ac05501423a2414880931cca086c03786d912e244e4104406f8126399402a80a11d12086c8c9915300ad001e08f8e8b00da01bc02a80a11d120a440498e650436464c0238091000e420c0338e93086a02dc1578e9d023a15c437d812b876a3eea08ec0671d2610d40508e89104e22f42b98e9a800f04741d5811d086a3a4c03383af0ae2001a08fc06f00aa028474480931cca086c8c987d4823b024c732805501423a241da83f8800f01bc02a80a11d120a440498e650436464c023800680df01bc08f8e9480df047474c805501423a2414891930126399410d8bad050a3a4421284211d3a3a4c0378800823f047c74e842924ed047e08e8e9900aa028474482912326024c732821b175a0a1474881971001047602a80a11d120a448c980931cca086c5d682851d220244211842b084e3a5474e8e93056a416a003c0070f4102860498e6501420aac74582b11d22161474240a181423a54048842f016e0a0474d8589023d028602a82b90122028474d8281016e0e2c0498e651d360eec02a822707522682050c589023901560498e651d1a028474d819f1d2a04ac74482a50b120152095c19f1d2a3a340488157025610942108e9d1d260aa403780b68257070c0c58e8b052e01940498e65033e3a541008e8d02aa011c09541c39d1e3a3440287d682af062c74581c7052e024c7328e8f033e3a541008e8d008e02d420f843b086a10f474c8e931d3a055c399819d1d01055e032910f0e7e055a0c5c0931cca062c10b82188317067c74a82011d1a05540488e8f03c2436c0c5841f087610d421e8e871d323a4c74e81c300ce397c14f8235047a1e820f0ce8f033e3a541008e8d02aa028474d80931cca011c0488e8b00ca0a5c7ed90cf046a080c0f080b7083e10ec8878e99047b1ccc7238e8083c33a2c037882d03c23a4a101ce8b00ca08040498e65008e0aa41538e9d1d221f5c3f641e18b023a742e3882e8317062c746419f9d1a02440508e9b085e0784744819f21b63a2c0e383cb04063a740aa82cd04a23914395908f04723c5a0f0c2a50b1238fa0cfc0a11d3610bc1e581e11ad2104c0cf4205812610cc732419f9a42347c1bc8e8e82ab15c41d780a10759047e21784508143024c7328281014215c408f8e8908c60a940498e6500aa34fa08fc0a1050202442b9811f1d39028614080931cca023c0aa821f044a0284744415582aa3a7414080931cca02441028e89033e436c05b8e8b047a0a9c0328fdb1d22433c4b886d900ae024c73283bd1d2e2cfc0b08d711d31081610282810122393c047843b1d32091c012820f1f85091e0498e65054a0a0404884cb1d2a0eec90386e30de639a2102c2810126399404882051d120a9426580551d2907560ea8212840b055474e80930122067c86d8e8b047a3f6c4b886d91af6024c750419f853e0a040498e65012202d410284cb087610d474a8e991d260eec79e850f0332067c0e38e831d223a2c198824703863a1a102c093047905561408091023f0aa418f40a19d0e02660e68d46812709c40aa8e9b01423a742c68e8d0502023c2b885911d120a4410e80930e9a433c10281c10386047a049c0931d16028474e858d1d1a055474d85911d12087414885710566035c74a91931d0a37fc1608e8104a249441628e8707fa3a5c2958098858b00dc7fd409381423a742c68e8d02aa3a6c2c88e89043a0a442b882b323263a146ff8e81031e024c7ef42b381423a742c68e8d087a055474d82811d0a024405b828d05660abc15a8e891d163a4410e81c704e215c410290cf0e9a1e32138c0a10bf23a72050c1551d3602842b885731d120f1c35442199d1a3a1c0c5c2a308cd055e16782510471028605080a902ae02840aa8e9b085e3a5410c8e8508763a642948cb50a820f3c0c58d3b1d1108664ea80a902af0ea443240a182aa3a6c140808f0142055c746821d04463a2474380372419055e05081551d360a0410c8e850122035486d924b1c9e3a2c1538e8900ca071c748804b031606441e68e950416080486787ec8143055474d82810122028474481571d1a0354727415781423a2474281571d3247cc748819106d60c6c74a84251d2a20cc41882c482af055474d828104323a14931842b0d5e1e342fb87510e9102860aa8e9b0502086474280a11d3209c474883511d1a055c3c6435181423a6474281930856055474d82810432024406a90db1d163f7c100922484e310ac0aa8e9b05023a140488f311d1a0a9c92540a182aa3a6c14082191d0a028404e8191031a3a4429d8e828143055474d828104323a140508e8d2326055c3c68e9104e2109474a831b879a1f9a0abc1551d36)) (q (ReplayFast.packedGroup 6 0x29ec65b4baf91d624c42778c04917301b445c4469814a02cc2344bada30632ca5d2c5090a0e2eba5cdcdd70cbd20263248808941312c42578a089707453c27984f112652db60d0816496bf036423443ad875a337a5add02708392d361c785b8961707141c54b038c7e33b256ac63d1f8d2b2e3078f648f6b49cc3da8ed8958f0d2c1234a9b8b5e3eda547cc550bae2f7a53ec2230ebd29de1b791371a9d280e2eb8a9c93d72cf42eb8b0e93b72c3c2ed8b38931731ac7f2497b9c0a388a4bac14b158e4412123c14b09d2091a3e2c0450ad61f124b8cfd310c11f9605d87e492d73ea46cd8d5c92070d2c6ad8cd092032c2c277890291d713b427a895e91bb06dc64142b18c6e0ac2399c2d903d21cca45ec4f30202365a42fcb1b053b24340808a7685330a7414c8f18907b3fcc7d4476d83be1db241dc169190520be6d982ee905b258c56c8c4b22aa332a415c401173d207e2398511093104466348cac821304240888022900f048446e45f1831a17c22b0c4a30ac1070e17181c2900b13ac8c748038ca645aa131c5d904c51f6e2738dc68faf16948c447d58d0245ca05ec0bd21e11f4e062915a8e1f1a0438741d18ab207423e6c21b1ae50fe635e83f88f631af4685419f862e067a165c0d9059507f682781fc8f5f02ec89147ab804e3aba3d0c4c123191e7e18990a48d6b197435a478d80c2407a0d0c1a120551da621e8fcf215600423b3ccf101d61a44826868f00d6325c0c482a722291d5e069919c8ea319045b6474d85ca3092302c67d0c091d2e1a08cd68e930b8c5ff473f86863b02399c5d515351cbe3218b5e8e5710945c147278c8244f238ec5d523351c4632787cc8a6713cc299470f8d222c0a383c4fd1b991bee2758c368d9b1a045a646c1802e201a35ac64b15a9146627d85188d5313946ca462d85c2477a315c4f322ad18065d28bb70a162ec22fecfbb12d610722fbc63d0c862b2a2f8c0bd23dd0dde0d18d5086e70dcc1bb86a68b0b16140bf458d897a36622c2c5e51ca1160631e91c08af7447c80445738b6238621e8c31707a1158627591608a770d140b6450f9b0a0cca286c20f03b9036e35e84fd068a200c06d44d7821e050a265c7690cbd122625b8b6e88cf13a40a58ace88c713f42a4445188e2371426c843f81fa276a21ac63d211910ce2f28b7487fb191c7bc43f989f23b8a1f3c4f121250f462d8920e879716b470b43b3820212220bac10109e605d21d6ccd30bd633621c5c06521ad0dae02191ec86af459468b42b186160c3415881d486a3190467343279d6604e218fc63d225d0c6e0f482f886033e2425e903e85fb12847c142f98c861b2434486f90e7246842af42c59bae3392160c08f0b250ad6254900885670d2c33a42af8a0206240b283411c150aae323864907410a5e27691d0850b063c0dd427989c6129c31642718966110c28691a884c319546be857a848f40144098d490f4a29f4193423d80e209546044235804249bc8b383a684671af471e42198a4e43241974209830a00ec0c142058d8e18442ae420381d6057a043c03b010d08062848a8e83c314bc3da84d6838f31a4660416183d2058417841c394b634ac1ac80f11b0a0c420cfc4c50cb217220cbc12305be43320c5c6111f0906061a3818282c337c42b041578ce6462a015c02b1d9a3ad41298ec482ab1a54351837e829f2fec2ed8c9c823f32549148caa823b0cf41c040f78c5618e418540db8d7a0d141c040a1931608ca04fc47313d502767e48333028a2d6a04dc5e502fd024e1a086810c922402048c5e51735023e31b8629061101be20783f280ab0d141c1402b80563cd412b8f128057096c12a8f0c804b1a5c69a400f8196207a003c00701a209b46b5400780aa00ac7449263000e036474a802b1d1201bc0128e8101263994007809f013602e4150897b1d3a014436c8d770f5500ae74780251d02024c732800701720274743802b001e0a7474882971d1601bc04780910f623a0c1988a3c813b003c14e8e9105223a341ba8297248101be00780931cca01bc7448291053a0a5c10b8e8d1d223a2c7438e8f06ea48fa037c00f000e028c0498e65012247cc748829324c210fc74640559d1a003c1498e91052201ba007c00f013a00947408007017202a405380a30126399402a8e890142109474e883d0bfa1f6c74d40a1804a3a0400380931cca3a5406c8e850e1e3a3202ac09d004a3a0400380b90126399402a8e8701b63a5406c8e851d1a088405090670302352c36681d301ee2f3474e40f7800e036c74a80d91d1a3a14215878d1d320c0474840db8846109474c8e4b1d39015600380a7039a009404982130b223a740b0813a801f003c02a806fa3e63a2202ac055004a3a0400380b901263994742818f107901560128e81000e02e405480a70146024c7328047043617f410b8e8d1d363a1c06c8e951d0a063c02a87550db201bc00289ca80df001c05c80a9012639940a78052801f00947408e910336001c05c80931cca023c0078e8900de0194033800b1d163a4c0e990991d0e03dc74a80d901b503de04780651d16074c0338e93000e4264743800b004a3a040cd80b90126399410280db9d1a0286861883b226901be0128e810336001c05c80931cca011c3aa90830e3a417403780251d02066c00380b901263994023808f0122) (q (ReplayFast.packedGroup 6 0x11432d89b903e528e60848f08937328e490d49b3a3aa18343268d8b18a526be4dc89af095226ca4dcc4af094a31bc2cf89b8988330e42eb8bd48a1f1a6428749b39882167c4d949af9852167c4d74b1786260d84091830696272c4c2548b16988f041c52c4c31988e12a46184e99824200dc09f831d19a13a5e0908037099e3a565b5813e9d2749ac25792789d2318dc314830d061628e464d4c27984e13946314e8f86964432496c4f112590d4608083508b9b11bc28585cd1a1a03f408b81389d1b176c81849bd836e26f2745c4f517b139ce00c808883ab0d1491340f781ee07525d6cbad19213846104808922992eee09e8141006a43f25d4cba9177524e627389389bff00fc0c4415785be0d6452d8d2b21c2055a0fecfcd03f937d63248f671825351e7ca8812995b196c64f84cf0cb60c442c58985824211e21d9c3b3130932664d784a913652e8e1b18365016d2b3e0088ac785ee0c724f0c4ff13c21256084849493c30e6c7b34975850632b414345a5933a12944cd4335a392366449c42478cba169c12389750b4a19740f689bf066a1af42d283130daa047428c88df132226ac4e4867f0bb613d423989e1136a12948c849e18d7a0c4c08e89910cfe1b5446f863d1bfe0fe219ac65d048e28fc0f689751a4613042d289bf0c7a2e8c46f89e1136a272423984e913be1444563899105be351c19a8c99159d351e1a4910d193317544eb4ba38b4a18f41408595174626d4244838d0c6a11dc4e489ab072a19f42ed84e700461b2c55d88130bd248744ef4ba38b4a12945d18bff89ca27225d1cfa3201125d632e897503d92e3e16f8e8c92eb091c2d289cf137e091c254864f1fda1fc488385a512ea26d41c689c9135619f47df4975895240ca41ec293214115ee239857a848f197412385a68af713a44ba4247971e15ec35e8313023a2ce463e883d12c6197466681ed0d7a14646068c9d08e6144433c863d08ce091c2ef834914ba0d0c1c04b8f8cba07b456c883d12c633345bd857b18fa27445c78c9d0a222b1c59c82df08e613045d18349066a3a2c567c6790c7a2b3c0a28e72974714442748add200a204c40c90010e8e0db41b7822302d20bc25c7c9630cba312c25284f3105904761ac811c94cf13a46a3433585be13e432d83110246438419a869914ce150a4f0c4f3213d0b0632d82a705520b02171c2e317451dce35587730ebd20f632e85a718fa15ec32e81ed0daa274432e81ed199a2dec2bd84fd0502165456c8c9d0a2220f459c82df068225ac6258489021e0e3431a8477030630341ca8023028a139c55d85e90d6125ae2888473094a13944f09008907b0d2c41e896b187e03f40a2818114b929f653e82c48dab0c4c26080da8af732c456c89d10af631f432784a90daa0ad459c87f105b237d480080fd2442297436a8b390cfe3494606903d1c211b5616f86d5204a33341a488148dab05142048c9c8b2f0d2c36a457b9962258c2cb831309de2dec0db8c7d09522ffc2bd45978b2e196c5c782df19323a361ac90e314b532664b18b7b036e326432e81ed097631f42548f009d170e3481e4e6986c202da38fc50b09521c7a5c7cb8f1961326664c89631896455c56c4b8f92c62ce463e8e691939246e5c7891b12393a265c984f5123d3a1e5e4854f02a226821adc35b21cd2d965b29104974f18042848511174d3a161a38e838106140c0c24e81896e04ea02ac6bd00a939ee35e838681b737ac06d87b0827713f44cb81831c86068409d4e6fa1c20c42734c14b081105de0bb84dc9ccb2a2c5e78bc51c9e45ec4d04b8f89d213d45c7491b89ce246a72fc501031126364c683809c7b28f48a64d75868e38f21f0c3e105051c1e28087070912043c25b85490a8600fc20a88cf1ae93976327831e811703440454e5586362682727c5d51791392e08090629c8f444c71b4e4586da08b415c8e249a1317946844e3f89864372506c5dd0baa283271ec5e501060a226ffc50508cd37c67e887f09baf0d0c1c34dcd8b7215ba6e3c67d17692b3e2748ace9577083c55d4d8f8c12184c6c74dc588de0d426dfc6bd068a0e1a6d9c2151a011146275850908a1366e2f191849aeb060c6ba81649b3319f47a34d97868e020c2f2828a96e70d1c2f18b729b2b176c2a68fac9b2713942284d83832606ea67dc2211cdd263e8d6898e8e4f1c9c17686150c3633ea2c6c6590b1928e62aa81cd0add27664ec8a39094a28aa6bdc03500b935de2e38f3a9ae713e423c4d7183da38c258fc5110fb507b60f68b1f178a16a44e841ed979e07b44ee4429884a10ac2148f5a9ad3094c7584d5b874e0e8c2f08fb6806f00dc1e380f300b920be1d98101105d352e03080671d4d351e0a58adc970f129462e4a7194e20af45c34d3f867e0cca69dccc518fa32743ed8c0c8ddb0af453740798842100422486ed00f1348669089429a73257c914896e8deb032c37a4d3589fa0602690cf591a3f13d45ef4933924624cc4928f590ea1345e2528b609a17129425789b899db25a42eb893099cf0fcc0084a3f96f628fc5c24cd7884a113a668c0ef173a07e2659c03703f102860508010995b00f40fc48db89da236a64bcf451895320e33c867f168d30de7b58cbd1916128462d4c25996231f45ffc50b19992f3665f8cdf15d618ac62e4bb78c8613cc080900a94f7) (ReplayFast.packedGroup 6 0x46dc365492984863b7a493c929124d2f5625b8bd48583190c8e442a5854a0b02361c6430d85135e25b84d6819b033466b481f8ca6207a0c5c609031508d600f823488c71af42314d8f8d7a440255dc5571575352e27e8e3e8e1f1a3c3874d4380c6352a019c6910d1e00cc01a818896f313ac5bc425f8c86097a3b2c67b1b41081631f820484f319f413c42018cf21d920f0c4e303c1054e271820081c7038c0a9474d803e1d320c5c683031508f615c823c846b006c11a400f8326003a682ce0b1a0934869269090942319fc70f4a05940a2842515d24d21cd28262748a94940b281450484b31455347e2f0856e9a17091c8378d8f24c933568f491ce99a32cbc5eb906e92c318ec2478f0a92b7256c27184e912c1308e49b84e9184501f603e9020999f138c2778954961b19ec93284a51911255e586895709ce24ba586c4e909ea2fe2039c67f0cf626e46a1890b00e62c32664c4fd1c7203ac8a64cb58d421a3431d8b6b1ee932be25a8bd49903043c2808180986708b419c4c318d2a1a6414145a589ca16925eac10f0d7a118c59dcf9122110b5613b82d494fb3ddc23c446788e614442334941967613d453e493f8486077249cc6bd0a91146635e85188d0b3d6468f8684925b13a45ea492989c624a2411c93f104624b2499c933128213c4497493389e613d45ee46858d0a3d6449c893297db13d44b14aed939e12a44df476995da1da25eccc4b094a31f25d6cad1095e2ab251aca3517d92a9e0a180e9028112ee7b384958976125254bd10b1759269e61884af22f1251e8a28cae927b465c5ec84e7186924ae4958e8b127924fe411893e926b30cc55384f1152d236e46d894709e224d246dc4f309ea2f8a469c8db134e13bc469492b89e613c44954c198bb233221adc33d06b52fd668584f319692f1e7e4814509712f0e1a38c18976f13cc0808db496fb19745cc4a0d89522eaa505ca0d141617645e1493196fa24c4273895896fb13d42748bfa96772554273892a94fb13a45fa4a59979217645074a39a0322b22501c613090120be16c882e93eb04d41c049b98cfe19ec4fa49b3868e0ff2109cd85042526be42f82f092d73d6469046d781ea0c2a2d4ca0315c5010601e80410311167e2a9921a8b3b333c2eb8c108b1713b436b88028adb13f435e8fdc89930b7c91c43e78bc638ea123c24707ce13241c9859c8993091c1f389af050216541c9839f07563a7422acf6714710f9e4d784550b3e0f9c6288cd50b3e2b7c2ce8c81094a402486587fb12ca1d1c36a8b7d14fa2cec16f834112d632821f3c2470992178422a856d048e16a44d78595195a2e845d58bd107ce2e52264c24708aa16a42648a8b155a2bac55e838f07ce2a72264c24715ae26bc31e858b071e13044d989b9185a31745ef8c55099230ea4dcc281048e16542a98fb7008a0f1c4d784c1071e077c32384a517da32342788679137228d62eb8c849373387c5db8b2312a61a046098c4708f126ce14082470b2a154c7db8045078e0e3c323863d1fda133c8888c1308da26cc5ef8a8f1b3230ea4d9cfed0fe2441c3b4d019090216962788bfa8b17115412385950aa63edc56b85a917422eac5e889b9094a424c865858b09e2248407e8d251729162e85e856e88ab11542ce8247071e275c83d8d11136511561408455048e28d40228a330b2a26bc2c58e0512f613041e3804514b233441e08f9c8b1728d41408247008a28cc2a986470b2a2c040f98abb0ed211e42c54455848e2f1c51a8045074616541238a351372381422a8045050228cc01185a50b2a091c7028e971a4a494c4da90cb11bd3a5e6688131026a133a4dcc5951371115651a82470b2a01144dc8e05074601141408a330046115424f8e9888ab0a0402282471466196c0118121006e154c4d786471d2e04e427d804519a21a2c59f83ab08aa151251ac2470b2a26bc51a8cad898232b2688c9b5094a26fa685c9a309ea235265ac4f111a526ce4d98988995b3edc3508695078215225e3c5e10ba6494c2d289b2946b28d42d2c5a5096226d251ac2470b2a3edc2f085d324a626ce4d589df136a13c48b149af946a091c2ce8393146a2f1c6568247146a16741c789af178e275c33d907b136532b62cf8cd518a2424c6404c2f814e2bd2109c213054a0a0a4d9c40513652f1e5e3859f18a213ac65a4bc7939e13ac4da4b6996d225fa2cec59d1342167c5e3459d8b5216744ea4a35848e28d41c98a351ed60f1c6174c999a163262617c247146a0e5c1408a33185e191c2ca865b0aa6164c1d490ab195930be1408247146a0e5c2a9865b0c8e083c0118c2f078628d2567cad723a928d612385530cb60a042ca8a351c0a45dc688839924362e2c01b83f3159d344632e84c71732091c2ca8553146a45dc0f88e050cb6191c1408023006e30be2678b6b14b128d651a82470ada3a6a51ad2190502091c74d868d0b2a196c2a9921b041e2e2c32e83ab015221947508b9d08da17846bf80b5059e10ec51a4b8b8aa60e7c6fa4a35850219741238ea10ce6178435185d31732131c7858d11144230bc17b8333165e28d45c584ed0b52273a617c65d098e2e6412386730bc21a8c2e9813f060a0ccc5978c2f177228d2750c2f5060628cc1cf8043098e04fa51ac4051a22362c51a4e9d8aa610f455d4e9b848e16547db89b98aa6)))) (q (q (ReplayFast.packedGroup 6 0x2bd24b8c681048637d21d9c039048e055c59783b320ee2a0a1d9c86b07651c0635e86470d4e0fcc36643b38072055c83b8247165e303c4b8803902ae0c4c35e879f049a426c35283b310ca3e440548ec0876704e4182824707651436170850c8d5b092c17dc0b5075500e632e803917f20d1417d85e3050628ac18985b9210245dc7028cdd011d0bee1898bf90cba00e417d817f0b721c0434a8dc1068a0684356470197f215a61a2870085f70d1428086bd1b7e37ac02a82f306b20bec17b88250b72375c3468647073e15a40ee4bf98cba35dc2f18343050633245fc4d77807221ac35a865d20ee0c4c1238155165e35da435c79f07f221ac6c74dd78c8e15bc31786a69b9b00fc1d14cc9999218a42dc917696af2cbc35a8b5480730c4c32e8039098e091c70f4155867a0d645ab81550c5237325fcc5b91c0a2fe26e0ce910add332669582430bc60cf41ac82df042630ba656c4fd199238f201cc039066b0d1412640398d7a00e41898dd6807300e4351824d862639ea01ccfd324de091c323865d07e632b4597833524de191c7e98cad049a02342dc83a3005600e4189909b193617e44c18bcb14d932b616f833d0466296c771915c866b192c71a87f1220e0cd2475c8eb14051e065d7811f0f0131de2558c7686f30dcc1bc8308926b24d40f28b3694eb0b7c80a499592e2050a1d9cb9717ea19944ca87f1220e0eca4f1c17f14ea278c5689031153928ae2f183450a02191c3408a2a978716bc656474b872e1d2a515d1850c620e7c52a824305060dcc5154a558a02042c01184911785286e4d29087063d286650d84ed09c6286251cc7f1220e28e2523c9e31592366454e49b982fe26e483b863d14aa37045104a1b948e366450d4db99956406462e45558bc6155467080810e7d31162eb8cda947328e45564b8d82022ad66dc90790cbd2a9e0808ad4950f050c553886095072ebc8374a0d896628324cac43520de19fc4ca4a03941212ac48d491d923a12ac4a449a3a2221fc431e8d9923922ecc2558c6492e725cc2598a828fcb2e342ef8a0286a70d4c3f2404f853e013a4b9cab509562a1a1d9c68712e63dcc1d988d692e725cc2ef89a2940729542598a0e87c3280c365420d9b0a08341f04c2f9cde3ab25fcc73f185e093a2cbc59716c1292e6c28c44866b0cd45fc9279203228642eb8a4a920f12c480c4901920e240278ecf2f13ed271610f8f1c85ab0b544ee44cb8c9e132a376c87b13ad07760ee863a815b01b403480a3015a472a0eec1dd1ecd0b563768b84807b00f416a49a5934a2712797c5df161d3c5e4e885db13553c467b591d49e1b25fc2ef89aa934b138c27689a491ab235427484f313613c1e76c89989e033d9c7844ccf9e120e4c31a8dcc97f349e42ef85d920322fe24aecccf12b93bf666c85d519953be615c913e9cfb177c60e4ceb9962176c60243358c7a2d5432f89331eb21fc48888334913f12ac259889e981f24ec8374a25944a303a646cc89094a316263cd0eb1cf92e1e5c38c8c97ef193c3268c78964346cc27284f117ed29fe3058e748b2f31747668597163528a653f84f309ca2562472c8e509e613a45144b13962612942578b2091cf2c3c2788b1a91cb239427288e6953333ac54c4c0f981e177c5304ee3816209248994ee189e246420e3c1c714dd3b7e27284f312913b3662e90c518a938a67628cca9b171b246c586f91c512aae33c8aaa9d8b176c60e4913a38a0a0a488c91312213b0629085449ceb18fc8924e71833a3bf2634c11f1ead071e2ee8cca822331a40e381110a0e323a5e5cbcb1c3939ae0e58b5e9aef2ebc5aa4cfb831a063c0e4905506f9225e2a4854310fb0364218846490f717544e8487789f238ea300c51b0c023d4242ac8551cea39ac10d8f1090ab3c7467d8f069073010c1d3481b90fa21dc42a88391036225c43d4c879e0a3adc12b8f1897972f2c10d8e7097973cbc6bb8f408bcf179c6438c5709462f2a5d3cf7314812e9613490ec8c032e9c3008ba5178106fe06181be9d6b10c42a1458f81b2163a6bfcf631e72171c7af4a15991632a42888cde823f285408f4d038b5a386265fc4451839047e6398cbf0a22047a50ad229142a047a5aec6410d921be42ae86171b1529fe61d84e9128516962d28a7e94132f942748924925b35fc6818927857e1502491c8eb0d0e2e344938da109d22fca19ac335125a248a47ac8f509ea2822471c8e309ea139c47348e391c613a450c48fb8c9e31ac27484e7124923de5ae88fb09ca23da5aec4f309d22a9246ac8d909ca2352488c91109d22d7274bc10f1d2d3ac6327921718d520ee6ae883b2209081633087f122221f0c1024da780da01a46d34eaf8c2e121a753c5050a813a86036806905113a767218e6c922713cc48943358bae0cd2626cc4d094a31fa342c6870d09257664884e912b92e4651a84ab17292e365c684b309562f9a5c6cb8d09522e4273ecc2d09562e8273bc0c90fa139c673b8e7d0b8e39c274dce4312fa0a2a47ac8f509ce23ea172c5b91c090426087833f1a6e0b94084491389ca244a37fc3e5080d0efe3fb86ff077d0b9617282431f9222d41014e998d320d043834e9789fa0d1c0c480811a4a0e92745c50b052d38fe5468a689c3f16e47a94db5851243fc1454d1d9a3a02426d0c4ef20dd27fe2ec89fe99af) (q (ReplayFast.packedGroup 6 0x28d440f8ca2891b31c45d443e18cf219ec64443798c7a0de43f8865f0c1235121bcd10707c10d465e985d718550cd61bc85d715262e3449241c3848e1ad433087f10fee1c140e18335151e0454499882322d2236a19ac1c30d6a091c33087f1094a01cc08a84f109e624920e1c351048e49940e1896b06690d4612386b50cc21fc44b5910706a10de65718b8d12a10d4680c8f7315662e344a441c38d0e070a19ac31f0c9e193455c894f154e30a2193cd0b20de19f433d90652166499208ac63d0d9610d45864055816a3fc2015c02b00aa0d1408a85530b5e0e5c54d865b22ee1a84193817f066a2094286835100d601a48a643518c8e28cc65a8e22866b1a5429d432795361a843468393072e154c1a286471bd629f4609411580560e4c08a41dda22240040bf863d134a26e44f18c03164d045602a802b0daa091c08a83591ed61ad45eb865f0fe2441c193411580aa00ac36a8f6b022a0154015853b0c62077435a82470cbe1fc4883824700aa00ac36a8bd7064f2cbc35a8b55049f2a3c7b98a3483bb34ac121874a822b015401586d5048e05fc35a811503ab2cbc83b89a71626276464c89351e2104560bf8b2f20ee2f5c5aa405580aa00ac0ea839312762a6c2e9811506b22cbc2a985af22ee2b3c123824e83ab00ac1c981150d6a015449d8359048e077449d81d4856318d431782b0822b00ac1c980551ed60452127c93b134e3a4c21a424d87b615ba08ac02b0786045211ccd2b0117296c6c2808a822b015449d802b048e04542d78a9b1cb6174c837411580aa00ac49d82470c7a426c08a8b2f0d6a197c3f881c30d950456189833d23ee34ac6c28b17060e048408a82431c45045615181cb194e492c00d811502850156015839300aa091c4b581dd80e6076621a8b8680e72a3c2528a3480ab00ac1c9802b098201cc2f1802b1536091c02a8359165e0764326859d041107664b581d5965e2d540e1ca8f0b520de40aac10119d901ce01584c10056091c02a8359165e41dc4b58cef16aa18343268bc318a62b841a8896680ab00ac35e831307021a9449c83d5150d00e65978208805700e424f865d005601541a2807302aa2e64515839f091a01a4136810b004215520aac039093e00ac02a807302aa2df2039c46310fa1ec202ac02b0072197402a85e306860b2457a886500e62e640ec848d118616e41ac824e80e700e424f802b00aa0b24432831300e6265202ac03900aa02343f282470385015602a802b09f21af401c849f0b1e152202acc79007100ae01c849f00aa00ac0ea8a2b0a021e7c0878d050301075601c849f02ab0c4c08781d51d66050a015cc0f00720154435865d02aa00ac3488238838723ac21a408da47631dc5e0402b80720154435865d02aa0c4c1268349104a00ac0e18553104a14340ee8b8b14ca2192015c65d0fca091c2fc85b9011a00ac28d878107e629b45288d7e849b00e402a886b0cba0554189837f0d1608e61cf83af0aa61ab42868df50387227c40d41558f3e0c4c34082df14b605542c18b9c80ab00e432e8055066a2e6202ac65d00722e6401c849f0d7a0c4c12686a50a922eec09088611f22050a01cc0550072070c11c82c91456219419345558aaa008c8bb850d0b7112362f182c910ca0b1c14481d90b7237ea193c313021e32040d081388473015411c83270385075628081d4864f05fc28083450626043c0c1818903420c9a1d9c50d17150e267398cac861f00441ba831c847300e403981c38cba00e40e1805524de0c3c16488651fa608e412383890626295a1c4cb2f17ae03f48378379951e2ad42d4430f8cba015401c81c3059221949378fd304720d14123868105be0d6452d8145061e2e742368bd70cca1fc488387a5090231545ef8f7b18750c3e2f1926f042616e4127d1770626023a11cc5e304a20d1432386bd09fa15b46eb83d70e1e0e2403783eb00220ffc7e681c5207606b418281c909ee0df418782388387015483b8247038605fc66841c3807201542c78ae50fd6141435e82470a760d246b38a4f0385055e27e83451c21015601c805502ae0b2457a8865049e07662f18343051201b42a9865b0c8e0e7c4b88a330e7e42041f98fcd03b212341bc424f82ae178c1a1805500720b2457a8289058e196c9378fd3049e296c189819702bd0c465b5886082af01540ab9077048e2cbc541831100e600e2188c05502ae2cbc83b82470411070e5979077159d015601c865d00aa0c442f1834305920b1c2dc8af5073e45dc70282890c52093c03681c319c10c4601c805500e6091c83b8baf16ae34ac52d8ca70ce6008458b815e81174384183407387f221f46c740558072197402a85e306860b1c6e685b90512230c8bb8dfb0c6e18a41ac8a5b131e0c4202ad0770072015404582470cba16e4039820992d641ba02ac0391a5649bc65340398072196c1d9834500aa178c141828b01020e8c515908104110bce1f883d707fe0e141f4842d00ce33ec21091bc84131404189879f021e0b8c51e818080ab00e41d98cc900aa05fc2808345021e384c0c48eb303bb154c1f986cd17161ab428640558a020d1432d85530c8e36fc6f5805505e60d641b082f7104a32b475987010d1a07745ce8e0b041133261d9833502fe0c4c1a290a5070e1a5c6e68fd31c790ece1d98c0f8bc60d0c1458bf981e6) (ReplayFast.packedGroup 6 0x55c1c48a3c864f471c46a42918522138c274895e85233254277895884d70f944eb40c5818a015c14887c6847f004c135823f18190bce5fb831e847f09ac0098bed064e091c11f8e5d05e50c9e135801308b50bce123823f086a09ac0098c7e85d31fc43fd90011a921d1c41d42af8cba2f64416426b84d6091c009903d049e23ec15784e91ac224ba172c64f15790abe1238c6b1ac2255a135c5db055e45ec13584f509ce2362157c8f504d7176c123824f8c7a081430586091b5502ae0558ad883bb2b5430486151fc9070e2ab850c82ef13944f241518d7a151207dc67d114d036e27481768157176c54e40398e3225fa015c247007200ac06d80ab22f6277a055c5db183d00e60158013199900ae01580db002640f401c864b0cf202ac2a78151143502ae6a787f10f8603ec4eb40399a9e1fc43d28a971a7500ae01c802b002602ac6578e96815702ac6a787f10f86036c0e189ab03d23ef460b41c38156004c81e8d4f22221fc433c80db038618f48bd8d99136102ae009903d0155070e27881dc8073070c009824f207a10d401c88d2849f192c33c801323760c7c11fc013207907762ed91aa83871af406d802b0686004c11f81c307f214147ec834902d9070e12781dd03861f5c587424f9a9e1fc4800892b086a276c64b896283873c5c0e1423f8d7a04ea0eec5db038745ec5fa843481b7036c575413b8626047206dc0130cba348c06d8a0715c5036e0098ad88057004c01580db02762894123871922f6260a0c5c18b14fe0c7a09dcaeb01b700ac00980db143a091c4fe897f1a9e1fc43e180fb83d2159206dc02b131227b41238d4f015b1fc43e18e088057004c66682470c9619e400980ad01b628740158cd5063d036e00982470c9619e450e8941063d02b61238013143a02ae49e8434805712dc0154039886a45ec8db402b821e036c8848eb3026238e2009c65d005603ec05585530bc62a6c056803902760fcc8bb857103860d1c74d81dd08c21afc6cd8011063a0ffc17b801305e507760878e80838700ac07d80ab0072154c1cf8de70bc62a6c12381c31246077404686310869077601580fb015602b401c813b048e19943fc87310c8e154c1cf8de70bc62a6c491906f0aaa07743488b8b18261434107848b04d603cc432885520f626a20eec91317f236d4145823f01e60b4a0e1c0ad09f212dc22a850d047e070c0ee828b0d321f9c2a141dd95ea1d5c49341c385a60afc814413b8aa60e7c3408971076500e609d80fb0156178c54d824703860d1c63c8038838749bc6e68db4807319943f8910700721a1c5478f73066904ee07d80ab0bc62a6c7e9868105be196c2a981158c8e4052055c115072600ac32e8115048e18f483b80ab0c6a070c127813b011a12344b98777164e353c7f391110462286209dc49f03ba043c38386990275093e27082af03ba043c1a0810d049d0abe0bf88ea849f127c0ee834103b1077650188fb05d219820e1c63d0d8e0c7c21a8fe10c1e193c4e18a4524422b02055c24701f6154c08a907703ba2cbc83784e10cca1fc48009111073e070c25b80ab0d1643cc26740ab896e1ab42868df5014602ac05784650a4215020eec24701f6154c08a90770cb61a0416f8b9d1bce41bc3408647073e25842458931068205fc0ecc92d132d075627884b106f1045607d870103b241dc08a8247178605fc0ee8bb90c9607520eec435134d076612386cc822b41dc08a9077048e25ac0ec4115848e1974342832681f704541c981dd01f6379c5eb82470e95077607d8f6a838718f48378b271586286460189a4822b197401581c301f6045435f81dd0a02178c1a385b91bad077632e80fb0056091c08a81c30d6a19843f8863d049e2cbc83b81dd0d95093e157817e822b03ec1238bd716fa19943f891071bce093a07dc1c30cba045407d42af8d820e7c1728a54822b0e4c0878489096e0e7c08a892d0bc6333a08ac4fd055e0094889854881f7165c01581c30e1e045403983471b2203ec597849f048e0e5c1e98ce1188e0f542a085050c190f4e0e18115068e36443878597005601cc12386b50cc21fbc7b780fb165e127c1e985050c6e0c7a1e9c4fd07a5183631e85a5086a0c7c306864d182a32ec63541158b2e091c08a43d38a82150c1e990b8822b1ad433087f120ee169408a420d841a084a3a5c6650fe2441c127c24f20dd165e123874b0056165c33287f1220e1da23a5c70f038600ac12386c10d9a03ee1a084fd01f6178c16f83971c463384106893e81f70d0416f815b020e04847bb80fa80f3030403c470f838613f43808347074604360868dfe8e03091c63c86cd9bce41dc2d2906e8d432c3c2738b2c8cbf3ad42a4463791ce293c8028fa91a2e216231ac6790cf61e522c7c67d0cf6448493642e98c7a44444d18d991239070e0e1839305d11016498831e85d3070c2028637048e1ad417486350cf6280c18f42e98d6a19843fb87050fe218f432f91c90b1e0ba232fc795086a3a2427a84ab12a118de1c986318c622e4231acbeb09562e4a318c5d7146a12ac5e445558bae311451a8bc91d1632da202c1c30726155460f863112621012318c5550b3a305c2a885eb146a1c445ca4555848e19943f8863d0aaa336c8e4896e8aab1ad412386650fde1e6c3fb87050aaa101427a858f92d245a44b245558bae))) (q (ReplayFast.packedGroup 6 0x195c917412388a22f440918bcf12d610ac5a78a8b02462f3c6a787f1200244440e989210c7a191c2c681df0d562c1c3408471172a0cdc2b685d31b322ed219bcbbd08e22e542158b4f1516048c5e78d4f0fe240042c681df0d562c1c5e48bb50bae353c3f8851f0f4a14241f28fd91c4e136c1a48617028a174419b447188562d3c5458123179e353c3f890010b1a077c3558b070c8e074c49085030bc208cc5de839917422de42388bb48b1b2a2c0e9892102462f3c6a787f12002004c2c68b070c0e03f46928a0f180626822c6c123179e10ac5a78d4f0fe2441c32381d31242048c5e780130a061784119839917422df480c8bb48857048c5e781d31242220c2e6858d08560d241a58b0705be0d041999025176a056c0ac860100261a141cc8ba114b2139421a46858482090c1ce845d1a3918061a58b0703a624841a482df204a056c441892b0692074c490834b160e0d0416f8333039e0bec124442b83a617342918123179e353c3fd8747110221fc3be8fd914ee0db414a842b032639da2f4c5e910f917360918bcf1a9e1fec3a38bbd0fe2163454589a10c8e048c1b486bf0fde3dbc80081d312422f3c2e68a0f0bc60d1c5da85091f522c1c16f809302ee2e822e6c12306d21afc5e781d3124218f40f282bd151a34b49108349160e0b5c1a0858506662e545da822d1f0116360918e6483a7074c54542fd83de07c422a41d388a2048c5e7816703a608fc0ef891b0c7a371c17e850f8d1245fc18f42fd83a62e542eb8bc883a7048c5e781d305f911460918247179d074e0e9839917890bf61238123179e2e8427982fc83af075c88242fd98f22e320e9c123179e2f44123864b1ac22f22091ca8b1c1e2ef40e98123178a2f444d081e905fa04745d58b0718c219d217ec123178a0bf44908a8b134207a45e88e0f177a074c6e38b4f175619d4409881920021e543a382f1172a2a3407e845085fb059c7078bbd03a61a147078bbd03a6048c5e2863f1b8e12f47fe8b4f1c9e452a07dc4730a2203ea0e9c34905fa2c1c16f865902462f144418dc7062e383c820830b177a2eac28785c30b921a642ca833303a616345d089e115162e542ed84ed1ca916365de8bab09421802287cbd10a16194c08b8123178a371c24f84bd02522e84275846f1516126c770879d172a259c7b6892108a33494507411d8d760c5408e42fd86922f441a58b4f15161aec7078bbd0a7618344b88baa82470c5c7078bbd02460d245d582fd169e1aec29d860d1516248408e8ba10202418c58342fd9c1e2ef45e88bab0a16194c09183490cb20c5c1a58b0705be4104185811705fa127c25e8ba108de13ac77b42fd8b8648bc287412397a2383c5de8bab0cea204c8838123169e3ff4306849f20662e82091cbd11c1e2ef45d5867510321d1c2858659062e048c2e1858d1342127c5d08a8d05fa227c68685cd0dca390c28d8ece82472f447078bbd175619d440b873110261e94883850b0d2e1a640918ba109423b6449084511769048e345836917a2383c5de8bab0cea20643a389830cb20c5c44184bd0b9248bc4d0836f151a06dc507812312411a163428ba09307383c5de831717a22eac285851b1e91119632b846492e32e84725892085673da4159496b97a2192c5e28a8b1c9e3a1a4b3d107200213cc89d495183be00aa4a7c1df1ba5250612389fc927f1a045c583a2927b34bc7bf493b8cb6154c1cc839d243643046ad49359a3e004a21fc43f16f524ce52682bd139124be3a387390e8a20ea495c1f103de008a494c2e70675249e0618056924b16b48bb492396f6258c0db8cb0923b1a04316820f1251244e27388fa8317091c0c548fb848e192c18f48eb8d7a230e32388c291b7190c80548d9821e3a644cb44d1816a1342469c019074d2316771815f23ad230e2f08f7c914f361c178487d848e1df22f6c06d1e6e2312232c5ad0bd910fe4e882bd14b90b8e2799042855b090c92141c38486070a091c5e30c8e0d1c2b3856b041a3a6c1718123054e0b4c21f836708ca29d2091c5e3068e365c145828301020ab4091836704860e8c1cf8a3310f9227e5d58bbd22be2f4243ec02302420b8c64d830a8daf0e7c7b345558dae18ea15fc2bf0aa921ae1cc801290b3193c55b48558c9e1934637482d8b66067a411c9ff16fd06be28181ae90371aec1c047df8c82190c55647c9873a28ca3e3c5a70b6a3c4a3cfc2cd0f3d07661c68e9903b11e7e0f685bb1e251e5631f8e8c847308e432d8b8e8f030e348f1477981220f7c3bc476983d22a223a5c4a1095a2672309c63f0c25079e0f3903712fd079e0f381eb13110c1e2ee897e81ef196432280f7060d1c3e33c8d528e0f1a5435183868e030d141b083808d9b18fc2788d948d5b1f7c1d2468597562a2c5e888ff124119de33c8de48abb351c401450d8a1a1572309cd8b0c22184c70385628a1b184c28687c88c6f1114542463595a641ac557463192da13d460e460d897a3ff22dcccbd197e2f3a2cbce991b2115960b486768aaf17747e04555a0962d6a290d0bf15c5046632d8a33193e0c2c10781188a1b1c8c40244b5848645ba091c0a502464792232c501021e01ea21fc1230281076625a810f072a07621e9c38d1d2d0ece1d98e711de10ece0ca81991de90e26689877f1a790de6882843f1fc50cd60d28e4682af) (q (ReplayFast.packedGroup 6 0x39b46f68def212e09cc13e80ed1e363c641968f271e463bfc00783bb09221f1479440ed8a6a14e413f40bd8982000a01ed129007901367c88e6c807b000401e91d91cd900f60768eb71dfe05ec77d818d0006148c0b38f23019606ec39286f30e42431c0be84fd000237bc02680bd124e456478287b321f2038c01e888f078a2042071c3fb081e080c22440bd81da3adc77f817b1df60634001852302ce3c8c06581bb0dce05f401d8069076a038c1dd83b91e523c9424885391e161f1402d8e83017a008a076c00309fa059c2918071017239b477f91291e4600141da80e307721a5479284910bfa3c2a002c0bb0f5e001436f8f270dce360a071c4fd0a922cfc71b40cf804e02ec1dd80b10f5e0fec20086e31e421bcc1fa841f089d02e605c80030266069c2a040b9800204cc1ea8125042902c63d780bb101d01de5d686348007000c1e080b0800b032c01387af0db6428c03b8d5907f6033a001c0b901c63c9479180b10006059c0028ef3024a39b477f83b50a4e1f7439240058006059c79180e31e4a02c41da819d092e03bc73680ed2072046c77f8005043103be1e380b08007000c77f40ed876a031c2118525224d000e07180b100060f1c0a040039e46038c792852501620ed40928e6d0f22064c06587870f12000c86386e70f5e015c8ac81bf1d6e0aec78290971e35038e1e180b0817f245445d40b98a363c9a058c043017237b46f783a7016221841d7855316d6195c5cc914280b703bc0768ded1bde016a058c0b900860e8c1d3850323f2041c05c8043074e0e8c1318efb0002008c67080e300ba1db411d82351bb63cac79281c10ab202fc11a8f051e4a000416780b1016a0a8c153874d104e3c6478f81d3064228145408aff03ca264a05fce6d1e0a0fec78d8b97079202fc3718eb70de610543e78f2284773c9400087c51e52219473683bd0476223c4cd874b133d08ee17d82ce81c702e402183a707461db40b382631df62cfc09981291e4e0ecc7368ef31dfe030c07180bd0f8a0ebc26386570b3d02f636f86eb0186011c03183fb00023c1411a80bd0792376c75b8f1b1e56105467f82cf08520a3411d4263817203ac43080b900860e9c1d185e10a0605ec2fe421590ca050205cc491042a02e40a04237892e1f9c79340b9817200046bd422f80020ee46bd8e6c842b124479291291e4608541dc81251cd908562488f2522523c8c05c87e71e4e14940878fbb1e423c9c5d890e1211502e61e2810f1e520ed48948f2300020e34247849315ea0f1c75b8e6d01821ebc37186f30172434c2fc8f211e56100422540b9850212546f68def0c59016e2be83ae801f011c032800e8003482473680b91d6e034478d8001045e02a43fa83ab0ae20f14794888f0fa61b84377805a817302e477f420388423c8205cd2091cda009c000822f22523c8c19786db214602e41fd8401019f10dc79040b981720294808820300ed016e12385aa8003000479391291e4614a477f400f851e1bd2000cf270002003c7e78f20801f44a47918423045e003c3c390c700b63c6c06880d5042a3ada02dc22f052a3cac02d8eb71bb6033c9048e6c819f1f343d5405b845e033c736805b0fa63ca2007c22f22523c8c05c844908023adc06892051e3500068948f231e4e108c0008eb7019e034478d82371cda3bfc8948f23045e02e4001c0470f0e1e0c863800f0006014a11bc22f22524814791407987f610041f98f208003000477f405b9bb63caa000c06122523c8c7938423045e029c11b800f008e000473680d51e36016c790807904a2096c12a8f0516823c6202dc0471cda016c7dd4237845e44a479180b90db21e0c22484011e423eec1e391231cd908be05491528407080c77341f783ee3c62101c16702d6080c77d42158f5e39b2103cd651ac61a9a0fecb0108f1013e15e81e50d0e1fc43fd87412002013c13341af8c8e06ba0e2c2631bbe1d0a0d6c187045a2d220ccd09d20b211fc1bd4163848e3f620a6ce050b6649ba072c593087a1cf2027d22105e20b743a38a8d10e206443f484eb0a79012e84a8ae8805f18bc1ce876d209a1a042f1802f22ee0e640ef838f009601bc20a8e43085a06f409183b7099e2cfc3b58c3b165a25644178ac880971a44025805d110a029c11b828680973f3c0088ac703f900be2b5868101ca42043b6904d20a21a441fd85e304a20e3c74d912d07ae0fa4025814d0516081c7e6802f0816198c7dc842d09ee0664027414d8d0242041f4804b04a21054136842d07e208540a688d109ed053639589c9029a2642072c6910bc609442b5828902c601bc20a897d00223f341f583ff07ae03941c28349060a06b40e2822f0bea0df42e3829b00920e2a1c2ccfb07091df635e853a8edb020c2f1838f0a0617f23afc1b70e8e1c6c1b88ef921a101ee34b807a8ebb349407e91050ea6400485a87711c8a1f8a393c34b01061c9c3b890011a92441487b8fe28e4f1d7c15c8e831b2e05143b644538c821c9a1c8c45307223472372c45301210bbe17791470eb6158c342c7231d5d185e2ef86430d8d180627185d18dba1cb43ae45cd81861f422c6c50b1a1e200a238c4011da110ae0fa8de103e710ac4c04041808207ca089c1131ecd10ae2158adb23ba27ba11cc359062608e2228d16d070510ae4e98adb14bd0cde60c8a6083a7) (ReplayFast.packedGroup 6 0x2a746a787f90e622af4254850b052e0e4c091407980f22b64055cad7010f2b8c042c2471ac101e603c8393143d01e6564806f153a19f42738aeb0c9601e405591d480f32bac672911100de004c31e885105fa291a037c06f15d501d61a48edc80df091c3258ae30732358456c405b89ca1d4202bc503068e020c0d68d7480a713ec87c40518b8201261a5887c807b091c72e4039807a00ec0fa82cd007210fc52e8b7b13a22b640f28dcb14ba1f0463e8c9d0c9e198418f84e7009d00e601e803b03ce00e44f6804923621fc2024c6610c9e290201cc03b007a00e402480ad05ca1982024c03b007a1c6201cc039131100f6123803b94de0b3416a81f503e61e7c01d8d231b96071c7c38a3f007a0144024896d0c6213cc1c68c5a80930764529403d93ba1a247bf91b514221d1c39b8739045a0d245a1887104ce0bc416f817106660d044b6403b859a07d416a81f31b961e7c3e381c70092332c01d8a6f05aa0b347878523076a2ba45c289dd1f2e337c39a87710ee608ac1148871151a2d0c0ff834903220b7c8c581271dca05cc01e404983ea0b540f9879f00a2012466540518f022a62024c2cd03ea0b540f98dcb038e00ee17c8ae8805b487c65b40298d461a544c687068013328c9018cb6800b029c15491a68003000477f400386623372000c00922523c8c29480cb000a3adc000805107f62bd40b3803f01120124034802d1e42000c773803b074a11ec280818100a63bcc1fb80291d39014e0d080f105ce295449582ac80a344a40028eb7009201440238e9c80a300248948f230a52032c0168f21084e064c033844d0092486479582951e360a3489480051d6e00fc0008ded1bde0a8414d8f1f1e3235bc136841b08320dcc1684049876a44a40028eb700123c8c2948193005a3c8403380031dce00041e38e6d008e00f405e816715e900f6014832f21924182004c02d1e423c9c004842120e23c8a004cf2700a601bc79580491e3e06440288f251e4e00b4790806700063b9c00080571cda00a4061832f00b61b6c36f82930532428c3738f1b117200f40048eb70a5609b43dd8f22807b06440018ee702e2001403a803d0372094478d83690595016e023805a80df3c9c02980491e3e0a840c8802d1e42019c0018ee700ae39b402380290186016e80e832e80af069c7934049a252014479280031dce3c8c29580491cda00a44bc404980a23c947918f27000a3adc029852b000201a44008f2b035610ec02480b7051a0a9c78d80cd0f161bc42f983c70ff9014e1da87e680a32cfc7934049805a000436781ab1aa23872002c0031dce05c4002402d805a01bc75b402d9dfe000c77381711f260012007c3a122fa3c02002c049008a014473680051e36003c44787bd04a2016a007c0051e3601447368049008a000c773800f01c23bec06f8ef30ad600b43bf825104aa07da016ce6d008a01ac7918ded1bde0ed41dc87c51e4a0ebc2458806800b01440298251000a0ed40e583aa800b014473680031dce3c8c01680b107f6100479084371e4e001477f405180020bfc024c05700920144029ce6d00063b9c00780df1de6038477d80710efe0ed41d783ab0cb613448d68b6d131d003e0018ee7005a003c095805700a639b202dc2551ff63c62028c25100e200040248d6b190d003e00780031dce00b47918f251e4210040288e6d00af00048ec4051877202c2007cf230182000c773802d00ae39b40268f210802356405886e9076a0eec86386fd167e3ca4028810502063c9c23d800f0f8a0ebc2638f050b5a07a461240579dfe04b4779818f1e46000c7738b3f1e4e01342948f21080214f2029c0b107f60fca026c3c31f7501267368f051e362e5c50b400580063b9c0b88529000900f6064874e801f00048ec85231e46000c7738e6d0052031c00783ab083e00f479483bb101900f6791800f1f763c8401d83ab087602d473680c700063b9c014852300021f147d387870f0a431c8518051172e012401e8eb68093000c77390111dfd00f601f83a309f60544169403b87f610041d1803f1d6d003e7918e6d018e000c77380290a4600041da83c50786014c794866f0dbe1b8c14086e70de6003c227841f084a02dc79582470552223c4ee400f8a461504004c0031dce06a40d28ef31dfe3bec0b482848007003c79280031cda0f1c0928ef3046e0024791822f175500260268003800644a4791400380123adc0248079001e3c941dc87af0dc61bcc36f86e7017600f400185230892108c793905700763bea004c00f1e4a00f40008085010e1d5c20783fb1e463c8421080b91cda031c1dc80bf0f0e1e148638d3122b2014c02b8f050012425c13983ed111e376c5e54049801e3c9401e80030a46000406e80e901d63bcc77d804900c6065402d8eb7010e1d5c79180bd046e046c38486f3017e219473640bf807a1d5c7918001010e003c79280030a46031c1dc80e2817b103c7908421076a0f1c1e28e6d1e52031c07187870f06431c3aa8057051a02fc558405b81d63bec001852300b60f1c1e283c11cda3ca479180cf02d63bfa02dc0e91de603ac77d819501ba003c79280030a4608dc08d905d0e4200ee2f88efe801f000c00780bd008612441d38f0b09f617842fe400f8922003c01e803b078621841d7805b1ab5003e0018001007a021c04285e50266))))) (q (q (q (ReplayFast.packedGroup 6 0x237c01880fd131213bc8f59085028a06dc0bc864313ae19ec8a5825f06923b744bf407b80b2273c4c4803101fa01ec08789b501622642060c9b50163418c4df407b806203f402c807b136a02c44ee89df05be030432c89cf062e26fc2858d0d0692146c18581291ea1030602c89cf094226fa058c989006203f402c89cf208a043c4da407b821e00c60c78835016200c407f819503723c5c4df89ab05be0d044c4864300f601140fc81cf0666277c1a48b31139101ee0c7803100f600ac0bd407b831e20d4058803101fe06540dc8f1713a226fc02c89a5139e01ec4eb867b160627a42ca888b13b901ee1a0807b0182009401f8a548183090c06082d3186106e61a085010d0226cc1cf8a55048607bc0608c311a5601ec1694195937e01644e7803101fe063c78689a5068202c44c486431392140433e85d0831f00c407f8341016214044c4864300b2273c4e4867d137e1804692830702a30e644e840ff806203fc4ee824700b2237c05889cf139205441c681b9024619944df87f90812141c39891fd032905464e4867d00b2262446f89cf09de08fc84381df028103fe46f803100b2273c08e8999036e0c5c28d811f1e0500c64e48059139e02c407f89dd137e141c0a88031135612f40c7812308c2111428d8f6082a30544091818f806202c41c98f1713a2272402c89a51356264433f89890c86284436481e70e06063c46f83471cbe01c41358406831f00c405883931e2e01644d289910cfe262432189cf201e3fa47fc89be82a301644e784a7137d03fe0188991037201644d28989048e19fc83786651e2e1fc44a780128063264433f80b1131201644e78833106205444ee8247037219946fe87f10fde1fe48008d490e621aac0ef8031073227440f181e700ae277c46f864b09de368407f855b071a1b0c4df8123031e11d438f90a7102a111c13882a10362406a0dcc05915d90546058860d01620e644e889bf132201644e7899902a2349446f81b70566277a0a8c059139e26244c8830703ce284427189c8816302c44ee8059136a326412386650fe2441c80c89c8816302c40a88173898a3ff20a8c05913be26d44c489cf1332054446f81b7020205ca0a8c0b102a20f444ea41518162054441689d082a326244ef867900b202c454c89b50372349418381e702a20be20dcc9ab0d9a05462ca819e828f34544df40b1936a262402c89cf137e02c44cc814711be040468a87990e7204747a28990828f02c44cc86bb136a26fc23781230c8a016454c89890c86273c4ef86790ca618dc2b089ab102e161440189d713221b7416c85bd0c3902c64e4898900b2273c4df89b5024612b441988310a0e02c43ad87750372237c0db81010a661ed41b8836f05e2111c221814702a220f20dcc059139e2a644c486430cfa048c4df80b10dba26d428386fb135634945b440b180b2273c4da84ad15324582013c027016106b6278848681d318a407441ab8c9221da0d4c4e510dd069e2a98924833b139470a419980de2ba2064c621209a1a34348868f0d16331c02082771052068c43181f9019237ca0cac4b31e0d064e01f892c831f129c1df413d87b63a6a09dc67d08cd045e33c858a81d3188c158405b85ea292a02cc9df00b2237c4e484e90276266402d899102960d2c56e89be80b7016446f89c909d20b7c70789dd048e049421a89bf013e0cfc5b4405993be063c70789dd0c9601644c480fd048e3f9430d80fd048e26d4688848480b3016c70789dd048e03a4260818f136a050c09e89bf1a22016408b846f1ea6132c3f08ea681d3383c4ee89c90246063c4da89df0c9603a20c7c05b031e135c72188d8831f064c4ee818f1391064e02d86b90601063e4ef867907260e3478b8913135503a62588df11fd9016e0c9818f01d226d44e48de7137e2da402d4193862e27720c7c0e9136a0c5c4ee8247031e1db44d589df09e2421c21a418f862e277412380e9131227444ee89b513ae066458140e9862e063c4ee8247106a277407489d107a6272456b89ab1e2e139c10240e98eda004c0748488831f04ec18b818d89fa00e446c84b71d320e64086892c827704ec0c78bd5136904ee70789dd031a048c0c789b5096e26fc255813b047e0e642dd81ed03230c4c7a9413b831a048c4df84ab13121af40ef89df058a04ec4c8418d9312063c4da83f91b1e10c427c818d11be20d428c845f135608fc27a81df072a12ec0e7835b142226420c7c18f1c1e27720c7c18d048e277c5ff8434831b1bb40c7818d01562da20c7c4fb210d06364eb8b69005e41ea0bec6430d963fbc3f882d9024a26440bdc11d13b905ce7c689be82e31d7c3cc415189de096c12e920a828318f4287412b868234dc92441278d56077c4354125848e353a08dc5d71b75041653889de8207178c14440f189a20b0c06c884321b646fa077ceeb0cd63bba076ccdf06962e12074c1ef0dad038e27d843281c30cfc26440df8202114a067c0450add033616f8c2e819309d401783fc818f13d42ef86c6818727e4539834b1401030612291be817f13cc5c640bd84820e4205dc6530a1611bc25086790c82354c6e286770dba2aac3cb819101961ca421282a117b6126a05cc2470cc102b61c780128157191c1f3406f957a01bc55684a51472402203cc519024501be1238aeb00de02ac56c807915a2) (ReplayFast.packedGroup 6 0x21ac0ef8399146a10d40a08ac0810b021464285d518f902160078247086a32245818c7e807b003c0428de700790216255807302460e341c9903c80e702142528c5500e602142529265001e175401e4073810a12949328073001e3124046803c810b01cc0078247190a021421a808d8baa2f62042cb03189901ce039808500dd01ce63c838f00e5021663c8085001e091c046800f048e10d4646408d8cf60c7c0a086b503be2f0a042cf6b048e021407e810f011a0704642810b03be0e3411f41c1801e091c58181c10cf6021407e800f048e076463e84a920f9076618f81dd10b107061c9808c821712a432788a715a1023604280fd001e091c246897303ba17540e0886b03be0bc439c87fb0cc2193c5d584b318e5021600782470406021404681df02160762046c08504062b442c7800f048e0504675838d091a2a240ed408584062b4404282df0d02163c007824710d6077c0f3814124d647d40f7833f07262e2c24688550bae19840468be7013e2fca101c4b309522eac1c984a909662eac1c6858f001e091c08581df0409042e1c68085093e163c324800f048e08fc0bf91f5072a042c101891d049e0bca042c58f001e091c0428215096612a45d5838d047e077c1c98205843205041028a89237108665718a89156d0856042858f001e091c5688b3303ce08fc0ef81410d561ce43fd86610c9e28d20f3c00f048e0e341cc81d9891a2c0c0ed40858b1e003c12381e7042a021450e838d091a282c58184b303b10216123803d049e021455b89bb03ca28ea10ac1e70b1e003c123863d1a4a0d1c72f807104061b2401e824f0e0631ec63186ff17d1080e0078247040612a467542038406081663d85db17d5080e58191b883cf127c5b785010b1e003c123886b07260e640ef897302821f941a3924503cd0766007826503b231b20f3c477125621aa0ecc9470079070609184b303b5021e1788198810b050442c831e801f091c10184e7001e0704042864f1ac2021c8e389a8810b2fac042864b17e1070600781d9093e07040f384e1021b156446c8e990912043c1e98415030607444678540801f0764007838d0732048c2558c7c801f07640f381c109c2127c10288d91d32165c244810f021a3d9c007886b03de064a102c1d90726080c2738c0c8407080c1238c6b1ac2021c8e389c68407076424f81c103ce080c46c8597091211dc64e886b1256064a101c1d9071a0e6409184ab18c5076610181d90b4616941c78c27094a30d20ecc4e709ca2f7c10181d918f1080e0f381c1048e197410185e715c61c6410284e509ce28bc5ee85e5010611643d18546840b31942528c388407091c10184e518d63582101c203185907fe38c806e83cf079c0ff832711ed07fe0f381ff0c9e12ac102808512ae0e3448f4205895613a41018957071a2eca101c64f010907fe0ff84e918cd07fe0f388f9238e235a0f3c1e703ee07fc4a4894d09ce0e6450441ff83ee13d42748be50732318a0fbcedf1845079e25281e709d230ec2748931073232720f3c94312620e644b141d9871e2f620e0c1d90381076e8e1812283b32a640ec8a99071a0e4c0ed8eb1010a473a0f1d1051665076627684e3146d0706148811f1532127c246808d16de11b423b8a0d0c96021454c82470c7a070444481d910d6077c4958ad102fe2cdc59941d999223e2c60041c1873209920dfc6ab166506ee7f18169220906e62538676836b175c33d84e707ca173c7268b628363160c35641958aca33e20c7c315063905f6080816183d20bc40b086850eb505ee0f4803082f3175447d41518bb613b418d41478f8607a47cc40c1972e00c203ac4fd136500c603a80ff023a264401880fd131201644e7860d018103fe058897f131201ec46f8059139e13bc01880fd13ba41144da824703ba1c640a88f0c816326fc4ef8059139e01ec46f80b1036a06c44c484ef006203f441988310a16194c07f89dd056a205438f84a91fae1fbc3f68df70f36417430d82dd2186126a07fc0ff0bca01644e7807b11be01d41a184ef13121aec18c838113920d2456e88ff029626d44c88681101103fe02c89cf00f601d41a18989006203f407f89dd0d760c641c083491a1a18344da40ff8ca608fc25490bc816301d44c4807b11be01644e784ef006203f4058910505e20bb44c881df0c2a04744ee89d713be23ec822887b10d626d2058c03101fa01644e7875b0e4602c40a389b4816300c407e807b11be01644e784ef0eb61c340bc8731016226ac07f84030a62272428489de81ff26ac7f089890c8636644e440b180ea262403d88df00b2273c277803101fa277c33c817d07321bb203ac07b11be01644e7803101fa26640db80b101fe2da40bd9085028a063c800877100ea0dba0c7c07b1312266405889d70bb2175c46f803101fa01644e781b709de05ec0bc835300e242140a280ff16d20cfc83d86ed0ba60bc417681df0c36183c76e839905161d7c4ef834906c626d407890070f3220647fa84830a4a399a0bdc0ff01622da419f89d720f61bb42e9807b1312266402c89cf11be06dc01880fd0e2e1c347f0877505e20dc41b781df05720d241cc828b1dba03ac55040ff80f626244cc8059139e237c0db803101fa264447089c8816301644e7898900f6237c277803101fa02c480189908163266402c89cf00f6)) (q (ReplayFast.packedGroup 6 0x2bc45778af305d6177c30a88c6818b0314037409980de0264062c393018a2a642608687078e094400687f1200202b40ef82f101fa0bac16b86150d5616bc1da8247001e03cc03491f5108a2d4a079c5af048e0f1c0de8b9d07260e3c4bd80f91a6a0822062c06f015a0e4c00687f12002077c175861b0c2a0e3c883863d0d96003c2408a8e81330e4c037800f06d202b45808db10b5e0e3c00687f12002077c17582db076a091c83b82cd035a2a642608f43078e026473f8f2d01e60312122c00d0fe2091c31e86cb086a19f4655421183e20e74009420f895a09145ae40b98d560bc407e84f10172349447340b98d562644175860f01721aac57c86ab009e27da020c3450ada060c6638040835b05043048615215d02ee32383108007000c05d413f80061732095c0031395041600190ba8183196c1e3831d01820a041cb8a33173a0e4c2a986470786041480a40c1878616bc060812b071e0fcc7a583c11e9e38cc32d85530c8e16443a4866d027e25ec0348471112104fe2d783c70256164406083c107260e5c1d48f530cda38cc32d85530c8e1d2409f8f3f111e0b5441b9175182635cc49c413f854a17fa095c0c10b5e196c55d838f07e60f0c1e385530b5e38cc323866d072e17b46098e23020b03d474a40c18b5e003c1e18f528147196c16f83090692091c2a98c0b059a028c2d78f3f0b2617a408240a38aa6196c90d865b18160b342b580db0181007612e85bb0cb6302c0d682df0b2a21ac095806b00da007405186c11b3a0cec4328861114a0d24182820f093e04fa107c66520de1fec3a381e6825716ec0d68013073a15fc435868105be196c8cf863b041e008c07c812b0aa9079e46a88e5151a2442095c3650692004c1ce85e10422083c16f812b23ae1a6435281e708ba0afc2a241e79bce003c08f8a9903cd09765808db1013106b6537865b1816066416a82cd119603fc0f28f0f16020262042c1e90bb6021430c861b0ac639040d6425b8b6a05cc2db4257805e339a12acc2117de2f846868c06849f119434a90d4848b1844341850c847b24cc5b8423b8c5630ea11bcc3512aa04044c5423583be02b2117c04f063d082e12381a19592293438c8c9c824b04941cc8148824b19843f890010d5624140928b148293091c33087f120021aac4828b2b05822c22092c10105e231ac6c34103981208f412b8f0e81e703cc10d82271e5903ce4e28f4281b703cc43240b3842a32ca04dcb4d0b69025e86c81e2812b417c17840678cb232e2032c7b1068a13f45ea84c118b60664645812300ca32a45298c1b01fa060c0a28a1509b23fac7ea406580ce01945a1406798b6322c3d8849f1952294c7e587930f4e296c50a814523f50196882875b0e461fac35e88cb19162f5429d86d518b60d841af812308ba3ccc60e40638686040a030c4fd0d7a453419a8cac80bf020c71c405781fa015a003cfd10ef21edc5c040038006018c03388cd024a1fc43d28007115500960f280fe801b091c007866480170794018400380060032003c4df1141000e001800700c6019c030800b115e21d40db80db08e6228a005c06300ce002c59a87151fd2136c455400380062082006c8c91c1e22ca005c00710e5000e46480071c1e000c0bf806300ca002c466887310ce0ca432988a0801722cc466850b1141000e04d823700be350c030806700ca3afc001800b1da62ff41bb400b80ce017c030823700163b5c001851b004a3b52005c23700c2019c02f80031a86026c0d08e9f001601840338065099a3afa005c06100ce00340058095012e15c42c88eb91162082a04dc003046e017c6a1806700c2019475f80b50166052202fc003013602d4059843906ce017c117409b800608dc04d878d07e638941618a3d01d634941fa422f846e1e34001822f0d8a38941f9422f80c208dc0328ec70a363b0c00180251d79026e00186632262338c02fc2350a36000c11b806300c23aa47558ea5004b1abc11d88b70a0e22ba001c24f1d0a08dc00183310489000e25a815b046e093c32285850006347402180248007102c04d805f00ce01840328e011d7e350c121824102b2000c87286e51da63b5c7cd822e849f146c1f9806700c208dc08f8ed4848b018403283171d7508be1178ed4847721b4451834b10b508de4598083111a4124031806700ca230445585d70c0908d68988577147908be35788cc800f001c464822989863ff2003c8b311923ff425e8a99107e08a44268ffd097a22542628879113a0c6435d864500c20194457851b0c6e142c2b088870ec6205c427867510ba0d2419e8e5106fe27d440e8101000e3ba2114cffd097a131424f806300ce08d411490b7112508a618c86bb1ffa131425e82290f5a1d14427822f067a2a6403182371136346c56e42379ffa127c0318067216d08d611487a70f26212c423884908e62012117c2290f4e1e4c42b8b1910a508a60318067160a2d2c44941ff848e07fa10cc35f1cd1078e0f18ad0842b4474145420580460b9c8c04203863a299402e41e7848e3f642e5906e83bb0f8c6c041bf837e2b420edc6891fde1ce416c82f1132607944fc41d9896a05fa0e0cefd1d961db491a410f9aaa355c353410b83ca07a452e408d83d2166c1ab408589e207a42ed82ee80e7104c230403d8b32048a007c073001e091c01e83e1010a) (q (ReplayFast.packedGroup 6 0x19241fd80272022059c0b58d4d1b1203ac430403b876a191c32284d104be035406c80d10f4202c41f983fb15ee00ec06f82511a322e7c6a040df8c922a64322864700763bf46918c5b04a2037c61b838881631a7432386450d36107471486490c8a191c01d825104c6348c62d86450c8e00ec3248a990162332c61b81e90c2509963228c1c84c734647298e491056350212fc4d10586191c311861f0c8a02dc00282498b4e092212ec6471b4a3d540fa42578c8e191421542498c8a17e41d68e60842333142f58ccc841312f403340078a12001a100c2d9040107f627980de80eb1af412b807483ef0d1c39340b98d961a0c33d80b915c5079e00687f11532497a0e1cc03006106d651884e5149906b65979268834f091c00780be831b16a435589ea820730240818d691d91057e32e8013013645da016c02d095e499a015c277005503d62ec896881cb400433f86ab19ad03062f1813c8173091c0d640a38cfa202a04cc0990fe2003440982df067e1a042f18edd06720d2411680b9014603042708a9921f22e0a051cedd05be0ce404c87f1001a1a042f180a3173902e604c80b90d020b7c5ce83391dba1fc400685e30147028c2d68c5a8147154c32d80a281730b7c19c822d1dba0d2404c87f1001a204c34080b9153203065478ecd18ba1acc6b686030c161d9462740b996e63b346698d6d18bd026619f82df0bc6026400c81f1017222d419c82890102057a05cc22d013207c400983f301721a0407a85f91d9a03045b98be118ae06d461e40c1951e49940c6409981ca47d40608ce10a960b7c932851f0d0203d40ad8339045a02645b98a99034e190c54786ca834f2a44571811b154903d6932833f0d02178c0d38a8f031a43e427080f4834f2f8462b8ca5239225120c6ca9901eb1f7c36540e581720b7c19f80e4818302e416f833f0182039600687ef1ede18f493280e501ea039434383511882175c04f8be281eb147c3658b212472293a072cbdd18b230ac61c84e7013d0306060865917c2315c65292650bae29ac36540c18172147c3d282df0182190c07a8be118ae19ec0728c3c81eb0cfc34085e324ca2a3c36584e121f22a62072c5d70e75030632386810c7611b45488aa915c615445528f7b0236051461940b98f4a0b7c34085e3173a009405c8aaf152216b46798aa3097e30ec5718e03188502e601285530cb60cfc16f86810bc6191c32180b903e2069c54d8a8f17c2315c4b0803f0cf647243658945132e2a6205cc68105be2e742a9865b0a3e40042f186470746405454d80f903be468416f80250d022e742a9865b0bc63b7419c822d013216b4051ccf301820bdc072409997c2315c08d8c3c803b196c3238553002a1a0416f863b0146094405c81c30cb600540518251032a026449d80b9001e1a04323855305be18ec00e839d01ea094423682df001a1fec3a387f1220e1fbc3bd847901f23f24494834106920bdc0f3848118ba30ec4c38c2c81eb005405182510172196c3b086810c8e154c16f863b08f203d416f867304920d8c8c540b98732005432d886b03be028c128819500de091c05c818d02fd02e605c8931035902e612890768147005434086470aa6196c16f863b014602e48fa811581e61b5a05cc0150cb6028c43581df00de091c0ca81150172063483b81f6831b19740c641f791c606b205cc115002a01bc051886b03be091c05c817f175d04561cc80a3814607dc27d865b002a1a04323855305be18ec0fe83411eee04520fec06f004a003c12381fd004a28c20fec0bf11e107de012865b002a1a04323855305be18ec0e1c1fd002502e683b81ac8147196c00a8025001e0b7c00687f10d02191c2a9863b08da02e200ec65d003a028a0cac313181502e654c9107090228c2012c65b0aa60054007806f004a1db416f86810c8e18ec236800d0fe2441c123811501f23b741a480b91b72359c2888c3b017e256205cc1f7090202e449b40f383de070a05cc0bf18590096108809907450056007806f001a1fc4800865d01721aac01280f3032a0054104876d04ba1394518425d81e606543b68a4c84130654037800d0fe2400405c86ab01e61db400a910704122e9c51840b9832a03cc3b689f7017201bc104c65d004902e603780f3032a00541048b1b001a1fc480082f101fa2a64281876d0bc2191c05c8345008223ac1898dd08413005458d800d0fe24004037910705d6186c24041bd93ee176459e419580de00343f89001032a004c0ef86ab161d0656037800d0fe2400400981df0d56005404c910716362c8c799812281e70054037800d0fe24004079801303be0312079c015013231e400687f100de005407987fb0e8e352480081bd0412065458d89b503ca28c40178b6110763172017c4fb005e02aa0cac015037a2c6c0de801518860824037800d0fe240043fc87310f4a441461681951875082600a8943037b091c03780bf001a1fc4883901912b103ce00a806f001a1fc480080c58d5626ba056c2470281005604c80ad10d607bc037800d0fe240040ef86ab0fee44ac12388691716005406282b9045602c2062c0c5209e3eec00840c59c8615ac0de40ad8732003c037800d0fe2400443581df0d563c74350872e81330e4c0628099015a03041c7806f01e61a0416f81fd173903ce00687f12002077c18986ab13e2) (ReplayFast.packedGroup 6 0x63c019900d07010296068815680b7016c5b8407b80b6006c0b98b7080b72b2400d8e0f00b632ac33c8c9500f6067c2ca803102a22fec1c68a990ed2328a03dc01b1c1e0c5c02d812300f6001400d80a5192a32ac33c8559002a146c633811f1c5e129c7a884bd0cce2a6461d8557041e29347c7814e814b146c634407b8036383c65585950412019c54c8c3b18ce047c24f86532085017661f803080b7006c7078c9d0036016c416812280b7005402d8a4d0eda2fec02e85d71945017600a805b149a1db464a8bfb088a13b465586430372319a02dc05b195609441b48015047a00c40f2877302fe2cb202dce0f003500860f282bd0c8624f4369401f82fe2c9a00dcca31956007c654801500361db400981df068e00343f78f6f0fe2147c8008ac917f61aac2eb82eb165a0b5c91c801d1941007e654800d0fe21f0c1238ca320b2327200dcac9149a005400d81e500f5006e6548ca3246e00343f78f6f0fe2147c800801505d61aac16b8b2d0682298c6548247003a068200bc34121e9005600b8ca91c1e005200bcac9001a006c4ac80170fe1006e010800d048e1fc400d823f03be46c447a8a950bb6062a00dc015003612dc45689e08037016c01082e1003e156400a84b70036082a02dcb2d004200343f88ac9200205ec35540219592256464e83990042005411f81f103de22b422a4021873208fc0ef800d0fe2444480082eb0c2a18f452680c717f5006e4f08021003604241218205116a0e340d8401792ce30ea00ac017192a2cb400a8b7112b206dc65582b318cd009e16f8d3f04863ab487085e323ea0cfc3408659019a0c2c02d90d506aa2e7200bc027149a00545b88c9512b206dc14880171952047c633805d0246129c29787bf0e8e24cc1b8405d85222b246558679144e20b464e4027992a005c654865919560b7c01383491d5a438418b830a804f00545b88959036e0dbc3b78f6f0cea319a00bccab002a256464a800d0ff21cc42778b71036e33dc6334015802a32540548ac9002e009c654800d0fe217dc02e80a5145206b202ecac9002e009c654805d195502a605486bd1592005c0138ca919561a0419e88c300b902a65648017004e32a400687f1200232ac325823f03be0bac0a482d7067a34ac034c1cf1602231202eca4d1282327202cc00501c5005e11c80b1015201a402c80170a0a0fe402e40b1804e32a4655864b048e358465140a9804e01bc6544069804e32a402c802f047e077c655864b048e049202cc0151929005e6518027195232ac00a800d0fde3dbc33c9187192a2b24650801d193a01648e38178802b009c654800d0fde3dbc6558523047201a40549187002e328400a8c9c80d3148c08f80271952091c655835d02c60a8411c806904a2148c00687f90e621fc46a4864b15922cb44ac88a918ce0a4416c8607166e0d3c25491a908d614b40b480cb16160caa054c523023d01a62918027195232ac08f8163069201a452d8d2b21c219cc84440698a46009c65480a900d2091454c80a511f901a605480b1014a01a2058cae30bb2279a054c027195232ac05480b1149227cc3eb89768163148c0138ca9001a1fe439887f11a9232ac123894112ba2ca44aa8c63048a0b643038b370952429c0b48259065502a64f381ff158902960138ca91956192c123812503be01b61cc823e80d3009c654823b12b101760138ca9048e2ca416c8236804f2b2408e8e0f192a009c6338b2d20c604044ac40358c4a3c22013c60d1875005e33c8ca3052205e2002c005093e005c34e86930c8a19248798c36800b191c3228027000a00d40f68e58806b467c002c01707b6009c0028e1b1cb2005c01b8ddd044600c2013c017079e1f9c013869300da005c34e81370a86189a013c06d002e0f34013801700da035c1ee8517002e001434e86470d3e1a6c721805d051600d4054813700d2377469e80a51b6d02a634d80050d3e0a2c34e86470d26373c0878d331b5a02960c485fa80db029403683cf002d0296349869d0a7e047c72b406d8d3a1a4c32286490a8a131a034c017026e04c46af40278c8a191c6b840178c8a03fc00b86470c8a009c03680a51a0201a468c91990b750296113821b1bf219243e2406d80da1a6c002869f0c8e005c01381f512ea006c6f480690fe63882036c06d039e01144fd406d802e191407f8027804e01b467e821b1b8501b61108db2804f00146838dc9042e37a200bc0050c8e1a7c322869b004e16d42d38d851a32388403680171bc20a0c110897e802f0014323869f0d36073400b406d8c8e09440fa80051c4237841298e0c807706640858030804f01b401d85891a3200c411080271bc101b601d80050b12388201dc027000a00ec68386451b92089407f403b807600c4111802719f900ee113803a80d3001410f821d1a0d005e4ba81f4800b001434e869b002e22fc2fe401785560016002801700da007c0348daf1b1900ee32280fe800b0f140024027808a0ada002c3b50d3a1a7c349869b000a003c1238e311cb20f3c09a812f1b7a34640ee8206800b0014323864507520922002c03b004e001416380b706c21a7c349816c800b191c311861f0c8a45b40e582cf04ae00142d34027876a191c32280a50152035406c80d1059209740f98dd919fa368c694802707e609942008dd4804f34a43d786db2146)))) (q (q (ReplayFast.packedGroup 6 0x75460b80e1182101d6019801303be091c0378b371a9e1fc4800864b0cf20634350831e804b0424012405b848e00cc0238013009e077c0378b3700a600cc023801303be091c027806f166e01d422f84570bc60d1c0308da7072613f46a787f1001e027c16f8ba300b634fc07e8273031101d60278033068e0e4c0128074813f239c8b14075801e13f41238d4f0fe21e9488385470a0a043c7668d930029014e1a382471a9e1a1c4f58a3505be027c00a404f809e011e019838f0066059c3b6806f002a0e642f083fb09fa091c6a787f1220e192c33c8523006203ac0298341019a02ac078804724ce08bc5b0404785be091c6a787fb0e8e1fdc895807502ee208c2ec85150a2638fc15e8871069a011c11540f185be0d0400a876d073206d404f8a408157048c01881e5015503ae09182471a9e1fc488390010062300c055c9071461014e0de80751635013e019806f048e353c88880310c7a004c83b81df166e00540278d991441013e00a9077048e353c888864b0cf218f418f8d99009e1a845738b58809b23bc5718c031215011e023813e806b0e64019c0bd0066258c01a8015001a444405e845b0c7a13a402683370d8d013612387c1086900d605580bd198a00cc0268035017a014c02b80bd12c613cc1574035817a2ce4019804d01e202f41238d4f0fe2400432e863d12c6066407591c91e8a441435e8c0d189603f401a40f1848e353c1a1810d01d702f432e896303320ba45bd40b79a9e16043f8404d806603ac05e865d12c601343158198809b03ac01980bd12c613bc1238d4f0ff61d1c3f8865d0c7a015c6258b3911ba367c0078c7d16f640f438f838d0b7e16ec1898191009a3d2a019c247006202f401980ab1a9e1fc43d280f1016e044452d8145002a32c43548056822302dc01980ab048e02f40378b391a9e1fc46a49001166e01044a840b7806200cc05580f1048e353c3f89001017a05fc05b40f1848e353c3f89001017a018457380b7821a2b646018a5c815702f466640338cba00e40198015068e17946d3800d0fe2352480080bd0cba2b646668041021a02dc16f80570d7e05dc7e88505093e12c47428541024603c40554033a07a00348888015017a18f4019410d817a2ce2028c051064903ae05e8cb08137026c49a40c981fa062204cc243013102f6075806e815705640ad8083068e1794712821501790216272801480ef140425b88d9021a064a03ac4e5048900ae3458569019200541a2812501060444015807503921354269857480570d14064812501061a343178e43049a40f4345868f0222060c0988381069205cc0998c8101fa018454c8681005638b466580ab04aa45d4042807682230d1406481250106018487490550222390c18983d88223415487480750272135418c802b02210496347868d0d0236d4663818481931a3c1a280c90d1615a2064c27701920612055cb1d20062aba03ac437061d018603086d517aa006c1d040618daa13f42f180ab0eda0334030807501020c4c1014079894601e208bc643201d043e123835c81330e6c52a4057824a009c625809918fa015c09180531962129c56c8643021e04746668c25025e0054658847309c61c3c08b81e0825f324c49141179962138c32983df0b7e16340a984410122248a087ccb118fa0cfc16f8ccb001a0054271809f1999026663e80570246014c56c903d181a32c4222864304f20052029cc7d067e0b7c34080990bca014c6658ccd001a005404f84e907a6258a04cc015181a015c1f283f31c1e12dc6658247001e16ec7ae405798fa0e34606805707a2332c00687f10f4a333458f801480af0e34606903d18fa330c02b8ad9199a084432181171c1e32c202bccc3207a332c00687f10fde147c7b780e11999009e092810f004e015c6288551105a316c123800d0c9a1fdc766857880af47d416f8681173a03cc1c78e2301f20262013c125021e048c013805718a215447078c5b1d9a04ba02bc5e323ea0cfc340802518b6014c02b4027824a043c09a8b610246178c16f86811532310c09b83af173a16b462e8cf3185a1db408f8027094e194c4a18349137904de6218c5b001a00943f78c5d1d9a3dbc7d58014826b048c087811d18b600946288ecd0aa204be3888c2c822b178c19f82df02290496662810f18a904560f78243248634ac106410f8212042e1c983ae821347d416f8681022a2e7207fc1df02e103ae00687f1048e051c01840178a06020c00b868101520cfc19981d9017902a62f284fb0151038e247883881bf15fc2c3807a819f27b40808a3080af178c2a985ad1c0a033c49f40418d5644140ef8056800b001402040d9800a15b206bc0050b0903560028432819b001411940cb800a3e3a063c0050c5902de0028e50816300145ba40a9800a38ea052c0050d4d01ee002863a80bf243c8c3890880b72b2c88d40598bfa10bc7fb4043a4ce1b2a019cd991819006e00286bd0686179402c805f1f1e020c7428043198e07e46da40158036005402d86b7002a006c03d805b00660d1435d80a9035e047418a8701014a02c45fd40a5868a1aec0d78dbf195a2dcc05240b1992a01ec0918cab187618dc63340a9815215c400d807b00b616dc70b40a98036016c70b8595023a02a46518c9d15922cb439980308153006c2d68ca080670c5435d8ffd068a) (q (ReplayFast.packedGroup 6 0x34c35e84fd0cbe37ac10c4029870e0294068827b0051059e07e8b3b1b1d03c600481e90331014e07880530a0e016a04fc4e309ce027a091c4470245058e221812281f7194c07d41158a0607da079c0f30229055e2508156800713ac001415f834611420abc4eb0ab90556189881a803f154c32d801e82a713643d6872d0e8a205c481414f8c8604da0a4c01509d2026a0a3c589172d050605681eb016104fe8008d49008100260048cca80cb002403241378012076a076c00901d9030e00480c28097002402541358012334a099c009139904c60049094825f002473e4127801216e2092c0091d8904860049232823f002471441118012071a087c0091905043600483ac821300244db40f5801248f2078c00923b503ae0048efc81cb00247d940e18012232a066c009191503260048b24817f002463a40bd80122afa05cc00915f502de0048b76816700245c240b18012288a056c009153d02ae0048bee8147002460e409f8012301a04dc00912d9024e0048a78811f002466c40878012280203ac009197901be0048b8880db002466f40698012308202fc009168d016e0048c8e80a70024660405180122c42027c009168501360048918809300244d640478012290a021c009138100d60048c5a805f0024019802f1df900ce0048eca805b00240e892151995009e00481c0804b0024537401f8d020b7c03d401d81920bc2009ce430a3a02ca007c4fb019900362888014801300cc00e80150066004c43581df004e00241cc800d0fe240040df91110c7a063405140098026002423d8027017a015c0bf40098012007c6f3802712b600343f89001002600cc123800f004a41ba00fc01308f602f402b802c8013002411c801f1bce00343f890010026009c019824700da077c0df80b7004b0e6401a401f802a00343f78f6f004e00c4012801f005a00343f89001222218f402685d9014606fc0f28ad0805b004c004803305be34ac19e806910d50096325800d0fde3dbc009847b004e00cc12380bd00da003c69c81df021e14845cd805700be242a009c033003a009400980091a5636141ac80330626023c0168ba500fd00b632e809b047d0096016800f004900b600687f1004e2a64597863d008600cc3658a8f073a01bc8008b1b11321aac0ef801d001200b40194025806200cc0138009001a1fc4009806f048e02fc5979001153200942f0890d0d56300c0ef88f106860e74750801d005b057c6708313024203a2012c63d19da1b2a009c167004e00241b48033048e0054009802d046a0092009c009004e00cc0bf8d2b06b21db484d8269002500b600a8167001a1fc4883800906d2009c019824700de00940ef80130eda02aa012c06f001a1fc480081bf0d562d1458d84af001a1fbc7b787f10f4a441c7e590b11f561c4c354401f91de23cc47491e111d9002632e802700661afc00f8009004a00b402d8244805b178c00981df001a1fc431e80e5017213840588900804b178c32e86bf001a1fc480091110c7a1db400a801303be009404980a3037d00966f381e68013007c00687f1200219740138033033200b45bf80090bae2be45ac81270eda00945b0402d803e00343f89001004e00cc004802d0eda00d600981df031900b60198027003e002432e8199001a1fec3a387f11a924004012804f005a20ec0938c5c805b00cc013801f0012021a012c033004e007c004865d033211ec0238051053a411459940098cba066435f800d0fde3dbc05e802500ae0b7c23d8009006a00b4023cbcd12dd00b600687ef1ede091c0168a7b023e0d72016c62b005a259201ac5d701ae167460f8c05005b478400a4009867e336c00a800902ed007e32e80270062011c00f8199104600d40169267219601240de817f01ea23c2024c00d0ff61d1c1238d2d00923f9c2e08a68806b007c01a9076803f19740cc8033048e011c013843500a6004c0ef8b37003e2eba029c027006a2a62023c027001a1fc48008033006218f42e58053008e1b2c02dc3991531014e2e5800d0fe218f400981df23a602e2013c033004e0e3c019801d075d011e30a867b14da488483240278066004c0ef80270cba307c0cc8015188a379c27380ac804f091c33c864b008e009c02990770809014e019838f006600540138047048e353c3f8910702460e64483824724ce28a421a404f80b601ba013c047048e353c3f890010066178c013802f0026077c0298681019a06ac2708075009e10d203ac247151e10d2029c033004e00bc00981df008e091c6a787f1200219e40c6801303be01bc4988140804f011c013806f00a61a1c03a8051053a33a45914051848e353c3f88d4920023d1416c896900a2245a03ac03300de011c1238d4f0ff61d1c3f88d492002016c03a8033010f021c4f54053806601bc0238027048e353c3fd87470fe23524800864b0cf20c7c029805b09ea01d4587808787322c6a03ac12710762d8202dc90d024e250a029c64b0cf2091c18f8d4f0fe2352431e8ea312d2245c48686071aba01247f3847d0b8a0c8a013c033008e091c6a787ef1ede1fc428f8679017a009401380531d4625a4070896480a700cc05e802700de011c34381a72126254a027c65d010e05540cc40478066091c05e80470026077c027805b024601bc59b8075004e009402982471a9e1fbc7b787f10a3e) (ReplayFast.packedGroup 6 0x1d454c80350c82009c33c86dd0e4603340258d148007066402780350006026c33f80271179000e027867f001e2a6400180350c82009c34487390e8a006c02081988037003c00d8009009e2a6401381990266284200dc027006a1904001804f001e2a643b6867f03321a2439c803e801f000c00d8033033200d42f0800f009e02140668005220a1d6c391846f00f2120a00dc003033213ec01986bd006a002400d809b005a013c06a813322e2023a016c01b029203340cc846f000a2d9200dc00903321af4002801b068a00b40128133009e023c11881c5159a075a001c03100ae00cc01a80a309e21904013806d0cf21a2439c805900c201d400180cc80b3066401a803301363d1400e804e80af066401a80a309e21904013806d0cf21a2439c8033004a079460182f1009e012c002817e806706640198131006a0524013845280ab0d2c33c86890e721d141bc403380da06640598679006a1904013800b009e03b402a80a309e21b74801872300e200ca02ac04f0eba0174012402f809e00740034027805e023c2ec86870ba600d40668025004e01d404d8055009e039402b80b30332012c68a80ff0129015e04785d9003a009202ac027005e01d4066803500aa0662017c08f0bb203340128027005e026c003804f002a02cc01a846f0d0e052c036851102a501560989062807f070c0124033806a033461b8f7280470d1403e401389fe34242f280a51b4e199c00980c713c1004e2f284ff014a199c33485ad0b62038c009813d0285004e2d885ad01c616b42f285b10026050a00fc317063a222c34b8695062e019c1048e171c1e19647dd801f15ee0ebc057843d1576008c20e803f074e28cc7e181191ab6154c03d80f900aa408c19c8b0080471ffc86a83a0803f0164230401d8046196c1ac8a5b04a2047400e82df0626065c00f4023862604741ac8d2b04a20074045401fa1be0c2a003c01f01d603d4004863f000e0524363819902f60fba00fc19900ae00d400f800703fa026a00fc035000e00cc04d8131016601b40448edd028a03cc19f91f7011e001c0a4839d0046348483f80dd01f2005400f819d026a17e4086878f0f32194476d8eed0d623dbc38d819b069a17bc0ba81b3020902260368007026200d40a480cd069211bc32984870f1e3dbc006c00d1fe9015e003805680e300541fd80fd09fa139c047802701120f9474c88d90912060c038846d028a101c5a884dc8113028c0478027006a03f427886411bce403c05183e509fa3fa40d492710a0a051469a816503061a643dd8e3680af023c024c55908f6015c04d8149016601b4321867b009e24bc1cc80330d11008602480ad00a203c4508400b800e2b9c059800b006a0074010819880170664044800b0039022600e8089011a04ba044c015011a022404cc4e7014502361cc806a8113022432181988113005433e808901fa236c0cc4089802a14041a08183028a023c0518089097101ae0358083800e05fa035c06b01060234036406b8d02036403540918bba18fc0f58141166202f2046c0150146002404786790c7e00741a084e707ca023430b81eb20ea3f84175822d0c360b5c5e3408d817a023c1f284e70012153c31f834101f6445c16b87a90e16046c116809c81071a54003802c80430b7c1a0801509ca19f40138021006101ae0038038803b0094003c08f010600242ea806b0692005400380610c7e0334036801d1662028a035c015011202441a08d27000e01840358015028a1b040418009045a023c2a78099011a1f643968f7b0145024616f8d3f045a09040418009000e0184035801501d604240478159028a1b0431f84b90122139401a40918a9e18fc67a83df01461174048408988e60332035c00700d61224742800709fa060407e8088811b046c05140898106005408f8199014600d4273845280d718e400380610d820d0419c824309fa01ac0408f77040901ae27e818702263eba003c01501060024047854f00d6049404f80070c7e028c1f282df239a0ce2035ce85000f01d40418009000e01ac036867909c618fc8f8406b800e138c0a2806d0112023a003c007002f324c051400785be056c035806d0146035c35f8359002e00d42718a2d000d02261f284db222e02fa041c0150332190c047867b0eda009c05183e509ce1b74396806d222e0332032c04f01da02cc3ae8198803b1db404183470a0600c40cc80f100ca1dc4800801c80cb00c43b680f10332020c2f280b31a4a03f417887590df2019404482b91426365a044c5e5010601943b68009068e03841b683491dba0b7c0ad8159011e0ccc7de8241072207b2032c347048608547ff916e805301942da85a7005202a408685f91cc500a62d3813500120014088802880cb002408f8031026a001404681988053153401286d10331006600285d3001e004604d804f0af60332002c167000a08a4025400581fa1af427e8e39068a37ac030818301421514069815f00521a34877840d19e2004400c808908ba11641538e43000a1f52014c0fd0d7a13f41a28e3900520c5403280a181fa13f41a2818301a238e43be8169098201841a284fd0d7a390c050802906ea15a2050d0ef0b4202841f583ff0b8e023a0b4c0d10a6e352a068c4fd068a060c0d28e390d7a197c23180d107061d9c06c84170daa225a068ce3908c6))) (q (ReplayFast.packedGroup 6 0x5e3368002802b131400140118cb2000a007c657000500362d680028017172400140098b86000a003c3170005001625e80028003000c18c8031000600040b9800b1ffa127c004811d1c2e165400b8011000e048c0b1800f000a44141768b1b168a183c0064005800600147fe849f00121d643a9875b0e0a3dbc3cd87231a2a314462e8b1b0caa142c40186750932098424e829f069e039c095400f8006000400b800904522a647fe849f00361d6c3918c2d0032120a003c00302e6047400a8e170cb200040038005001e3ff424f800901de38ac09480e90175006e0018001001604748828b228033000c0058ffd093e186c5db401180060474004822915323ff424f8c430022078a00bc003023a00241148a99001e3ff424f80171886025c4a540178006047400789530012003c005890d20c6250a000c001000600241148a99001e3ff424f80190036257c4a186530a16410a000c00b0202000c11480091886001c00b85e31c2e0d0c002800f00161aec00c801b1132142c08e801d018a077c060831d07fa00046c2821300c610640a6400183be2c5c0008b97042e3d5421d8e78803b000c3a98f6f0cea0d240aa4017802e000c0048229001e002c7fe849f023a007408080190036257c062865308de142c8548752803b000c00482291532003c005885f24ce284200bc00b00120794067800f11e1001e002825b002d0016001800f001600246818e190b2a00c400282291532310c4af817d1961001600180051c321654681801d0012148c54c80310016001c0b08c7c800f000c0059063012a0474003401d8006002400280311a06002c7fe849f185a317462581e91f620092002c0031c321654681857300120014007800b0062006400d850b003a312c0f4851b23463c5200ec003003200240028a9900163ff424f810108de258c38e89688037003c005800918ba04044b740198012002c4a98101185900560018229000611840398411177e1054234800f0cb2385c7c8818f1a12006c5af807f002a159c3e4807b104a006407c815c802b01fc007800911a621040ae86710029006e001800f08c210447c8818f1a12385c32c841508d202d412590171cd600660078009002a15ac2b38103017605bc4784015801e0024469884110c207ec0b7810311e100463ad8723090611bc639400f8006004400a800f00120e842b58e16802f385c0014015801e004400a8009002e02041d140178006003c0088015068a1aec1c38009002e0064137926f0e7d00660078011002a002403183a0802f04740014015801e002400883a100060d1435d8387001e340c0e583b08023000c35d834507020e1c15380110452035c0e582cf22da2bf401181071479004600186bb0056032a007c1730005002e005800f15b20f2c001400f80122ab4001800f04522b42007caeb157a14840ab400b800605cc0018319001608a40048a991ffa127c55e8aad08de1c74571400d8a160b8a005c0030b2a00f470c8ade801318340014007806207a459c40038012066400580070006023c006876d009100360cc8643001a0052004c015000e000c004839902410036066806d014611cc0064009801202640cc8009019a003c288806c801f19f408b8fe9011e1f6c051400d8a2200a2004c00f000f0024008801700da0054003801b00d6006427381410162014400680ac803301b400a80190016001c00d806b01d6005c33c80090c7e443474780c30dee024a00cc007003601ac0758015002e01b400880090156008402380c9017a139c0488a10800f066400380eb002a006400e4007868e002c0038199002a01b400880090c7e023c2a7802d09ce02ac01380510ca611cc2888200805b000c28080eb002e01b4004863f00aa013a013c017002201a41a580508043016c1a580c8803b002c003810f0292002431f80210136007402f910d01910046008801a8043002431f800b16ce0134037813b017100460cc80110042009c08a806c804f01ac0058065004e000c03b8008804f01ac00580b905b201bc0018b67071a002405b87770a16009c04385dd03d60bac3ac87530df21e6c6be8562804f000c1c6800b0eee01ac05c806f16ce04fc012c79d103e0052010c06b009d003635587531ede0b641a58da90086194c006401d8d121d143638fe103761ee200dc011005e0064036809b002a299c0664019805e002c0764017801602ca008c0390017005400b8005019a002c0cc8061003201b4288801080330074005c0250042006c33e8017000a002c0a4865b032a0064090814f0159006600580170cb606540a4867d000a06643218137019a005c0368511003100860018bd5002d006e27385df0cfa005c005865b032a00140a78198802f002c32d8017003a065200bc01700363e1c08f8313005a009c236801500a6027c0148020805b0054029851b1c5d009e189801b0016031c00a80530a3642b40138f1480533e2c047402781e200c200dc01700060e4c2308127002a0c4c029851b1e99005e001839900060e340f685bb06260054029851b1ead002e005810b0005003e1cc8002801701b400581490b4e066400480310ed2023a005c679005204d42d385b500160664004800300ea00c40a88016801700242a6803b03ea04440cc8de30abe39d43e581490e72020c355804e800701b4001800b001e) (q (ReplayFast.packedGroup 3 0x2400180150016007c006836b00060054005801f00120034000800f027100060018005002a2bdc00091a3172d003e0048003002a002c00f831d0606037c00289848017000c00a8009000600148ca803700450026001801500123dc400f400980060014008812d01d2002416f8019061a0c2c6bc8c9a8013000c0968015002200241858633003a029c43240098006005400d88648007000c00883c50015000e00980db075e00c400780090d32005c010831d028e01141d281f50006468a009c0010755000e0098002803f007c0014023849e000a000c00109a100860e98002803b03dc001401b80022ff200cd1af0005) (ReplayFast.packedGroup 0 0x70062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38075 : (runProg 6 (evenMask 217) (s38075,get4 s38075 0) p38075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u97 := (R u99 (R u98 (R u65 Z1689 65) 98) 99)
  have u34 := (R u98 Z1712 98)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z5245,Z924,Z924⟩,⟨Z1928,Z5732,Z1928,Z1928⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6456 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4503 u56 56) u120 120),Z290,Z290⟩,⟨Z1123,(R Z5353 u90 90),Z1123,Z1123⟩,⟨(R Z2157 u34 34),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6884,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4948 u90 90) u117 117),Z459,Z459⟩,⟨(R u91 Z1378 91),(R Z5524 u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2393 126),Z5978,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3424,(R (R Z7449 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z700 u80 80),(R Z5071 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1655 u80 80),(R Z5648 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u99 Z2645 99),Z6226,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4111 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z5265 u56 56) u120 120),Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5752 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6526,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2243,Z2243⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R Z4999 u56 56) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1461,(R Z5552 u107 107),Z1461,Z1461⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6032,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5669 u56 56) u120 120),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2676,Z6292,Z2676,Z2676⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4244 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1051,Z1051⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6600,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2286 76),(R Z5852 u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3318,Z6978,Z3318,Z3318⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5017 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 Z1536 126),(R (R Z5583 u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2502 u80 80),Z6094,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3528,(R Z7696 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z811,(R (R Z5163 u84 84) u107 107),Z811,Z811⟩,⟨(R u99 (R u98 Z1845 98) 99),(R Z5692 u127 127),(R u99 (R u98 Z1845 98) 99),(R u99 (R u98 Z1845 98) 99)⟩,⟨Z2723,(R Z6348 u80 80),Z2723,Z2723⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4405 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z5302 u127 127),Z1095,Z1095⟩,⟨(R Z2077 u120 120),(R (R Z5789 u107 107) u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6710,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4921 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5411 u90 90) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2348,Z5874,Z2348,Z2348⟩,⟨Z3357,(R Z7070 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z649 u109 109),(R Z5041 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u91 Z1585 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2584 u34 34),Z6160,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3591,Z7843,Z3591,Z3591⟩⟩,⟨⟨Z866,(R Z5196 u90 90),Z866,Z866⟩,⟨Z1873,Z5715,Z1873,Z1873⟩,⟨(R u126 Z2815 126),Z6394,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u27 27),Z5251,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1950 u34 34),(R Z5737 u127 127),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2938 57),Z6480,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z296,(R Z4524 u109 109),Z296,Z296⟩,⟨Z1127,(R (R Z5359 u90 90) u117 117),Z1127,Z1127⟩,⟨(R Z2162 u34 34),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6888,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4974,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1389 91),(R Z5534 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,Z5988,Z2404,Z2404⟩,⟨Z3430,(R Z7502 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5652 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2649 99),Z6238,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R Z5269 u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1993 7),(R Z5756 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6548 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4637 u56 56) u109 109) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5377 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2248,Z2248⟩,⟨Z3228,Z6929,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z576 76),Z5005,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1471 u30 30),(R Z5560 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,Z6046,Z2463,Z2463⟩,⟨Z3498,(R Z7595 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5144 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1797 99),(R (R Z5676 u107 107) u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2686,(R Z6304 u80 80),Z2686,Z2686⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5286 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2052,(R Z5775 u117 117),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6666,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4723 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1222,Z1222⟩,⟨Z2297,(R (R Z5859 u117 117) u127 127),Z2297,Z2297⟩,⟨Z3324,(R Z6982 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z606,(R (R Z5021 u107 107) u109 109),Z606,Z606⟩,⟨Z1553,(R Z5589 u107 107),Z1553,Z1553⟩,⟨(R Z2506 u80 80),Z6108,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3545,(R Z7738 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1849 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2738,Z6358,Z2738,Z2738⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4412 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R Z2081 u120 120),(R (R Z5794 u107 107) u109 109),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3115,(R Z6796 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z415 65),Z4930,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1296,Z1296⟩,⟨(R u62 Z2358 62),Z5910,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z7115,Z3375,Z3375⟩⟩,⟨⟨Z653,(R (R (R Z5051 u56 56) u117 117) u120 120),Z653,Z653⟩,⟨Z1606,(R Z5623 u107 107),Z1606,Z1606⟩,⟨(R u98 Z2592 98),Z6172,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3610⟩,⟨⟨Z879,(R Z5201 u90 90),Z879,Z879⟩,⟨Z1888,(R Z5719 u107 107),Z1888,Z1888⟩,⟨Z2825,Z6406,Z2825,Z2825⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z961 91),Z5256,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u98 Z1961 98),(R (R Z5744 u56 56) u120 120),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u57 Z2942 57),Z6492,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4548,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5363 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z2177 98),(R Z5817 u109 109),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3199 126),Z6892,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4981,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1393 91),Z5540,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2413,Z6012,Z2413,Z2413⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1751 98),Z5656,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u99 Z2658 99),Z6252,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R (R Z5274 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5760 u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),(R Z6562 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4648 u109 109) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,(R (R Z5840 u56 56) u120 120),Z2256,Z2256⟩,⟨(R Z3232 u64 64),(R Z6949 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5009 u56 56) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1487,(R Z5568 u117 117),Z1487,Z1487⟩,⟨(R Z2478 u64 64),Z6060,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,Z7637,Z3505,Z3505⟩⟩,⟨⟨Z762,(R (R Z5149 u84 84) u109 109),Z762,Z762⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z5680 u109 109),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2700,(R Z6316 u80 80),Z2700,Z2700⟩,Z3754⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R (R Z5291 u109 109) u127 127),Z1076,Z1076⟩,⟨(R Z2056 u56 56),(R (R Z5780 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3029 57),Z6680,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4905 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2308,(R (R Z5865 u117 117) u127 127),Z2308,Z2308⟩,⟨Z3331,(R Z6999 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z620,(R (R Z5025 u107 107) u117 117),Z620,Z620⟩,⟨(R Z1574 u27 27),Z5596,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2518 57),Z6120,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7763 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1854 99),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2744,(R Z6364 u28 28),Z2744,Z2744⟩,Z3799⟩⟩,⟨⟨⟨Z247,(R Z4455 u117 117),Z247,Z247⟩,⟨Z1107,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1107,Z1107⟩,⟨(R u57 Z2089 57),(R (R Z5798 u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3120,(R Z6819 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4934 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5511,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2365 62),Z5950,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R Z7178 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z663,(R Z5059 u84 84),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5629 u56 56) u109 109) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6188,Z2613,Z2613⟩,Z3615⟩,⟨⟨Z909,Z5222,Z909,Z909⟩,⟨Z1897,(R (R Z5724 u107 107) u127 127),Z1897,Z1897⟩,⟨Z2842,Z6416,Z2842,Z2842⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5260 u109 109),Z974,Z974⟩,⟨(R u98 Z1968 98),(R Z5748 u117 117),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2946 57),Z6516,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4580 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R Z5367 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2210 u35 35),(R (R Z5822 u109 109) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3203 126),Z6898,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4989,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u76 Z1439 76),(R Z5547 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2425,Z6022,Z2425,Z2425⟩,⟨Z3456,(R Z7568 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1755 98),(R Z5663 u107 107),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2669,Z6276,Z2669,Z2669⟩,Z3715⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4208,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1046,(R Z5278 u107 107),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4683 u56 56) u120 120),Z334,Z334⟩,⟨Z1182,(R (R Z5385 u90 90) u107 107),Z1182,Z1182⟩,⟨Z2282,(R Z5848 u117 117),Z2282,Z2282⟩,⟨(R u126 Z3302 126),Z6965,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5013 u109 109),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1498,(R (R Z5574 u56 56) u120 120),Z1498,Z1498⟩,⟨Z2486,Z6080,Z2486,Z2486⟩,⟨Z3519,Z7685,Z3519,Z3519⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5158 u84 84) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1836,Z5687,Z1836,Z1836⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6336 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4384,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1083,(R Z5297 u127 127),Z1083,Z1083⟩,⟨Z2067,(R (R Z5785 u117 117) u127 127),Z2067,Z2067⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6694,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4913 u84 84) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2318,Z2318⟩,⟨Z3351,Z7032,Z3351,Z3351⟩⟩,⟨⟨Z628,(R (R (R Z5033 u56 56) u109 109) u120 120),Z628,Z628⟩,⟨(R u91 Z1580 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2560,Z6136,Z2560,Z2560⟩,⟨Z3568,(R Z7768 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5188 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1859 98),Z5711,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u62 Z2781 62),Z6382,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3808⟩⟩,⟨⟨⟨Z270,(R Z4483 u109 109),Z270,Z270⟩,⟨Z1115,(R Z5338 u90 90),Z1115,Z1115⟩,⟨(R (R (R Z2131 u97 97) u107 107) u109 109),(R Z5802 u107 107),(R (R (R Z2131 u97 97) u107 107) u109 109),(R (R (R Z2131 u97 97) u107 107) u109 109)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4943 u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),(R (R Z5518 u56 56) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2386 126),Z5968,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3390,(R (R Z7297 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z678 u30 30),(R Z5066 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1643,(R Z5639 u117 117),Z1643,Z1643⟩,⟨(R Z2634 u35 35),Z6212,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3620⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5233,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u97 97) u109 109) u117 117),(R (R Z5728 u109 109) u117 117),(R (R (R Z1923 u97 97) u109 109) u117 117),(R (R (R Z1923 u97 97) u109 109) u117 117)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6442,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z5246 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1940,(R Z5734 u117 117),Z1940,Z1940⟩,⟨(R u57 Z2933 57),Z6460,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z293,(R (R Z4504 u56 56) u120 120),Z293,Z293⟩,⟨Z1124,(R (R Z5354 u90 90) u107 107),Z1124,Z1124⟩,⟨Z2159,(R (R Z5810 u107 107) u127 127),Z2159,Z2159⟩,⟨(R u62 Z3181 62),Z6885,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z461 u12 12),Z4968,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1381 91),Z5525,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u126 Z2394 126),Z5980,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R (R Z7450 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5072 u84 84) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1656 u80 80),(R (R Z5649 u117 117) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2646,Z6228,Z2646,Z2646⟩,Z3689⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),(R (R Z4112 u56 56) u120 120),(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z983,Z5266,Z983,Z983⟩,⟨(R u7 Z1986 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6528,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4619 u107 107) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5373 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2244,Z2244⟩,⟨(R u126 Z3208 126),(R Z6922 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z5002,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1464,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1464,Z1464⟩,⟨Z2454,Z6036,Z2454,Z2454⟩,⟨Z3472,(R Z7592 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),(R Z5138 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5670,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2680,(R Z6294 u80 80),Z2680,Z2680⟩,Z3733⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4248,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1054,(R Z5283 u107 107),Z1054,Z1054⟩,⟨Z2035,(R (R Z5771 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6656,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5390 u90 90) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2287 76),(R (R Z5854 u56 56) u120 120),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3319,Z6979,Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5018 u56 56) u120 120),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1541 126),(R (R Z5584 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2503 u80 80),Z6095,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3530,Z7728,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 (R u98 Z1846 98) 99),(R Z5694 u117 117),(R u99 (R u98 Z1846 98) 99),(R u99 (R u98 Z1846 98) 99)⟩,⟨Z2729,Z6350,Z2729,Z2729⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5304 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2078,(R (R Z5790 u107 107) u109 109),Z2078,Z2078⟩,⟨(R (R Z3094 u28 28) u64 64),Z6712,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4926,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2351 62),Z5878,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,(R (R Z7072 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5044 u56 56) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u91 Z1590 91),(R Z5618 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2585 u34 34),Z6162,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3595,Z7852,Z3595,Z3595⟩⟩,⟨⟨Z873,(R Z5197 u90 90),Z873,Z873⟩,⟨Z1876,(R Z5716 u127 127),Z1876,Z1876⟩,⟨(R u126 Z2816 126),Z6395,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),Z5252,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u98 Z1951 98),(R Z5739 u117 117),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z297,Z4528,Z297,Z297⟩,⟨Z1128,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1128,Z1128⟩,⟨(R u98 Z2164 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u126 Z3195 126),Z6889,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z473,(R Z4975 u117 117),Z473,Z473⟩,⟨(R u91 Z1390 91),Z5535,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z5992 u28 28),Z2407,Z2407⟩,⟨Z3441,Z7508,Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R Z5086 u84 84) u90 90),Z705,Z705⟩,⟨(R u1 Z1678 1),Z5653,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2651 99),Z6240,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4136 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z996 u28 28),Z5270,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1997 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z6552 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2250,Z2250⟩,⟨Z3229,Z6931,Z3229,Z3229⟩⟩,⟨⟨(R u76 Z580 76),Z5006,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1472 u30 30),(R (R Z5562 u109 109) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2472,Z6048,Z2472,Z2472⟩,⟨Z3500,(R Z7596 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107),(R (R (R Z5677 u56 56) u107 107) u120 120),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u107 107)⟩,⟨(R Z2691 u56 56),(R Z6308 u80 80),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5288 u109 109) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2053 u56 56),(R (R Z5776 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),Z6668,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4724 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R (R Z5395 u90 90) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2299,(R (R Z5860 u56 56) u120 120),Z2299,Z2299⟩,⟨Z3325,Z6988,Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z5022 u107 107),Z609,Z609⟩,⟨Z1557,Z5591,Z1557,Z1557⟩,⟨Z2507,(R Z6112 u80 80),Z2507,Z2507⟩,⟨Z3546,(R Z7757 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1850 99),(R Z5703 u117 117),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2740,Z6359,Z2740,Z2740⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5308 u117 117),Z1104,Z1104⟩,⟨(R Z2082 u120 120),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3117,Z6802,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z418 65),Z4931,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2360 62),Z5918,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,(R Z7132 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z5053 u117 117) u127 127),Z654,Z654⟩,⟨Z1614,(R (R Z5624 u107 107) u127 127),Z1614,Z1614⟩,⟨(R u98 Z2602 98),(R Z6176 u80 80),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3611⟩,⟨⟨Z882,(R (R Z5204 u90 90) u117 117),Z882,Z882⟩,⟨Z1893,(R (R Z5721 u107 107) u117 117),Z1893,Z1893⟩,⟨Z2836,Z6408,Z2836,Z2836⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5257 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u98 Z1962 98),Z5745,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u57 Z2943 57),(R Z6496 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4555 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z5364 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2180 98),(R (R Z5819 u109 109) u117 117),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z484,(R Z4983 u109 109),Z484,Z484⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5542 u107 107),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2415,Z6014,Z2415,Z2415⟩,⟨Z3447,Z7520,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z714 7),(R Z5113 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1752 98),(R Z5659 u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2661,(R Z6256 u28 28),Z2661,Z2661⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,Z5275,Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R Z5761 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),(R Z6564 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4663 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z5842 u127 127),Z2259,Z2259⟩,⟨(R Z3233 u64 64),Z6955,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z5010,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1495,(R (R Z5569 u56 56) u120 120),Z1495,Z1495⟩,⟨(R Z2480 u64 64),(R Z6062 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3506,Z7639,Z3506,Z3506⟩⟩,⟨⟨Z772,(R Z5150 u84 84),Z772,Z772⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107),(R (R Z5683 u109 109) u117 117),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u107 107)⟩,⟨Z2706,(R Z6328 u80 80),Z2706,Z2706⟩,Z3756⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4375,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R Z5294 u117 117),Z1077,Z1077⟩,⟨Z2057,(R Z5782 u127 127),Z2057,Z2057⟩,⟨(R u57 Z3030 57),Z6682,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4910 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5401 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,(R (R Z5866 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨Z621,(R (R (R Z5026 u56 56) u107 107) u120 120),Z621,Z621⟩,⟨Z1577,(R Z5599 u107 107),Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6124,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7764 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),(R Z5181 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1856 98),(R Z5708 u107 107),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2772,Z6368,Z2772,Z2772⟩,Z3801⟩⟩,⟨⟨⟨Z267,(R (R Z4459 u56 56) u120 120),Z267,Z267⟩,⟨Z1108,(R Z5312 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,(R Z6829 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z427 65),(R Z4936 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1368 91),(R Z5512 u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u62 Z2367 62),Z5956,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z665,(R Z5063 u84 84),Z665,Z665⟩,⟨Z1634,(R (R Z5631 u109 109) u127 127),Z1634,Z1634⟩,⟨Z2620,Z6192,Z2620,Z2620⟩,Z3616⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5227 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u97 97) u109 109),(R Z5725 u109 109),(R (R Z1919 u97 97) u109 109),(R (R Z1919 u97 97) u109 109)⟩,⟨(R Z2848 u56 56),Z6428,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,Z5261,Z976,Z976⟩,⟨(R u98 Z1969 98),(R (R Z5749 u117 117) u127 127),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2947 57),Z6518,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4587 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R (R Z5824 u109 109) u117 117),Z2212,Z2212⟩,⟨(R u126 Z3204 126),Z6899,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4991,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1447,(R (R Z5548 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6024,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R Z5128 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1756 98),(R Z5664 u109 109),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2670,Z6280,Z2670,Z2670⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4221 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5279 u107 107),Z1047,Z1047⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2964 121),Z6588,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4684 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1187,Z1187⟩,⟨(R u76 Z2283 76),(R (R Z5849 u117 117) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3303 126),(R Z6972 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5014,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1499,(R (R Z5578 u56 56) u120 120),Z1499,Z1499⟩,⟨Z2491,Z6084,Z2491,Z2491⟩,⟨Z3521,(R Z7691 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5159 u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1837,(R Z5689 u117 117),Z1837,Z1837⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6340 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4387 u107 107),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1088,(R Z5299 u117 117),Z1088,Z1088⟩,⟨Z2069,(R (R Z5786 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6695,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4914 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),(R Z5406 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2319,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2319,Z2319⟩,⟨Z3352,Z7052,Z3352,Z3352⟩⟩,⟨⟨Z631,(R (R Z5035 u109 109) u127 127),Z631,Z631⟩,⟨Z1581,(R Z5607 u127 127),Z1581,Z1581⟩,⟨Z2567,Z6148,Z2567,Z2567⟩,⟨Z3569,Z7834,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1860 98),Z5712,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 Z2789 62),Z6384,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3818⟩⟩,⟨⟨⟨Z287,(R Z4484 u109 109),Z287,Z287⟩,⟨Z1118,(R (R Z5348 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2136,(R (R Z5803 u107 107) u117 117),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4944 u90 90) u109 109),Z436,Z436⟩,⟨(R u91 Z1374 91),Z5519,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2388 126),(R Z5972 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,(R Z7322 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z683,(R Z5068 u84 84),Z683,Z683⟩,⟨Z1650,(R (R Z5640 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2637 u35 35),Z6216,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3656⟩,⟨⟨(R Z915 u90 90),(R Z5239 u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1924,Z1924⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6444,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5248,Z940,Z940⟩,⟨(R Z1945 u34 34),(R (R Z5735 u56 56) u120 120),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u57 Z2935 57),Z6472,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z294,Z4516,Z294,Z294⟩,⟨Z1125,(R (R Z5355 u90 90) u109 109),Z1125,Z1125⟩,⟨(R Z2160 u34 34),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u62 Z3182 62),(R Z6886 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4971 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u91 Z1384 91),(R Z5528 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1657 u80 80),(R (R Z5650 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u99 Z2647 99),Z6232,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3690⟩⟩,⟨⟨⟨Z35,(R Z4121 u84 84),Z35,Z35⟩,⟨Z986,(R Z5267 u127 127),Z986,Z986⟩,⟨(R u7 Z1987 7),(R Z5754 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6532,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4624 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5374 u90 90) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R (R Z5833 u109 109) u117 117),Z2245,Z2245⟩,⟨(R u126 Z3209 126),Z6923,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5003 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1469 u30 30),(R Z5557 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3475,(R Z7593 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5140 u84 84) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5672 u107 107) u109 109),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2681,(R Z6296 u80 80),Z2681,Z2681⟩,Z3735⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4260 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1060,(R (R Z5284 u107 107) u127 127),Z1060,Z1060⟩,⟨Z2041,Z5772,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6660,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R (R Z5391 u90 90) u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2288 76),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3320,Z6980,Z3320,Z3320⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2504 u80 80),Z6100,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3531,Z7729,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5165 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u98 Z1847 98) 99),(R (R Z5695 u56 56) u120 120),(R u99 (R u98 Z1847 98) 99),(R u99 (R u98 Z1847 98) 99)⟩,⟨Z2732,Z6352,Z2732,Z2732⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u30 30),Z5305,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2079 u120 120),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6713,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4927,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1279 121),(R (R Z5413 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),Z5886,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,Z7084,Z3372,Z3372⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5048 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1591 91),(R (R Z5621 u107 107) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2586 u34 34),Z6164,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3596⟩,⟨⟨Z875,(R (R Z5199 u90 90) u107 107),Z875,Z875⟩,⟨Z1879,(R (R Z5717 u107 107) u109 109),Z1879,Z1879⟩,⟨(R u126 Z2818 126),Z6400,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z5254 u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1954,(R (R Z5740 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z6486,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,(R (R Z4543 u56 56) u120 120),Z298,Z298⟩,⟨Z1129,(R Z5361 u90 90),Z1129,Z1129⟩,⟨(R u98 Z2167 98),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u126 Z3197 126),Z6890,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4976 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1391 91),(R Z5538 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,Z5996,Z2409,Z2409⟩,⟨Z3443,Z7510,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5107 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1749 98),(R Z5654 u107 107),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u99 Z2655 99),Z6244,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨(R u71 Z2007 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z6556 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R (R Z5837 u109 109) u127 127),Z2253,Z2253⟩,⟨Z3230,(R Z6934 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u76 Z581 76),Z5007,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1475,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1475,Z1475⟩,⟨(R Z2475 u64 64),Z6052,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,Z7628,Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R Z5146 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),(R Z5678 u107 107),(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨Z2694,(R (R Z6310 u28 28) u80 80),Z2694,Z2694⟩,Z3741⟩⟩,⟨⟨⟨Z141,(R (R Z4283 u90 90) u109 109),Z141,Z141⟩,⟨(R Z1074 u117 117),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2054 u56 56),(R Z5778 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),Z6669,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5396 u90 90) u109 109) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2304,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2304,Z2304⟩,⟨Z3326,Z6990,Z3326,Z3326⟩⟩,⟨⟨Z615,(R Z5023 u107 107),Z615,Z615⟩,⟨Z1562,(R Z5594 u117 117),Z1562,Z1562⟩,⟨(R u57 Z2509 57),Z6114,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R Z7760 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5174 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1851 99),(R (R Z5704 u117 117) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2741,Z6360,Z2741,Z2741⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R (R Z5309 u117 117) u127 127),Z1105,Z1105⟩,⟨Z2083,(R Z5796 u107 107),Z2083,Z2083⟩,⟨Z3118,(R Z6808 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z421 65),Z4932,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5417 u90 90) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),Z5930,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩,⟨⟨Z656,(R (R Z5054 u56 56) u120 120),Z656,Z656⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5625 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z6180,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3613⟩,⟨⟨Z887,(R (R (R Z5205 u56 56) u90 90) u120 120),Z887,Z887⟩,⟨Z1894,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1894,Z1894⟩,⟨Z2837,(R Z6410 u28 28),Z2837,Z2837⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,Z5258,Z971,Z971⟩,⟨(R u98 Z1963 98),(R Z5746 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u57 Z2944 57),Z6500,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4559 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z5365 u90 90) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2185,Z2185⟩,⟨(R u126 Z3201 126),Z6896,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4987 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1427 91),(R Z5543 u109 109),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2417,Z6016,Z2417,Z2417⟩,⟨Z3451,(R Z7528 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5114 u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1753 98),(R (R Z5660 u56 56) u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2666,Z6260,Z2666,Z2666⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R Z5276 u127 127),Z1041,Z1041⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5762 u109 109),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4664 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2279,(R (R Z5844 u56 56) u120 120),Z2279,Z2279⟩,⟨(R Z3234 u64 64),Z6957,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z5011 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1496,(R Z5571 u127 127),Z1496,Z1496⟩,⟨Z2481,(R Z6064 u28 28),Z2481,Z2481⟩,⟨Z3509,Z7641,Z3509,Z3509⟩⟩,⟨⟨Z773,(R (R (R Z5154 u56 56) u84 84) u120 120),Z773,Z773⟩,⟨Z1818,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6332 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3758⟩⟩,⟨⟨⟨Z164,Z4376,Z164,Z164⟩,⟨Z1079,(R (R Z5295 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2058,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2058,Z2058⟩,⟨(R u57 Z3032 57),Z6688,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4911 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5402 u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2313,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2313,Z2313⟩,⟨Z3337,Z7024,Z3337,Z3337⟩⟩,⟨⟨Z623,(R Z5030 u109 109),Z623,Z623⟩,⟨(R Z1578 u27 27),Z5601,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u121 Z2542 121),(R Z6130 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,(R Z7765 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1857 98),(R Z5709 u109 109),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 Z2777 62),Z6378,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3803⟩⟩,⟨⟨⟨Z268,(R Z4467 u127 127),Z268,Z268⟩,⟨Z1113,(R (R Z5336 u90 90) u117 117),Z1113,Z1113⟩,⟨(R u57 Z2097 57),(R Z5800 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3123,Z6835,Z3123,Z3123⟩⟩,⟨⟨(R u65 Z428 65),(R Z4941 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),(R Z5513 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2368 62),Z5960,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,(R Z7254 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5064 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨Z2626,(R Z6196 u28 28),Z2626,Z2626⟩,Z3618⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5231 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5726 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R Z2849 u56 56),Z6432,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4091 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z977,Z5262,Z977,Z977⟩,⟨Z1974,(R (R Z5750 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2948 57),Z6520,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4591 u107 107) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2214 u35 35),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u126 Z3205 126),Z6900,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4994 u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1458,Z5549,Z1458,Z1458⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6028,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3469,Z7584,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5129 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1757 98),Z5665,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2674,Z6284,Z2674,Z2674⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4224 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5280 u107 107),Z1049,Z1049⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5766 u109 109),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6592,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4699 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1193,Z1193⟩,⟨(R u76 Z2284 76),(R (R Z5850 u56 56) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3306 126),Z6973,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5015,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1530 126),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2497,Z6086,Z2497,Z2497⟩,⟨Z3522,(R Z7693 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z782,(R (R (R Z5161 u84 84) u107 107) u117 117),Z782,Z782⟩,⟨Z1838,(R (R Z5690 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2720,(R Z6342 u80 80),Z2720,Z2720⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4391 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1089,(R (R Z5300 u56 56) u120 120),Z1089,Z1089⟩,⟨Z2071,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2071,Z2071⟩,⟨Z3071,Z6700,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4915 u84 84),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5407 u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2320,(R (R Z5871 u117 117) u127 127),Z2320,Z2320⟩,⟨Z3353,Z7056,Z3353,Z3353⟩⟩,⟨⟨Z646,Z5036,Z646,Z646⟩,⟨Z1582,(R Z5609 u109 109),Z1582,Z1582⟩,⟨(R Z2581 u34 34),Z6152,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3570,Z7838,Z3570,Z3570⟩⟩,⟨⟨Z859,(R (R (R Z5190 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨Z1863,(R Z5713 u117 117),Z1863,Z1863⟩,⟨(R u62 Z2790 62),Z6386,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3823⟩⟩,⟨⟨⟨Z288,(R Z4500 u117 117),Z288,Z288⟩,⟨Z1119,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1119,Z1119⟩,⟨Z2143,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z440,(R Z4945 u90 90),Z440,Z440⟩,⟨(R u91 Z1375 91),(R Z5520 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2390 126),Z5974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,(R Z7359 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z695,(R (R Z5069 u84 84) u117 117),Z695,Z695⟩,⟨(R Z1653 u80 80),(R (R Z5644 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u99 Z2642 99),Z6220,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3663⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5243 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1926,(R Z5730 u109 109),Z1926,Z1926⟩,⟨(R (R Z2874 u117 117) u120 120),Z6448,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z941 u27 27),(R Z5249 u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1949 u34 34),Z5736,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2936 57),Z6476,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z295,(R Z4523 u109 109),Z295,Z295⟩,⟨Z1126,(R Z5356 u90 90),Z1126,Z1126⟩,⟨(R Z2161 u34 34),(R (R Z5812 u107 107) u117 117),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u62 Z3191 62),Z6887,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4972,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u91 Z1388 91),(R (R Z5529 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2402,Z5986,Z2402,Z2402⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩,⟨⟨Z703,(R (R Z5081 u84 84) u90 90),Z703,Z703⟩,⟨(R Z1658 u80 80),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2648,(R Z6236 u80 80),Z2648,Z2648⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5268 u107 107),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5755 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6536 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4636 u109 109) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5375 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2247,Z2247⟩,⟨(R u126 Z3210 126),Z6926,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5004 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1470 u30 30),(R Z5559 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,(R Z6044 u80 80),Z2461,Z2461⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),(R Z5141 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5673 u107 107),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2682,(R Z6300 u80 80),Z2682,Z2682⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5285 u109 109),Z1070,Z1070⟩,⟨Z2048,(R Z5773 u127 127),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6664,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4720 u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1210,Z1210⟩,⟨(R Z2289 u107 107),(R Z5858 u117 117),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3322,Z6981,Z3322,Z3322⟩⟩,⟨⟨Z603,(R Z5020 u127 127),Z603,Z603⟩,⟨(R u126 Z1546 126),(R Z5586 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2505 u80 80),Z6104,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3534,(R Z7737 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u98 Z1848 98) 99),(R (R Z5699 u56 56) u120 120),(R u99 (R u98 Z1848 98) 99),(R u99 (R u98 Z1848 98) 99)⟩,⟨Z2735,Z6356,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4411 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5306 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2080 u120 120),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3114,(R Z6788 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z402 1),(R Z4929 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2356 62),Z5898,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,(R Z7097 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z652,(R Z5050 u127 127),Z652,Z652⟩,⟨(R Z1603 u127 127),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u98 Z2589 98),Z6168,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3609⟩,⟨⟨Z877,(R (R Z5200 u90 90) u109 109),Z877,Z877⟩,⟨Z1885,(R Z5718 u107 107),Z1885,Z1885⟩,⟨(R (R Z2821 u117 117) u120 120),Z6404,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R (R Z5255 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u98 Z1957 98),(R Z5742 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2941 57),Z6488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4544 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z5362 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z2171 98),(R (R Z5816 u107 107) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u126 Z3198 126),(R Z6891 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4978 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1392 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6008,Z2411,Z2411⟩,⟨Z3445,(R Z7512 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5111 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1750 98),(R Z5655 u109 109),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u99 Z2656 99),Z6248,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,(R Z5273 u117 117),Z1027,Z1027⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5759 u107 107),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2958 121),(R Z6560 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4647 u109 109) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5380 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z5839 u117 117),Z2254,Z2254⟩,⟨Z3231,(R (R Z6936 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z582 76),(R Z5008 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1484,(R (R Z5565 u109 109) u127 127),Z1484,Z1484⟩,⟨(R Z2477 u64 64),Z6056,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3503,(R Z7633 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z761,(R (R Z5148 u84 84) u107 107),Z761,Z761⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107),(R (R Z5679 u107 107) u127 127),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u107 107)⟩,⟨Z2695,(R (R Z6312 u28 28) u80 80),Z2695,Z2695⟩,Z3742⟩⟩,⟨⟨⟨Z160,(R (R (R Z4303 u56 56) u90 90) u120 120),Z160,Z160⟩,⟨(R Z1075 u117 117),(R Z5290 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2055 u56 56),(R Z5779 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z6672,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4904 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5399 u90 90) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2306,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2306,Z2306⟩,⟨Z3328,(R Z6998 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z618,(R Z5024 u107 107),Z618,Z618⟩,⟨Z1569,(R (R Z5595 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u57 Z2512 57),Z6116,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R Z7761 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1853 99),(R (R Z5705 u56 56) u120 120),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2743,(R Z6362 u28 28),Z2743,Z2743⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4453 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,(R (R Z5310 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u57 Z2086 57),(R Z5797 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3119,Z6814,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),(R Z4933 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z5510,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2364 62),Z5942,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7163,Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R (R Z5055 u56 56) u120 120) u127 127),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5628 u109 109) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6184,Z2608,Z2608⟩,Z3614⟩,⟨⟨Z897,(R Z5206 u90 90),Z897,Z897⟩,⟨Z1895,(R Z5723 u107 107),Z1895,Z1895⟩,⟨Z2839,(R Z6412 u28 28),Z2839,Z2839⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5259 u107 107),Z973,Z973⟩,⟨Z1966,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1966,Z1966⟩,⟨(R u57 Z2945 57),Z6512,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4560 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5366 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z5821 u109 109),Z2196,Z2196⟩,⟨(R u126 Z3202 126),Z6897,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R (R Z4988 u56 56) u120 120),Z493,Z493⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5544,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2423,Z6020,Z2423,Z2423⟩,⟨Z3454,(R Z7529 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1754 98),(R Z5662 u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2668,Z6272,Z2668,Z2668⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4184 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5277 u107 107) u109 109),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R Z5763 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6580,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4671 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1177,(R (R Z5384 u90 90) u107 107),Z1177,Z1177⟩,⟨(R u76 Z2281 76),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3235 u64 64),(R Z6961 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z592 76),(R Z5012 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1497,(R Z5573 u117 117),Z1497,Z1497⟩,⟨Z2485,Z6068,Z2485,Z2485⟩,⟨Z3512,(R Z7650 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z774,(R (R Z5156 u84 84) u127 127),Z774,Z774⟩,⟨Z1835,(R (R Z5686 u109 109) u127 127),Z1835,Z1835⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6334 u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4383,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨Z2061,(R Z5784 u117 117),Z2061,Z2061⟩,⟨(R u121 Z3046 121),Z6690,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4912 u84 84) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5404 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2316,(R Z5868 u127 127),Z2316,Z2316⟩,⟨Z3341,Z7026,Z3341,Z3341⟩⟩,⟨⟨Z625,(R (R Z5032 u109 109) u117 117),Z625,Z625⟩,⟨(R Z1579 u27 27),(R Z5604 u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2548 121),(R Z6132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z7766 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1858 98),Z5710,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u62 Z2780 62),Z6380,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3806⟩⟩,⟨⟨⟨Z269,Z4472,Z269,Z269⟩,⟨Z1114,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R (R Z5801 u107 107) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,(R Z6842 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z430 65),(R Z4942 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R Z5517 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2370,Z5964,Z2370,Z2370⟩,⟨Z3388,(R Z7295 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5065 u84 84) u109 109),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1641,Z5636,Z1641,Z1641⟩,⟨Z2631,Z6200,Z2631,Z2631⟩,Z3619⟩,⟨⟨(R Z913 u84 84),(R (R Z5232 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1922 u97 97) u109 109) u117 117),(R Z5727 u109 109),(R (R (R Z1922 u97 97) u109 109) u117 117),(R (R (R Z1922 u97 97) u109 109) u117 117)⟩,⟨(R Z2850 u56 56),Z6440,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R Z5264 u117 117),Z980,Z980⟩,⟨Z1977,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6524,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4596 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5371 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z5827 u109 109) u127 127),Z2242,Z2242⟩,⟨(R u126 Z3206 126),Z6911,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4998 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1459,(R (R Z5551 u107 107) u109 109),Z1459,Z1459⟩,⟨(R (R Z2451 u109 109) u127 127),Z6030,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3470,(R Z7588 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R Z5131 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1758 98),(R Z5668 u117 117),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2675,Z6288,Z2675,Z2675⟩,Z3719⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4243 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1050,(R (R Z5281 u107 107) u117 117),Z1050,Z1050⟩,⟨(R u71 Z2023 71),(R (R Z5767 u109 109) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6596,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4700 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5388 u90 90) u107 107),Z1203,Z1203⟩,⟨Z2285,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2285,Z2285⟩,⟨(R (R Z3315 u120 120) u127 127),Z6976,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z596 76),Z5016,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1535 126),(R Z5582 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2501,Z6092,Z2501,Z2501⟩,⟨Z3524,(R Z7695 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1839 u34 34) u35 35),Z5691,(R (R Z1839 u34 34) u35 35),(R (R Z1839 u34 34) u35 35)⟩,⟨Z2722,(R Z6344 u80 80),Z2722,Z2722⟩,Z3764⟩⟩,⟨⟨⟨Z194,(R Z4392 u109 109),Z194,Z194⟩,⟨Z1092,Z5301,Z1092,Z1092⟩,⟨Z2074,(R Z5788 u127 127),Z2074,Z2074⟩,⟨(R Z3092 u64 64),Z6708,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2321,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2321,Z2321⟩,⟨Z3355,(R Z7058 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5039 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u91 Z1584 91),(R Z5613 u117 117),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2582,Z6154,Z2582,Z2582⟩,⟨Z3589,Z7840,Z3589,Z3589⟩⟩,⟨⟨Z864,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z864,Z864⟩,⟨Z1871,(R (R Z5714 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 Z2792 62),Z6392,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3824⟩⟩,⟨⟨⟨Z289,(R (R Z4501 u56 56) u120 120),Z289,Z289⟩,⟨Z1121,(R Z5352 u90 90),Z1121,Z1121⟩,⟨Z2149,(R (R Z5806 u107 107) u127 127),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6879,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z446,(R Z4946 u90 90),Z446,Z446⟩,⟨(R u91 Z1376 91),Z5522,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2391 126),Z5976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R (R Z7413 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z699 u80 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1654,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1654,Z1654⟩,⟨Z2643,Z6224,Z2643,Z2643⟩,Z3675⟩,⟨⟨Z917,(R (R Z5244 u56 56) u120 120),Z917,Z917⟩,⟨Z1927,(R (R Z5731 u109 109) u127 127),Z1927,Z1927⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6452,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38075 ok38075)
