import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s40568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 7010555471708161441828) (lf 90117)) (node (lf 12953329821) (lf 1106006) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 737332) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1103500666968145956) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 8191327243009885143088) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 900805693421453340) (lf 102815948431523) (lf 102815948431523)) (node (lf 50033081294923) (lf 12885688384) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282128667113555558440) (lf 1103509465611436106) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 1116998268757737512) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 9150611993433217990732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 1105972) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8412634126500250615852) (lf 12685107373) (lf 12685107373)) (node (lf 136354006204616) (lf 1144050653250650208) (lf 136354006204616) (lf 136354006204616)) (node (lf 14093884496544365527102) (lf 720660607338283034) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3309867) (lf 8191327236412815376420) (lf 1204359)) (node (lf 15235080355) (lf 136348502524000) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 105565599039546) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304034852) (lf 1103509463195516966) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 253963) (lf 3490135) (lf 972886383511928902) (lf 253963)) (node (lf 59926403915789) (lf 1035913683047989276) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710733) (lf 954873077937373256) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040878251) (lf 828743704692031500) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295408787) (lf 136348502523915) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 1117009263874179112) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 1035944469373648980) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 6125039689778361270292) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 12483354682) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070832476190) (lf 11543461932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241820749) (lf 1103478675124649996) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 891813891624452122) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 8191210143922015158310) (lf 2483134469)) (node (lf 125355869642914) (lf 774704900767809564) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035937878814244998) (lf 9371900854828492554298) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 134701986119728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 3375461) (lf 891817184522174526) (lf 1695879)) (node (lf 8707709976289488486540) (lf 139648446742556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 1144024264971337800) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676941) (lf 828747003226963980) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563860629) (lf 1144000076319801372) (lf 14563860629) (lf 14563860629)) (node (lf 12819161239) (lf 17046683688) (lf 12819161239) (lf 12819161239)) (node (lf 1098999269854716114) (lf 125351037239382) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303956299961) (lf 972858889278619668) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 109960223178824) (lf 2080595991) (lf 2080595991)) (node (lf 17114325151) (lf 12482723892) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701855) (lf 1103509461987557396) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178765) (lf 828753601639006240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188989886728896516) (lf 3195205) (lf 855785096081817648) (lf 1188989886728896516)) (node (lf 2751782949) (lf 85767678754844) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 109964048269376) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 134706147819630) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715085) (lf 3342703) (lf 1071978764487606340) (lf 10805715085)) (node (lf 12819243183) (lf 5771788328) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 9150539935839179931724) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 50031738724379) (lf 11543085067) (lf 50031738724379) (lf 50031738724379)) (node (lf 32439015923739) (lf 9150422824656682041388) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348821) (lf 786522) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105589) (lf 101165136642070) (lf 2105589) (lf 2105589))) (node (node (lf 8191210140627843104918) (lf 116557292945492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 112156629106740) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332690018337) (lf 1103478676466827296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 936836688792551456) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 8191147092427720228900) (lf 155659)) (node (lf 1335331) (lf 139647037456470) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 786484) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007331) (lf 1103512761596231716) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3260753) (lf 936853188446388286) (lf 112711552868493)) (node (lf 12550791339) (lf 918820091930968092) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 9371972915721065496640) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835915977) (lf 1103503968992739416) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 13422362664) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 139651667968076) (lf 114912858317001) (lf 114912858317001)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 51129237020685) (lf 139647037456436) (lf 51129237020685) (lf 51129237020685)) (node (lf 12684992669) (lf 954857684774584364) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 139653278580836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388927) (lf 7453223280784909303834) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3522861) (lf 828759099599880230) (lf 1335435)) (node (lf 1351717) (lf 15301959780) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 900822186498523194) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099005867797004452) (lf 1103486373719425066) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 647215) (lf 3391835) (lf 936859785516154954) (lf 647215)) (node (lf 11068532859376786243596) (lf 1035913683048022044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132458639373) (lf 8486457146985404858440) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857723248810) (lf 7453151215494289850380) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 14295408773) (lf 837755296490422283) (lf 14295408773) (lf 14295408773)) (node (lf 1387172460461588500) (lf 136347495612456) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 7305631310497920057364) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506572181645) (lf 1144016568994218042) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117051) (lf 125355869110316) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832803997) (lf 1103496267310956556) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 7453340374375221149722) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3162431) (lf 7969885243834116915238) (lf 4630814725)) (node (lf 1368103) (lf 85768349745180) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1026922976333479994) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643239) (lf 1103503966308384816) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7600842271574581133446) (lf 3506533) (lf 7969930293024530235454) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 864785690750451752) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1144024264971386952) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 7453178237092054122508) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416458901) (lf 5771689995) (lf 12416458901) (lf 12416458901)) (node (lf 1107989974287270054) (lf 94563771777068) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1098999269854716052) (lf 139646433230934) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136904835801273) (lf 7674755343157132083220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375596055) (lf 1035937874518523976) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1026926274868150324) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658228184424664121374) (lf 1103478675795738646) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293453) (lf 828755800662294560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106507) (lf 3211591) (lf 936849889374634032) (lf 106507)) (node (lf 7046766631) (lf 7822257242551085383708) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527527676485877828) (lf 112163071557696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870067985174806694) (lf 1103509464806129726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 3424627) (lf 8560226107782356140102) (lf 14027071633)) (node (lf 16040452267) (lf 139646432870440) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1144026463994560588) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 8191120057635816423436) (lf 1007715) (lf 1007715))) (node (node (lf 85232590831888008332066826) (lf 105557411659787) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104749883086422042) (lf 9150449846254446313516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769431) (lf 1144040757645852762) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007277) (lf 891795194289618966) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293663) (lf 1026937269984591883) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 1026937269984591924) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 1103490771094913056) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293463) (lf 7969885240535582031904) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 909828290805055524) (lf 548883)) (node (lf 3422871587) (lf 737291) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 1117018059967332404) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162520101) (lf 134702523793446) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112711552966797) (lf 3391829) (lf 111063023042628) (lf 112711552966797)) (node (lf 26941055131685) (lf 9371864809538799108124) (lf 26941055131685) (lf 26941055131685)) (node (lf 927853687049044106) (lf 918844280918343752) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 1103512766159634536) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466419) (lf 112156629106728) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1035944469373567060) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 675621312529612820) (lf 958549) (lf 958549))) (node (node (lf 10478164982626875768844) (lf 954865384644313146) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356244511) (lf 94564443144236) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 139654620758136) (lf 1810525) (lf 1810525)) (node (lf 1153061708849987774) (lf 6494019610548032061466) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1597603) (lf 3309873) (lf 101166210383910) (lf 1597603)) (node (lf 55528357437477) (lf 1117019160485757030) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736550504854519879) (lf 9150485882748046737466) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 57731273482311) (lf 1103500667370799146) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1302673) (lf 3277151) (lf 999913478834339920) (lf 1302673)) (node (lf 103915460059301) (lf 1026906483659112476) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 109957605933128) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613))) (node (node (lf 152834129715218) (lf 85770967367708) (lf 152834129715218) (lf 152834129715218)) (node (lf 12819308711) (lf 125351037239336) (lf 12819308711) (lf 12819308711)) (node (lf 51132995510293) (lf 9371981933915436531796) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089207) (lf 8191120062033862934548) (lf 2089207) (lf 2089207))) (node (node (lf 8117414157133615939724) (lf 105559156588555) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117039) (lf 136350985551916) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 1103464382010146836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7674737332057157451802) (lf 3514795) (lf 3514795)))) (node (node (node (lf 90169886736517) (lf 3350935) (lf 8191327237512327004198) (lf 90169886736517)) (node (lf 1324114368224616482) (lf 7822194192156302082076) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 57729796874311) (lf 125356808634426) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288199) (lf 134703463465030) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288473613) (lf 3309929) (lf 1044943972181000260) (lf 3288473613)) (node (lf 3154468903) (lf 94564040146984) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 126457259802696) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 6125039685380314759180) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 101165808402580) (lf 126453166161960) (lf 101165808402580) (lf 101165808402580)) (node (lf 1107989973884518550) (lf 1116987273641361452) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232641470535) (lf 15435874390) (lf 52232641470535) (lf 52232641470535)) (node (lf 9187586568371679461560) (lf 7305631311597431685142) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421873) (lf 109956934729780) (lf 106115691421873) (lf 106115691421873)) (node (lf 14966964382) (lf 1103490770423824406) (lf 14966964382) (lf 14966964382)) (node (lf 3244303) (lf 101165807730720) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155211) (lf 3342663) (lf 1071957878195994672) (lf 1155211)) (node (lf 7046832169) (lf 9371783744745506291740) (lf 7046832169) (lf 7046832169)) (node (lf 128107668971721) (lf 1026926274868330560) (lf 128107668971721) (lf 128107668971721)) (node (lf 57731273498665) (lf 134705744511044) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1543675923) (lf 3408249) (lf 8191327260602071187536) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 102261024309288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 1117004865827717196) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 116557292929076) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 900814489246040108) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 1035953265466703968) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941693) (lf 7969885235038023893014) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293649) (lf 1117009264881107028) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 6040502324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 12986944728738332016672) (lf 1103475378200330276) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244315) (lf 8191291205416773091360) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 1044936279626416164) (lf 1138821)) (node (lf 12013838499) (lf 139646433181707) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 17046683700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1103490771497566246) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 127555697705028) (lf 7527046286980775231620)) (node (lf 59926403964965) (lf 116558702215196) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162635) (lf 8486421118188385828936) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960227) (lf 6051198665889813790732) (lf 16040960227) (lf 16040960227))) (node (node (lf 46732801122309) (lf 3539327) (lf 46732801122309) (lf 46732801122309)) (node (lf 1532083) (lf 116554004594728) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 116554675732564) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 7010456383720266088468) (lf 2007253) (lf 2007253))) (node (node (lf 86322065875085) (lf 102263641817146) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705567) (lf 1116987273641639980) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869853) (lf 1103469879031496716) (lf 6241869853) (lf 6241869853)) (node (lf 17249018049) (lf 7453250302382673575962) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 172037) (lf 3473717) (lf 972878685722574886) (lf 172037)) (node (lf 88255274378863047984037892) (lf 16644137080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 112162668904506) (lf 127007486189767) (lf 127007486189767)) (node (lf 56631493189671) (lf 101166881873968) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 3440993) (lf 1044953873154637912) (lf 1433739)) (node (lf 130304007577741) (lf 125354795368476) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 1144024264971305032) (lf 121510062301325) (lf 121510062301325)) (node (lf 1639370194458083372) (lf 7453160222693544607756) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 1237139) (lf 1026906483658555403) (lf 1237139) (lf 1237139)) (node (lf 16577405095) (lf 1117018059967332392) (lf 16577405095) (lf 16577405095)) (node (lf 102762974726248130400518164) (lf 125351037190230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 972878684514615316) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 17114325179) (lf 918836583665713204) (lf 17114325179) (lf 17114325179)) (node (lf 53332690001999) (lf 1103478675661520916) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 8191327230915257237530) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899282949) (lf 3506497) (lf 972878685991010346) (lf 4899282949)) (node (lf 15503515811) (lf 9371720694350722990108) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852101) (lf 139650460008506) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 134704671424600) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 663569) (lf 3244399) (lf 1044949469739221060) (lf 663569)) (node (lf 7449468967) (lf 1116987273641295912) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 954875277229064268) (lf 6375989319) (lf 6375989319)) (node (lf 17114718415) (lf 6493992581253686394892) (lf 17114718415) (lf 17114718415))) (node (node (lf 118759605141654) (lf 136348502523944) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711688377) (lf 837764094462738476) (lf 16711688377) (lf 16711688377)) (node (lf 103367511432038939215151126) (lf 17046683734) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 828753600967917590) (lf 1007675) (lf 1007675))) (node (node (lf 14966579355) (lf 112155958018059) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1117002666804314164) (lf 106115691323553) (lf 106115691323553)) (node (lf 139652943691934) (lf 1103509462390210586) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178773) (lf 972878685319921696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3195211) (lf 7674737344151785357360) (lf 1155085)) (node (lf 10994466657705893576714) (lf 8412580074508629049372) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127557845983430) (lf 1144019866924793920) (lf 127557845983430) (lf 127557845983430)) (node (lf 66527500738633) (lf 1103503967784779846) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 105558888153128) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 13690994764) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 837755303000948874) (lf 9060433972) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 855787295844155546) (lf 7822338316140471222316) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136903762026697) (lf 15435874400) (lf 136903762026697) (lf 136903762026697)) (node (lf 69826438225983) (lf 6051252716781923729434) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829789) (lf 6040502283) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 704564) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 1103486373316771876) (lf 6913024067) (lf 6913024067)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 7305703376888051138596) (lf 155653)) (node (lf 106113677893777) (lf 704523) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 139646433181748) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 1103503965503078436) (lf 15369789603) (lf 15369789603))) (node (node (lf 86321394720901) (lf 3178833) (lf 104465953226814) (lf 86321394720901)) (node (lf 11611234467) (lf 900805693824106524) (lf 11611234467) (lf 11611234467)) (node (lf 99739700883462732043010058) (lf 1116998268757999680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 1103509466014089296) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 918844280247222312) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396576851988690042896) (lf 9371972922318135263308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 8191210129628363997196) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 425995) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 112161729380396) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 126459138850916) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358953199) (lf 7305631313796454940698) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335431) (lf 3391789) (lf 8560262117887677497380) (lf 1335431)) (node (lf 12013887651) (lf 139646433230859) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 7822320309438543102010) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474425509) (lf 1103512761730449446) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385035) (lf 3178841) (lf 999907981276201030) (lf 385035)) (node (lf 11068262641749675245580) (lf 10469687324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 59928820162629) (lf 954873078205808712) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040681643) (lf 7010429357724455305228) (lf 16040681643) (lf 16040681643))) (node (node (lf 117108525670547) (lf 139647037456395) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387172460461703204) (lf 6443155496) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916739) (lf 14227865684) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 828750302298767380) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638221) (lf 12482723851) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 1026915279752134700) (lf 12953575611) (lf 12953575611)) (node (lf 6241820701) (lf 792710508485935116) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 909828290133966874) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 891803990382641190) (lf 4630618117)) (node (lf 1026915284114751620) (lf 837755296490520604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 1026922976333447226) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 108203214755541699262988326) (lf 1103490772168654896) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1433759) (lf 3391845) (lf 936853181466968126) (lf 1433759)) (node (lf 8707709974640019669132) (lf 9372062967922403770396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1026930672914923592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 7010456379322219577356) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416458903) (lf 105557411561483) (lf 12416458903) (lf 12416458903)) (node (lf 16577454247) (lf 864785690750517292) (lf 16577454247) (lf 16577454247)) (node (lf 9003002018649834406036) (lf 126450683084886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956185305) (lf 7674737328758622568468) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228112411) (lf 109960223211592) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588751483038) (lf 1144016568389681204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825364451415) (lf 1103512760522489876) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 7305658338692754096160) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145140367032324) (lf 3227973) (lf 101166881472560) (lf 145140367032324)) (node (lf 57727112241189) (lf 85768349843484) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973352521) (lf 9150485886046581620800) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 134702925643838) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456909) (lf 3482023) (lf 1071984262045827140) (lf 11879456909)) (node (lf 16040468655) (lf 6442876968) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 9371900864724097204300) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7010528436916257636364) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 11543863340) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 9371783753541599313964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 48934106603593) (lf 136347495694426) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105581) (lf 936849887629803542) (lf 2105581) (lf 2105581))) (node (node (lf 1318945) (lf 116554004594699) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 13690830900) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332689952801) (lf 134702523744288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 1044923081460056096) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 8560081973902582349860) (lf 286731)) (node (lf 2617548835) (lf 139646433148939) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 136347495694388) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859779) (lf 1103475378334548006) (lf 1859779) (lf 1859779))) (node (node (lf 95118293049477) (lf 3293521) (lf 972881985465417790) (lf 95118293049477)) (node (lf 12550758563) (lf 918820092333621276) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 136352327729216) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 1103509466550960216) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 1117002666804314152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 9372062994310682837068) (lf 114912724066449) (lf 114912724066449)) (node (lf 1108019663920054450) (lf 8781559983183671934988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10478164982626875818004) (lf 139646432870411) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 864795044787617948) (lf 8412670155297269645356) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825608357357895706) (lf 136354877866086) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140203773386943) (lf 6272640667264605274138) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3178801) (lf 7305703377987562766374) (lf 1597579)) (node (lf 29139809902627) (lf 1144039658738401380) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027664488512367419458) (lf 8412616119798322495546) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1099008066820260004) (lf 134701583466538) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961593105864873607178) (lf 3440987) (lf 972888582535184458) (lf 9961593105864873607178)) (node (lf 97318390292645) (lf 10469720092) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857723052202) (lf 7674512144379207122956) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 117108525670533) (lf 900805696441352220) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819308723) (lf 139646433148968) (lf 12819308723) (lf 12819308723)) (node (lf 46734814781461) (lf 9150611997831264501844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 8191075026037589147668) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 1144016568389681163) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575599) (lf 9150611975841031946284) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1103503963892465676) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 891797393312874522) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3244351) (lf 8560181054193896308774) (lf 10000375941)) (node (lf 56628003282983) (lf 10469310492) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 12482986042) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726957799) (lf 1103509463866605616) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187857) (lf 3539301) (lf 936857579513495620) (lf 1187857)) (node (lf 3288719399) (lf 918828887084204072) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 8486529204579442917448) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493358686254) (lf 8191048000041778364428) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14563942549) (lf 9060433960) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974287270038) (lf 94564040212524) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232775721031) (lf 1035953265466703958) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812360920) (lf 7969930269934786052116) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 12885426228) (lf 175926223028256) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 134702523662358) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326221) (lf 7305676353091263610912) (lf 3326221) (lf 3326221)))) (node (node (node (lf 221195) (lf 3227975) (lf 972878686393663536) (lf 221195)) (node (lf 3288670245) (lf 837755299040804892) (lf 3288670245) (lf 3288670245)) (node (lf 119311039013063) (lf 8412670166292385923136) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908841) (lf 134703462531140) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3506547) (lf 8191327255104513048646) (lf 14027202705)) (node (lf 12819226791) (lf 864793387331960872) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 112156629221452) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 8781415867995595816972) (lf 1007699) (lf 1007699))) (node (node (lf 85232590957989897410068490) (lf 109960223064116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 9371810775139363586092) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526426882121) (lf 16643981402) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007261) (lf 936831191234412566) (lf 2007261) (lf 2007261))) (node (node (lf 35736342732817) (lf 1035944471588290644) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545776) (lf 14227767348) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 1103500666699710496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 936849888569327652) (lf 548899)) (node (lf 6644097059) (lf 1138778) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 1144039658134208564) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930430971973) (lf 101166210834470) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 6346382602072256233604) (lf 3424597) (lf 114361557975108) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 954848888681562140) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 918844281186779208) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 5534689831825006821388) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 1026932871938015272) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 14227783764) (lf 114912791199888) (lf 114912791199888)) (node (lf 958517) (lf 8191029990041315360788) (lf 958517) (lf 958517))) (node (node (lf 88521223397525) (lf 954865381221548043) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956091) (lf 1026915279752052780) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321755) (lf 666609718516678668) (lf 6510321755) (lf 6510321755)) (node (lf 1148553160883421374) (lf 828755800259641370) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 29139809902597) (lf 1144040758250029158) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736550504854511682) (lf 7822338323837052616762) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61029942616135) (lf 1103503965905731626) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 3318163) (lf 1044949475108126800) (lf 1433745)) (node (lf 95119232770189) (lf 10469769244) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1026930672914841672) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 8781316788803793485836) (lf 7315693645) (lf 7315693645))) (node (node (lf 1252047977422446610) (lf 85767678558219) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819308695) (lf 786472) (lf 12819308695) (lf 12819308695)) (node (lf 102762974726248130400632900) (lf 136353669906516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023655) (lf 101165002424340) (lf 2023655) (lf 2023655))) (node (node (lf 8117414155484147122316) (lf 105559559241739) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200686117023) (lf 139649520484396) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 1103469879568367636) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 7969903251635556663322) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3375425) (lf 7305703380186586021930) (lf 1237127)) (node (lf 1324114368627277863) (lf 774704903854850076) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 5436416071) (lf 9371972912422530613306) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 108864000188486) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3342697) (lf 1044946171204288580) (lf 5435957261)) (node (lf 4228243499) (lf 94564442800168) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 9150620998433449492552) (lf 5302214727) (lf 5302214727)) (node (lf 17114718439) (lf 7010483400919983849484) (lf 17114718439) (lf 17114718439))) (node (node (lf 118757994446996) (lf 1105960) (lf 118757994446996) (lf 118757994446996)) (node (lf 1581241) (lf 1144008871808237612) (lf 1581241) (lf 1581241)) (node (lf 47834326425623) (lf 1117019159478976598) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854496202495295672) (lf 8191075027137100775446) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966595743) (lf 1144024265575612488) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421857) (lf 1026930672914726964) (lf 106115691421857) (lf 106115691421857)) (node (lf 17047478430) (lf 1103500666028621846) (lf 17047478430) (lf 17047478430)) (node (lf 3260687) (lf 891813892027105312) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1269899) (lf 3408201) (lf 7305766433879904206896) (lf 1269899)) (node (lf 10920940892388331929636) (lf 7527136358968959959068) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044953874766045382) (lf 1035933474257289280) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500755017) (lf 134706147213380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3424633) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 1450033) (lf 12482723880) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1144026463994593356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 101164465553420) (lf 679987) (lf 679987))) (node (node (lf 6862900449933387776138) (lf 116553870114827) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 900814489514475564) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769417) (lf 15301640288) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 8191246163922941165590) (lf 1810621) (lf 1810621))) (node (node (lf 10625612834976808796176) (lf 1144030862645379156) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 6443155508) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 12986944727638820388896) (lf 1103478676735262756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277083) (lf 8191327234213792120864) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8560145024297365651492) (lf 1204357)) (node (lf 15235063971) (lf 125351037239307) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 1144050653250650164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1103496269055787046) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 253969) (lf 3359063) (lf 130854232637508) (lf 253969)) (node (lf 26941055082509) (lf 9150539909450900865052) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 112163608428616) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960203) (lf 6124985642184786214924) (lf 16040960203) (lf 16040960203))) (node (node (lf 10182836931262867980292) (lf 9060024331) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466531) (lf 116554675683368) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 14227816532) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 693635711039127572) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 102260621656075) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935505438) (lf 1144008871808516140) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321749) (lf 1103472078054785036) (lf 6510321749) (lf 6510321749)) (node (lf 141304291852480) (lf 7674611231267590848538) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 303109) (lf 3506485) (lf 999900283486847014) (lf 303109)) (node (lf 125905692565667) (lf 17046757502) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 9371864826031473524794) (lf 127007486173379) (lf 127007486173379)) (node (lf 65428391780423) (lf 134702523875376) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1695883) (lf 3490145) (lf 1071975470918910040) (lf 1695883)) (node (lf 6936768500368374268044) (lf 9371972895929856196636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 109957605965896) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 6051225687487578062860) (lf 1941733) (lf 1941733))) (node (node (lf 1302679) (lf 10469212171) (lf 1302679) (lf 1302679)) (node (lf 16577405079) (lf 1144039658134208552) (lf 16577405079) (lf 16577405079)) (node (lf 121510599237843) (lf 126450683035734) (lf 121510599237843) (lf 121510599237843)) (node (lf 1693419988264583256) (lf 999900282278887444) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 1144019867529101376) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 954865381221548084) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701911) (lf 134702523645972) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 828752502127362080) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4899282961) (lf 3522881) (lf 999900283755282474) (lf 4899282961)) (node (lf 15503581351) (lf 837755296490618908) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 9372062984415078187066) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 118759604838488) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 3260783) (lf 999917870841004100) (lf 3288604689)) (node (lf 7449600047) (lf 1144008871808172072) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 954875277631717452) (lf 7449731143) (lf 7449731143)) (node (lf 17114718383) (lf 828753600296828940) (lf 17114718383) (lf 17114718383))) (node (node (lf 118759605141652) (lf 139647037456424) (lf 118759605141652) (lf 118759605141652)) (node (lf 1531963) (lf 837764094731173932) (lf 1531963) (lf 1531963)) (node (lf 103367511405016791359471638) (lf 1144050653250650198) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007725) (lf 7305658333195195957270) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 112156226453515) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 1144024264971190324) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051161) (lf 1103472079396962336) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195157) (lf 999900283084193824) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 7969885249331675054128) (lf 42334217805837)) (node (lf 10994520702000933650442) (lf 105563585773596) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044953874766045382) (lf 12885639232) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66527500738601) (lf 1103509465343000646) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 105559559241768) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750395977) (lf 1117004865827766348) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 972878683977744396) (lf 2007251) (lf 2007251))) (node (node (lf 837756402512576650) (lf 6040223755) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 846779546229620890) (lf 918828887755554860) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564368585) (lf 1144040757645852768) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529118) (lf 6125039693076896153626) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 106113677910173) (lf 9060483158) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 139646433148980) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 134701180813348) (lf 6913024035) (lf 6913024035)) (node (lf 3440925) (lf 6494019616045590200356) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286725) (lf 3244321) (lf 7453277329477995986980) (lf 286725)) (node (lf 12953329809) (lf 1138774) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 125351037239348) (lf 15235375299) (lf 15235375299)) (node (lf 1892579) (lf 1103509463061299236) (lf 1892579) (lf 1892579))) (node (node (lf 95118293082253) (lf 3211601) (lf 891817192172601406) (lf 95118293082253)) (node (lf 12550774955) (lf 109961632350236) (lf 12550774955) (lf 12550774955)) (node (lf 12175202411205714526218) (lf 8486529200181396406336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 1103512764549021776) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 954873077803057192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 126457528238156) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7453376395475658784780) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 1138740) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 9150503889449974857772) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 9371981942711529554020) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887647) (lf 7453205266386399789082) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3457325) (lf 8560289139485441769508) (lf 1597575)) (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 900822185827434554) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132901) (lf 1103478677137915946) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 385055) (lf 3277145) (lf 1044943977549987910) (lf 385055)) (node (lf 11068532859376786292772) (lf 1116978477548617756) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388872717) (lf 954873078608461896) (lf 44535388872717) (lf 44535388872717)) (node (lf 15235375275) (lf 666609715228344332) (lf 15235375275) (lf 15235375275))) (node (node (lf 10537312389) (lf 85770967089180) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703188) (lf 125351037157416) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14295916691) (lf 1117009263874277460) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 7010483405318030360596) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682637) (lf 12483387450) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405487) (lf 11543511084) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241755165) (lf 134702523580428) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 936849887898239002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 936839987327434790) (lf 2483200005)) (node (lf 125355399856260) (lf 864776894657396764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035941177349128326) (lf 1035930175722405946) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 1103496269726875696) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695903) (lf 3424613) (lf 1044939574134472766) (lf 1695903)) (node (lf 8707709976289488437388) (lf 94561490010152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 13422559304) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906480301) (lf 693631312992616460) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563942551) (lf 112159246352424) (lf 14563942551) (lf 14563942551)) (node (lf 16577454231) (lf 918828887084269612) (lf 16577454231) (lf 16577454231)) (node (lf 1098997070630109332) (lf 786518) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956185273) (lf 7969885233938512265236) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 109957203165195) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 69825364451407) (lf 1103472078725873686) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 7674593220167616217120) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145140367032336) (lf 3342661) (lf 891813893100847152) (lf 145140367032336)) (node (lf 3288670247) (lf 10469408796) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 7822338327135587500096) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1103490773108179006) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940557) (lf 3359091) (lf 7969930297422576746566) (lf 14026940557)) (node (lf 11745452199) (lf 426024) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1035940071327055948) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 102263641554996) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104751532957909018) (lf 8412580083304722071596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426882133) (lf 15301640282) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105565) (lf 999900282413105174) (lf 2105565) (lf 2105565))) (node (node (lf 35736342749213) (lf 116554273030155) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695665) (lf 1144026463994478644) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332555800657) (lf 1103486373048336416) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227927) (lf 7453376406470775062560) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 101166076166180) (lf 548875)) (node (lf 2885984291) (lf 6443188235) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 139646433230900) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 1103478676869480486) (lf 1859747) (lf 1859747))) (node (node (lf 112710479093893) (lf 3342673) (lf 999903583229689918) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 8412634117704157593628) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 139650862661696) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 1103512765085892696) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995960976) (lf 954875276826345512) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912791199944) (lf 116554675699796) (lf 114912791199944) (lf 114912791199944)) (node (lf 991349) (lf 8191327223218675843084) (lf 991349) (lf 991349))) (node (node (lf 10478164982626875817996) (lf 900822184887795723) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564735) (lf 116559775957036) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 139653412798566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708850118878) (lf 828753601236353050) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1335443) (lf 3211569) (lf 8560081975002093977638) (lf 1335443)) (node (lf 55528894275619) (lf 15436144742) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736546106405347394) (lf 8486403096093294919738) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1099008067021611172) (lf 1103490771766001706) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1187979) (lf 3490139) (lf 999910180299456586) (lf 1187979)) (node (lf 97318390292621) (lf 1116978477548650524) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 9150539933640156676168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 129757540335786) (lf 7969660049559096819724) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 954848892909928580) (lf 900805692213133323) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416606375) (lf 6443188264) (lf 12416606375) (lf 12416606375)) (node (lf 51133264076869) (lf 9371972926716181774420) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040055) (lf 828753600833699860) (lf 2040055) (lf 2040055))) (node (node (lf 8117288054694580748428) (lf 105562176667712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575583) (lf 9371972904725949218860) (lf 12953575583) (lf 12953575583)) (node (lf 121510263619740) (lf 1103509461450686476) (lf 121510263619740) (lf 121510263619740)) (node (lf 3350935) (lf 1044919782925172762) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3277119) (lf 7969903258232626429990) (lf 11074117765)) (node (lf 1324083581899038754) (lf 6862963500321660567580) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4899528773) (lf 1144016568389943354) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1103512762401538096) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139277) (lf 3359079) (lf 972886377069330500) (lf 139277)) (node (lf 4228259887) (lf 954857684640038952) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 125357748158536) (lf 5436465223) (lf 5436465223)) (node (lf 1648386740299874350) (lf 8781343810401557757964) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14564139157) (lf 9060483112) (lf 14564139157) (lf 14564139157)) (node (lf 1107986675349635222) (lf 94564442865708) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52232775720983) (lf 15301640278) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302812360888) (lf 8191327227616722354196) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805829787) (lf 13422362635) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 918844280247222324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105785658223678075989245982) (lf 1103486372377247766) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 828759099197227040) (lf 3162383) (lf 3162383)))) (node (node (node (lf 352267) (lf 3260743) (lf 999900284157935664) (lf 352267)) (node (lf 57727649128485) (lf 8412553052910864777244) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 116561118134336) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 134704133701700) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 936845490254913676) (lf 3252619) (lf 8560262136579375169606) (lf 936845490254913676)) (node (lf 16040452263) (lf 954865381221548072) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1026932871938129996) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 828759097855049740) (lf 1007667) (lf 1007667))) (node (node (lf 87421711769747) (lf 109955995041803) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276715) (lf 7527172396562072010796) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 17046683738) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007229) (lf 972859988790247446) (lf 2007229) (lf 2007229))) (node (node (lf 53328528777233) (lf 14228185172) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 1117009263874179124) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12986944728738600517664) (lf 1103509462792863776) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 9518817198302440800260) (lf 3326247) (lf 972878685588357156) (lf 9518817198302440800260)) (node (lf 11208532131) (lf 136348502523994) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 15435874356) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1103486373450989606) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7526974222789667537028) (lf 3473749) (lf 118759604551748) (lf 7526974222789667537028)) (node (lf 59926672416811) (lf 954848889352650780) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 918844281589432392) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 5682263784414951669772) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 29139004465157) (lf 3441023) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187619) (lf 13690830888) (lf 3557187619) (lf 3557187619)) (node (lf 114912791167120) (lf 1117009263874195540) (lf 114912791167120) (lf 114912791167120)) (node (lf 2040053) (lf 6051225691885624573972) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397517) (lf 102263641784378) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 1035922479141011500) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869909) (lf 1103463281961631756) (lf 6241869909) (lf 6241869909)) (node (lf 17249067257) (lf 765696603612069914) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1089541) (lf 3391797) (lf 909828290939273254) (lf 1089541)) (node (lf 55528894308389) (lf 16644104312) (lf 55528894308389) (lf 55528894308389)) (node (lf 113812943986883) (lf 918836584605384762) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616103) (lf 1103509463463952426) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 3375457) (lf 1071971072872398928) (lf 1695889)) (node (lf 97318390243469) (lf 1116978477548699676) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 13422477384) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 6272568601973985820684) (lf 7315693613) (lf 7315693613))) (node (node (lf 152837887868951) (lf 85767946993675) (lf 152837887868951) (lf 152837887868951)) (node (lf 16577454265) (lf 136347495694376) (lf 16577454265) (lf 16577454265)) (node (lf 102762974726248130400632852) (lf 139652204838996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 891813891221798932) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 12886007872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 9372062976718496792620) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 1103473178103300116) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 8191264180520473935898) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3408193) (lf 909828291207708714) (lf 1368199)) (node (lf 1324114368627269666) (lf 774704904257503260) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 5973286983) (lf 126456320278586) (lf 5973286983) (lf 5973286983)) (node (lf 131407143526599) (lf 134703731900490) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 270353) (lf 3342701) (lf 972891874627551300) (lf 270353)) (node (lf 7449468971) (lf 1026915279751708712) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 136352864600136) (lf 6375989323) (lf 6375989323)) (node (lf 16040911055) (lf 720652910756888588) (lf 16040911055) (lf 16040911055))) (node (node (lf 972878685320429716) (lf 327691) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711688377) (lf 7379535393577343860780) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 1144040757645852758) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 6493992586751244533782) (lf 1040507) (lf 1040507))) (node (node (lf 10671579287) (lf 1144024264971190283) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 1035937872303685684) (lf 106115691389105) (lf 106115691389105)) (node (lf 139652943691934) (lf 1103509462121775126) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293455) (lf 909828290536620064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1400971) (lf 3457353) (lf 891809487940780080) (lf 1400971)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 118761216090310) (lf 12885606464) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500754985) (lf 1103496271203270726) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422724115) (lf 3449251) (lf 8781650092559614853200) (lf 3422724115)) (node (lf 35737416622125) (lf 918839882200645672) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1026932871938179148) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 891813890684928012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 711654513434574986) (lf 9060401204) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 855787295844221098) (lf 900814489917128748) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12691792317210438565960) (lf 1117018059967332448) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153055660864929980) (lf 7969930271034297679894) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10625756950164884652048) (lf 1144030862041055243) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 125351037157428) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 792723702625468452) (lf 1859683) (lf 1859683)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 7674737337554715590692) (lf 1335429)) (node (lf 11476983971) (lf 1106016) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 7527136375461634375738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678058756990325784612) (lf 1103500667102363686) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 385041) (lf 3408215) (lf 909835988728627270) (lf 385041)) (node (lf 59926672416805) (lf 9371900838335818137628) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 9150503904843137646664) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960171) (lf 6272559594774731063308) (lf 16040960171) (lf 16040960171))) (node (node (lf 10182981046450943836164) (lf 112159246352395) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466515) (lf 1026937269984591912) (lf 1466515) (lf 1466515)) (node (lf 6107603027) (lf 1144030862041104468) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))) (node (node (lf 103914386186381) (lf 1026922976333217803) (lf 103914386186381) (lf 103914386186381)) (node (lf 96114251527134608856825886) (lf 94564443177004) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321741) (lf 1103473177566429196) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 7453277323980437848090) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3522869) (lf 1044936279760633894) (lf 565253)) (node (lf 125905692565637) (lf 17046683659) (lf 125905692565637) (lf 125905692565637)) (node (lf 927851487757353094) (lf 8412670162993851039802) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808136231) (lf 101166881923120) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 3514795) (lf 1044957171689521246) (lf 1302663)) (node (lf 8707709976289488486564) (lf 126454307012636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298815690) (lf 1026930672914874440) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941709) (lf 6125012663782550487052) (lf 1941709) (lf 1941709))) (node (node (lf 10805764245) (lf 10470121500) (lf 10805764245) (lf 10805764245)) (node (lf 12819259559) (lf 15435874344) (lf 12819259559) (lf 12819259559)) (node (lf 119311307530389) (lf 737366) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988130267224) (lf 891794094777991188) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 1144019866924613643) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 102260353220660) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332690001951) (lf 1103486372243030036) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 7305649331493499338784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 145138219352068) (lf 3547567) (lf 1044928579018194986) (lf 145138219352068)) (node (lf 1035923583015338118) (lf 864776894657495068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 900825484362317888) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 134705074077790) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 3285391) (lf 1044953867785797700) (lf 5436088337)) (node (lf 11879702699) (lf 105557411659816) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 8412670172889455689804) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7453232280287582666764) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 94567060422700) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 837764095133827116) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215052822) (lf 125351037239386) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 893021) (lf 8191102048734865047574) (lf 893021) (lf 893021))) (node (node (lf 14966579351) (lf 1026932871938015243) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 954875276826345524) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690051105) (lf 1103473178908606496) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227925) (lf 7305766425083811184672) (lf 3227925) (lf 3227925)))) (node (node (node (lf 80999653353768227677749252) (lf 3293515) (lf 8560181059691454447664) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 7527172387765978988572) (lf 102816082665643) (lf 102816082665643)) (node (lf 127557846040777) (lf 1144019866924826688) (lf 127557846040777) (lf 127557846040777)) (node (lf 57731139051561) (lf 1103512763877933126) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1026926274868150312) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395921) (lf 1144026463994642508) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 999900281742016524) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 125351036878859) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 918828888023990316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 16643981408) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529086) (lf 6272613645666841002010) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12953329823) (lf 6443155467) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 6443188276) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 1103490771363348516) (lf 15504023779) (lf 15504023779)) (node (lf 3490077) (lf 828755800930730020) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 7969786163542802956324) (lf 548869)) (node (lf 864779649745649808) (lf 136348502523990) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1017928978064261315) (lf 126450683084852) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15504007363) (lf 1044925281758674980) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3244369) (lf 909831590682116158) (lf 112710479126669)) (node (lf 11745452195) (lf 7822338307344378200092) (lf 11745452195) (lf 11745452195)) (node (lf 12175256455500821782538) (lf 125357211287616) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608659657) (lf 999917872384557144) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961004) (lf 1026930672914726952) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632368042000) (lf 136353133035596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 7674737324360576057356) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521677) (lf 136348502523956) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559197) (lf 9371864818334892130348) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608357357961290) (lf 136354743648356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388959) (lf 6493992588950267789338) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1204363) (lf 3506477) (lf 828755801064947750) (lf 1204363)) (node (lf 8338730055520019054755) (lf 15301640203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 900822186095870010) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008067021611234) (lf 134702523826218) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 647199) (lf 3359067) (lf 1071965575314260038) (lf 647199)) (node (lf 11068532857727317475340) (lf 1026906483659063324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162573) (lf 8412670170690432434248) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723248842) (lf 7305577262904345001996) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14295474325) (lf 85765396856843) (lf 14295474325) (lf 14295474325)) (node (lf 11363716796102272647188) (lf 704552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 116562394103954) (lf 1144030862041153620) (lf 116562394103954) (lf 116562394103954)) (node (lf 7986798679) (lf 720657308803399700) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914386137229) (lf 1116994971229945914) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 1144008871808598060) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1103490769752735756) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 999900282681540634) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 7674737338654227218470) (lf 4630683653)) (node (lf 125355869642884) (lf 918820090991149084) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646665) (lf 12482953274) (lf 1646665) (lf 1646665)) (node (lf 128108608643271) (lf 1103500667773452336) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695919) (lf 3457381) (lf 7674737351848366751806) (lf 1695919)) (node (lf 1433647) (lf 837764092583575592) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815628) (lf 1117002666804510792) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 14564139159) (lf 9060401192) (lf 14564139159) (lf 14564139159)) (node (lf 855785096216887446) (lf 954857684640104492) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1098999269653364884) (lf 136347495694422) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303956054201) (lf 8191246162823429537812) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228112407) (lf 109960223260744) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 105558888153140) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364418591) (lf 1103475377260806166) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260685) (lf 8191102054232423186464) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138699) (lf 3162439) (lf 909828291610361904) (lf 1138699)) (node (lf 57727649128487) (lf 7527109337371195686940) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159881) (lf 918839883542921280) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266164902) (lf 1103500668712976446) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 3391859) (lf 8191291226307494019142) (lf 11879587985)) (node (lf 12819226795) (lf 136347495333928) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 13690912844) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 105562176487476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957843482) (lf 105564659515436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332287348809) (lf 15435874394) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105533) (lf 8191210135125922136086) (lf 2105533) (lf 2105533))) (node (node (lf 53328528793629) (lf 116557293027412) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197630113) (lf 116554675683380) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332555735073) (lf 134700912377888) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 891813892295540772) (lf 286739)) (node (lf 2886000675) (lf 125351037190155) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 15301640244) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 101166210785318) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3375445) (lf 108863999754308) (lf 112711552835717)) (node (lf 1417261) (lf 112160655638556) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 7822338331533634011208) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 1103509466953613406) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 105564995944592) (lf 112156226453544) (lf 105564995944592) (lf 105564995944592)) (node (lf 941365585509941392) (lf 1026937269984608340) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958565) (lf 8781650055176219508748) (lf 958565) (lf 958565))) (node (node (lf 10478164980977407000588) (lf 918836583665713163) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244527) (lf 94564040491052) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 9372063008604333998182) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061708850118846) (lf 7453232287984164061210) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1597587) (lf 3244337) (lf 855785095410728998) (lf 1597587)) (node (lf 29140078370853) (lf 15435874315) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504451858498) (lf 109963645616186) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892455) (lf 1103496269324222506) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 3539291) (lf 972891881070067792) (lf 1187975)) (node (lf 130304007577771) (lf 1144000075715526684) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114897932) (lf 109957203279944) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857051963562) (lf 8191020978444014092300) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1237015) (lf 954848888546885643) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 737320) (lf 12416606359) (lf 12416606359)) (node (lf 48933972254741) (lf 126458065109076) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 8191102047635353419796) (lf 17114783975) (lf 17114783975))) (node (node (lf 8117414157133615939732) (lf 105558888153099) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114341567) (lf 126455380754476) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 1103512759985618956) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 7453376403172240179226) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3309887) (lf 7969930279830390702118) (lf 11074183301)) (node (lf 10847144907794660253730) (lf 7527046286976412385308) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933703852103) (lf 12483035194) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 16443179076) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3457383) (lf 999907975236206660) (lf 2214731789)) (node (lf 7449485359) (lf 94563771711528) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 9150611991234194735176) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 6051252709085342334988) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14564139169) (lf 6442778635) (lf 14564139169) (lf 14564139169)) (node (lf 1107989974287171734) (lf 11543150636) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 48934106488855) (lf 1144039658134208598) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812229816) (lf 6272586621870053474326) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805829783) (lf 13422911560) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 954873077803057204) (lf 175926222913568) (lf 175926222913568)) (node (lf 17047478478) (lf 134700241289238) (lf 17047478478) (lf 17047478478)) (node (lf 3211535) (lf 7305703374689027883040) (lf 3211535) (lf 3211535)))) (node (node (node (lf 614411) (lf 3293511) (lf 1044936280431722544) (lf 614411)) (node (lf 7046766629) (lf 102265050841116) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906183) (lf 105559559422016) (lf 128107668906183) (lf 128107668906183)) (node (lf 57731273498697) (lf 134704670638148) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1204243) (lf 3375481) (lf 8560289158177139441734) (lf 1204243)) (node (lf 16040583343) (lf 102260621656104) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 13690945612) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 7453277316283856453644) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 112155286732811) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 7822320301741961707564) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1144050653250650202) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 7674737329858134196246) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293661) (lf 14228217940) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 1144030862041055284) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 12986944728738600452128) (lf 1103473179177041956) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195163) (lf 7969930276531855818784) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 999900283352629284) (lf 1106053)) (node (lf 11476967587) (lf 139647037456474) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 16643981364) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 134701315031078) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7527046280383705464964) (lf 3490133) (lf 122058139484228) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 8412670146501176623132) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140427) (lf 8412634141893413404744) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080077512) (lf 5903624713299868942348) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 1144026463994478632) (lf 3557187603) (lf 3557187603)) (node (lf 114912656949392) (lf 1144030862041071700) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007269) (lf 6125012668180596998164) (lf 2007269) (lf 2007269))) (node (node (lf 121506840682651) (lf 102260353220619) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823350956063) (lf 11543429164) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869901) (lf 666609718919331852) (lf 6241869901) (lf 6241869901)) (node (lf 17249067201) (lf 7305676349792728727578) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 106501) (lf 3424565) (lf 936849888703545382) (lf 106501)) (node (lf 55528894341157) (lf 16643981323) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007083520195) (lf 918836585008037946) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 1103512761998884906) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 3408225) (lf 999917876880851032) (lf 1302667)) (node (lf 130304007577765) (lf 1144000075715575836) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 1117002666804428872) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 7010438364923710062604) (lf 7315497005) (lf 7315497005))) (node (node (lf 1252047977422446610) (lf 85768349646859) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12416508055) (lf 15301640232) (lf 12416508055) (lf 12416508055)) (node (lf 102762974726246480931749908) (lf 9372062998708729348180) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 936849887495585812) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302559) (lf 12885426187) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 864793387331960884) (lf 12819325087) (lf 12819325087)) (node (lf 53332690034719) (lf 1103475377126588436) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211529) (lf 8560199061995336056858) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3440961) (lf 936849888971980842) (lf 1630343)) (node (lf 11745419427) (lf 94568469331996) (lf 11745419427) (lf 11745419427)) (node (lf 7047028807) (lf 136351925076026) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526567) (lf 134704134553680) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 401425) (lf 3162479) (lf 999913472794427460) (lf 401425)) (node (lf 4228243495) (lf 11543085096) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 139651399532616) (lf 7449731147) (lf 7449731147)) (node (lf 16040911023) (lf 7305631306099873546252) (lf 16040911023) (lf 16040911023))) (node (node (lf 118759605059732) (lf 1138728) (lf 118759605059732) (lf 118759605059732)) (node (lf 2039993) (lf 7527109346167288709164) (lf 2039993) (lf 2039993)) (node (lf 103367511432038939215151174) (lf 16643981398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 828752501456273430) (lf 1007707) (lf 1007707))) (node (node (lf 12819095707) (lf 954875276826345483) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 13422362676) (lf 106115691389089) (lf 106115691389089)) (node (lf 139652943691934) (lf 134702523695130) (lf 139652943691934) (lf 139652943691934)) (node (lf 3326223) (lf 936849888300892192) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1663115) (lf 3162443) (lf 936845484885573680) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 864776896805077020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 127557309112518) (lf 1116998268757917760) (lf 127557309112518) (lf 127557309112518)) (node (lf 57731273269289) (lf 1103500669249847366) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 954868679756480552) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412365) (lf 1035940071327137868) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759242) (lf 5771788299) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 855787295844221082) (lf 109962706092076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12691900403601495457864) (lf 1144039658134208608) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2089087) (lf 8191327228716233981974) (lf 2089087) (lf 2089087))) (node (node (lf 10625756967207516225552) (lf 9060434006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 126450683002932) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 134702523777060) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 828753601907441700) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 8560181053094384680996) (lf 1597573)) (node (lf 12013854883) (lf 786443) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943859833552900) (lf 8412580091001303466042) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076771388835266596) (lf 1103503965637296166) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647185) (lf 3424599) (lf 936857586492899398) (lf 647185)) (node (lf 59926672416781) (lf 85768350122012) (lf 59926672416781) (lf 59926672416781)) (node (lf 42336231399437) (lf 9371864833728054919240) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040878283) (lf 6493920523659648335884) (lf 16040878283) (lf 16040878283))) (node (node (lf 10537312403) (lf 9060401163) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 14227767336) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1026937269984690260) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 1035930177937129530) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732696719620923834398) (lf 1026915279752085548) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321693) (lf 1103475376589717516) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 101165405077530) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1071957877524906022) (lf 1409392645)) (node (lf 94569074278532) (lf 1144050653854679160) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 116560715481146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1103486374122078256) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433735) (lf 3539297) (lf 1071978769453793374) (lf 1433735)) (node (lf 8707655931444491223180) (lf 136349911810076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990906280989769868) (lf 13422510152) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1941677) (lf 6272586616372495335436) (lf 1941677) (lf 1941677))) (node (node (lf 12416376981) (lf 1116978478555529244) (lf 12416376981) (lf 12416376981)) (node (lf 12819259543) (lf 16643981352) (lf 12819259543) (lf 12819259543)) (node (lf 121510599237781) (lf 136347495645270) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303956299993) (lf 936830091722784788) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375612447) (lf 954873081225707592) (lf 6375612447) (lf 6375612447)) (node (lf 17114325167) (lf 102260621656116) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701903) (lf 134700107071508) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 8560027928508030550048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 145140366835716) (lf 3178821) (lf 7674737340853250474026) (lf 145140366835716)) (node (lf 26940786663461) (lf 918820090991247388) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286981) (lf 900825485033406528) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 134705745166440) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3309935) (lf 1044957166320730180) (lf 5436219409)) (node (lf 11879702695) (lf 112155286732840) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 116561923440716) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 7674593209172499939340) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 50029859676187) (lf 94564442800139) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 102266124582956) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 126450683084890) (lf 1777753) (lf 1777753)) (node (lf 1711434936395595868) (lf 828759098526138390) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14966841503) (lf 13691347020) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 112155958018100) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 1103475377931894816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 891800691847757856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 81000833945388945089052676) (lf 3342667) (lf 7969903263730184568880) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 7822320292945868685340) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1026926274868412480) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 1103503968053215306) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681310224) (lf 12885426216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750363153) (lf 125358016593996) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023651) (lf 7305766414088694906892) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 126452897726516) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 918828888426643500) (lf 12953559227) (lf 12953559227)) (node (lf 16711885001) (lf 17046683744) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 7010483408616565243930) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805813393) (lf 126452897726550) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 125351037190196) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 1103496268921569316) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 828759099465662500) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c40618779073e0f141864813a3ee22cc409824d001e00148e851f78f7a1fa48fb52718ef20e7a937c8dd1099475605591d503ed49b61478304a3b7005405591db0f4120864598820a4d7031c28a511b8bc6133c88d486391da218a934c217058121c64288870a4cf0f5418647ad8f5a02aa932c04d0566498e10b823e8f9f1f3c055511b8156141488d87cc8fb700e406a817f00be1f6c08d5261a4720f3a92fc0e30609497690981f2a43b013c90e525b819a01f402f9259a3de1f1292bc0f7026109de1af8276a4ab164c28f85b10b11494e0eb925185c20f0a920c0c32481493e0368276a45f1c34917524d85f20f3a925c0e707c648ea924c3930791491e4898841920a2102922c0d5037607cc09892438fca201240fc8dd103d4906058830ca46f038c91b523f81ce0c3291ec88d10a21f2a91dc2df0619482e03880e3056a482a91cc8f310ad48de15a8308a46b1ce4919c75f11e22414481481791c6205a3d8c7b1112d48c628b85eca45f1c7439c522d922622a648288a8a45711b428848f391ea23ca914c7d50155489e45088bd122d22464828890a32b1c4c1898324907f465441f477f8e4a16ec3bf522586260c8a911c66d2211243e488890f23511f6e3ed88ff0f6d488627280c8a43f13c42ea521d842a08fa908c7130626484290dc7d3102202ac3648254a43309e440dc0ab23b6206a40cc8fd1031485e107863d04a94856476880ea42720148f7c8ed0f71471e13291c6826f02ac8f78136a4230c8c8c28364a41f244441f520d8e260c8c8d38738905b206c41682fca38f00e402e47c391fe1f0a415c82b05f9443637a875f221a23923d9c7b30efd230637a91c71181482e02680928f4b02ac3e887a5101e094a902c8ff10351eb63e688fd0f811eae43880ab0f5a1f5a3cfc80b10261e7c3d587b510de4812904c7d10155481e05587cd0fa21e7c3d287b510d648168f68060a40702ac21687d1240323b443551ff902622cc43751fd841e093a8fdc3fb0aaa10ca8fcc0f70f5147de02e8003026120b647f882ca3eb01dc8f9c4df019147c68f780aa8f531ea405547e591da1f928f7c7e511da1f423d4c7a90fa520c63d58830a3db001c21651eb809a08fa3f0c8fd0fc147a611a8b4ea3cf00ec06a91e580ba46f605591bd0f69478e46e87f28fcf219c40047a98f521f9c09851cda39a202a8f0c1c10261477e47e880aa3bb0d4c1f947ef91fe1fba433c8fd10cd476e47f87cea3b30f641e151d7900207d28ead1bd100105de0398176a3a71f9c46e8810a3a304c402e91cf8fc2473647e87b4a397200c8e4c8ff0fb5471e48888e4a38b1eac40951c385c2038c1844247902602ac3d587d48483090400e824682f701cc0bd51c1841e09320bdc10302f546fe17d882b815620ac8dec8fd0f992e6e3908b9aa37743f439b51b9803e00c411f51b78efa1ece48787b3120324043af51b580e605ea87fc71d21fd46ce06283c2a3631c642d38540a30b461441f51af843e0884385516d870e16ac8b647b18f6223e28d6c087098d46ae0b0818aa3531c748c45179a2f220fa8d3c8f1106b241441a47af91e61ebc42b83c8a34b0bcc1e451a38f3e46864418502a33f1c9c2128556a33b077c1e1919b818e175a8c6c75f0bde463448151998e5a1c543cc83550e9d465e10d8032a32b1ecc42951938bda1c4428d88b9112614d28c8c5eb231f22448c6c905116d462e0f783caa3131d543bf4837906e0f2c3d78856a30f243c8c2c9111065460e192913b8ebe44ec41b473b8e1a1cea474c8e90de9224e47a8892914f229c48887f6a3031ca43c7517f915a22f4422517d911e45ee48888a6a2f3244447751778dea22ac47a88e8a2eb155c8b9c88f1137244444d51718ff645be47a8836a2db080c04381b0a2d70e1c3ba516985ce0a328b3c5a70d8212f28b2c419002a217c47e879ca2c71cdc8b0c5eb0a2f23cc47a88b88a1b143405a8516a2bf1c5c313876f0a8145763ca874ca2b71c442b1851b0a65456610c821706f50ac610b82b10519455e276912ea2ab0ea41bb45d387fa174a8a9ccff1a0e19b4682515198aa19d4579514f87020dea8a6c0b1016a17428a5c4ed03ba1742424c8fd109145263cb83850ee910f602b843ca28f21b48a2c8dd0fcd450e21f91418c8e1944385513f81760304019513d8e1e1884462c75f118a44ee47a89068437086410d870aa273015c273843ca26f1ca42e7513589e20322899c1010a4d44c6271912e9e273d34789854f1e8d44be0e985d0a25b1cac3a8512b8b6a17ba894c0af017a081a3a9c7150ea5449e38a87290e9d44962718514a247030c103512181ce0c2a88fc0e7223b0f8c186511b91fa220a88cc2e30dbd174e03b84e70921173e2e980c50b9d445e27185d4a22b1d7c1e48903120a2152889c5ab07121dd2888c5ab0ee9443e2c3875f114e44364888900a217087414651098e1a1ce430d88f1118724144615107854a44163af882511c624222e2c7570b8a163c26b877aa207164c2c451018e1a1c743aa86650cd219ac36390ff8e721df487ec8ef21f7244448750f9821605d287bd0f71a4615946a250f78ad215bc6894c838a4614940194c778b261d5c2d8851f0b0d31be2b384fb21ed317e63785690ad6317a637cc5d0ae631ba631cc771906159c63147378e1a1cda87bc42508d1) (ReplayFast.packedGroup 6 0x4cc63c59316a65f00dc02e532d86260d8a995c4a500fd4ca6270843ca64f477c95d53258bd207d2991c64d08894c86099931fa3a6095200ad14500294c76270850ea63703940d484b901294ace45e87d70f6a21c49598060a633155409951d7917a475a98bc2ef0dbd4c56297811ca2b3456411f531383be1742988c8b30d994c3e011823ea61b20c417f530b8c5e11123f9c1670fe609ea984c35b02cd4c1e06b846324e94c163da91df04994c0e1fb842ca603138422252ff8976025a97ec2ef057f13bc06442bb857e1dc415d52fb8f16175a973c6bd0ee94b46462861ea59320cc8bd8586a57f49e402f52ad80fa1f148f7805ca54f1afc160482d859220b294ec75f10b60f2a947c1c511794a2602e9279a39e478293ac4d10a05449e3ca9126a4e71ed492dc7e10261486e1648291105b08344168278a423240c45d85ea869f1d2434a4347868e1c0c1a751fba3fe10b23d6c0690f591ece3aa87b2a3cf0b6490d514380ae450a881c0df259143fe037928e98c7134c95f4c5f8376479a13bc06d04ed244606c92ac921b133c939490b859a49d22e6c4dd0b99242626a91fa8fb703cc3ed490780d2496a482c75521fd23fe62f8c6291fb06ec97348f580ae4b42476c1bb026523ae0dd927891d3133494e48e380d24a9a470c7592421163e3ab858e8b171d5c2c545878eae161a30ec70f0c39187e387861e82cf01ac0b3408180d2020213cc06d04f105a6035816882d701ac0b5407d80d201f2242c06f0909120e0378482890f01bc243407f80d201fa193c713064d0c96389832486531c4c19445398e2214e229bc7110a6d14d6388853486471c4c191427b80da09ea244c06f09111ce638687388ef71d543bd43638eb20d8a2c6c7570b1916263ab858891bf1d5c88143698eb20da21b3c75906cd0d963ac83648e7b1c3439e45338e2214ca3bec7550ef91e063aa87808c431c3c31046198e1e186230dc70f0c35235e47a88e8913f23d444f48cf920a23aa411c90510451fe648287f88f4723b43d147dd91da1f7245ec8fd25111e7647e879c90ef23f446b485d91fa21da42dc85d10b5211e42e8846907b217441e482990ba20a23ffc85d0ffd22ee45e88ba915b22f445648a1917a228244bc8bd112d1ff645e87fc919b238c467488191c6220243ac8e310e9231e47188c68f4f24443d348519222233235cc8510d71237642888e091a72144469488d90a22232432c85110c922ce45988de91a322cc468480991662022458c8dd1161229646e88a4900f237440347a191fe1e82430c8ff10c11d7e486875e9207242c3af48eb92061d7a472c9090ebd2356483875e8deb23ac37a47a791ca1bd235cc8d50d7100563d380148f471e8c00a47a18f4200523cec79d0029497606a925ca5f30d7c0e182d30735478607b91e0a5eb06e497a52bd89c24af2912c713244949563ab92548eff1d543bf516980ea45a28aec71522b944b638a912c856301d415851c781d24492248c077092102660388098812f01c404b425d80aa0972146c0750519442e03a910a8e971c543a545438e32150a21fc057087d02560388094812701c404946278e2e189a316c7170c5918a638b86288c571c5c31545498e3215222a2c7190a89150638c85408a8f1c642a3474d8e2a1d323a8c7150ea11d3e38a874ea1f301cc87c417580e605d20b9c07302e505e603981788883015c220444380ae110a89cc3fd2271470617792209017099406d82cb238e1ed447e880b23814bde3608774a4bb497402e52f580d603cc0bf8166a5e7182c01952f18db60bc2412c8e310491ee63dc88ed105e49d20d6c0d7238d06ae0d6877303554bbe16680db078e0bea976c6c50979495e0e19256888b015c222481f83a6175a3f9c81f0fe547de8fb884f9166213a407c7650ee60faa1f8c80f11da212a1f4c3f10ece0fa25c7c5bb171d4bae21a840690ff214443f47ed91fa1fb2974c06901a20a6c020807ca5cf03c409852e585864b8e071830ca5c30d4c18652df80e6076496752dd846a442296dc1cf01914b6610a8244a5af02c405a85d89037206c13d52d586a60fb2426c4470a091f4e2768668815702ac3e988dd109a0e7a969c7d301554b4607584e101914b3e07592cd89c603223d6c7ad01014b2e171830ca593114c28152c7851e0bf2962c3c703e54b0e1328812a34701b409b47cd8156468c3e652c190ce1ed295fc06f0f564a7a945c0f703824a2a95ec05508da194c2215243a48607da95dc2d123814ae607592b690f323fc43c52b780ea0b74064486b81561f3447e87b500c2001494245cd8ef217323e8c0ab0f9a1f4447e88ed0f6a21ac95ac05f2567001c21552b181c64abe02a82df01914ab622e8500a55702d40638308a553183c12152a7806e0202952c35102860d223eac0ab0faa22cc46f86cea54702d418652a1a3de2072947c0d709a64a3a94fc4cb07f64a76229842ca53702ac3e89299a3de018294bc00700bd1f5e3eb80aaa52b03ec09652938162030c1845291a3de221a947c27108ae481a946c0ab0fa62374426839aa517155409b52898f9a02aa943c35f07414a16123824ea50707741a848e7920a239c37a528188d6145293fc2610076017293ed1ef105d49ee8de8064a4f3035413282cb102549de01e846100bd49d61e382fea4e7178c28251d1836e)) (q (ReplayFast.packedGroup 6 0x53f620986790c3153ee0e89456a9f31c7439b452b8dde14ac30f54298b3650a2a70c5fd29c153de2ff827f0d5153d64728881095d53ce2c985b50b0d53c61c486c501220b029a2c07700ea4d12a77d09b089a429a89dc713227553b6818844d206553ae39594e98f321d32a73c8d522de0c8aa72c7990afa1d3a9c1d38300c1538e38685730b3e4f5aa70c6870c4d537e1188620a9bb0b4445e54db87f6476aa2cd4590bd9536600a88fca9af225c29954d591e220d48ca54d3864a534641e88fb0e75533e038801900ea00a412282c2a99b01c403a82c105761b0c79254cb918e20e2a64cf1f03023a62a63c9570cf628a289dd13b2449531647894c3906a4892a60c51d0a6952fe29a8325297b20f444c54bb803200a411f54b98f2e1e42322c6450e154ea69d482c2a94323944638618a7730b0405c80ad06193dfe26993b89e4b006401482449e331d644674ed39e32528479281831da53c6678c8f7ea94720f4a5154b78626460aa5ac5b50b1152ce01b805f24b2238aa58c20107d952be3d88534a95b01c40398141028a06aaa55c0b9015a0c229fad3f511a952a6a0b8532a94f1dcc1f954a58e1a1cdc47888c3119e1ba430d54a391f61ce278ccf19030a3b0aa50c17f03023a8aa4fc2e5043a0972a4ed27324ed526e16f948ea9332c7458684131609525e37186ef0aad0a863898835119e0a841945495844608943855493915222dc2f6549180da0b24914548f842a0972a46c5d7291702c4289548981d6144aa43c20b0f39521626b83fb0c7a10caa41c06f09aa22f2a40c271207951fe16b81cb241151f60eb837102e51df6391877ca8f7039ca3cc1d1019151de1f18306a8eb039ca39c1d3019151c62778442a8df0b74184546d85ba51b2954c28f255151b6155946b842e0a32a34c67919a1519e339866d1999243e48788eea8cb515c064807306f5518e24d84951d494e769ce842aa45b48b42c454618d5e1af4248545f81d20384755545d8b0a120aa2dc1c101ee059a948d2910a05516645d8902a62b011c98a545780ea0b9c06454558ba6514e35e86a8a8a314bc2ba544f81e203dc74a544d8976144aa25c10923694a86950924ea8930a4c107924ea88f181ca22c7330e15510e18183850d8a02241605441859208341488278a87f136c319842ca83b139ca0e51f1837647c409a543d86e245a2a1dc38d04ea0dd29adc3c306de4d6a187c0e3012d0c1e18780b3060d50e68b78856a86f0e8c18c8374a86b16ac04881b4a867305c572867b181d4f3e1c693cea86317dc30d542f8a36158429a54298a3650a2a16c5ed285722ec48b54298ac21dfc29a88931229509e3cc8774a84b03f40b954238ff222daa05d40b0a81508627886dea83f0394289541d87fa10faa0dc71311c950660728096a82f225c48154158b6a504e2c985eca823224446186190dde14caa07c39306cd50362dd85690bd9502e3828626a813210c8b79194a80f0a148a753fb8aca4fec29a54058bfe1a9aa01c38d06ed500644885bb27ff22dc2f553fd8b6a162a9fdc89727f323e439d53f791564fd64498534a7e71c7439d53f185ce0f0a9f7c6030c0200ca9eac59f27a94fb627a85eaa7d715bc29a810f036a131c0f184f50be54fa61c08774a79716549e553e78e421cec9f2d2390795063e08b818ea7c70a1435453e18ebe1b8439d53df92020c4c9078368a7bb48cc39b53db850a0dd29ecc31306d14f5e919873aa7ab01ac03493d383de06329e8d255279a22aa9e7c1e307d94f36479873aa79714742c653c990de48048e292090016093a9e3c06f09ae22f29e2c07101c203229e1c01b047d45b62d5916d070e032403881b0a7831dc43b984bca77f013c12253bd81d2081a9ddc27127730fec22b93b7885a4ed69608060a76713b40e685d0a59b074c07492cca763155448493afa28e04ca9d6c18500f94eae16683c707354ea638b8244a74f00f406b827108c201829d2c6050d4d4a3616683c725194e8e068849f008602029d0c0d1093e010c3d6539f807a1134216939da582017a9cdcf0b0c7a3c129ccc1d5020605ca9cbc6c509894e5631986caa7270b841845391878e06f492e538f838e04c29c6c0d30086129404053378d764cda9c5d35306114e26238834ea70f03ac184538580760182979c60d25e5195632a86590e1510062d4877487ff10041ff870a903701b4169835f10354e0e8e6824ea703495c8e9824ca6ff474c098537d85c20f549ba43e7834a4df41f0c3e707c21dd29bec30d061e031c0488512a6f7138421f52ff85724bfa9bcc51d0b0d4dde105930524fd4dd6075830ca6e706040f95371899e22f29b7c05303b603229b6c71704814dae1ef8774a6d300dc22e84a526cf017c9b2d25900fd4d8e4468504a6c31af4356535f8db21e329aec5ff0c4d4d6e1e1838326994d661718308a5b7014c96d53578bee187a9aac2e1247d4d4e063850ea6a3169c3ba534f86be0b4c3f68819269e003c13d534f86be070c0b3534d86320dea9a5c3d505c20c321d3c3a701914d2617081df259d44d60ef9134a68f1b7c9a2c6050d594d0e1fb842aa6831afc16151c183b6014c8e0480383ea01fc3e18802a66313c4998533f868a0cfc385533d89da111299dc2cb0c6a1b2a89ac2ef22694ce62768442a66f17fc3565335a5221402999c4ed0879) (q (ReplayFast.packedGroup 6 0x5fc7d590471ede3c1c7d881bb012605cc147835b20a6482c156901d20be49fc10582d12541414e02980571ede0154823907920a64b0a7d5c3df02fa11747d580bd004205d2829c05700420b2c16b82d120e651f48294fab82fe015c7d553f98e42155c45093f8a61f005c9874f838bc63e0a9b5c18526d555861598092aa9701b410787a0a6d7033c03f4803830a200a83dc05302a541263138f438e0a151a79ec54d0ace15ac4958a209e23451409a43dfaaee3cf422e8f1107be015c84f814d1e853dd614d80809e7b015c788908f07be053479e4f3f8bfa189a788c44d1e7e0f7c7ba80531ec205347884f71aa7a0f961f2936a9edb082c1264f5b870605d27a2c83d06510f7e1ef8f4500ae1154ab04f4587be015c850844d21293d06390873a87bf247c1ef8447018202bc029850f0b4e16ac7b68f411eb6054c1ac91289e83015c7a2844d1e813db61ef8447123e030405795710a1d3d6e223954b2b1a278248fc0571fde563a1efc05307be113422a8f6d1e7e3dd41efcf3f00ae015402983df2092247c7ad43df80ae014c1ef8f7108be3da21efcf3f07be015cabc891f20f555e6165826501ae3cfc0e48812aac71ce48d38324a09f035c13282cb117a04dc3da800300b9247e2a68a0087bf0f7c48f844d08aa3d0248fc91f017e015c0298f3502a60f8c9ba491f80ae247c7a284631e85247e22a84531e950f7e48f9577209e0f7ca9e491f923e015c864d0c92142558622f908ea193113422a9094a09f015c827845508a642ba827d0a108c6427a48fcf3f123e0f94a9e4f758aaa280248fc447018202bc02b891f0a2a3dd47f7c453089a115486a4f759cea1174735491f8eea0524a9e84472a5a0f54ab084d900aa014c22984551fde413c7ba90c901aa155448f9562aac3111ca9680572af20d64ab05593a9961882ac7d58f2b23117c23190caab1f015c866d0e508ba43328fec2d123f94dde1309376ab1b15ac2b189f0ab17243c917558987be4dd2ac3c7290e95561605f80af061154ee398953aab07525c31f55818b2a5302a68d4d1232955fe7ef84531fc155f613090129e7f3cfc50e557b8dce0c92abcd57908c611948765579a1ca119c8745577888e54b2109c21304221e9aabac86d240245149048009026555ce3bb85d6aae3008400b85a70b5604b2ab7c93f03de26e2ab4c6970d2a17f43155561817e02bc34b86c306113cfe79f9561029a55a2ab6c5f70c3155ae16b8812aac3558422a844d1f06111c06080af0a2a4352ab0c92b2ac23e0c22380c1015e015c28a90e48ccf20d419446638cce1bfc3314f3f9f06111c06080af00ae3cfc28a8f429e7f3e0c223844d2a5a3cfaab4c0c1015e111c02b8f830a2a54d684f844d21253e0e229845d00ae54d48674ec79d8e3e0c0c18ed69d8f06140bf8ec6aacf169c2a355658e3a1deaab1c2d723e155862b98567140d557e3628091098d556e4958580aab30e4c8d4555387f6120aa99c8f12a5f20d419154df846a4892a6ad4d50e794d6e11b86b50c4124aea97935b1256537c3a49553017e02bc02b805508a640cc4a9830d2a65554e9ad857f1395554644888b72a87166c2f65541802600149db54df86ae55048aec72922b925ae0f1815092570d649ad857d0f324d6ca97892b0e9a1cac4b5955129be550c02a95532075537e2bf89c892574d6c2bf892b1395464e01e805f13db106c4e3c8610f6d24ae8c986851256043c4f6935b0abe271a8c9d52f26b615fc06080bd00ae272c4f68a25082a174422990cea2e71ad4a6f49bf8a36467a495d35b0afe24aca979559137d271e50e8a2d1402166c28d919f22e650ba4dfc92b26b6157c02989c7137e05442cd89c103c6464a495d35b00a60544100857f2a5e015caad892b2145556e06080bd2ab524ae229892b137d55760dd88bcaab754ac2eb555980ae114c22e8f3caaaf114c22e908eaaab1b0c8a455538c6e42f2a74c72d06aa53a2aa8c05708a61194877554f8d861dd2aa6c51b0a654d6e8cc872d017e02f402a805306ae1d3c0ac8347069a1e5489483c306da4d6a9cfc3f7273d552e4e5856d14395526a658322aa8f49f417e496b818202f44b5552f86ae54baaa2c861083154bea979545216e015c85180531eca153c5005545818202f4aa287950bad551606080bd0e9e25ae39485d6925724ac08b896aaa87015c8515541817e02f402a8053068e1cb41a694e906320f0aa9fc85b123150d61c49434aa7b02fc057830caa77015402983b906320d42a9cc26504c23ffaa97c57f06ae54d4a9755378bfa1992a9ac0c1017a1742a99c0572a630994832552fa16254b606080af0a2954ae02a8053075e0d1a9d4c76d27514ad63dd886d08a64ad29d5c1bd27551e7e3cf824eaa530e041bb552787ee112c21555258416548e16c824eaa4316a42a0551f885a02a41275299a532221aa8ec86310f5546e89f843eaa3313bc21f55178c0a1abaa8ac653291d544e36a86050cbd5446398878eaa1f0b3c068920890fb121436588b310f944461c1911082d716140b5550d838203dc099550b839248a2a84c4050e15541e1688254aa0b071c09953e5a7ca1cf2a81c6d30f1d50de1bf9436914f015412e802901910636453818caa031cbc3c654fd8d6653f2980c479260211f2a7fc6f1064d52fe37286e7297d52e639883af2971) (ReplayFast.packedGroup 6 0x577e18182c4a84f1c54a1355dda7b24614912490f921e1ceaaedc5bb0bd957663908bfaabaf1dfca159542abab10548ad55d38cd21984344843c9f7b158408b81ef1f7a50baae8c0bf00654fee08b872127f5573e11e862aab9b23cc91755cb957e045c69955c98e1a1c445f655c7839a0322ae2c8cf11e248baae1c63720e557061a98346ab7f0e4c47055bd8ada15bc66755bb85ba0c32adcc8f10e6d56de0f7818a8cc711c43314f23822e07bc791466388d6198aadac46d0cd21a3aad9c7290f2156c607e812cab5f07bc6454cb78ada15bc2b08cb6ab5b073410347ad89ba1eb2ad5c0df105556a629a95a78de60c929efc75927bd56963aa871d27ad568e919873cab4315a49eb487d89ae21f29ddc4d32775206e0e1881a923b036c48e4803819e200a9d4c76927514ad606c92b4aa1f01a4a87548d81aa07d29d8c4e329194e560e493b0a50f0b4c943538189b64e528ddc2d72701440e268910298c70364631504389ea46ea7bac6bf208501060208f7482d707140b5544d81ca5132a34c66d28d14cae069932aa8f70b84a3d53ad807e4eb29fec59327f94da6069936884ef0b4c13b490d81ba2432485c0db121517360e585cca42f0b5490b4907806e241a482c70d120944ae2c9912a8907132c241504783b2411aacfc1d902e94dae01f936aaabf16acaaf559d85c6447aa7bc6bf29ed53961ac94e4a85f166ca1753bd83a64ef297fc0e525fd238e06688e2a2ab0dfc8aa55118f2e5442a02c6bb2809566e0ec845a9fcb19247f24f8385ce3e0aac3c7952b0d56660ec90f8a637012c98d51818f2a4602885c2e52215289e2c9859d13b50a9e35d8a2713061afc4b0823700d21ac40368961054e20a43898a110eae1d7aacbc63d0f3d5656035806d27b15646278958f85d20322ac6c70306e9561611b82a6aaf345ec2c655778d0a1d341988660aae30c641a4555d8e4a1deaaadc3a90f1d54461d79510aa8319c411886b5286154d6016801b04891f463e88001001a4e72a91c491266d18a62ff8628a8c35184354550781ae1e7aa43c7090699519e8e7805ea61f0fdc21752c785224bba3cfd5410f3d4b0e27892ad83be4bea950c20f2a0d49b6027812c951316542d185a11511363e39387210e4a363a8ddc4530f9146ae08b94289607105c20a8b02a1fb333ca338ccaa0a700dc82950e584160b5c1264243842e090a866c5992355432e3048032a0e71c748dd877a89070fe424a8482a0bf1934a8c5053819a4ab222dc10b23690126024845b0c2a106a823c4e90ba9411635e860b091a1a9a821c2850579407610083870f2e0fb27f2c6ff0df21c148d78fe185be09724fdc6b30c31279e4fd89e70ad227824fdc56f0aca27ea256c59d09593f7628984749ed718f4a9143df8b5606d20d6c3df035a55dc7b5491d830a24727e7c265059647927e5c7b500b93dae029844d08a63daa7e1c5950a3a14ca7dec891116e17ca7b4c5950a3a3da27d8c77b21fa1cea401c03f10053eae3d7873c9f070dac1584f6f90f212124a6c1bb01b604da48fd14708650f7eabb83de8847113486c43df87be06b44a68423123d3da6448853288471134229842306a654f483b442388a61134211805504ca4112211c0d7007201743da8453089a053c02a891b128e41147f08423059655727a8c5270e153cf61ab8a06923f111c06080af0a2a247a783c4532a693b5e02981569bd3072498c494d835a11342299577212506b622380c1015e015c0d695570a2a427a4a2c38d068d247614d807c903b072409841ad835a015cabb814f08151f263e4845d08c243a23e4d0cb08ca4342205d591219910260e3956a8347068c3ba439b88c239aa0d6c3df00ae01547838fd31f8606b47e7839b2b0a102415a8fbd04c202bc02b844701822514287894d09f63f9a204d5850572015c6f48f710972102a1cdc05700a63d4407880551f8600e476b8069019a0e6c3e487c500fa01fc147930f1f7a49fc10587b708121e823e4c05700a63d4407887e5271e3f749be840b9fbe11747f3439b80ae3b5c06680531ea203c402a8fc3007202fc05e80af004205f4763817306b61f247ee81c705ae4e3c40987e904c2213c7de839b078a0c1414782ab08163f2a3e4c021017a05cc1ad80bf015e015c1ea947d1f9649b4205c05500ae3f0c10782d1019a01a4927881d10421e8c3e488e3081310247ef41ad87be015c0298f071ea203c402a8fc3017a00840d682cb0f6a20643f0938f1fba102c0be891d1dae3b1ca3e81731f960d6ca24491d87be3c1c02b840b02fa01547e181ad0f7a20c4165826501ae02bc00b92c70125102e02b80531ea203c402a8fc3035a1ed43db91c90f86035c01c811d1e7a3f9c7ef8411081601fcaa58ed71f9649947de948700de247425a8fe49e7b015c27a845d2afd3c1e02b80532aee3c1c7d88f3d03763dbc22e8f689e7b0f7c223805700aa014c7c190471ede41e407881ad04ca0b2c3da87e111da3cf4872891b1f553e0e1ef80d500ae015422e8f8303ea20148f7901d035a410a80ec05720e93ec61ef8f07203a11747d8805700a63da280ecf072aee0f7c02b80531ede3ec6078953d078a49127d5c1bb01e2035401c87b50f6e1eec3f088bd2392201c476811d03ea14a42dc955a9e0f55dc1ef80d5017a02bc02b805500a6008400b817d030a)))) (q (q (ReplayFast.packedGroup 6 0x1b9c9eb4d158a3a52d2663c5ab0d825b4a65bc2f9079132866638cb719423452692c5952bdd34361908374998f3434b078cc69a1b3434692856b19495d2e3cd9712a7ff03a48d64d478b264ffa663ccc70ac6351a68acd150ace32b2ba4c5bb0b6a34f2ba3c70d119d4ffe92a85b127fd455627484eb2d0d300e0ae915497f75d1c60185b117f55d1e2dd85b517e15d0eba18ae4ae8b07440d757438cea3052ad1c70d2b455d061bb837900ea0c828aac5af22a95cfe039807506f1272e0d689ca86430c7c1908032ae7b01cc03881b2ae770b5c9bb51838e26460a8aad1552e555ce61d483eca7c323ec9f05737898a5cd60728514ae671d8c3c7573186ea5cbe350870aae5b04748e581f4ae571e5c1d487908ea715f41ac8752add316a4b7457298b624ffc63b572789f632faad3d5a70b115c963428750ae4716a409397218af61522b53c1272d4d5c7e2af8548ac5f1464379962eae3b0c4419156b587465ad2b8dc22f064555762e1955cae331994330971789de10f2b8ac6c129c15c4e38b86c1222158beb178546ae23086c11f570faa5e244ab86c15d0b19594628f9650add315f4b7457038e265c0ab85c1e3035d5c2618c83b906ed5c1e18c83b906e95c162bf912cad431d5cb505703919e5c0642a83ceadff07bcb738190aaa31584aa856fd8d8218aa89ec23722795bee14d8328adf3227c45556878f2a5a1ab7bc15d2d015bd691796f3a21223c4378952eaa931b9caa456f18096024ab77c8ad2ddb1acc48156ebabea1cf2b74c1270a915b9e38987fb0ffe45bc3af86ed06495b96a659430ab6f167cadb56e38a3e161a676c59d0b2633b2b70c237046a2b4a678ccf10b2e164c67d4cf19ac6167467856dfa2de53fab6ec237046a2b62b6dc04b01c6024ab6cc5c30b6a351a556caad1ac6166455a4aad8b26167c55656c98e0a1c04b6456d786325a66b4c80fd06f55b562d396d3811a131ab68c4fb0bd55b3e1329036ad9b33d42cb8d5cad971c7c3908d54ad93096433453dd8e1a4f72b63d53526995b163838374ad8748c439d56c18e7608a4afa4b31845e2cc2b5fc23115c5319e18c83b506e92a36b5f859d0b3e2a3253bd6c118ce169453b56c18b3a167c5394a498b4a2922b5fccf50b4a2ac255bd6bf19fa169455b56bf8b3a167c5484a63ad7e2f842d28a62ad7f16742cf8a5ead7b013c2a35403a3520574a0156bb85f2445268ecd1d0b2e338ab5cc71506325ade396870aad6b0d4cab856b38e26233a3d7c7af0e7153e68b094f8ad630c641be568985e65a22b57c51f1a295ab635a88cea9af535c4644ac9846e08d456451ad8b5646b2b55c19f0585597eb2f8736ad5322cc43756a7840206d2b4fc83d2d3d5a96359841729515a8e2b684150a6533ce2ca85a119e55a8628e94a8ad3f1b9c1914ceb8b2a16842cd8cea9a9315946a4569d882e57eab4dc0e101255a6618c837b2cd205d2b4bc6f70df2197ab4acea72d27155475754e78e26539ab48c23515b55a3e2dd877aad1b1cb41aa8348a44717dc38f9222a34b0e348d25629ac52347aaf8c8bb1142225c392851b0b7657c2b45c3190e660d32afbc2292bed575e2dd95d6a9531c44a54568983c60f3ab43c7290f1959d638f9674ad0b013404c5509880654227a2cf450ebd35062b2856f1a815a0e27580c8ad030dfc18c83a306ed59fe2b7967d822e5812544ca892cfa2a1c2ce8a94acfb167c2d28cdaacf7013404a4a7598ca169453a4a938ad22a4a94ec1ef253959e62b79605a97e58121e6c7ff10b607bc1c0914f06ea05741c693d3079a01e417982c0acef08a419151558e064552b3ac66d0e7159ce41d883d112e1d7c3758536ace30ee43988790acdf569c29b566d8e264f5aaa8c5bb2aa250ba29cd4170a7159ae2dd9458a69b05d49a6558dab1a1e4254fc565153d59a618c9667876e0dd2b32d14f2cc70dd40eb8174acc3231430d565f91e222a463b565d89be1452b2dc72b0cd159660f78ff2acaf57d439d565580ee594e6418540aca3170c2c3564f8e4a170c3d9564da85617aab25c5ed0a2e1cda9e6c71d279959261c29426ac8f1c343878c10ac8b1e54ad95643835a274ab20c1ad13a158fe51d8a1d0b762802b1ed5690c5958ee3868713130d568639095a0ac730b9cb1bc1d707854436393910ca7ff22a49ff563582ba4f62b19c56f27d61cf2b18c56f0e7958be0878324ac5b142c064562b85e60f3a930d2610e7558a62b48d0eac4f1bcc191562583f20322b11c10f02ba06cab10c16f036158661dc9618a7d716ac47888f9112222ec9f5561f8f2e1e32b0ec117234d586e28d8d3cac331cc43c95185a30a4cb2b0bc759296f1c4ca5b5179872648bc8bc932cac2b225c46451a7a32a469c91756138e5e19a2ae6d5cd122958462b7960f8ae23312b06c56517f1582e1a5960983aa040c0ba5607845218aab02c73b2b5323c441a88912b51580e0748514aa6754cc39e55c58eaa5712b00c8f10e7955ee46788d511e245bcabd8738abff07bc0c855fd822e2af279fc6851e7d57eea0b8536abf30edc1a555f7a2de0ca2650c5690ae63282afac66711e157ce28e94f2abe314cc2ab84490bd557be28e93cb22fa14caaf6c5c31a8557ae2da958aabd350e41e755e781be1f3296ec67b25b94fee28d93faabcb45ec45a55e3a2de22aaaf0c01f0489) (q (ReplayFast.packedGroup 6 0x175482381df06ed5fee1c98364aff3166c2f957f785ba0b8c354576381625d8a995c04326554f0e0eb91b4a0ff00b49e1504da09a099483f57f5801222f2bf9c0f10265358e201849083c317fc0f04d3fadb234fc2dd8d62ab930e3441bc837064541ae83582652071363e38995c89aa7363c6a957f186925fbe0a38350afdb0bac12e57eb89da10fabf4c3930795461e8c39224a0f332dca1c9224a0ef41dc2269078a117422c85b877921755f9e39997db0e155eee01c805eaa735eeca9c8ff6afcb08bc13957e3845e4892bf0c34d020e1c2abefc0b301620f0abead7d521615f6e18d97daafbb015405f97caaf7709acbdd41e183c21aa2bedc31d0065143e271850eafb30bb412e4fb18e3a3ec2923c59d248d5f5e81d906d1eca23ac7ed524789f617ca80ad03904c240521b3c3932312491c1b357d5a16a1de484457d3a0de099481e57d1836a06cc0fc91b4af9f1c241a453df8e264f7abe2c39306c55eeea9c9028ac4b07741a3478187260d8c9238780820303fc080870aabc716ac263505983fe58927ecc1d107853ce6138826920512fbe2d5939697b70d5c1a4480ba44a0e4c8c24745947e256c33a8a32895b531491741e18d7e17fc31386bf1fb219ac2ff86bf0d5a13ac1c48717095a3cfc36b864f29c2192c3cd87750b2216a42d590590b9e347438b86bf07121e6c3ba85ab0bfe1ab424884030e1616a40f083c3065602c40e8830d0b02328416081a91015078668e87170d7e0e243cd87750b5617fc3568491005e100c385802500ee11fc18885a90b2208a40f082b5061a02c407391b50356043c1938833107a32848bd88fb0e7a36446b596af2db2161a0f0c5a907121afc1608085033e06940d480c903c20cbc2c08ca1101512b62ff86bf0d5a13ac36f85ff0d7e1ab427586c70166030c17182ed05de1afca7885130bfe1ab468e84910baa00bc20191b50bfe1afc35694f10ba60e241608079045219ac23f8d1d0e2e3ce4396868b0e160c445ed87450b2216a4bdd97c5095a33bc66f8c392be61df6af19224895b2fbc19188391066220487d917b2f9e13ec2568411187e34bc1c9877caf9f32acaf98cbe97df31846368bef18f55f161ab97c4af7735fc66b8d351a125eec20884fb0e92424a3a2c7750e861d142a097bb2f8a5d2484690a3216240ec7d3905b20da133406f97cd841e206abe2ccc5190233e46918c4f08220e4c84157bb9afe335c69a8d0909f65f125edcbdb0b2216a482ccc1920b230025edc7750e8615046008bdb19b241666048bd717d62f8c5f7d7492eb52f6e66c8c0d17b62f945f78bfb2eb53ce611490592f7636446be8d6b18ae362c2da92250e463ce2be5c053017a0f0c1a34b2b8e422caab65c739245e5b2abddd7bb0e7223c441a922518965f2662397c918b1416682c8c16af93170cae65059978230645e5839312093f661c482c3057a02149654f39906620f487d88fb0ef61ce46c8480ba0d63f6481c905910163ce2be3cbe309f62f5abe2c4110ada4352be1c1950332056a68ec7170bfe1afc14286a90d5a13acbe1849108063472be1c3a70bfe1afc14286ad00ee1aa41c480910b56573ca78848d05860b8c11d830d015e039c019817103615736ae695649a3b0a141c483192e0e511c98b8374874f0a14a1b43a5874a0e9a679ccf31a395f062b28d3caf7f12cc3ba57bd8a3a1654bae5593ab260c8abddc71d2f731c846ac57b78b862fe2b7ac2372de9354e3918d52af6b1c042a057b38cde362abd8c6790cf62c22b0dc51d2c355ebe3998660af5b19ec57f57a5882e5e92bd5cbb1046e305abaed75d12015ea6392979d0ef548b639285c30a3e48b43bd57a787060ef40b78376af4b105464e57a3882e105464956af8a3a5ababd0c5a90a85568638695a0af3f049caa4c5a90a8d432eaa4861a8c0f181c86554038b86500abced2270ab1500e47888ef115243eca018588af375dcc92a579982ba5e5e9e88bf8af2b03743e6490f8e3a243abc9c15d27a14f363bf93cd12292e262b4856f17114f462b493d0af2311fc2c3578fa47a1402b00c56f0b361c3c9eb88cf2d421854b00578d81be140abc5c27505495e2644d88eeaf0f52f429b5785aeba20cabc1c417082a326ab7cc51f2df21622bc0c4e30ba15dfe1c6977cad7f08dcb5f577d8e4a147c2e1922d23115dee6b085951a452cb6588859716595de63ca95b32ed21742bbbc08d07bd5a4611b9690aee316a4bb857758b623562bb9c15d035d50b6a169188aee35394380976ead235a445a94b8f8b6a2e3abb7c1270afa150abb6c3570e9d5c2e2cd970aaed70be458457698f2a460427895b2adf35be42ac576789d21742b16c5092c590afe02b82beaecb0ffc22253d18e424f42bb1c0c50a1d55de2fe9576ab4b1c34ad2576188fe4f2abafd1c910d15d768bd8588a80315b4a00915aaeb7104427d856d232346447e157599156224c7e157578ada158465a5755871a5912b3bc3112ced5d4e1ab874caea31b04313574f86ae1d42ba6d63f12555c2e2c98d1aac1f00b40188526abdf233c489877aa96b233c4898780a88b10448ad516182ba5c2a675c79d10be106a66ccceb19b1300e2c38c030b1934668b0873a99b7147446f4cd999b616742c98cd899b7336c2cb8d18a7c31c5c2fe9444994b323c2ce8ca4a7af4f8441e83230dda) (ReplayFast.packedGroup 6 0xe34ac591010c6e27fa318d63f018202f42eb8631018202f42eb8639024e1fba31cc05700a618e47b247ef9256030405e85d7143a05241a9956f13323fca31cd0b70a9e428a318c6310e4a287408780bd00aa014c010856920a23ddc31c817d02ea3ee48f087e9238a243cb2b826121c918e63928a1d0ad2014c7bb8631021e02f4010812702ea3ee40e080f723c21f8c3f794d102cd18c64958a1d130e15a43188127124918c64bc8a1d017a00840be81751f7205844b29681225259644b340258e5a287401286310ad23f72318c0250c621c0450e89890c7255ba4c4c631004a262489487311333281c50e80c1017a015c02996c30bae3d4c2a78fea9313009438086398c72281a3bdd53f2fd118e62af9521144100963988f670c6200944c4899912562484b1d8a1d0e3628fc3aa89d10c7240244f885810b36146c2238557113a228444f8891119e245c45c954d23121dec2f685eb09460e541cb84d1208307c43e64a318af6590231cc631004a26647b389d1125659042bd8f67133224ac01286311312030405e85d70c721ccc518842900aa014c7ae89d1147e261c4908a1d13e241041c68395072e0d1c0a7814d1f8e3cbc0f881130f514106aeb94292082078c087833502a118e67b389991256009451f89872c76287480489f10a36166c3aa89210e361ccc51884270c7a18e43bd97a91226245c44888e7117650bcc2a83150bda0464a6c50098c6200944cc892b1ece59042bd89d1818202f42eb892b147e28744c4870100ae01544e890eb20a227c4c26891711766084a90893e9ecf00944cc892b140d26663968025143a1cc4b614989943a26e44958729137616ec4d64025b0ae00924a5c59d119d009650e8631018202f450087310bae26d438d873b11f6216c02a8053004a252c1e583c903c60bccbeb8335208223ac7b3494b8e621c6c39d88f9117660842f888ef1136285c28f93d10ab207048f092bf0fc60e3cc1540258e361cec39889890be21bfc4878fb1072e0e4c1ca86c7257e02fc05780170046252c4cc802527c60be41178305047e402295fc73b11f222ec477889b11e222a42c9851f27a231dc2f5855900d6132c8fc49898e361cec47c88bb30421c0c4c48925121e0e4c1c6896507060ddcbc989788be323ec42d88f9117607c42f88a0981be0f3a4bfc6a904ea4f624a0c38306ed1bd623f86a68c63617c398985712fe612495f871b0e660d4cc2d838d07463134487870d141227cc51989a90a362504189888f112e1bd444d88f9292e18c439b52bf818202f42eb8701015e014c01080172c86111c2bd91b11eee548404a81751e1a3ee401b80cd257d590eb21890f071a616ac2fd849143a15a4500585d90820d923f3c51b0b3623c447788f9112243ec44d88bb2be250bcaa691a92aca155c2f585ed022e0fdc0de84db01ba07cc3f3842cb0b7015402995c0b0b3058492a58578e6258fac2ac0f901e214d27eec1ad13821c0406080af00ae157c4f391b11fb90d961898364b0a715ec4a0ca1d00a627cca17810f022e05441008940b08b146c2ab497f8e6228744ba80c1017a175c4c485bb12fe015c1a990a292ff28744ba89890b76030405e85d7309215a44bf805500a63d744ba8353308925feae1873312fd570e31e95c2b0a303540f9921300bd27462cd805700aa4144875984d122e22ecaf885eb13a2613e27a8474b09b1c6c3bd863d0e6628c2c25c1ad308d61263968a34b08f27042dd89d2a2d716a48b556c3947e16ec5035461918a27ea4aec59b0ade5b0a012c0c1004a26644ae828528c1611602b80552066155481d584380aa014c38386ff06991e9e3ac83130f4d610641a875906261e9c46785912c5d52bea578736b07f1554476583d91e260ee448954cb073015c02a80530e66603c3838350a7b70e049ed58378d863d0c3155835a7c60a14b6253e38d7e4f8a510c9e713e21584510576f8cba5f6248ec03f12394a1e0e19286ae731e5cb9c4bef81222fbab80c5a92edd1d4e3cc8752ac8f1b14ae74f7587023dd2020c0d100814eb606793acab671e54ad94c4d8eaa3132abbc7132c8d474616d91d0a51b06f494643e781ca0f9a260c72b2aed12fe260876f097d47ee31e91fb1ed55bee0dd97f2a73b117401e805ea56b20443dd805d000a093a476d2b508a64514476801100064e72150c2a12df557a6af4919485431d6c14f82a12e015bee46788d510aa45bcb7d83cead5b1c3cb56542b8bd650ac8c445398e2214e2c19c30306020322c18c59711a956ce394878d05de56ca36ec72f0dba1e3ac17c117232951162d09444b05b03a4910582b8fde516ac14d0cd22e345c48ca582787d660961719474b0470ecc1d880c8ae730dfcb9c582183de167c2f655df810a577ac0fc6a9221619a2c0ed7f70611606e0388077098950062cd9400b03313542c29552b02f04e41a658158e021c0c08658138c02189ab50c5952d41574605c95d0b0231c1c37f834a9aa71fbc3db4ca58e3a354a32dc65b0e153256652859b0b423252c07c7330cc960362ce95a0b01714948da5809a7e207440eb81b0b00f00cc0b89740b00b01cc8da80bd00655d662dd9210abe75d64af957fb86265fea119c233244941e61179078ae53164cb9458038eb22f0a626c7570eb23132c00c07300ea0deabffc76703695ff609280508bab))) (q (ReplayFast.packedGroup 6 0x94a98fc7012f9d4afe26d959693db00f41fc849f13da49f60668060a3f706f406e87d69f031384221426384c64064837825f2079098e7c0826d04c640a27c0cfff04ce3fda790c5a70a913b5638885a3119d3b16762818302fe3b52762cec5030a3e0278ecf1d1d4d3c5e78b8e9a9e3b3ca40c08f1c9e2f3c5c0c08f20a3e7112c1fb820f09b647ea573d24323e62cfa56ccb3915ce08dc56c4c11845e08c46085243a4862cdc3368b3ca48719d433d8d82a3e7361c3388d8aa3b319f46c34fb980763ee28eac27100c946a601d805ea253097419c91aea1d700dc03e50cb84364efa840c38703614146a4a828ca04306ecc285009a92a45a27f9d27d05f53fae39a86969fbb137c2884fc7859a47527dcc26b00b93dde1fd84d308593dce01b805e9ecf01b40358ebe9ebb06ec92181309ea7082c12747cb90ca1f2a7a6c0dd26493d1e27383fd0889234e31a9525102a234c3404f3da79210b4797c00d00264a12795c2e325464462789c4dd09a217aa439c6bb10e53a1e26e86d09aa7354c37190ca9aa75bcc39c4a3f8b62504a519c7b11e8128c6265850294571d8c79f4a178ad24f3250ac70f294a1b8c3709660940311fc36382750d5527fe274849093ef1af4a1349f38b4e131a4f8c1fd075a0fa24f5c35304020fa24e9c70d0b4a57124e8c4b5283d27262d79755079526ee2b2983d27e526e62c28f8c935b0b2ca8349a9839a01cc07491f2933f07340b941a3834a068a4ccc1d123b126560cc8174931300e4079817f01aa05a46a9805e809312540244979865a0ce4bb2496783921534bf9496589b2549a4aec4cd0a9e549a4adc07505ca03224acc4d307f610aa4a2c45f093e4d9a49fc28d044a1a9a492c5e1037e5232491c1032b3d0f761ee83d30ee924861fb844b0a5e106248ac0e509be12d404a88fd803e1242439c5ff0d511fbe1a9952a8fcf617442a47e38afa449a2f8c57f224d154e448887288f74654109d4bd285d07a606b806081831c84a6840159302009400a8213140211ec2af8a1d1e8223ec42d88f1106a06b4390805500a603042a989d312b628cc1a9857b137627cc3f1831906a258fc50b838d0be225741e481e905ee4afa3f1c1ad13a602fc05e83c3135260e49128687046a28aa2a9c55f1e8223bc87d81ad00ae01542dd877f1f620e34363855307265fbc38383190cd2267a3a2c6c329c1030601280150426280423d855f018202f42eb8a1d029a053c3f3847b0c5e157c50e81ad0e6a248c4e9895b0e8a0d4c2bd89bb13e658fc7a088f1112250bc08c81130a36166c47c88bb11de226c47b88170e4217c44ae85eb0ab2155c0f484cd11fa109c3d487e304960bdc3d0822b04e51f9e0d6805500a616ec7d887e71eba3f1c31c8f2e8fcf015c029863d1fd63dcc7a3863981aa23f401c94668aa716ec390855f00ae01543f386390aa6272231cc05700aa15ec4f585538c0a19a223dc55f0aa628747a088f1112206b423d985313a511ee7a088ef21f60154029847a8aa702fc02a80530aa65f2a28bc60527c5084e109974d140d084e00a8025143a01540298517021e0534109892b147e261c1a3834d071a0c643bf9429134e244c4f88841024e0d9449f81611429084e00a8a1d04265b0a28bc015018202f42eb8025143a145c0d68639125615fcc234639829e157c02b805500a658ec51f96c31242261cb20857b13e2166c31c87ef06a606ec4dc81f1137259042bd89f10a36166c39289210abe2564492877f2856244c48a89191122227c42d83c905ee61542ab8931899a1ea2492c9b900aa0e341c997ef0632269a3f7c51b0e4a015c02a80530ab25ea47ae8f73113a136c31e80d511224e7caa646399e563f1c7f58f530072044c31c4517802a157c50e805302a2078cba696c30a2e28c44f8455386320d3228bca3f00aa014c2cd85ed116a43ec23dc9450efd084e2bf984a802b014c23d815708f6030405e85d7143a015c02a805314761d5400a870d0e3a145c9f988ef21f61fbc2dd877f21d641447bb8f1305ae154cae180f1038e04c4109931e8fdf005451d851708f6030405e85d72c7e06b402b805500a643ac8288f771e9a3ec448795c309b610c407881c7275d145e51d80150e3a28740d6847b00ae014c2b489c12c7e27dc0a9859303c611e423a866b09ea1ce428b85ee802b287451d847b00a6005450085bb0ac224ac4f8964102a6078c50a85930fde0e3449285ef116e22a492a815d2e4615142a4893f0e121dcc0b08377134d249602b984e8fdf015c3bf89171176613c8954015947611ec06080bd0bae3cf450e875500ae015402985bb0e4a24ac87590511eee3c4c74389210072154c078815303c628542c985ed116e22d445490fb042631dc92a877f07f6005492b46398aa61c942dd87550b3617b445b88b5112243ec109954d0efe0fdc00a938e88f728ec08780c1017a175c50e805500a6008400b802308f604b40be8a010b7624ac51090511eee42dc0a481ad1fe6035431c82d711d64ddc8409021047e0a3c15a89071e1918e62dd890f285227c2318c59b2cf111ee06080bd0bae009450e963f125618c450389f70b260154029863908f60e341a88319132a0e4c1a989ac88f706b44e080572352562c48b866b117611ec093835309ea24c44d681ef0bdd18e602b805500a6428c81d83473086) (q (ReplayFast.packedGroup 6 0xcdc19d832f1d366364753976507fe18bc994846d1d4a3ac493b82690f6a636e8ef9324b1b3027c05484c908aa134c26d8ea91d6601dc06482e905c63a7474f820f04ca635e12698d5a39a0192c69c26131a33a8419b8e9ab19f0174c66c03d1d49632e19b8e929edb114c74f80df04d600ec03087b523be632c74d82cb1ed9632e2298e9f01be09ac01d80610f7a20c43da8867313218bcc638eb309e213ac7578ea912b215542a58e933193051475658c79d3e09ac06f82cf293e0bf41488e9cb18b0f547505693a26a5a4ac61c3e31d41630606c8060b17f037c2825491b1563a6c06f88d9240222cc26d98990c5e527ca478e9d05d6524475198bd838e62ee74998b9866e3a82c4cd89911d162de09d834ab16b0cc475058b3a2723a9ac58d1e11d2962be3eb928510fe004c24458ad80da01bc74e8ea909be515a7e5c2530f4a477c0008fca9ed718f426d9201242a10b40098f6ab157037c16c82653153114c95f58a7889a3a92c52c8b30d952f9e31a8be7270700040059382b14701bc265886ab143026c032589f90263a4ac4ecea306823a4ac4dd49f1d394e063198451059e1334c4c842d10de22cc9c0589987ee3a92c4bcea1312b051c22a8eacb12718f41fb84db0865192e1b5838922d119163258644b1230e2404281b4b11f32dca1c971a9f93178c7e44b878d6a1acc5c34c6b98d60e4c61e588d81aa07ca8a7c381229d622e2d584bc9e93622c7a4849f1d55622e25284951d514a6606c92991461622606d921ab10f13bcc4352d98e2e4b62c43d76f0cba00c4222588581e21ea2889c06d222552ce0d08c9ea52f153cb704f6fa52e23a26bac0cd2965327e025812c981712545188c059ede2212518c49514612fb63bc8c9e97cf0b64134886a966b03642318c0496435b8438a871916422cd42b0856917d92cd6590871518162f9a590c7170e2a2c845f385651aea08d459a4b218e2e1c5438c85610ad22c82c41cb1d1672159459257699ba239dcbb496e0b10313bc2224c0b8aca302a91ed23d0a0561fea4f949b0585600609b95752fa700442155753aa824064130903caa8309a41378ff6a29f453c0eb83749e733ce4be953f783b205da7fcc51d27ee161a7facff51ff12bf656e8ac915f9545e3969752960b550458254c786ae0d1a182c30530ca531aa64c51b0aca14d2802c6c10b4e606a182ca39060a02ec015900508894a7603880750ec61d9c161511385a61ea2802c0bb00560c1421e866b0afe3de439580bb017201dc03a95870e961d8c9a3500386fe6002800c6bf26893fee36291129f0f00ac2224f7980ee01d4a8b4f558e061c1c32f4f1f8b3e4a7276cd3470d551f2633584570f910c1605c80ad147261fc78f83050f570c34a66430592ae61fc05680b9060a09bc138807700e2019c00c8075005201cc11f98811ffe40147c390031db23fec12e83370662134c1fd8457019a18bc7aa9001085a070416987aa9e3f1cb433587672ea53c56a648f149d9f3b3c7bc81831e3d620605c80ad003200a4182823f1fe961fe33594e89feb09a4138826f1fe9536e26994dab0fb0c64c00587b80ea01cc18c914e9da3060c7684f1d8cd60d5c8ae4ec79d8e3c72c3cce990c2a3a92c3bc07500e60ee4b58587586fe0de2b29c72f0c0a594ac39c5790a9161c633d82352bea48ba7a1c5a71e865bf2c37c75d2c8719ecb21586d8b3e166c54b586b8402049ca1a4a6b8b3a169453558698bfe00bc14293e3266e619e2758490b0cb01d403b9336ab9f1b0cae75863850a0e047ba98618586038c04a585f8c0608ecb7e585da93e3f94354585b87261f9cbf4584d8e2e6132c27d84f1d05615e2759316b0a74964471585188ba39c2c27c4531cf561260a2834aaa5f54bc378861cadc36124b7087151aad5b862b78d44a6c7036406b8e448423082c108832284a3082c1308250964334ac11a8b20980b017c5d1d3630f7d2d365718c0504622d32598d6e116622e8ac26c2b50481612e3788322b0931c6468958478e2e1c5434b48a390ce228a5f3c7170e32347c58d823517cd60f696089589fbb12d40728fdca46748ccb3a55b98d6a56e2460c8c10c3160ae10598278596093ac12c08905895fce960806290bf219c42f57ef88da39c2bebc5f729415f3e07382c4af9703649ce55bd9a5656f46ba45718ae25f2a661ccc32b7a329abe5c5731a3d5e7607181b49243011c490579381761742bb4c54f0a9a39e2baac73306a15d3635f86050d515ce611a84acae5b169c4fb56f387525da4b22918106fe1e5cb7956f586e65664b9856f3b04e5ce2b61c6052cf31b4c35456598e320e2420055b9846e354aa08d4112b71595e385833d0cd1594e369865e91c305844705643846a354ab20c6d32a2158fe2789824ac771b4cb4355c389e213a49d2502d8e5e1b4c3304ff99ff20994130900a9ff33fe4135902cab2f1dbc3b881b0aadf08549df4ff39f7209ac7f9553f8e3a1ad4b7a5349ad0e4d248c0552b8b6a55928b1c7210b62458a067c7252f3a462203ec51b0e4a1dfc2dd85612f3900fe0c2803f019e01f435b936aaa4f03c40dd972caa0f1dbc3b982c0a9b316a4b2954a587f21214a8e841aa91b0abc1835175aa9a146c8ba54139136155a9e6c28506f20dd4084959ea75f1b04316536780ea0ba4c164ebd830a05fc75e532585ae) (ReplayFast.packedGroup 6 0x119c22a803b1d623a9ca8a8e98843f3a5c0e88ea303a63abc0e68e950faa087c2178eb323c2137416d87e93246213c06b91d0843f3a5c0e88ea3039a3a543ea80c5018602f405b8d931b2e087c10a821d1d323a741be835f20b207f45788a4315d6167c0c887ff0ffa1d7c42c8299158e58ac15d40498faa03543e88eb3085e085410e8e991d3a00ec02e87b50f7a1f844188c5f1d460124963992a98bf06dc0eb8c5f289e04ca3e8c0d5036e64c488e8001000600ec3d48e99059e0b543e88e9f26763a7288ec7d501aa06dc88e805d001249ca88ec7d5036e035494491e51d2a0b6c0eb8ea292f31f540618ead0a9a153c7578ea703b2074cc9b8e951d2e3ac406a9515251200ec74c44318fd621c421847d5836e030c3ea948f293e3a64c9a8e9d04d6634c759806d05aa3a7c7498ea1327a0cc49ba89791d563a5cc7d80d9039a513c3d447d5a23a3ac40db862f0c9e194c7598ea709b664e474981db03aa07740e78ea31d2a3abc74b82db0ef201ac06a87d4b2734474758864f1d66194c75384db32723abc0ef81d3327564f6750826b1d3e0f8c1ea993b92f23a5ac9ccea70aaa3acc31781b7026a1fac438992d0866016c00680110f520b6cc8e511d8162030c1388ea11d3e0cdc1988e930092447474b442f81860974327976f085e3a9ac9bc1dd03be074cc9b8e92885f3ac409d8e93085e155475781df03a664de0248e96885f030c09d8e931d62097431781b7026a1fac8a288710f76115c0318007085d64d674c826f04d664ae758992b1d3d172e2a589650b9664ce458886cb263136c26884d71d4e3aac754992f88d644e28e8d1d11d3d64b62aa8430a50f4a1c74e592588e214524bcc0491d62035475180c51b2a1f4474c826b1d3e3a84c958eb3324a3a9c3298978b25702c4061864f26b20c34a4f8385268164960db82db09b664942aa8eaf03b23a54a27992980d61ea2c92d57523e201b4c7bc00d1d3a10cc317949e8fa3012475880d501865454a478ea70c5e193c75984db01ef4e7c752404981aa3a8c0db80f71d6601241378e9932523a9c3e88eaf03b2513cc92404981ee3acc06a81b731ee3a6401d928900ba3a543da87b703b21f844308eaf026a04c42aa854d00223a9c756865d28e23d1c2358ea51d52012475558f781ee3acc06a8ea332523a9c22b87d100ca3abc3da81d90fc262c2bfacfb91d3103de06a80f71d2a076475784dd31ee06dc7529277293a5fd43da51f781aa0f1c13891f7073d64a6061865d291d1f4606a81b70162030c22b855509b21f4416682d31d3e3a74c93c2ab061103de07b81b7324b5274752592381ee01ac0db87a8b1ef027416a82db059e3a747518e9f03b6075c7498e9526763a6401d826f25114cee1db946ca5fb015c18280c928ae0b1c17582e11d3a3a6c74f820f25fa093c40a88dd26755a4e16c8269099213b427084e70d9e3abc7558ea908ca0364c5185c10a09317e10e8e9d042a3a64014802331ee197462f96931d4d63de10e8e9d042a3a6401880290046620475385551d5e13c489a878b03be63dc40f8afb01d9648632e9880b23f0c14c8c991db16a3a8ac8cc2cd05b66462c8dc2c905aa646674f8eb301d6139495759178a9e04c475681bb322b053c74b5913838e6372970d2e11d416446a4d98d31d31643e07392dab21b132cc85c3f90909247e48f8134b0f3002409848d39d3261e4469590988c23a9297ec3050c6e18d475392fd1d65641e0e39321241204dc90a800f04a94c86004800b2641641612a91d32a193d4e1308f52b2070f1c45e88012452213c19b93ab25f23a4c1ad8e950f52623407798e6b20306ecc804c5f8cba3a9c3278eb1019600ec22b826f00c21ed43de8c5f10623a7cc7fc2c905220bf262fc0eb1d56317c26684d11d4e19747594c5f81ce3a5c0758eab01961f84433862f00da63fc75388e90022317c05282d31d460d040988e9298bf317c45e99019d2606f41a08ea2b1ff03ac755803b0ca63ac423298c10c5e08a43da87bd23be2344c7f8e9b0ca63ac4137846530f21a02c7fc20d05a2098412758fda39a0182c7bc0eb1d5663ec06598f71d3602ccc7f8ea731fa0972c7fc0e71d2e06ec03680eb1d56032c22988ed0aaa46a475787b523de22f4c6e82d51d464cc475958fd806202d422258fb89961334c7ccea91e8e3a9ac7bc2d126ed3db60df8f6d1d2d63d600880130266474c12758f390da21bc8a291c50266003c1274f119e2221b2c78c34123c23a4ac77ce9715f2032c0ad833706a60ccc74d8ea305ae06f445e937700da3a64c76ce9d31d70aac18358e59d5e63942a598d91d5963a61ad98e782fa05cac72ceaf312e219c57c80cb085600340038ea100be0cdc19991ef1d3651fc75158e381d63aac0738e97019602d40588ea528c64e7422e87bf111a14042f198e18ba23abac6fc1bd059a22f2c6ec06d05a6482257cd8d915f2636e0a18ea0b1b3051c75052b9a39a094a580c2cb05a23a7c95c8e9c95f7139497d4af9899236540ad833706760cbc1998e9b1d462bec57c82691d563ac426684d11d4e3acc326976495f7027c2648ead1b2a056c19d832f06663a8c57c8eab099a118c75380652eca1ed431798da95f33a5c75698d901d63a7c0ad83c7066e0d4c1ab8e9b04ca2c0457c856915f5636609d8053013e13247568d9502b6))))) (q (q (q (ReplayFast.packedGroup 6 0x16140b587f510fe64462418ea4b20b0b6436c8eb296030b64759804909ca2c02b97d91b05a23a6a3c4c7892e5d62760e583331d455a4e0e481bf1d26636c74b5257899e036492b4c05806211147a3988108823aa47598c051d36087411086aea8c707240e5989c980b13b475784c90412301446e8eb0a23706fc88d48dd8c6a0b64134824f102a223446e9692980b11bc7568ea528c6177c1fc8c05122161e63638209006218bc304873304b2198474d82d904aa477c3da98fb30f23aaac7dc46d2651634e3478ae71d6162c616c85550c7a64128fbc4d109b6135c7558ea71d5201dc47a439f8eee3a5c0dd80cb015a3a7c176804901da3a841988ea332320f1c8fb839f1d62212c32791ef2feb523cbfa525d837603bc001944f31ce4972c4dc1c723de0364c6e8e9d0f6a219c0048011117a0b5c74d949f0c5e19744748ea6b127071c06c98790f6a47bc43387e102620024008954b1d66621c75384cd11d26374317989ab0f3036487257d3838e03640008007000600ec0988e990fd61f94a4d88710c5e23a4753865d1d66552e26882db24114e1e74e806d0f6a22f4750924f9d46071c74981bd223f050c74b42778f6a219c3db844726fa11b47518ea71d4a0b5c1fb87d11d3a083caa580ef04ee0b8c75984db0c7a10b213bc7d11d3a4df475187bb100e1ed440c804926ea4e1c88f83c5051e3a5c9278277037a0d6c74a98e703e51f4616e87d0ac5709940f455758926174aa3bd8931d4948861719220a4970fdc26d844b0c5e10b443887bf007a47fc74b924b1d3647cca33c2651d3d492e01e83f709b6112c317842d10e21efc9258e9f26ab035c02f5335b1ba3a72925c44b007a47fc9258e96a3ff035402f51f38c5e3a6c16c91f304c23a8474c947705563a7410781431d263a942a7825523fe624a8f9ce9b1d42447c16e8e9d23e63a927b7cf6f039606fc7518e97318a4d527b7c45301b2136c16a806d25a622f43eb91450f6a21c499a8f6f0c7a3a6ca4d8e9900760184c888e930aaa4ceebe98de89edf01b416a84db01b21f5c43888bd0f6a114c7b7533581b21f5c43888bd0f6a114c3178f6ea56b0b5413c481b8c5e206c74d82df061a0c241c2987f0d861a3c1aa8ea0903718bc26680d9009218f475984f105c6446499887771d464ad495b80c91d3a01cc107881b1d294ad616b80531d26071ca9e83c5073e212c93787e530f24b4a945d49f1d354a1e036829110554a06aba842a83b7471495040498092076c755927f88ba3a92024c1db1d56036402484cf1d5e07740ec8e931d2a47848f3d1450f764392024c1db1d560364024806b0002002474a81d503ae3a4c7519467271d2b1e3df888d121901265638e9703b63aac06c80491d36479c7598ea524fe0b5c1688ea31d3a077c3518eaf273a3d242f19334a4ff3a940ed8eab01b206dc92bd20923db47bc9ce51e783b63aac06c80491d3606dc16c91bba41247bc872d39d1d492b1e0ed8eab01b2012474d81b7039e07340e88ac71d253cf635192869b2f47b402f4c5f88924d0a563cea31d2a513c16b9928885f136479e8ea683b7012474d81b7085e3ac45638ea303a2076c0eb81df1d2e3a4c74a944f1d5e03540358c5f1b2e3a9c79e8ea126fa3a7c75282cb04ca00f48f24f3d89ba135475990e51d51365e5638ea303ae3a5403581d11d2e03540ef8eaf03b63a4ca2780491d3606dc06184d90aaa37a4827928b228a3a7c16887bb1d3a49fc3e88e9898bf111c2368ea51d4e00f4a338de8958f10bc75880491d3606dc06280b101860b5c5638e9303aa07740e78e951d5e3a5c03580d518be3a7c79e91bb1002365a8ddc1b7290622f475484dd09b23acc753846d21cb0ff482f4f3d878a4dd262fcac71d26073c74b80d503ba3abc2178eb100923a6c0db80c5016209941e38c5f1b2f07dc2f08d938a2a11c47564c5f958e3a4c0e78e9701aa075474a806b03ba3abc0248e9b05ae06dc4008807117a4ad426c862f18be3a9a563c1b7018a02c45639257026a3a540ec8eaf0a9a155475692811d4d2b1e0248e9b05ae06dc06280c30fd2451442791c5158e09841328e991d3e3a849c39375223e0aac1e28e971d3a0e7c06a806d041e4a843bb91e70c5e44647594ac780923a6c0db80c32ad6439495d80d71d323a7474f87d185564e1a217c0491d3609a43e880d51d2e073c0e681d11d263a54751842f2376451400287bb0fa91f466c980491d3609a40db87d11d4e18dc22b8f3d05ae3a8c5638be7a39e01923e8cbe71d52012474d82691b2e3abc6c987d123a349dc75247d180de012474d87b523de1f84a3f87d11d452f9e0248e9b04d2364c0db9139088e3a9401e8be71d66474416893198d463a728e8c0491d3606dc8f2806b1d2a0754c4f4be784d20b645f3511d8c0a1a8c3304d9380923a6c1349909013e365c75784d91d4e364c7dcc7b500c9365e0248e9b036e07740ef8e932ad63a8a6c9d1df0152012474d8d930c5e094a6c9c09f00923a6c0db8d931d46317c75781dd2ad63a4a6c9c1df1d5e317e26a8f471d512bc62358f80958f06dc0ed81d703be3a4ca2793191d5d0bfe16782fe92f3035c7dc47d5b212018a217c1cf039a10ba3e8c1db03ae10bec588e92809362e4024421f8ca60972024ce930faa06dc061821f01aa01247568979026a45143dd806500ba) (q (ReplayFast.packedGroup 6 0x35c7f08e9e9ebb3cf41338ea7020a3a4c01080270092132426d84d9099a3acc7578eab05da60b496780c9073e4b5a086d8b5020a0574c0a810d01b2035c7558e9f05be4dd418e834b07c6035474b410d821a3ac432782671d4e3acc7aac4db1e7b0414749806b038205ae07780070f510436751815d04ce3a9c0828e930042009c024866b021a0bb42e48f3d09921334064927902d53cf6082826702ba19ac08682ed0b9218bc74981c100d63a9c00380ef0042009c02492290fae22f4969884f10e21ed48a28de91d5e13c4064816b08a210b41fd8ea92ae63cf2086d8151eaa197c382810c9603138475548db807a036494c85032aea3aa2322c3711d39099e13384ed1d5e041474984c90392138475580d901de001c2738ea900de1ea2133c02f087a19148a287bb11b63a6c1338e9f01ae0d1475580d721c90d1623691d11d61099e016804904ce0b7c1a248db8c8a45143dd87e9238a111c00388db16023a7c04f82669603111c00388b104d23ac423690e51d5522c6458806091b70994b1588b1800a0932322c645020a3a4c43fc0ef02611fd64aa929a8d0309a49c187a484cf0414749800701de00bc34082e305be0b8416e8eb31d363a8c74e81c700da099c90480d91d5610f42368eb10c6a4a848e287e9271d1ee68e992a08d030414749800701de00bc01080270092365406488f50196039c7558e97037604c43d4914500d600043dd8e9500be0424085844708ca450c7584645820a3a4c0e481bb03823abc74b93b31d290d168fb8eb30cba0972133d21526164a82082c02f0d023acc08288b1068a1a0475982e31d3e0bb474d826505de3a8c06b80071d4262540a180650f723a5a082c3450d023acc1768e9b05d23a741718e9f05de3a8c0818e95020e04146ca862f0c8a3ac41338b008d0321fc1a281031d2a01ac0838105000e36543408e9f05ba0b7c74e8e9b11b620343fa862f23fa09a47588f5d22823a9a7aec4db0f9e035474b91f331911fd646d81031d2a21fc03580070fea1f3c743cea101aa447a46dc1031d2a0d143408e9f05c23a8c16e8e9d06be0b7c74d820f000e236a340d8d104ca1a02469c90b1d4521aec66929a8d03035c003802f003600b443584d109b61fd47558ea70c5e4ca4c7d84471d4a3ac49d388d30f7a20c446882fd25521a02435c0d710fe040c74a806b000e48241a280c7005e21ac75398971ed521ae222843d0c5e111c435487f868a031c05981031d2a041c0828007005e0084013809b014e07140dc81c31d5e3a5c751913528f60bac7598e9f1d36099443f8ea7257e62ac22388b38a2a3aaa43fc0491b2a4bf47589141088917369be8ea0868b0d14244cea306663a821a2c1031d2a01ac00381c3068a17242e684c909de13c427587d71d4e3abc754887f0b0a0fec24445cd868a17240818e95038662e474d806b020e041400380491b2a173431786550c8a3a9c758826916023a7445986a31d5e3aa426c8585315d2c06003820f06be47f440688dba40a09ea459c6a116021c2a2e6c02f068a236c2e481031d2a62e474d8105020e17340248d9516021c2c35088b296031e1c2ec48db868a17240818e9500d6001c0e198b91d3600bc08281070b9a1f5c43f8eaf11b63aa42c2848907f622c246dce950d4622cebe68e9c8b9b173475784d91163620475345cd9b2a620475385cd09a63aa22e6c6df0d3e1e1c38545c98042009c02480cb01b203242728eaa868b040c74a81c331723a6c00380ef0042009c0248eb3068a032c06c80c91d56138427184df1d4e3abc754863d0ef216142e6854b1d5a172446d8e868b93036475584e31d5e137c7548585013e478c45881690b9207b40a28e968b9b5214c9985cc868b3acc1a281031d2a01ac00381c331723a6c3fa87d710fe48a4459802f16023abc7ae863d0c6a3a9c7588f4731f63aa4755858532213d763bc80071d0d2c063fa802f267a3a9c75098b91d3618f40818e9500d6001c0e1920923de4804c4a8d968feb136c26b98f8868b3acc0818049068a1bfc39787f5099213744ccc5d71d5d1fd63178eb31d2a070c1c6806b000e00bc00d8021005a48a445986d10ef23abc32b84e92b861abc3b886bf2e820a3232bc0490bb10d1608381051b2a1814385416b9d5603ac74f845723a9001e1a28eb30cae3a9c00380a901de009c0248d95063a1fd4317864f0da61b540b58eb1020e3a4c2ec8eaf1bd24e543f58ea910e21a8cc968e9d08a25cbc75547f5800e0b1c016825c8cb74e9435f948d07460a321a2c2db068a3a8a32bc007323a001c01782db32423aca1a2d8b5000d05ae32b865a800f3a6c16b8ea3068a0b647598007255a3aba003ce9b05a23a7416c8eb30d463aa416b8ea313320dc474a835b05963a7c0138345004251ec74b80a901de00bc2c2816b0fe21fd48f7887f0912001c1fd8ea72e2e111c8ff49999d360b2c74f8049004e0b1c1a282d71d460084a3d8e9701922c0475582d11d3a0b6475980a9013a00bc0168d9522d20c0c9f8831d0f161e243698eaf020e6204749983f1d4d0d160108e9b16023aac1688e9d05963a7c16b8ea305b23acc04e82c701de01246ca84f11d5e6414c8d899907860c7474b83c507aa1a842f197e1068a3d74749591b85b23acc2758ea909e23abc0108b011d560b4474e82d71d4603bc1ad83711d2a) (ReplayFast.packedGroup 6 0x510474c42779d62139407587b90a2a193c74d862f088e3a9401e8ea12b3a4df474b8ea301aa47fc16b87b504ee477c7a98e988f730b8c0758eb109ca01244538e9b1d425674ac4937d1d2e3a8c18481bd05ae1afc28a84471d4a035401e805f04ee3a641618261256e014cc4f465b9d460f1493845c98a96632204dc30501ae3a7c06c8eab0092176447a8ea701aa3a5c749809b0a9e3ab40a78ea081373a4c18280d71d3e036475580490bb223d47538457013e026c04e85c91d5e4b3c02a8e9b04d218dcc7a98f308591726749830501ae3a7c06c8eab0092176447a8ea708ae027c04d8f110b9264b402a86371d35195ec618e968bb3035474b98db1d26035c74f82df1d3609a41718eb30c6a0b7474e91fd23be1ed44089145013604c400187d48b93012406580d91d560c1406b8e9f24423acc47a80c91d4e137c13383fb1d510d0e2e483431d39172617584d70d8e11fc10e85c91d3e196ca4f45c9843a01d4175806f000e0bcc06b85c9291e0d0474988bd03823a54a3e943d0c961afc16245c985d60154433806f0c5e194c75383fb117a10b41a08e93121206ec7578e9708a64b34755434389ae21dc1a184338c5e1b2a1a1c2eb0fc22064003804904ba082413d835b236a63c474a42b7a36a3a52133c457287d076e0df948282d71364753846d085d0416075922081df3a5c08280ef1d3e015c75384d31d52027c05480551d363a8405f80af099236549bb8e9906120adc7b884b10a2504160868049020a0b8c967410d800e00a400c802b00ee0c147548eb109a63a9c326846d2a3503be02a80ee820b3a5c74f81050992012406488eb1d360e7c2648656820b0bb4077c8eb1d35001e6ca82671d4e043474a81090216001c26d84d909a63acc7578ea90d3e1c2c3c39046804f23ac74f4007821a3a540828e93000e03bc010802700920d0c757816b03b610cc7598f2f09e203242e48eab28be4b7c74b894d1d3d17262e485d91d2d17261338ea70f723a6c2298027004210cc75983431d5e58fc74f8815135a18bc0828e93000e05ac0ed85c91e5e4acc0e393311d4520562198eb30f723a6c1a18eaf0042009c2ec8e972c7e519a2ecc1db08663acc79783431d5e17240b581051d26001c07781bb026d10ce1a18eaf03b617240b5810d1d2a099c75381051d2600842198e9f25be3aac2ec88ed1d2d17660ed83431d5e10cc74f816b020a3a4c3dc8e9b0b92001c1338ea70c7a3f82219c2671d4e1ee474d863d06863abc0ed85c902d6041474980070042009c132843303763a5c96698ab1d55076e0b587b91d36099c75381051d26001c0ed85d91d6618f4c838ea305c20b9c74f8e9d04ca47f440a887128ed076e0b587b91d36099c75381051d2603bc04d80d71d3e0b8c16e81331d663a743f4863d03b517660b581051d26001c07782ef05d23a8c74e81c7234505ae1a18eaf009205ac2e480c70ba105ae1338ea7020a3a4c3dc8e9b06863abc0778021004e05ac0dd81c71d2e3a8c7b58f5d1d663aa431e83fb0bb24b3475588e910da4514c8b8ea08bb3031c897416b820a3a4c00380ef223e05ac0828e93000e03bc3d482671d4e1ee474d863d0d8e0d0c7578021004e0124036806f145e3a7475484e901924b5c352961282d71ee474d83431d5e099c7538049018e05ac036806f1d3a3aa41748eb30bb21a9431e9613145d05ae082816b1d25091e12392a08f730d0c75787b9018e01242e8511f9d663cbc3d447b9820a3a4c1a18eaf0b92001c07787b90f52071cc8e4f6b89e21e2c40f4f5d89d244ba3dcc3431d5e012403797671d51172601080270092032c06c80c909c63aaa1a1c5c91d361ee417581051d2607241338ea70aaa043474a810b0212001c0778d951eba04dc036806f1d3a3aa435283430e153d760168f5c8f73172474d802d0f72035c74f82df1ebb3d74317825c8f733a8c3dc82671d4e03bc0828e93039215540868e950212001c09b8f2f1d660d2c398877914151ee61338ea701de04147498de90fd621c43f285c91d3607242aa80070f7204dcc6e98f68f73043474a810b1b2a035c74f82df225218bc7ae45c99ed63a7c1338ea70b923acc31e87b9020a3a4c0e48555000e03bc7ae9321026d1ee61338ea7020a3a4c07782dd1d3a1ee46f44fe1b20e3a8c75083d5247d17267b58e9f020a3a4c0e482671d4e155400380ef05c617247f04f6b820a3a4c0e482671d4e155400380ef01ae3dac7598fe19e5e04da7b5c0d7020a3a4c0e482671d4e15540038f558c7a09942194f2f80da01bc74e89318d463aa2219d3c91e5e10ca086c10d1eaa3acc0828e93038201ac1338ea7000e03bc010802700920b8c2e48f6b019203ac4988eaa9ed73d5475981051d26070403582671d4e001c26484eb09e213943eb8ea91d5e3aac43883fb0aaa114c215410d821a3a7a79ed3311d5d04367b580d7021a3a6c79e82671d4e04147498021004e012426484cd0192517c4758e969ed7035c7aa8eb304ce3a9c02480c71e7a136475786db0bb13d567b58e9f01ae3d527b5cf6b018e099c753810d1d360414749804905ba3a7410798b131c13d561338f551d4d3dae1338ea709b6043474d863d020a3a4c0e0806b000e03bc3d48f5d84ce3a9c0828e9301de00840138049019603640648eab09c6137c75793951d510436016810d1eba))) (q (ReplayFast.packedGroup 6 0x1c02482ab256e014421a8c05227d08e605584470136099c74d830106723aac06c828f0c5e3ac431e84cd10363acc757823931a60afc74e86a305563aa474c8261007601843da886712b2152c2bf8eac857f3abc06c806d05a2083cc628ea30396486211cceab099a108422380d9051e183c11c8e9905563a9423a8e9d07ee01b4c628ea328fe48047508f2f085502ae04d82671d360c0419c8eab051e18bc75886950d22183c0558ea70c7a114c40d8eb304723a6415598c52c8a4464275933684730984105803b318208e440487bc8157026c31782671d360ce47558049283a0afc27680ab09de3aca055ceaf1d52132c03780d9078a0b64c628ea30ef2072c05542bf80ae0afc06443398c5e3ac4024816b1d6618f475384e111ea11b415fc02b087d099e317809b1d620b7ca4d949f04ce3aac9ba8309070a0b0c361869131a611c48cc42678c5e026c758949f1d3a01241338eb305be229c15f8ea71ede206c757426785be4d6418683850d7e61fa04dc305013618bc8f982671d363dc4a4d8e871d3200ec15f8ea70c66115c759806109d613c43da8ea91d5e219c4ac8ea10aaa632a15fc2df1ea62c02133c09b060a012431a86371d663a9c17182be84a3094401d98fc81373a84133809b017e499a04dc0551d3609a4029809b1d460b5c4694267860a01248f8826704d247cc74d8ea1255e0ce419b83310992026c75284610bb24e7c75345d99d4a3a8c75984ed09ce138421c8eaf0f2612fc7a48bec84cf47c475983050092099c2ec8e9a84cf23748f88eb3060a012495784c91efe3a9c83d8eab09be138cc8f8ea91d5e0fec133886d24de01bc22b82df28c6481c06a809b1d2e0d0432d923ea0f7115c75288b1007a21c43df98c09eff001c273843b1d523dfc01a8259227d3dfe16f8305009223d4755846520f52376182804911ba3a6c7b882df29363a647438f7f1d4e23d47a98eaaa35f46bc12e4f7f88ae00ec2648f7f00c23aa43da84e910ce3abcc9698ba91bb47c475983050092176646e92b701923a742ec91fd23be1ed4c84806491bb0b641828049018e132474391f71d4e23d427684e71d563abc7548465314623740e281cb041e3a547518e9d06e251b41058e98a3ef115c3cf4e879d0e026a8f8c30500920b8c8f880c8a3e709a41378e9b29363a628f8c049060a041475584eb1d5213bc753929f10e21efc23280d9319a017a8e9c3d91d2d474697d8ea2a3473a7c74c914385ba649a894c2cf2411444e184828f25693f867f08172801b13340dd844f0a9e444c0069800a227113c889511f82e63a52889c1bb0a9e4a02458c4cd08924c0a2e4cea71d360b2c06c84c931563acc27584f11d523abc03784530b9248a445e91c50f6a22c22e4c1bf03923a5c74985c912b221c43df80649edb0bcc75984f11d5e03642648215043a3a6474e82c91eda4a1a136ce9f01ae097410a821d1d323a74136921a9ea7526c74c803b1ea6139c754821f1d621194137907ba5323a9210fcc05043d3d4e7a98049114d3dae27684451ed63ab423180d907ea0ff47528ea90996302a7b5c4ed1ed64ce475284451e8e11bc01e802b1d523ac47b88e9f04e24a627b8c0491ea64aba217c42f1d413dae22384651ee23ac2217c42f1d3e0b7c169806d3202035402a8049066e25347498eab1ed647c4889944f00e64b7c47a96949ed703ac16f8049099247dc957810d1d6510be169806d3202035402482f3109609c47508eb132063dacc66805f085e3a927b5c3c70f6a3dac4248fe186b64eaa217c447089a10bc7538eaf1ee3194c99c4f6b800e01243da87bb1092201c97c988d31ce3a52425d9011d3e035c02498b51d460f1c4258ea1066e3a4cc67925d24e5212e06b835b2756212c8f798ce9ea703ac6c9ceab12b73a844a6c33706623a4cc498ea29263099406b91ef00c9234e74981c7313d09de26d8ead059e035c22a82771d3a01b440a8e9b04ca4afa40acead08aa0cc475183371d26153c0e3980084ef0b3c06b8277293e25323dcc5ff0c550e7e01d82cf01ae4afc0308e9b0f6a015440c839e8b973a740de98dc873f01241679441257e3a744ad8e9a84ef115495f928a82d7234c13b8e9f1d62139475087b9073e3a6c13282cb01ae172c317864d1d4e2054756816b11d3629c3cf416b82d63abc0778930902b3ac431788d304ee3a7c2728ea10f720e7c74d82650596035c40a92b900c9172e46982771d3e3ac42728ea10f720e7c74d826501663a5c06b86df0eee23a49c48ead00ca1ef44188d9308da3a9c752890b1d464cc4757816b037e17842e54d9386ae1a52474c447102a1a543a48eac873f02cc32786df066e0e7c74948d389ca3ac402488e91d6213944698d929e5f1554498c1471d25234e75882771d3e24c416587b91d2e035c27280490abe205403287bd10623a9401e88d312163a8c83d80c91e5e01cc0dc8e949e5f139402480c9315a04348f248d385de234a498c4e5009224c24a6c2651d351ee6272804901d21ee4498c26511d33a6c3eac2ed0c9e229a3dcc9311d5a03a406b84e50faa23a474e87b510324c9c74d82ed0f7124c607484e5324923a6032881588be3a923eac0e909ca012403a82e926ce4b6c02b81ad1d263a9c40a8ead0a9e019496087d4902b11c4a9647d592b224c23dcc04900aa193c4ad948f1d3a) (q (ReplayFast.packedGroup 6 0x99406b92bf09b63d542238555224a3aba123c09b01563a6c165826501ae091c759863d09b628bc3d24247843e3aac04d80ab1d360b2c13280d702d618dc22b90ff1d521a8c74e98d523f9087e210809b01563a6c165826501ae0124c5585c908a61334759879f0c5e087c74e807505d203240298e93048e246c93d4247838e3a8c0e48f3c843f02ac74d820f08a6026c0558e9b0596099406b98d68157026c06b80ab058e0bb41728eb31d3a087c75584d104ee3a9c22983431d325244219809b01ae02ac16382ed1d660b9474e821f1d5609dc75393811d62091c268806d1d420d3c40a4277848e087c75580ab05da3acc13b8653067109de123809b043e3aac758827108ca2c22123c0ab05da3acc04d821f1d560b9474e806d05d63a8c1638277088e134406b98cd048d09de04d80ab058e0b9474e821f1d5601b41388eb1073e09dc753439f8ca617647b58eae84ef3a8405582e51d3a0bac751821f084211d42179914843f02ac1768eb30136087c1cf82711d623a8423684711d4e3ab4752924b04ed0e7e16382ed1d660b9474e82eb1d46111c06380d7073e3ee403680d7009221dc45e86cd03961ddc4cc439f85da3acc1758ea309b6135c26e8ea71d523abc2368eb11d4a4e9c3de883112163d7474b4343807609ac03087bd04db20c4c7f4267a3de099a10fc09b043e3ac41388ea508c22c22133d3a71d49087e10f92bd1d4d087e10f80ab05da3acc1728e9d05d63a8c04d842f1d2e3a840a78276848f62f494d421f81560bb475984db05ca3a7403682eb1d460b1c04d80d70c5e3a9401e83f7089a4edc31784db01ae3a84752844d249610b47569201028e48240e38e928157015404d80d7009202ac75591f51d5201bc1238ea7043e134c1fd827104d605ac74c8ea11d66523c1988337059e18bc7518e93038e482490098a70859091e0558eab00aa012427080c900560c14758865308da4dea10fc0ab1d56015404d8049043e3abc27180c9060a05ac7599125088e0e7c74c8f79291d087e0558eab0136087c22b845502d63ab47598247037e072474b81451d25091e16784d300de035c9049201048e2424c5d4247859e035c9e387b50c5e5fd211cc4930909087e269806f01563aac02a809b01ae087c758816b1d660b3c11c9207253618bc01d948f1d3108e60e58ea306863ee210fc09b00920c1406484e51d6618cc167969321fd02ae02a809b05e601240558eb1060a03241368eb108ca026c138821f1d4e10e4584421f8c5e119404d80d727023acc2758ea9253e21c43df91d48157026c0558ea7099a087c317864f1d660b3c11c824704d63a64a4886ca848f633432b42398f6a219cc4c421f81563a9c04d82f30092523c74c803b04d6195c3de8831318e09747b688a68157194c10f409b9d3e026c758823904ce3aac0558e9b05be194c7a940ab84ce3aac74f823900ae01242e680ab09a2132c7598ea905c601dc06440ab8faa172c74e82d100da099c75580d91d3e02ac12347d59d423a7c9a5924e8b9b172c74e820f05a23a841338eab01b23a7c11c80c7099213b42778eaf1d661734c4e81c91d25173603692291042444a2e5c5cb04c2468a2e5c2671d56036474f823900ae02ac0248ea10b9a4adc2e584c909da139c2778e991d5e3aa4759820b00de549416c91c510124a122e6cea104ce3aac06c8e9f0472015c055809b1d62012474e806d05a247f490a91c50faa173406484c909da48a47578809b13a542c74945cd80ee17344a847d59d3a01b406c82e305c23acc751924f2a951736323864d0d5d172e8a18e9e85bb00f415f42679d3e026c758823909c211b428a42398156026c753887b04ce05ac75982dd0a2a3a941fb8ea5007a111c26d842d10e21efc11c42dd9d4e3a942268ea70136099c75283f702d63acc26d80ab085a48042e687d5061a3a8c74b82dd01aa172a3eacea70136099c0b58eb309b63ac443d80ab0b9a3a84751851508e2050c7568ea51d26153c1fb81c7123d099e43d8ea70156012475588091d521f5474e8075256e4abc74d88b300a63a4c1338c6305ae206a133c1bb038e099a3eacea701563aac4048ea9253e21bc8e287d525423a6a3eac275101221ec04d8eb100923f943ea86ae90133a9c75584cd01b221ec0248077255e3a6c40488b31d3a0c349658ea105c23acc751924f31ba485490b48b3809254f495b480990f6012403b92af1d363a9c05588091d664c6426680d91d420f54751924f31ba48549504809899a114c06c80ab05b220241308e991d420f8c1ea8e971d4606f48a18e9d270e63749008d9690f7031c970481bb18a3a8a404c0d93151195e22998c0857f117494c4267a3a63a8a055c2671d3602ac9658eb30c7a3a9c15f86571d56196e27085148caf026c75880ab25963acc1338e9b0c7a3a9c31782bf067350747548ea509ea135c01e845d1e9252943078690857f026c75880ab25963acc2368ea50c5e3d1c75584d101b23aa47a483f9090a47b443d40ab84ce3a6c31780ab26b20c2475980c7058e0b8416e863d1d4e3a9401e82bf087e50741fa8ea91166135c06c845d18150afe04d8eb1088e11b475580d909a24e1c11cd1ff0cad02ae1338e9b0c5e026c024830106723aac05582391d4e015c15f8e9d00da0b442ec8eaf09da3e1c06445d99d4a5a4c92b42bf80ae) (ReplayFast.packedGroup 6 0x43626781cb117903de177947881df03f44ca40ab81b644a2054c7652ffd029e06e9370814b43f4a348cd481371b7c27586ac80bb0124001402780e20e0c013404981c60ab4a374027811a601a003c48b000b1af49d24003804e001c74d991d000603ac75580071d36029c04d8e93000a02a405280cb05b65f4c759805d0f6a626c92d40079d42026c7498003019602ac74c803b000a0b5c75182d11d3a029c003804925123a541b891b48157001416b8ea305963a7c1ea82d131d9029e00280a71d360b2c16b82d104c23a7c7518e9d1d323a841ea98ea814f001400180ad009262d475199191b25009e74f8005059a3a8c16580aa800b00140778ea7014e026c7498003019602d407b8e9b004e13442658eb31d520ff4409826926463ac2013c09b1d26000c755945f01d6009c74b40f7800603dc74c810d1d56517c0758e971d3e09ac425410d81de3a9c26784d11d5e3acc32e8f6a81ef000c05980ef1d4e085404d825d0cba3acc268993128be054a077c09b1d26000c26684db09b23aaca2f8eb301de3aba002c0f7000a02aec5a8e9a800b02ac00180cb02d63a7c10f83c5000a4c343de40058156000c065805d021a0004002421f82d63a7c05580f701363a4c00180b30092087c00281c1039206ec74a8eaf1d2e517c08687b50f7e477c44682471d4e62ac759878b07864aec32242478006026c74981bb1d2e517c055824711b63a92123c00301363a4c0dd8e9724fe517a086c00301363a4c0dd8e97021a517a002c16b1d3e02ac04d8e930006032c05a88bd2412479482787b5242a0014032824f088e109431784431d4d087e04d8e930006032c050881282d702ac04d8e930006032c0738e970376204a055c09b1d26000c06582651d3e03ac0738eab1d2e06ec055410d8196439207bcea301ee3a6c752810d0012000404d8e93038e000c065816b1d3e03ac755845d24e6017a0b5c10d00d63a540378ea900da3a74004809b1d26071c0018007009205aca2f8e97078e04c492287e902fa213c7f0416b81363a4c92d845d000602d46ca87b511064e9c758949f1d421924399832d0e165e342498d62821b026c74981c70006032c45e920910021f944ad809b1d26071c00180cb000e0124755945f01d63a5c74f91e1078e4a3474a98e9311903de04d8e931d46071c00180cb2ad6099474f80eb1d5602ae8dd800301d63aac04d8e93019600248f38130813763440558e9f01363a9c003804915f2000c06580b50492099416580f70c7a091c7598eab01da114c0ff814300ca24c43da91df31ca09342eb800b0f161cc49048ea32ae2070c88f40f781563a7c165826501363a9c57c80030196625c3cf40ab8912000c0738e9701d63aac04d8ea715f2032c0de98b91d3602ac31e8eb31d4a638c9ce8ea923de1a8c99a40ab8006032c07b409bb1b22be400180cb016a365404d8eab28be03ac74b815b1d3e0cdc199833b065e3a6c751976504ca0b2c0de862f1f95026e7568af90006032c05a8d9508c602ac759809b1d3e039c74b815b129a0ccc19d832f1d363a8cbb282d7037a18bc32686811d6102ae055809b1d3d02ae7568463000e000c06580b5015e02b46ca80e702b60cec19798ef2eca0ffc3da9879006600d402f409b89ea000c17998db01d9000e0868eab00063a9c04d80ab1d360b2c132816b0f6a477c1268253000a18bc7a38ea9057e3a920b5c10d1d56026c0558e9b04ca3a9401e845d3181043608680031d4e015c04d80ab1d360b2c06b804909c2087c0b5830501920ba474e806d04ee099c9044277843e000c753805709c201240b5830501920bbc1748e9d013602ac74d826505e2111c95d91cd3141087e13b80031d4e0ce410f8ea900063a9c270804900ae09dc17f82f128ae3a740558e9b041e043404d82cb04ca001c8fe880d240a21e413d835b0a22124c2438163056d0bfe10f8ea900de0bfc0018ea704ee0ce63178f8085ff043404d80ab1d360b2c13280d70f490bc675181cb037a3abc8e38e9684ef087c754806f1d66000c75384e1021a026c0558e9b0596099406b8049088e11b4498886b1d6220bc46c863525fa0bfc36783971d45087e0018ea71e8e02ac02480031d4e015c8fa809b05e63acc10f82f104ee11b4399911c84ef000cc59421f80063a9c1fe84e1021a026c0558e9b04ca012497e98fb1d6104360018ea700ae026c0558e9b0596099406b804909922be44698ea328ae3a7410f8eab021a09dc75984d71d4a3aa401e941d00ba11b43da8eb123be18d48fe421f843e3abc04d80ab1d360b2c06b826515f2234c75180031d4e015c26884cb1d663aa403b913484ef01240018ea700ae043475984d71d52132404d80ab1d360b2c06b826515f2234c75194571d3a18bc8fe913923be1ed41a2410d843e3abc04d80ab1d360b2c06b826515f2234c75180031d4e015c0869134843f026c0558e9b0596035c1328af911a63a8c0018ea700ae012426784dd09aa3aac7598ea905de47d2001c21f014e2be4001421f81563a6c10f8eab048e026c13282cb01ae23a2123c63d0c6e05ac7594003843e3aac04d80ab1d360b2c13280d700923a4c75082470c5e09dc759816b09ca115c8fb84d91d5e03bc19c91d104ca4c9440891df228a1ed4a8280032c550ce62a7814f1d5909de04d80ab1d363a4c10f8eab0596)))) (q (q (ReplayFast.packedGroup 6 0x11348ad52f9860e41a2970c06d0592482296fc0eb0a29456e9a1803d2fe53b9603680691dc92e0e35a86b317052c2e5ec8c3119a62c2c11a94df0ce25b922a9c56322b6154c234485190a222d42f552db87122afa967c91f0cd11f9e0ae87e6a59715ec79052bd841a3a7a95dd4bd2b012efe3ab8759177d45fe8bf93fca56b5fdc9ba52b38e1a55ea958c791117616bcc1052ad88fe4aa636993a499b7336caf298208c7f1bc431f529f8e3e19d439c5239872648e294dc38915091f9e3f383ca865f17d4197529985de0f0a91cc3cb247248ba946c02f003e04b2945cc390d663142942c01700424a12757c161022e3aba944c6d727494a1e0b0978523294a160968156a5030334997527f888e018293ec59903161fec3fb916f22f6569a93dcc370b3e299a7c8c59d0b4a2aca7c5c1ef2fd13a663838e989efb168c08b94b69e9f3e447be8f8b11d63d3a8b8ccfd152232ec6714c6b98d634b2757d1711d5d49ce61f927194de045c5e0526f8d4a1c2a169c2d705a6409a933cd7d2b5e2afa92ec2292b7d496e0bf97e8a4af2ae46078d292cfa361a927c1ef30b5492e24d8d74a48b147c2e18556a46b1c8428f85b10e6e5e242ab52318e4232d26b7cd3f1add48a6090812900653a963028ea49e7b03a479e4f718ac63dc2910c2cb289126260dc8988914f00f44534afb83be2bea90dc4d93259003606e800ca433166cb5152178e4a5a3a7fcc5951ff148561c093cca42719ecb9c51d581ae4752903c3872bbd480636095e2831f168c0c751f78b3e4f4a8f9c265290147c62699552a3db1254c8648138df2204a755c0eb1d551b2e1ab86ca98bf133462f51e78b4e61ca8e9c071256140b6302902c9ee703347b951d1816e5e4a652c03724f9274626f89d092cb152c4b249f186a627c240dc7771949064e0c9881a9ecf01a47b3417b83aa05ea8e5d5b50d2d175627485d4a38b0e0cc0351bb863a5f828d1c71327ad465e3ab9600a2fb1c44b3951438e56574a7dec5a31f7944a606d928ca23f1ad4ac251138b365d6a884c5a92ca9345606b93ba9983165468a4cbb8b4659fa657ccaf198216ec65d51058d4e1ab4277958ea1ff013c8cb50fd83fa0fa2875c29321d543960e39228a19b075ca2b43db83b203f40cd817487a30f441ed87749fdf1c04a43440b9fde102a797d557213d204e37f8707102519b62fb866d0aca3cba83dc59d082e15bca0848b392065a8445688b30b0d41ce461870d0b3a53f435986e9119d417e2f5858709ea11fcc45504f8b7650aa7f2c57d2ed933ae2fb85fb19d525363cb894c9fc311bc82f4fcb8cda1ad49ee4fb9a4623d02797cf2f2a993e1e34494ea9eff0d5c7594f718b3657c2474c38711d13dbea4f83749edb09641134f6b8b320584bae4f5b8d8a59627aac51d2982162408797729ea717f4b7e4f4d8e1a57127a4c7172a9d3cf627280f69e5f585430c4eb38d125c12758c68529d13abe08b85a303153ab6b3a88f1308223ba755c4e50a293aa603d85a5220a0aa2753c22f0462303a752c6d3274a1abc35f910a994f1c3c3888ca69d471ab43538ea185d21b7a74fc06d24313a7683f926c9d370a2c1134e9986960d3417591ae9d2f409c1af902e9d2b4334a118a3e9d271ca4a724e878a3e1264251858722fa55326cbc71127e925364a687909b2b1af48884d938e1a48d26afc3a9129a5caa3dcc6bb0f71177611a8c048bb7562c2ed85dd27c9318e266850298171584aeb4c058e2623943af88c7107a612c30d490f872656949f9890f11f6177442d97e897db53149f94bcd8ad23d02583c56104cd2c0e1c9877e96035e0c655841319bd2be62ce96d0938f11c428648ed899a23b24ccc1bb03e92656189959292b715cc27c85bf29f12546336871f24192146393889b10a2560a4a6c79707da0facb1f878e8c871c9ca4b86429263135cc8549099212242c589491f87fe10f248dcbd3179a105c5e7490ba93224242088b0692132c0ca4c48e986a652c22bac4d90bc2152c21588a30ae923763978790813f21a43db842b013e017a46dc5d311a611d246cc26b27211076137861500c6271c20e48d389be1242459c495093a4842453c45f124a484c8ff487d9e9a472c98a486b889a21aa43dc4d528b921de062948a90df013c02681b290d74ed44ac484f80de536a425c8d50dd21862417c381050a61a468e9664904303f40ba481b81fa07340ba481580960252409c3ff0881204633486650d8e19ac839480d8bda57942c348098b2616d4a4985888cf35c9c67746739a7e3602052c0a5101219e43398d8290135ecc6c3480180620a3417490448b9b08d42e683288fd315bc9ee47d5a0d2117483147a586e2566a3cfc6bf050a0e0416146cf918620d4a7f861a8d9b08d4189920c8d9715fc39687508d0304ec18c95f88caf105c4fd46458dd244222ecc389035d1736a65861c8b973d6c1ba45c980ee01541769682891301dc2749472890f1d8c3b883ea886733bc3598d64885f34ec2dd8d5e88033584ba48d6c87ab0dfc1f6439f83b25d9a1a7c7010e120d2a1a2d7d90d510ce60759124865f1b0c31542ff87f621f2178c51f28050afe2af9520856f1aec9ae427784021e6a133c51b082e1684299425383be175a127c6bf050a1ab2126c0e50125091e1c187190801087e3ab87112f7905ae38386ff0691) (q (ReplayFast.packedGroup 6 0x27044628597143a33546688ccd160219b465a435d86ba0d7c64d83610f2a120465f8a1d06c2329c2cb8ccd0c962dbc65489c111ca231c582464b8b2e287420b89c1130e157ca0b8fc28c771b64b4344818e2a1afc35687750bea0e2464d8cbf14fe28746538cab138214746178cd117ae32d4189910c86bf0d7464d836106be32fa1b0c6050da61aba1afc597143a329c4e080a50d1a333446285970eee270428e841720ba28947d690d30902192c1af8361218a1e2c35790e30bea182c16a88c12fd6434431d86d11eed192e20b8c31185a19b4612435d84ea192c1ae87150f2a1ca48c09645292a1b6c34e85af051a1dd41c48c9b197e29fc50e8ca7150a28b44e0851d1ed630ba1aec64b1236270432b835d192632746478b6d192e326438f85951f961594648435d8c9632fc1ae891b8e5e1b4cb9992a886bb165c50e8ca7138202943468ccd06ba23166568ca90e3e364a1aec51d082e43141ae8fac8da35aa4368435d938230bc66a8cd106ba1c7c2fb88c08caf326c32b8cbf0d7e4aa413a891a8caf326c65f86bf25524a6c50e868d014a329c66685970d7e4aa44e08657195a32a438f87859382364a32bc5970d7e105c7388a250eea1e1435385f5118a195a325c2750c96326c65f8a1d144128b66118ebb179d28862d28c2f1d762f5a48dca1d0b4a329c48d8a211d76308a510ca1d0b4a270428e81172d3a02946678ccb0e3e2882325c2e70c961da435f873120a1289686f90d30b0a3eb2510ccb3199e1594a57491b97b22f3c5ea891b17a619b45e8464b85ce192c146893f04461e2c36987890e2a2892325c28314421c543ca864a944b02943468e811bb23a3c7388585197a5e8c6514a21871a09d466c8c9b194e27045eb8a1d1202483c9968c2b1846309c6149197186128763598ccc8c971dd43258a84940f0a14b62824e8133026402687b893cf5fdc92f49e1995a5e9466749cb8e16270e00a92f293831d5c65f49b58da654024d3c3af2039268635f87749323181436986a90ec654024c3c6912b0d26063ab910e92eb039cadd497184b25eba4a9c0eb255d251e30286bf0d5e442cb2d47ef87ee106227ec51b1b2d02fe85090390c7a42ea057cfbb202e178c809405789fa476a02ac59b0b6a3d5200bc6bf0d51005600b87ef0029014e3ab8d92804711347f340218d86596200bc9530046005c0108057048a014c1ab80bf015e0154186868f1fe9015e0108357146a014c5168953253e23c441a89810f7208a491289a12a760052029c02100a61ccc1ab805700aa28d49eb8605220228ea029c95313960e34c1c868700aa014cbaa831900420d5c5128a351302268490993d7147524ae3ab983090af15a47dc48378712024436282c48f63473ca8641ad8d6641ea05ec5651466168c9e940258d6617dca304021804226d449580bd13c21c844f38053004a05440878971002a5344a9d8990804b078c4b889e7004a20da05ec9cb017a02bc029857b1dae05640938206804306b40108987143a0084029859b0ade215c0f1815112ea043c3d8485780a601541a3838d0ade00844da93e712e900864da80530042043c012815702a2157c0f1892b106f01540298347069a0e3418883cb106e4f9442b82292a8223cc7a08946925706b451a4021804218c450e4021936a06b44e5892b0e2214a422380530042281c0ac8157250a078ca59817d143a28842cd8e5b1df60a84483492b8abe24acb02859b143924ae5038a1d002a11eca9d89a68f633d043d894c8835b01540298fef30865ae4bee91270afe06b450e892b138216c44e153d780ae0154675c6050da6584a2fcc5f919d54f4e2b2954ca3b30a2c1bd517d8632501a1b9c70b06e641426afc37f07525cfc6af5043b0462532211d043084643a28afc6a70d5a0ba48285049985e13ec61c4fe58d82169c824474ba2fa0c9437686f32bf515e634585790e961d8c3b2940a9e2b1cb47f24ecf8b5215225a6c6ff0e0215e48af4b3196622d325fdcbfb1e293aee0b093de97fb01ccae34bfb9d9e06140bf8eba97e72fec5f98bfc9ddb476477c80df1dd9476606880d320d119fe8ec97b1199a19fc59b51d999aa476459f53cda2724e9290dc51f1ed5217e252804308920fdc458885f08353c460e485551e22486a764c06900de3b228fcc06b23f14f2638593bb89d2358a2e5c5cb23694ede0b0977ca76b2ecc17c8c8ca7670be45d8539d8e6a4e3a9cacc830a8d480e1fb84db24054e469148544a237037488d44318aca15bc591413589b610c409a538f990e5eb4645450589a214129c4d375018e4b7a9c3c68b056d4e0e2ff92891d454e0612784eb27c54df60268244949316745244c5b8eaa1d6462d50f7a1ee35f46ab85611a654dde6b98d4d0b7636229b8c6b327bd4d9e6308a8503de33129aec7850bad2f9e35f860d05061aa2099cbe702654d461c08285254d4d2e38985a3022e3d122e5c5cb06f93e467c88a8f0b3e33e299ac0752b214a3e035928ea65f111c28153278a9a5432992c0d704e2551c9d34c0d8162031428a480f8ee6203c1f9820501ed2fce60685c317e532e62da85b119714c86305860d24514c66a628736a61b1c649a84b5386fe0dd2574d69115d208c411a8b5294ff16942d08a7ea6171344af3530389b64e7a97ec78f2c7e1e4297dc17b0355451e8a3950ca2b7) (ReplayFast.packedGroup 6 0x2f3462888f10626534441a8323021e5c6c1148ba90cda321c1c48201218a362450b8fb1071a1b1c47489eb2e9a0124054466d979a23ec42d88ef21f631445818f550cda36228b6c319070645acb8489411b120e3450b516b82ba4f446b250c5875e431289ac12300293ee62ce859b19b928766b98ab9143a0d4c2cf8c8703de35342b48fb90b62359250ed2430e66287418c913522c70e8cb059680a26b2ae464381ef166e3534390856904e24982891c755236d0eb61d680c89f6316ec2b48fb0943b28746b9510f98521c2a50ecab918a2353450e8d64992734a48878c931ae5443ec3685a31561324e39a856f24ad2a061c0983494fb324c53e8a80a21b4b745845109874a32424a3c5ab128d44161248272a1ff165428e97872329438e6578cb18b6a170c65850d3871206c604885ab03611e162d58784944b289466646d78daa1b5c06450d18daa544c27393a493f727ec9d250bb8582086c9be4ead87520dfc39894b92a225bd4a1b4a838e3245aa53fc56914fd28d62fb871f0e1a3ab250ec16127a106360c6858c86bb0d745418e93146a42ec5418cd5199a287438789c12a221b4c9198cd0a19b043cb8f50c58e620d4c4a64a1d950628941c28a830f2e0d74358930d143942ee5428599197d2a0e1ae8fbb19aa28d45429367198a32d42cf85691505324e2cc85a5192529f62cb8a7ca0f71b4c822843d2ca5325e0599122945b1cbc3698792943b28745168c96a0bb05bc64750598b52150c29297d0a0a34e4c1f64ccf8f2e0f646675043a086414424d84951de5414684884a51ded410e77c90a9093e424a7abcf5f04d63d5a7e5c31907725e9cbbc4a3586ba3eec4e08a3520861af46668cd516ee32d46628cbf0e1e28942b487210b26147c2d88fcb13024ab46685043946a27046628ccd19aa32d464d8a25301928d61ae8127198a335465a8569146a50d465f81e30b2629fa51accd5196a1c846628569199a270464d8a2d0b3a28d280ec2291fcf043c7aa4fbb8f2a3c527d6c55f1d9d3dae2c9916287230e441c784cf2b553da60938ece9eab50d4b4488369e7b0e2404897d09e3b0a0c35646578712195a77dd2e505793b5e3828709259d3a560eb9744802b00549ca4e5b802a4cd25fec01517f9365e00a90429abf00546af4d0d802a4e42407c015101d336600a932099a7005487f4ccf802a4bf2665c015245132f600a910499670054b794cad802a3cf2654c0152199253600a894c891300542444607802a181a013c015004d329e00a91f4820b005408240f7802a03da651c0152fcd327600a93ee993300549a44c95802a5362648c0151a19323e00a983299070054c1149a9802a26a2618c0152c7d30b600a91c49857005482c43a5802a0e92614c0152fb5309e00a962c864300541904c25802a4422611c01529f52f6600a92b697ab0054a3a4bd3802a515a5e8c01528c92dbe00a947a96db00549e24b0b802a45b251dc015259927de00a9134819300540644033802a00ca4f8c01519050d76655835d194e27c44fb8ccd150a33145eb8a3b144a28ce1c08a329477045c4e08903112e50bc65a49f194761e5438a835d194e27046ca8c95199a28b44f88c9a960f17745844b0587725c1c34e91809603270c9f14a83997e29fe2d88fb8947728ec66a8a85198a32ec5eb4a3b996a0d74666838314fe28ec5198a2494ff166c6624a3b9942335439089c1146b59b45eb4a33850a5c1a516c6b31935289635a8b769443045c23d49fba27219a24fbc5a30b362a0a4f8ccc511aa224c5838cb4930f1b148a44947802a0244a1a955f17de26a40d9491b879209d4460c2f329e11b962d08417035a1b8c37294d713f51e161c4809117de06cc23f970c8c971814c0f435d86ba192c4608784918b0e1c2d589f6918300544e78729070a0d641d7894c8f0b0ebcbbc86d1818602c418489f08ce31af4b3c435d9956192c78e864b06ba30bc3388cbf0b2a33345bb8bd70d6a08dc4e08c048ce332fc3ca87151ff62f5c542811706ae33149b39127196a157c74a464b8c9632aa32bc6c501220b0a325ccbf199a30bc325867f19aa2f5c18996110e7a54cc47886171ed1192e33f85950a3a329c1ae8ccd185e1af44e087310ebe211c325867119a6181495486d30d5211fc13a89810b5e1e4c1c6865706c519c62ca89c12c22568a325c62f0c962c2a32bc31317b1192e2ca89c124650d7e03c81aa86bb326c6558cbf199a105c50e835d06be195c39487152c761814acd81d928961c2a1aec35d0df61c04382870906be1e54202864b2c761b4c9548ea5128e0ffc27691428c97326c6558ccd06be329c3258cbe86bf0d7c34b866daca640b42e98ea486bf326c0528a1d06be328c6568ca90e3e165c3c244058e02358c9dd935e86bf16840528a1d194e333420b89c12fae33421aec35d0ede0d7c20286052552174c3384405993632ac50e835f199a105c32b8cbe86bf0d743b587650ede0d7c39786050da64aa43c785d32cad0d7e64d80a506ba28741af8ca9195a1c7c2c8878486bf02946668cd519a21c7c0d68cc486bb0d742e9835f22aa124420286710cda326a338c7150e521c2c369965b067a4602336ccab197e287466684170caf33444c3855f1f862254463956d0ce22c221afcc9b06ba174c1af86972ca512061c283f286bf32fc2cb80a5143a))) (q (ReplayFast.packedGroup 6 0x437422e846121e55266277961ea92f170c4c054958d7a521aa49d13928e25012a43c5a7098918d62e794868c6718cc31a8637214d18ce8198633207d52468198453206d523604d86a8a91744e43269404a90f32bc85b548581ce6072174c2e90519520e35486ab00ee270a86ed0dd08ca4352a40c55511d951fe7fb8edb052e409aa39d065089a418a328c651123d438e2528d749993138496f4cafa1c632bc65c8cc8a73b0cfc0a847c9807200dc00141f781aa07da211c7c908454e2e075938a9e5f4e74a394f079e0e3cbaa3dc6c1261951ce859845321491006a398400880f1c1c2035479a67251c4b4354778d0a53aaa3ac4fb1a0d10066a28d7f0b861002a39d7492eea1002a37c0e90a251bbe38888e5118e105430c86ef2951154e2088552a8db346c2cc8a9894a329442d28b78a4f749ec2d2859714a549ee527859916f929ae535927aa8d32ae40b08d648c0f511c3038ca298e71c7c3908c72a7bb1c842b493dca4b75fec92d9194a8cf1acc7a65465a00a3d0cb7e81210252327200ac015306d4ee639c884b91e223cc461884a881b01d403893b880af103402b54638dde14daa30cf4330be005611e8014a8bf5604a2ec10f0f09515e03a80710585513ec1280c8a89316746c954419a5a15946a74ab19aba1664558543f9a2615ac65545519e8e11d2234c8f9117623dc43a85eb0aa211a29d7c6c12ad24ebaa1cc38901224fbaa16c04f048550ae114810f1e85508e17c8b96a82f50d4a08c83712ea195aa05c4710d2d500e7a196fd0256048c8028c9c9687167cad14ac995922bf41188b42a7f70374a934945819a25123d3c7130f4d1b962b786e4960b1dc4582450581be1412922c725248948d62b49234a1d7033487546458dc219127b5c5691ed523b606a88ec940f0e045034b4d8d162d32300c6012ea13b260358ec8a7eb148cab3505f8b26417a9f7c59b2c6548ce389923285431c4c15053eb8b364faa425c70f10950f362cf83cc9d0f165c743441d807610727e7c0d71f9d1b3633d86cc901b164c40647e98b361fa2985c2cf26152516021894490d700f443548d980762362485c493121519163ad8644a7cf036cc6f40a7837e029a128c26104a14f7e2329850a57f1afcc314ff381ae3fca89dc2d9257d26b613289ac99231d6489d41e18d7e078254ad73f19212a4e54a856f15253b5e3808ed6a7af44e425e50dfa1be11348774ced99da5b32028c08d00a14f4e28a84bea78b021c1ef4bd18b26167c55343bd877a0eec5e851358842568a2a3c3050cd616a4c098547226a00ca9dbc1270b521762660d581282a4bd46604d278ec61d9c15e430f9a4e2d0215ac2b5061d350e6a18ad69f7355345514f7b821e4b2a78bc11729913b465998569164d3af62b48bf89a9330242b78bea8cc7198cbda86609a8327c46884a9f953e15bc6a44d1f9e2e3af47688f7a99eb3504b14442f885e16d4af64ce39f72347c67a4b598ad22d6254ecce3153a16845484ce38b4616946714a7594ea168c2d08a72948f2924588859f148d44261bf9108a55f4abc15e539d88ca115c84f539581ca59ea9c9cfc318014e460a5814d07d92fde390871f17ed4d9ec40933d0f194d7e1e098b6a69321cc99b93358db21242591d49f16454c869398328a5fb2c7c33a8d2ea5e723c4972cf4117f14b7639892dc820f041c1a552dd86a60d22967c04d009e06d2966cc2b03694ade1c290c4a453043c00a4f6f98d21adc5b3445188a245d207bc0f706a1350e33a8bae9a4f19d46c64d118af61502591c25d05be0af2316c0b3018e144a218c43124511086210866b056d151e00d862d0cd6604c38b83050c4e1c1437f8546868b527c1a24b1996462c642b48d10964715bc2b28d430cea2c8a690c25d02d5345e3b38f6e9a23348433a8b1a9633344433a8b18953f349c2b48d16952b2a7c54a524783de491a94cc1d725314abeb3d82c08c5b19ac31652ad816a0314103529b995a054a4b5c3932c9d033e28d85bb0b36033ca14942d021e04bc4b5494b8d66252a943c3872d4d46be1a791ae9a3f168468f5285827a0d1a49fc93f0d55497e38c89f11945495ec1d8912a487053c0a2834ca4532c642b48b1aa2e345c45f25227877e03221dbc3b5076e032290dc5a70a82169c8b1c5231996152253fc2bd26fa0b024b8c71d0b2616d468c454799a6151a407c4e1123d19b60ef80c888431cd42108ae68cab52e427895108c27164c53f44218e6a19fc309866d0cf62c9c336867b1666489c58f856902fa1ccc3869229273a0d4cb208b410eaa16ec210921b15e611ce18c916288430d4c38c8733060a19ac09481210c0e11cc18d825912e2108440885190ca911ce18281290242181c2bd866b13e200cc8d884370cbe1504239840709d61d94a44880ea4374b2c58a8b2f0d66486a914c59f03de29fc59752278e6a32eca1946138cda19ec5998a4b0c262c9a4d3c7592d59184e33687350c2650ca39dc353134d184e2b487210e7623c4448867b0c265c8c58f46138ad2166caa686130c2a468a210c71d0e66603c33084210d8e155c9139564a3eb0b3441551cf8a3e473a754c6b71d51473e2cc928687ab0e8c1ea51c58b324eda8dbc5a327f5465e18e9816a2db4894a1c92488cdb19b46b94a1d84b2603a336cc0f166e490c50e83050cd63534390856922da) (q (ReplayFast.packedGroup 6 0x337a562c6b32d651b3e9098c3887a330cc9098b0c84c7098c60c430186a60f52178d5d91b25098e3dc873528662f8c0d682f1158a1ee4367826306021b1c6048fb117f10c0638c85a90d7e0f441f2830117ce347c15686a92e9a3482503c285140e61d454084eb20b9098e35f9659253a1acc9038385057a0b1413f82830116098c3638bf32b99098eada89f10e321cd457182630c5e181492f8733274a2b2c385848f065a0cf406481fb07d1098ea4f868f06a6098a565cc070e6618143348661274a44e42378c24958b2f8c53194668d9f30243728bea85e31ee460741ad8f722c740d682f1170e1084adc964315b51886322950b1b250bc660c81ad963a10840d68b132a7e0bc45658b7f24262d5cb40815d168d0bc63dc84212a7e0bc4af38ad285e31ee494383871aaa1084a9f922f11e2230cc379213046a1b3c310810f082655243848ac516e22d541788b72a50f1084af68d552bc92d1e5be93d116f52c4e210922f11e61c34ad44ac58af64a1a0d6c421245e23c43aa8b1d0f7206b4a9f8b1315aa2b12589c4212a7e3554af741ad835a1084589922f11e2230caf841ad884248bc47888c30e3a2d145a386b303592e2e3598b8b30e2045c5274b1d8f723624210871d0eaa1ee46aa8ced1b2506b60d6841716621882589cad50eaa48bc4788b13158a54fc5724ac595962b1456685a12d652c4e5898b1d0b42561aaf8d17317d6105c5f155efac863d345a385a1168957b65239586abcf1674ac355e59e9a590c5314af98ae62be29e7d3cf2829578e8798b08ab230e0cb834e5ba29a396a67bc08b2ff92c8eac88b228deb1b1c37a4ce599ca15a467b55df8d6e33ba9ddc5d704a658923c9c6a727761e4a8d9c0c72365575e12c83509d331c1474c55c7a86e5a04a4f95c6aba71954a5c92930ba14a1e1a981270402056a769c5a9003604acbe84d1f8b524a1a5fdcbfb1da65cec68f55c7ac120d1aae2c43d0cd13db618d8f6cab871b0cb1e55bfab4e5442adec257291956ee35b8bb2929b0ebc398894c95071e5c54155b58b3a3d32ad7c6b71e9956a66868c0112562f8a9c9d39317d534365a786b717c51cde08b94bf2b521cda5ddcf1917752fc62bd8d0c94c32fc40b08a60ab572facac08c00ab4f07f4102957aab4b614c940559d83b20322ac9cd2f1a2610946555591a93e095c77d558f8d8e5012ac4c79b0ee929162d28a4497072d5c2d28a4c95ab2e0c56a55878e3a1d549178d9311e22b54b5686b315952b5656a86b71625549ea938b5e8847108c23b835ca7674ecc59f55858eb230faac1cc27098d2646302867113212e2669f9077171215bc69447ab815a02e43d54227844e1c2a4c8c60506c21c2a113c22713e10d864c893bb06c155fe3698872aaf76194aa052278782489aabac62d26e927ee30289faa7674ecc64552f187760a24978557389160322ab5cf472ad555b68a78174aad7620435555418db61b6406442b5809a0ad2596c72f0da626d43c7954126252c3e5878b2caad3337c35b8b8caa4f1adc61c46ddaa4e2cda1d8c79707621b72682cd050d66360aaabc369279609d4aa9c47f266d553e3cb872f0d7e1b4c95489b50f1e13a41d985d0aa831b4c3029540a917522c34b5285a50a568aaa3c6872915550621c84e91d4a584aa9ec6b319bd009620b8024aa771acc61c552d83de184aa93c6b31629531656b86b716292c3e2c9859d161d4cd6c108afe956b1d5c3ac8b5a954b2ad454d856115492f4699a8bb095632f4455853c98e5e1afc30289b527924aa283bd4c51ae53ca67949076aa4b0a14b4c535f8e624d7a66ed5090989278666e89e0a5a31c3c968551b8d5a1a9c36d946aaa331bfc3c186a6aa271aa4355860b09214cd635b8d0699c31afc67086ad0d52007c99a4d039ae61acc67c4b87970e340aa1fd611287d352e390871f1a95542e37194b6aa0b093425e546da8da168c2ca8aaa8aa3154425e4d0f8b0e5b8c28e8d0e9713531435a8b88aa03314435a8b5ea9ff30e42d08c3ea9fb5c2cbbd4d039a061adc5d654fb8e1e5f5a011d57f08ba008aa6dc5a12d49536624584f2a9a3023c0194d3f9a7e2ec2a65c5a725cd531635a8ba48d33183434c54bdafee0c2a944c605251251ac35654a9a55a580a863d65d09891a664e1869900ea520a680d4bd1fa1101e38484068a7334046c3452b91ca14e4a5488c70a55200630588012185330e05980b50dbd1a664e186a10d3202e48634571998615c4ade4d7b8eaa57ba217c42f1af52e2e5c586b30d6a2de2695c3fd086a3a8a680c6b31a0d3386c3082bc99bb33846808d2a97172e2c35b8cdca9831af49b082e90d4d340620884151a013386209841519c1150e2be85430eca1d3aa5ec44d1fa552de3879660a95f10fca8c941d018e24fa9e9c64f0d514a163ab8759189544fe67c856f19bd4376146948ca1b34a141f450c78c16520c89f86dea18712349b050c189d21aaa6b4c75918a535565c18ba90d6e33fa217c42f1ad216c46aa4d7b885e35ea6b7c401217934fe35a8d868ce734fc3398d6f0b62356a83ac48d266d3c9e0388077015a02ec9e94f1ba5564b7a763d0d908ce4372762cec5089a11748634ec5a186114c86040039d8e113476280031e4e060478d4f2988ba114c83a4f279e4e113479450d9a1ba117c23190d8a1e72ccc27d8b14a1bb) (ReplayFast.packedGroup 6 0x295233dcb9d0b3e294a178cae30c41014e3dc805305e22a34210882d0cf5212e2b48d72905b1c846c987571ac91b8e18f8c2485e31ee417887b900a6108455c867b0e421ce447888a918a2340cc2c84328cf7014c3dc8d4c8bb723c447d88351082216c92d44058eaa35a2131c4170a6d014e2108053080a56e44258263162619ea202c05317c5098e0d6805304c6212c21085db125e28a4b218a010d7e1b8c3ac8a35148e568c4168ce30abe1d94087854519ca10149544a29987633f455b87592b4233a2500d5b914522dfc5ab859f0eb256845bd492f9772298c5f087592b422f7a2edd22f1e9a23c447d8a6314ee29ac41a884110b60e4c92d85db1515212e0298a8f00a606b43dc8c691a0610cca968ce6905b568c8668ce28dc729ac5008757186919ee5bd872116f90bc65898d5484c72a2402984210f72098c8b882f106320ee49ed867a85e32a24029842105e21b8c4978a4317ba2f84425963085e310843dc8acb15c5098e5448053084206b43dc871d245e3d3447d86b510b620b491788fb10b623c4420883504c60bc4522925b186632ec61b4a4597c23e2c5dc4a43ac86338c08b8b0c8cf73554514867b2b72338c08b8b788cf719ec56f4a29972a297a497ca6714be2a1c3ac8ce30a5e568a416c319105a24bc5038ad517162d12503d3db234a3dd24e9c1170652185cb37492f98ca2f1408b987115e920b60d68a73149e4f6c7ba838d05e61eba178cc65178a587460e4263a45e23ec42d88f1106a29cc5338a5f24925fa48bc9213244a036c41640539f221acc21082f12b72590c1318b1314ae24bc02981ef1742184c567405397222e743908052925f06b45b344138e422fe2178c6b3084218841318b1318021d5c6c98a0714b9098e35982f12c86292413186b305e2590c4e984210f721b8c67184170826043c1ae892f14521d6451a8d932b461c842af85490a8a1d943b98705165a33845508d3b04ea3aea514c4212c8628043ab8aee94031c64671810f1b26568c91987210abe15242a287650e124f24622492f95da1d642108a2884c70bc421086b3148a354c116964313a60a3c13185a50b2e16844978a01146a2abc5549179072609d448286c72e9929063028ca294031694521492f953a29a4497871d22f20e4c91c87af059209e4ac5890501b6481426e81bf0f9d098e359964308423d34626826285e3298c21089d305e21afc359870d14021d646c9875f0dce1c844238bf72d8609d4530836894032efc2108d930e422ef2178c6b314b6298c3ac8f4d05e1274e359842113a6590c53186b32c8628024e9c4210f722b94adc89d3148229343ac927b0d661b8c67195a30826043c2af835d0a921d945968ab4949b1084adc86b317064a145ac8b5c94831084adc86b314a21b8c20b8acc93a7108435995b913a61d6452685a514812936adc8f4d1736364a4e9ca4d13a62d8a52ec72115c1296e52d89d3178529160d68a450d661084b218a5d176e16943ac8d930e422f1a522ca75035a2bac3ac8421148a1acc7a686e32b46364c209855f0e422b74671810f0a9231cc63c8c5d0eca2cb253ac1ad14ea1acc21086e3082e2bda4ddc6b3082e1b8a33dc67b168a34144dd4bbb84ea5f12371c70d27721b8c37094a096fb56e493d805316f926562098994942b08dc50a4b95ab72293a425ca890e1a23c44258bba95c72b8c6074ab5ab722ad49198d930e422e52682c6b50d662d12528ca510b42168c5274ce3a5661b84376956293231cbc4c84c258c1a3a6a4a3c389128d2c4635d8b10980f18247b646718c0a19c25f9c7632a312e1e38c94ca96e7182c8614b4d8a4646c22bccb4d0af1033e39280ce857f0afc6504b71ae7a4b325aac5ab1e7906362cc818c968f0ebc96e4b2b9d5a5a0258dc1c123f12c4606393828fd31c94827441d88c210721a1c0d7068506b60d68797075e108447487e8945310c4ad147e9835a1ee43f48a290dba291c58d8b111b262c763908b26945306b4a8887e90f7228a458d8b1d2c8606b43f48385130a431258ecae325161b4c11a831312a23412514c1ad0fd20e143dc8a2921892c6e1c2987b21892c463ac8af290971c3453188f116221b945318be1082e212a588cf1917712b8e3598be2958b0a1490a958c8fd31ee43f48d55158a590c569d5b915ad2b165318ae51aaa2802503c231169d28065a789bb846218823f4c1ad0f720f4459b87b91aaa2a346078c51192208bc5d443d186fe61f486241ad884206b2131cb2b1b2506b61e881ad04c61b3cb218b408d9f1acc68443d1835a1ee46c441ad940e098c3dc81ad163a0f44ada86cf16290f461318a07035a313c9098b32835b1fa450083d1035a1ee410093b722d635323f4c7b91ae50f46503871d0eaa098c3dc89bb163a2b141e887e915a52b163dc8b1d0e3a1d54a248755245e23c4562946730de2c6a4ddc7b919c635cc67f871d1a5215bc7a693771a9a346425189ba940f28040d686bf1eea1e7c90380710116281c1d293810e0e270c0b8940695a730dc9098b10958b16845624a0184c61ee45718a0115a62c7635986cf0db9280691788ef21f623c44548841151a3d3468186b1251610cca34952b27b228049fe4b13850a4afc00d801f15b61c1cab6940695c70e9c0d64adb849e4e042484ad39e9a57945234acb95121acc89f8a8f0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cb41ab80550e9e3c542af80cf195501560898cd7198a32d43bf89171176244c45488910b761d943b38f2319561584605982103c62a1402a8cbe9e47044c66b8cc5196a1dfc48c885b139e2c241e58cb703de2ddc00a8a8496272c4c6554cfd998a0d5c0898cd7196a16ec2e7908c993b1cac67e4a2190a643ec3f1c77f1969044e5eb8113185e28843f18c6094431ca41aa8d5e8fc733140898c2f06320ee439487951e2a0d5c6558fcb224e0d2c542814502823c8a08cccab14422a12089cbd70f2a1cb41ae835719fa3344893855f196a1f8c6558cc51612273c23d8119022e044c542873b234a5f8c9128b7704521b0c1c48b23232e32728d2c7270a36166c38889cd138220cc41d883d22f61e9c44b875f2a9a17e424e8c77197d25361aa894ca21b1e540104b6f996a1dee3bd8b0292a30d7466b8ccd17ae1c74210873911e22dbc66885f712a2443464d4b6f86ba108466b871d0e7223c46668bd722e22ddc4e78605235a326c04891a5045212b43338c2f021e23249c0935116de50d28d7cc2f24262c228d6c35d19ae108438e873911e233344e0894b19894436359910c92a333341ae8cd717ae45c45bb8421234a08a425689510cce30bc188810f27b60ed44a351a581220d7466b871d199a2f5c3cf8c2f0d9a2c224e9c891106a3b542d189d2a31f08a40d64ac59a3a2b128bac229298545c6210953ea2d750ec8834aa185d62a8283eccf7190d412e5bf8d4c9e531c2438095d69d8b2e8417c8b2e80473b142058f29029e0f1c011502b87020a149a64aa5847a08ec019481d81e220723e4c7c900bd2a4e5498aa498c7318c13882652095318e83e826920552f2606a806496cb01bc269920895fb22346314ac995922bf45e4822f16c93cf62308f3c999715a4b2f4a9d84761b042d38a9d1996518289fd337162251aa89ec7b90bfe5c543608ea3266e501405a850914be12fc0269560a2431c3c35b88c31046233c8b984a90551435689c8f810979433611b93569e8b1c4c7a250c785560902861c8f111de22a487d86f4a0bb1934a384345a93e56f41a25059899612544884c638892318a1b7c36f2895413e03694dca0171f84433855509b24cea7e2c03d00be5f2c06a8fc49fbf12c4bdf4f8b87fe4d9a7b6cb2718eb508c63a49fb8da627ea79ec4571fbd3c5e06392a29da754242484ebb81664d4a756c9f10a893aae77a844d1de53a6e26e84db214535a679a844d1e6532667558c988dbf139436f4d3ba9460ca2695c765294d14f629e84748fa713c43e94d21a066136481d4d058842241267ec6850e9933de59b82f9175133962d1917499c307bcbfc42818502301a65ec6871e8e2974c409404802b180c2d4812700293276361862b19ee32724bac2c312ea0b12651c02f16a931e6087989098e7527cbf6837498cb1084339407d996a331403e8cd698bb08f43dc46038d86180c11d862a989b1c14ae789f0988b50548c79580986f13947514c358e2a30d2083c1070e1530d63ca8ffa9867295c5cb8b4f185b168c78b4c25a7ae3ca260ed28d26012fde11487b897c317fca4646018c02180cba84bdf8ace1adc27d8b0c8c0318046658fe4929b0e1c4a64bcf8e221c4c5e748139026189a5eec4e719792f1e10a8344978b181488593d2978716ac97b4bbfa3321e645df83ec977b2aec5de8c12977f0514a634bbd822e34b25dcc7110e262fa25dbcae70d1e402a5cec15d17370e04b84497f860e19fc34b900a92971c3c4a543cd850a4f6c1e6838d11af24643bf45f586261c942cf875502c2147c91698590d8e22ac45788d7108e17d44bf4b95ab8e1ccc2394a618d6a29825c8c6d30c952e2e1c2894c8a571c3c2954b8385f22d3a5bfcb7f23d22b5a5bfc231046e2b925bed0c70a192dee35a8ad696f31cb438a91af068d2d8e3b1877107e5206e40d918896bb19542e894b896b304acaa44b57891e4baa012c70f0b4200925a2c48d17dd2bd635a8af487ab0c641d1984907a92cb61c3820114a12c4e65a8bd719ae46ac5424b0d8eaa5d624f0c50d0b02278257bd257242d232618c93da8c33232430c4af5846e52da55ac04d0499187e89c84c48a5714ac37486eb29ae187a464c6eb156a2322577c4fb280127864f08ca115d64352576c57d23312bae6be947519a92b7e2d39505290d29863aa8a6095bb05fc92a4a61846e2982566cc0917822b345fc4ad5891624fa530c70f14c12b363ac93dc95971ad489e4a158d6a2852564c60f15912ade36b945286170c2c890979c956b225c90c4aaf81163b4a554c07300ea01c4acb82c29543031c17795c4953b169c5b9848d05661312545c3a32ae12a260939058950f1af4246988a94ef16acb694a75891a00ca539c0910d7a16ac32b883704fe4dd42634a6ba4b23292534c14f029a50d2533c50b2359298e334846f0cc1298646a96df296d297e35e848b09ca622a52ec4371a55296e0959776939727c44e54a53842e4efa528c1252eed293e24583a4949b1af4a2986a7051255ca524c5e31661291e01895e0945328a46164a4588e21502521c24103590ef635e8381050a1e7c047808916e601c41908a952cce0ef4aa0848b0d5528d613a96c2940f08a45034a2985162a52500c6b5169d24be36380048deb54ac37a94f2905b20b42c98599156520b66b0859f155519ee33d85930b32) (ReplayFast.packedGroup 6 0x2a56040807f052605f4a3e9026951701a401b953923c92a166e0877494fb1c543ca8d9494eb46e483f8526946b1c5c5e14a25836609d4b1a49eb86261cf4a6a953313d623ea4dfd1951066483c18983890cae20dc13a82f306d257a40ae81e303611e0e210958a8e831cb45ed473f83ba445a2b1c563137d080eae58c1682af0e2451a8157023e28920abcd1d19460e242d5809103660734c3285ff0e2e4b9c68e820302ae1e6cbe8944b02161c2c3c18bf329ee122c6154157871216ac04881b330ca1c5c97385ff14ea040c08581090e161d0439f815694eb080c552941084070e241018a35a86a06c407e8a258f7261945a28aa4840716ac361871707c2080c0fd94f104fe2fbc653955e822734740894a21afee4aba4f5c22910b63f9a48dc7650ec60e2404297cf31211f9e3f3810f232a20cc41a920f10aa246c99647e78b5602441c494350366078c3f34365872602444f58855106a21048ca962306c927aebf4924903c60bcc0d8883702ba49723a5c7110e952786613955e93a7225ca3149cf8b62164c4819459115a078cbcd49cd84ea554c2c649c18e263c624a8c0d523ad24669a286d691d346e43dc47e38c9e0bb4a47466d8a3a16547a088f1112222a4a2e94c88c6b16ecb269216890f138c33644738e1e2ee2201d5bb1a110cee10180c8857f0afc35d85ff0c5650dc14587e3074e0e8c31a837f04020c0215fc40306fe50dc145831918e60e8cae082bf074e09040d686bd286e0a2c18c90032d020e8c081847306762e542438b2d14e911ce201837f286e0a2c18c8c732d690afe20183a7019e0afc38b8ae70d1e0904702823384662b62180d2cf047d0afe3f1943705120e9c1d1837f06a60c043ba84732d020dfc18c9003218a0e8c1a983a7286e0a241808487208e100c7a3828b18e605ac98f8347019e0124184948501d61ebc0548673028242dc23a82be86030d4c1d18300890f0e8c1bf943705160c642018c7306a605ac80190c5074e3a8c955847393d62e52201c7e3286e0a2418c83a72d020e8c06787330c0a0d4c5458473069623a40b889eb04021d8c3b08049061203ac3858d1f0152149c0a0921d08060ffc26287b908ea06b44f0412b825627c2119c23318225b745a843018ec6121c184820506011f8e1d1876511d21ebe1d1863586a62e52119cb3918222eaa03ec3870e2e1e5c5e140558466015466a8bd700fa30bc31a8229244a20f447d92310e7118d631a8cd70f720d7203ec63519ae01f4542805519aa32fc1c1970902ba33149e88cb48c6b01f4542805519aa254431a8c9b17ae015466a922f11e220d43dc8229244a30bc03e8a85198a167468e95af16ed18d65eb805519aa48bc3dc8229198a1b04478883500aa33542ff8cbf2c4e430a2c7c6c70ef2501423f858e87ab1b1c682407d97ae08cc02a8cd502fa01f4029822914fa1c344e083d50bf31d7cb4f8d9287ab015466a817d00fa014c114823307aa1c6464d89cf0d621acc35b8ccd16ee08ec11e85ff189a17e45198731185e1c2c65f8c2902c2604caee8a350d2917e664d86b716ee1acc666805519aa335c2568c2f06430c64417407d80aa335403e8320846701542108cd480fb015466a842100fa33342d3805519aa1ee411482330abe152465a810f0e4234ea119c05519aa01f46668233071a1ee41148cbf056e1b0439e96eb11e2043c41a8f212ace0c8c3808709196a5fc43738695198a193c9d2847f19950f5602a8cd50643108402a8cd51956168c19043cda30a4652190d43f0e6d08ce1198cd700fa33342ff817d2dfa5d44114866b197e0c844708c2e86431c5c02a8cd514662ddc5958cb518c21c84bb587ae846701f466685ff00aa3354ba8866b197e32c4ac54119884212b411496fc822717fcb23871707020a149f1824f20ea2a541909857280e453c87c8a4080fb331402a860f06ba335466b8421245e23bc87d95b916ee1f8c1c688c9235d01565eb8cc500fa0154666811319ae2c2411a8119019e32d461791870efd046602a8ccd04662a145eb8b09046a044c66b8cc500fa270463083cd03c632d43bf8913123220d44a5885b0652326c65b810f02310f360898cd7198a01f451083ca846705f40898cc500fa2c4c662807d00aa3334387811319ae27042be91991e2a31843b181ef1e3e2dbc5128cb5185e0c641e6407d871a01f4617811306321cb402a8ccd139e27041ab95710696331465a82330e9e1d443b3866b06ea08741ea8cab24362f5c64d86b30b3a2c1a1eaccc5196a158431a42338226335c2dd8725025e015466689c10abe15f40a281411956166c28d8bd70ab2536c44e8c9b13a65ab45428119a86a2dda067c72d0f320d541ea919880fb0e340898cd7072631845eb8799198a23a45768119196901561ab872d198a01541c68cb500fa31843cc88e923322bb45eb8a8507aa32ac08b847b185d01f6662811319ae32d42dd872500aa0e343968357139a27041c98395072e30bc18c9571069604bc03e855f0afa32ac388851b0b361564bd4889d113e224446788b92a9a550c2f58f130946410203ec74f2e4a345a02accfd0226335c66289cd138232d4392877f122620d4448805518c20e8c8cc8eb115da2f5c5e78c2f0abe33445848cab062608cc28d807d0b365534c2a88cf11ce1fa425185f880ab044c66b8cc5196a)) (q (ReplayFast.packedGroup 6 0x196ca76421981aa07cc01e805f0f6e21843f7841920660fd499441f3807a111c235805f20661edc43087ee81db119402a40e1828a3d62040c4d1099e40fc618903a807f03b476d80e32052453481d80811f8200fc81b81f30432409c07082b32a722b1c5e4421980da2c4a070c0ed1db6038c814914d207602047e081bf007e40dc2f184cf01c21c1c3818709019602cc7088223051a0dcc1b68f8d205e01ac1e38fc681db453481d80811f8206fc01f90370bc6133c0f980cb16de1404444880703ea03b479680811f8202c441040ed807e40dc8a6903b01023f042f184cf03e6032c0c282f48103453481d80e1016a02c40598b6d01ce3b6c81480811e5a08643f88505051e0a4c07690271f1a0714111828d030603cc984450584321f1405880b3016a2db476d803f206e4e348184219816202cc05a8b6d168a3b6a040c0b1016602d45b68edb006e0384381870903e600fc81b80ad1c2203fc28280810432334c1fa8245047e183c1479031094a4e343e5841a810302c405980b516da3b6c01b80e7205200fc81b81f3019654e47fb8ca505361edc3e18a8b010114160739029016202cc05a8b6d1db607cc01f9037009e54e47fb9031194a0a6c92c938c85eb40c4252978f265504364c48f8c81db038438387030e1202cc708828f05260dcc81340e1a06203b481c86591db603847e0803f206e17a40719029021a07cc17a8fc50f7e22342829059207e40d41fe9139267a193423e4659a0622dbc05680b5021a02cc32c8fc117aa40a4076903903e600fc81b8f731aea1ed43df829310ba22348139307207e1a8c8f690348cb340c401b81f323fe1edc3e1803f206e02c4252932b26d62472076c6591db603b48198683007e40dc26681f301964a447b946838cb22dbc76d4503899a1294281465981da043481882f5a06607cc065803d00be1efc8f7888d007e40dc0708fc101c640a426681f3019628c481a839f1f1a01ac0dc80ab25c20bd224dc47700a903b608681f3007e40dc05a8e112062126c81e80ed1db6038c79c9029274e1ef416e88d1206a3d1c317865188421a0a076ce11016a043481881f3007e40dc06584a501da40a43289275207e1964bb2878722311966086865925ae1e2c1a44651968a221a076c10d007e01e405a82f3225e03b224dc46f0ca24ce2086c03f206e02d405880b31c2240ec267810d0bc6177c7e0903916da039c76d9029093640cc44588e308de41742218ed72281238e0f9803f206e032c9488b2a9117043405880b3016a00fc81b903b0bc63f045b68a8b1db5126e05880b3016a00fc81b903b0bc63f045b68edb1516126c81a80b1016602d401f90370bc63f045b68edb00d2039c81484cf03e6238c14990270d4640fc167930b22061704988888a91c702c405980b5007e40dc2f18fc116da3b6c26781f3019648f4471449b807e40dc2f18fc1016202cc05a8b6d1db6133c1fd803f206e126c0f980cb090a21748d04b6f807e2a2c81b4b4583e647bc7b94b39a0b2221443c91ec96270b2488d4a958d4640fa086d03b021a2a5481a8b131db6038c59c4b13962640ea59cd029059e0b2417ac2f5207d2c4e01f9037099e07cc0658ba303e63dca54ac03f206e133c54a888510f22c4a595d1f319492c4e01f903723da40c254ac1f3007e40dc065850109363b6c07198bf2051043601f90372076133c0868edb01c603848148a951f8200fc81b81f301960006443888323de029c000805e952b07cc01f98bf206d043601f90372076133c0f980cb00d204347ac81c9117a2c4a086c069007e40dc81d84cf019602d405980ad16723f04c878b2b251e04347c6902f020600dc81481f3007e40dc0658f730f6e1f0c5458a94967301a401f90372076133c0538b2b83e600fc81b80cb1627220c2808a8b894a40c248ec8211e5907ce01f903708ba40c201fc0cb01ca3b6c01b803f00be53b4545903f01d640a40728edb007e4a048f980370196017c223905c807f2a2c81f803f29da111c818905d08c240f201fca8b207e03a47e0803f037e06f481d92c3205d00fe3dd88070f6e1f0c3da87ed01d23f040728edb01d640a406580b3007e3cb40c2891d275a07cc8758ff7051e0f1c813946b042e40bc1ad943d25ea3e3201fc7b70f862a2c81f80e51db603a47e080eb205202c401f882121d60bd2410c17d030220847c64b079aea0a4c17ac6a3204d00fe3db87c301ca3b6c0759029206a00fc819805508da3ce4818849f274627b4020828f0526183c7fb942d204d00fe01f90390f6a219c545903f01ca3b6c03480e91f8203ac81484d312b23ddc9f3854b0c5e40bc998903a807f03a47e08a8b207e2c2406584f501d640a40728edb0abe00fc7968b0708d6015201fc7bb100e1edc3e187b51c1e384c0c293ad26d600fc0fa81f321d6167417a90270d4648440ed9034961306fc0de903b15f640ba583d0330f76201c545903f01d23f040728edb01d640a40658b0709a6348481a8afb073e40bc7c683c726e52c1e3da806927ce40bc57d903b20162b660a08f5895172a2c81d80b12f012a2e0748fc1037e039476d84dd019603ac81482cf15b240e4818950f23de4e9c81e84711ee653b454598fb227240d49d0828f23712b6681880eb20520b3c0728edb006e01a40748fc10196117c8ff87b5229a40ec26e81bf1179) (q (ReplayFast.packedGroup 6 0xb9c0fb9039015640cc1fe846b28aa18149bd40ab837201ac26d80aa83ef137c2f085d1207507ce17182ef2052074c817415583c6010c2af815483a7036c962419380863cb4079903112ca5d7c98a415b80863cb40ee81d303b23d647e08f8d02fe266209ec04302b503ee01e91fe809720148f797ca80871a0c22381932062012c07d817d027a124c25a8edb0086069e7b980cd26c904f60c9836d009503ee0258193007e03ec25a881481f71a0c76d81930096137c07d8683088e064c02584df03e600fc28984931aea0a3c74e40fb888e3b6c7b987b70f8600fc7fb8513092635d4020828f28fe40a49498bd8809707dc02581412071012e818803d0d06111c025813d1db603ec8ff850303423f0207dc13d1db600fc0fb9031206a0fe43da87bb10ba201c07d81dd039e075481d8fc11f1a249443d817d0926205207dc7b5027a3b6c0f981f701f6012c81e8305007e064c2af868308f2138406482c7027a3b6ca26931b206a40c4708817d0342069c0cc8fc10eea3e3406a88a703724f1c81d935d207d03ee07d8c9e827b012c81e830503ee157c3418479206240d41fc8193088e25147b980cd093e1ed46ba919310ba0a3c30786151fee013c09e82431f82409c0c0829312623e34814903f03aa0b8c47a404b83ee40d40c98683088e11b4819804b1db611942a58218809740d4341819308da40cc2699031007e07dc01e806f088e01c4025817d034206647e08f8d01aa47fc45381b90f6a40ec45e84e303ba0b1c064404b809607cc94a81f7a06a40c40c98683088e3d640fb847108da40e4819854f007a11944ac8edb10da21c48a287bf2a1a47fc7c68fc1039a03ba0fbcf59206a40c43418447207a07dc81c83db0096013c76d8ff72ea618544f641f7a062064c341844708d640cc269823908ca25648ad8edb10da3ce4ba9914503ee482a11cc1930d0611ac81984d3207a01bc81884470aaa40ec11c817d0fde113e271803d20660c1401f80d50376408493b939f0f6a18cc3f688bd15f60b1c81780c9071e0764a2d8f8c8473064c271868308d640cc2699031007a0fe4223803f0a061ed442e82390a250f6e81e83051eb2064c34181f30abe0f6c2a6903b09c6113c0ac8a3b277a207c1d88c1c889f157c81a903102fa251476d81a102b10f6e7ac903520621a0c22381f3007a0f6c28187b50fc25434227450380c63dcc79c975324163b6a1edd031007a1a0c223817d128a3b6c0d081991f823e343d891fe83ef06642824193832640c2032c90d000306fc06e8887111200048f788071ee601948d481f71db60bdc7fb920b2051064e1ed9039206e140c81d85df099e064c7e097cb114e1efc0be888d0e062442281c5031f82064e09e8f59206e5f2c3da87e10326141a281c3db0d06140c7ac914b08e9141e8f08f8c8a0740dc1ed90390bd2037434184472f961eec3df8807111a26640be87030a0d0f6e81b814b02823f047ac83db206640c4451903b1116140c7c648a3af961efc44687bb100e03742f184cf133224440be8702911713b40ec85d08a0749e4be543db82823d640a58fc1206e23b42aa903b01ba1a0c223803f20625f2c3da87bf0fc222342818edb23c23e340cc83db073e5bc497688148e0700fc24984a5102a3b6a341c6830e061fbe0a58fc08e071c0c01f868301aa40c401e81f3251a05047ac87ef265240cca7683f700be32d43db855510c240ec287c50f092621fe20d860f06ba173a3f7c68303e61c0c0a08f59037640c481b845d2f961ed43f087ef10fe327a3f7d031206e5f2c3df888d01aa3b6c2819033227228c481a4703a0621c0c81b878788ba0152381c03f01aa1fbc7c687870e061ed442e91250a1a14544e8903b09c240d4819849330311c0e818803d0e06017a3c3d031007a05f43c347efa06200f40be81990f0f3b6c3c3807f0f8a47bc3818f728f0f00fc249849f2ec63aec65390348e0740c401f845d29da196c81b4683a07207cc65091270b9e40ec89390392062117c657444fab623e320f9c1f3206e1a0c81c87ef089e40cc81887872f961efc44690590e05113e341903903e640dc22780550fdf1a0c81c81f3206e1fbc818847510435f2c3df888d0f0e416481a8f470ba61934249903f09a224423f7c68303e611f23e5c4cf0bbe2cd23c3c5e90bbe3f048ab903a8d0715ec3c384930d051e1e0f9903720621174294803d2f961edc43087ef083240cc1fc8703a27240d2341d03103e640dc2948683206644e481a845d007a198ebe5849507f2198a341d03103e640dc294803f08920fdc09388151db600f4be584a50cc755143db41f3807e07cc8188663263a143c819903b0d0653b465a855515b11a0e81d90332072112c2a58cb48cc740c4331903507f207cc294803f088e049c40a8edb0086127c20c88650f7e3dca331c1f306db00fc17ac4df0a250a36451857683e707cc146903309c22d342d3803f1c2246c438087050e12203c22298fb207a198c18282f4851b07cc5a690390a520db47e0903108960fdc2ba828d207614242e881df2c49196622a84648a0b54347c6436d83e60db2232d83d1ee50db681c90312262064c09e903b1f1a3d642a6914712c907ce249814b03e63f0217acfef23824c7a146d3292066112c65a854f0a963d6410cd03b03ba5e020f9c529007e40c406a81f30432) (ReplayFast.packedGroup 6 0x40f44b383051eb203840644005a062000401f805508c253b481e84e108861934002922a81c3000481a81d513720432015c09d00863cb48188047000240d40708f59023a00ac81994ed047100ae163803f09c24ca42218cb5005611849b7903d205e193416d903e823b010c7969031008e000481a801309aa111c02f87b50f76219c4529343206611ac81c85e128a1042601f82cd05920b3c8179027207e01d48e040e180863cb4b7d80d3a28a1eec04e80431e5a40c4023803f00be53b4223865a819b117c06a91bd01f5004e00981e3027901960798f8c802740ec00980cd292240ec032803f2249033681d803f019a138c0328514819b000481a801320660fec0329031019a221481b80dd1461033643080431e5a011c0009035007e020428790368103218424a887e80cb111c0009035002640cc269806f00863cb401f903100ca138c238903d01aa4e7c93b83050c661ed458488bd058e03240ec81dd1f1a3d640bf844e80cb40c40009035002640cc81b80dd092a5f2c57e87be8027078c009404b8f7e223451840138086452c0a8400180863cb400980811f82000476d8185023a64bc0008edb01023f040218f2d030a0474818804706da124ca7681a6800302047e080d3207606fc03284b5206e034c025817d00ca12d481b80811f82034c81d85e3099e037424980cd00021402069c0d32066004c89c846f1e8e40b42e7404b81023f0406e903b0096178c0fa40d381023f040848f8d037201ac07080d300ca12d481b8493206201dc01f8137058e03240ef902f05b62a54169413788921334bca4109873e038603284b5206e40c422484cd01023f0406e84932076012c0df85e303ea14040be800081a7019425a90372062112426680811f82037424980431e5a13a481d804b037e178c0fa850102fa05fc4418f8d201658247ac406581023f04818836d206e037406984e709d240cc81d804b089206fc2f181f502fa0192069c0d30ba640ca069c36d206e133481883f7019a034c2d780811f8203740218f2d008e11fc7078e132f964e7c3da88670fda317c39380e10bce0e7c7c6806b01e606e40bf87db02d24bd43ce96e30a3e0c4c2fd917681c30db481b90312f961eec40384cd01a602047e080dd00ee010c796803f02b60324163839d00d606e40bf895081a702047e0836d206e0374818903b037e178c02581f502fa1174032404b809640c2066d031088e112489c9032810300fc0668edb0102137c25a8512810340c40098077007e40dc06c80d301c240cc273913908de40f40a28f59010203240db949c810301dc009903701c240cc2738f47227211bc81e81451eb218bc81897cb0f7a23448f7845d01b2020479c86508103030c01f808105c22f648179913204d038600980e1099a004c06990312f961ed43f091ef01b200fc6f4903b073e12247c682c700d6070490440d380863cb407880e0819b0334223913929d903360218f2d019a3e340c19031008e069c24981f6819b01a400980431e5a05147ac80f11eba40ec0e480d313520b1c08490331a4215540668136821364bc00940d3802605147ac8f5d207607240218f2d01e201a48188047007e40dc08e80d302fa0424267903309ce44e45fe844708de0b1c8de85028213112426680ab9bd215543f588712685004e055903b00263e340f98edb207211fc0e783dd01ae40dc81484b505ea0ad48198455021205f40c941098a96010c7968053206214bc14689648157010c79681f31db640e40558493096a40dc81897cb0f6e218449090332272208423e40ab89d207cc76d803f015623f404b40ab89d223f481880431e5a004c7c680f303e63b6c81c803f012a05f498a87d901563f040d281088157010c796903900263e3407993150fba06e443e9037015607740aa41098d7e05f42748f8d00ee010c01f85d9091209fc813934f205e27dca89401383e63b6c03b803f07c240ec27481d90192004c0be959f02ee00b400d8109012a024c9ed84b704fa0e044fb82e129ee29fa009c3db206e40e40f98edb07c240ec274903108b2010c796852f008e076401f80770192112c7ac80f1262a1f643ef881910ce21944ae90330ba6124c20c801304f64fdc0ca8fc10bd24fea13dc2c706b60a2413d902688970f8481d81f31db65f0c49143e188fe0f6c81b83dd81b2073a1edc03f03e63b6c1ed903b096a137c81c80431e5a24542e98491032a40c481983f51f8214bc225857487b712d403b81d913fe00bc00f860b236a025c9f19541243d07ce1ed903b03e60e761cf8f8c83e70e747e083db2076010c7968185023a40e40aa81dd01561f740f940ab900a02aa1cec47f073a3d7481d43db88fe0e7606681ce85eb12d42e941cfa07240d40218f2d00720bd43e59036821b010c79681cf03aa04347e042f5a07200fc26f851309be010c7968039007e384424984b5096212cc76d903108be017c0d387b502fa06140c188490fc23f047c6896717fa56b47ac82c7078a0f841ee9399205240bc1ad8b0703960e743bc903e8487117c02a4239b07a017a10cc4fb00a9047681b936920610046008811c83ef010c7968f8d030600fc818936905ea40da0f9c0431e5a05fc0799039262a40c2055c03f194e137c0218f2d0fe24bd4055902917b20b8474b40ab837200fc65381f3207e036c0e981f5205e)))) (q (q (ReplayFast.packedGroup 6 0x1e5c7a485ad0e7604da082c4210e7102f6600811d0bfe02f49f186c7020a306421097b72b99041651980bd823a034c3868105070604dc6a492e511e602f451a95a8817b1c3405e95a8826f306408e85ff0d7630040698beb1812352408493f2820b299408e85ff0d76034c5f58c010b2a14743868c091a924b9447888f911e6042445488bb2b52306405e87b9020a2f2c1bf83a9180611fca0293372b4e0fbc93287d1097d04766078bf901a62fac2b28f4111e222441338be311f222ec4548c010eae1654b568b4f0cda04dc60441098a3a430a069c11d17c630242ce810900a608a421080d305e2303a069cc01023a055457280d300aa1d1460a929f11e21c7c2108be318121674386875717f23dac6658499119d034e6008c09023a2f8c21085730e7a23e445d80d315f105560aa87571801055608e8d0d08422f8c604859d27ba2fe2084c421023a2f8c604859d02aa34345668155070604745f18c090b3a34347a681091831056ebcb8c0082ab26140aa8015181d05565fc8c090ad23d04478811d17c65c8c8398bd6827b1aeca70411d8e6a047409e86bd02aa02f45418f5b004d055635e813d023a303c60c8c091d7a05541c382bf08422f0491788f111de23e460090fb1176164c4b8952b282a269c27a86c703c62d3c54396d503622f9ca1a80fd3009055660c8c091d7a04f408e8c0f0e321cd45e5879b1eb63654500890f178104f66048c0108423af439e88f111f222a445d8bf9026f299451f985903de2f0415f8bca823b2fe46048c01021b1c842108f6b199613d423f9166817b1e5c6048bcb1d7a108439e88f9117602f45328105b0422fe42d88c00817b302408280bc82135c24bcc8c00817b35249798beb180214743ab80bd1a9253f46048763112222a40668b4f2d5a303c15b866b0e7a23e445d905f01a716c45fc40bd9a922faca7e879717963024249898314ca07bc5fc8721179a146c05e885724c223c447788f911f616e42de8891113622ec42d853519c20f2c06f82cd25a61f348a2844901a504165fc87670eca04140f18127035e05749e88c00820b184c60040f583de4f9439e838d256223e2078c5fd0d7655fca35862a81c30e14a6790c481a720742ad40cd8a3a517a055c5ab071202445128656813f022c160409d84ca41c2040c3931a090196a1888cb107a0c8c3768c0480972b841188b48804f012c0218241060e009c83e8ba9190e2cdc607822f176e1ccc032873d2a663eac80388f706220e34bf88817220901964258d4c804f012c0218241060e2dfc032808116ce009c34b805512fe406404e90230ad62e5a04ec14f1f7e3fd41e383312035009e5a78d531aaa027447888f9118620d444888a90cce22eca6f8323021e540437886f3062203d418a861d008e009c5d992cb174a25845c68b89081e1e8c3f88cc11741009e02386b31aaa1ac483b844712c22e5c013916507ee48d45d04027877223c444889631866564453383832f4e4fac1459541208a009a04ec7390e422e5a040c043009601945bf864504821ad40408bcb170618844bf8447013a104c39c409d8d6a23c447d88c31046448442d91730552493401e8187034d0206021804b2b7101965698ae480971084021cbb1060e4ecc120823312fe010ca198df51a7e55dc9c7804b167e1d7c88396bb1922216c414883d04ea0e3462b924d05520ca418c818506ea0e0c55f404384824ecc119897f0096010c6c3404ba9fa5c8c5564043860e09049d982331bea34fc6028c16807f1a3c980402b86ae17c2009c7972ab500163b8876320a22d8a000d031005640e4002844700863cb401c804b00263f0400090351c2214bc331903709c211b401f87b71ee6018c2818edb1e7251341f3403f80863cb401590390a5e000481a83f90096001401c84470cc640dc236903d083a3fdc0098fc1007e21848e484190926127c76d967b02fa0654032931480570014223804b000240d42359037005640c2002c081000a40da040c001206a40c41fc80431e5a00e406c845d2f962ce424a91930f6a1edc307885d01020d742418cb92075012e0098fc1015640cc0258455028a40e2025c0431e5a00e4066809d02fa012c000903520660fec0098fc100de38442328959013e3b6c43891c9032a1efc7c680632f7603cc06b87a1023640a411583e71fee013497f40cda92240dc06c8001206a012c819895910e21efc02197bb1e59027602580131f8202ac000903520660fec0218f2d007e051401c90390cb2115476d8959013e21b44309031114a248429784930aee59ec029404b80263f0481980cd2072152c81d809d2066033481c8455009503360098fc1028a02aa025c04b206102ae0218f2d1eb203c400090352066134c0098fc1206253b4055903b0096027689890368097000481a802baf9603640254013a062000481a8013005640dc2f18b388057004c0df8001206a010c7969031008e00ac04e80cd088e11ac0699032819b033481994ed0056010c7969031008e004c0df8001206a034e06a8b6523de017a066c03f0cb502760158001206a40c400984d5037e01bc0669038805700ac04e82c700863cb48188047000240d400984d501a60014223805f0f6a0434819939f0a96402c81c8f5908e20424070903d20520c140828632821b111c0218f2d007e11ac270846d2072) (q (ReplayFast.packedGroup 6 0x2b947688421021a2cdc50a8ad7286a078c3098b26821b2cbc0128b33021a2c9a116c045063208b459f8421149600945998b2f07224b2c76880550e7a2c9c47c93d10b6222ecb7b857487232cbc3ab8ae514962ccc2cf80530cb208a4241422d949601140128b33019e1cb418c8aff03de15f478a83570d02449c3b3854321f20dec1bb82e70b9e100479d8fdb1f4e060c9568b6d1df901165978b33004a08b459f8af308d2292c59385b1072201145878b150eb22b94389857d0862015428684fb21e248442e786dd221a5312234cae5166605842be91991e2a2bfc3ca924f16810e462af839100aa10c60128b2f08623b3c5254431808a08b459f80250af21b745878af30eb22b943898b33120245ecc2c8b2687232ccc2b38b26845b01145798ed1161e2b9421087592b461cf436e815f91e245d43dc404595e61d64012871915ca2ccc4aa85a702be2cfc2108ed10e7a535447888ef11f220d442088bb0722489411480451e862cdc1168b7f130e02ac5a08a4b0e3a167c5a181110c22185c96587a7164e015423485211f62576c50b84ff12b60b6c0f391da872300940af8b3f1da210845728af306262bfca99822907223d0c01343918e7a23ec42d88f911762bcc5728b3312aa0a3c4f58a4b0b3e07bcc10918b079e0e442f9415f804a2b94579831316662c9c0af8229064620cc87d8aed15fe2c0c218415f804a2bb40128f43166e2c9c5798b3315fe057ca0b8a4b03de1dec218cfbb1681057e5998ae515e62dec5bf8c910b262cba012d4fd15ca009459f8b1f02be2ccc65d8a4b08621c4c210873d11e223e447988a91176194418c8b2f0eae147446a86b10cb2417c2d88b268cb31b7441794c48ca32cfc210873d11e220d45728af31382489411486510f721b72328cae5167e108439e88f1106a2bcc912822915fe27ac3dc80268c671ccc5e289fa82bf2b940128b3f16662c7c65d8a4b086253f41c384210e7a23c441a8841057e2bcc4e09225045208040d680ab0b562b5c0d782992c6900960af8025096f15fc8cc40258c662d0458f8ae516662bfc0128a4b03de045c25b402582be00947bf8b3c804b057c0129387166d0096572863316821d540af94fd163e00943288b7b16fe195c6024025962a009432bc66b0d9519461c48ae515fe255c2d5943501220d940d98af302de056ca788c67247d18ce015815e853b50bc593415f963e2b945998b2702be2bfc14e8a4b022e50bc44c883d019e60bc579429d82be2bfc58f8b2700aa2ccc14e8b410bf6231458a429d82be2bfc4ab894c82bf2cbc5728b33164e2c7c02a856d12aa16c4319883b10b2194452581ef022e3ef466d83cf07960ca427f84f902be0a748fa4651a9fa2b94389875700aa2c9c31989030d622ccc58f8055164e16c48898b150a3615b4a7e8651233e2cf479f8b372baa2dec447917b0f09194644e889f115222e482f463396662c7c2d89113162a146c2b694fd112e22b445d95d530422cdc52586c120bd1886003907a8c3b1bec76b444f8f2e113a0e9c1bd03a5061e8018186813f0e2404f46098d6a4332300c52316ad17ee2088aee8bf30e2455742638b42098a283c6ff0a0d03ee22f80fa8bd316549bc40ff81fe49b22f3c60914390bc680282f08b474014300457787122aa21b0c67106c113de05e8c1686df075c1b740078daa001a02bc4f700ad15d62b9933488d3159c23445658e021e4a2add81b2b05143ea4586948a0f1be474c45058c162972281c6050d311406a02802689fb104402a44e788fe55e441944cb8eae2cba25bd551164d0a762cf829b053a5bfa20ec359083912ce35d824689071c342fc446597ee489222cc421245d0d561aa8b8a889f0e141d48ac488970edc46440cd912222a40664429875e5a32078c7b90d21004e369872f002603c220ec7992961104e2ff86bb003e573c9a487b928d6546c207c0c709210c2e3b3876506150f9e38b955487c3122475287d287bb2ab493383dd19165c0c60b43dd8eaa1d646c88a3318ad0f6e194883d11f62c7439c439da76a2d021b6cf17248203ac9ba8bd918cd0bd679b87491e950bc62d3946085a736441c98c8a858f39ec2268e7085533c1c02a428d9fda11347f1427d870a268213dc49300a508e62769498846346e4b8b41f7afee4b8a0fac1170e9507ce2088cb483e31adc46a41d5a372498ca9141cfa37212420e0cb61176a0e4c5b441b1876e5ac20d3cae916762eb41178c12834b08cc6fb4187874a2d4a0b4c233203105963ba86fd06e9058e2d1873682b709f44f041378dae145a08dc7250b76146c2b087550e2259ac27e8b0d120635ec3d981bd01ba228426882db310a1562069c7270852611205ec9830e1a034c5f58c010eae14742ca80bd178204dc5e58c091a924b9447888f911f61fe444888a9119e22ec42d93932b5605a40ad81870326046c2d98587099617aa08dc16502c6011c90487dd0235064e0f88a092ff1061e0698d49026e108405e8bcb17820e3c7d582f715c9056e0ad8c0882d30584c1081ef23ee4f2c2d985b707960f3c1c7829f2741055645588432aad04de08e80bd026e055407885ff0d76034c5f58c010b2a1474ba187b92a3611fca5c85af0b0e22ac479960d0e7903c61d880f082ab04dc05e8bc118020474604815500fa29940b0979682ab034c1c2811d026e) (ReplayFast.packedGroup 6 0x3dc44ed8845122e56543bf899b071a0dfc88883eb272224d408b805d1e6107ce8cc857d29fa0a9c2bf83590abe1e6438a806b00de01a43e588af0ffe211c2b195950fa210744f18d25031e07cc8888932883b019c1ac8799233215fc2be87cb115e211caca87d119660dfc45488b729fa157c035841d13ea4f3cbbe441d8b62147c03383590f3246642bf857d0f9622bc42395950fa232cc1bf87ff1156227c44994fd0abe01ac034818f0f9a28bc8cf892d13aa5dfc20e47cd8e2a3cfc02a9219288a24e46ca89dc8ac71f2c455889f112625dc4b689730a3e16c490c85630f9a25f23e8c7cb1156227c4498993132e263428e85b12432158c4ce87cd993a28ba3e5c06b00de4f2c63b89e283e707cc4ec47bb8c9e5f623d9c22f129d06e60dc81bf1f4d183638285250a46183456d85f900651ec630787a78e6a009a3d1c6bf004d17be0638ad4875b10842f743ab87560eb22eec5dd18111e8603a8077017202ec76c479d81222df4aaf473780321cda3c9d0bb05791e1633594fa8ea749a4162460d8062183239bc02930ca1cda306c6bf0c1a1d4a3b8c0750e051d4e14187028e975af41224745864613da39bc76f048a515a381c6a930ce1ab237dcb7f1751150e2a18c088dbb419484283c71fa518fe38f873911e223dc41a88cd0c7e0c8a36bcc8b1afa57fc55f46d59b761dd234cc21526f91a0e89c9329097d19c6059926a8cdf08bc11a8ba88ca308d41178b808c4b1894348404b8ca2012c5fa4651846a1942336c38507d60aac5a94663851a339a32dc66f00a9196694990fc8ca308bc5c9464d865213da308c73107025c241dc97072ce2076472d878e8bdf56e405e45dda32a313a2e6c64d26665a1a2c1d473101e1f522bcce39222915d6135900e8ab30be45d24543a44a313a00bc5ff002e2f846618a208a430e243b796aa899717dc57a44af95ba28fa250c389134111a62bd8c9488b3043c15086668863045c1edc235065217344e9883a822728cc08943918b2616d4a5a42a1846a062a14ec38528f50a36359859d0bb9098e46182352a5d08b6a9c818a83db17fcba841e79e7a0a320c8c13100f22c9c07f8ad715ca04345258b330b3e011408787131d2615f4a72875316821c043358a61166e15e48d8805517be2c520c5c0790262033c5798045021e2b945998aed08d104c607f8ad715ca04345258b330b3e01140878b3f0c622c7c2108ce32b72531459b946504520f6a07fcb2700f20e144ab80ff218a2d0207fcb33021a292c07f81ed03ce2b942cf8045021e25542dd872503162cfc5e68a171f6215a468c88ef2a96534c44d87e50de60c5c09885588317062c3628b33021a292c07f81e300f20e14572879906b20fb41c691ab261a2c7a0c5cb33021a03fc0f18079070a2b94022810f03162cfc3cc835907da0e34a148aed163d062e39280530ad25b0207fc07915ca011408780ff232a0afc57940ff808a043c599883b112e03fc14e8b1e81ff0114087810d14962ccc2cf883b0ffa062c0c8883d11f622ec419917b00f203fc58a822d0942129c2f78b2f02c216d42c18af318062d02116cb1522de2b94389892b165d03fe38c8079070a169c4c38b412e5a116459f407980f21d6c0868ae515fe2ccc52581ef0b3e0114087895701fe33641168ad7298a2dec1508b3703225bf4afb87fa845b08b4086804507020a14b6b40ff845a01e43588ae5021a01140878b33163e18c459f871504c62d043ca839107024fa4a9285ad01fe0ef21c8c079021a011474e8b7b0f722cda131cb2f16662b94022810f021a292c58f8631167e08b403c8aff03de16d4622927d0ada0c640ae8055280e4e1c5bd8b36845b04345728aff1666292c0f78045021e2bccc148b2e80f32ccc572810d1496167c022810f00f2585c579407995ca04345258045021e2ccc57f81ef0b3e5b9c0c880792b6e05741168ad707020a14a03879f06f20c4411495c8845b01140868ae515fe2ccc52581ef0b3e043c26582a0821b043411687950e2a10c45798383008a5c240cd8b050ee908b61c88b3e821b04345a084af0dba2cdc3aa8b0f162a01140878ae50e26460c48186f3112e098c11644af96821d540868b0f008a043c5728713095e531446a916f09f72fdc19444af886234745794431821a2c3c022810f15ca1d64189843115fe46548c188330dba531490784af16822eec0f044af87222cfc0868b0f008a043c57283130eb22ccc8c194c50dba4434234443195ca0c4c0868b0f162a05f4022810f16660e1c0938b1f0c622cfc20e8359071a2c9ca14942f1682225444c912722ba21d4440883d0afe19ac1938055082243cc6378b3d0d0a2cdc36e823720a612ba086cb3315ca0114087810d024e2c7c2188af288d32c7c218c47b164d0436022810f021a2c7c1c88b3f14fa2d0418c84310e5a2ccc1ab8b270b7650a41c685cf0696050485b443196661584593439195ca01140878b330c6208b60938b1e821b049c022c025045a011408683912a921c142918ada81531d8c4ba80a887232c9c5998045045a0434a628383004a2b943898b2f0b521d5c7d689ce821b01141168383004a16a438c8ae50e262ccc6ca8b2f0eae043459f91e714fa2c9c02a8b410a3e159c4e7839116f62cdc7f287430a910e46a1a809103c606cc0ae8808821b2ccc1168b2f0b26))) (q (ReplayFast.packedGroup 6 0x1f449a8937124e24cc63b88af108e5654308892880fb002c51b879500ba01f404b8a0d13624f543fb920f2b2a18444cd409780ba26dc0058a37143e1664035806f27aa07bc3fb87fd22f621644e4858a80fb01ac037806912f625a4604897703de147c0c6400b943e019c02e806b00de01a40058a19137a07bc0c6851f1415002e035806f00164f543fb917b27fa2842033c0091275002e02e89b6801328dc02e800b0e2a1cb418c807d2dd2025c004950901410026037806900120d5c77b400980fa002c05183712dd253f41538067051226dc00483830e2a01bc0cf81950eea0c2c1ab90871faa0f1c83340a380d601bc05183571f45028e04b871500160c6439695092dd201f4050c6a50a4e5ae204bc00b070601ac0b897090b9e0d5c2008fa680cf002c033835700d601bc0348fa31dee05bc0774067801601f414583190e5a1c5403395090d4a5ae4080812b0a4d01f6005800906ae0c641c1837b2b221cb438a806f00d201b482a8ee12a1217540ca905b01423ff404b808d11a61ee403e8a1b2d7e257a04bc06d1ffa01bc82a80691dc2025c03e895f0f663022050c06d00de41540348ee1009a025c03e8a230ac6283203ecfc920ad002e005806b00da01f451e89b713460d9c3928a02812f12d4a0c407d8016287c51e85bb1405002e005915500fa025cb2296872b661a8c1e08067019201ac0368f671f262db4071833306623d3a04bc07d001601ac036809706ae3e4a04bd1550d464c4c8c0407d80161ca4004871500fa1a8cb4391810f4a402203ec00b0f961e5438a819d033e1dd434d839f2d0d002e3ca80090e2a002c03e8097033a067c0eb8775054e53f4c059700812f01f4004800b00d601bc0368f9922d20b9c00e80a12d0e24fc35e914d012d0286037806b00da3e64004807d22d2085c7c482250446442c7c7879500161c543c5869d0da63ed40d189e71f0a3e7412f8fa301423ecc2f0894e814328bc3ca87290e2a01ac0378f8b0e923ebc31b8fb680fb002400587950e2a01ac037806d230201f47cc8fa922160ba434e86a11f1e085c0d189e71f123e147ce825f078e250a03ed6450012002c3ca8715033a067cacd8775054e5c04a7e400b8e521c54037806900da3b9c764800b2c8a4604acd869d0d42457a005c7950e5201a4037806d1dce3b2438a91692012088c3d28f092c763bdc7c583331e0a0c1c75c85551dde31d44a440098e2a01bc034806d026e1f340ec807d1dce3b2400496452d0e4f0c1b7810b0f11002607e813700fa3b24034806f00da3b9c3e680091e025f7c654400980de01f4034813700123c2c3e681d903be3c22004c13700d201bc03e87cd1d924a6478080fd02f63ae40ec8f09031e1554782800900d201bc0368ea11dcd0026034806f0016002405080a30c5e197476e937f04a903f63e6813700fa076431d806900de031c764817b1d723c24b1b8f0101fa13bc1958f0481fb01bc0348f0903be3c2a03ec7cd0e2a01f406380c522aa13ac1e181cd02da512c22d86a52d6d01f60ec87cd026e1c5403e8f67039a03f43948c352c8a0dbc76940fd87123d9c171806900da4a64771841d29e2490407e441d80da01a47b3817b1d6a3ba42e98ee5065715540c740fda36a00bc07e923f286a1242171c2e3254d073609b8f6703b21f341c49687039a494c95341cd80d204dc0368eeb03b25a1c77487cd03be3b8a03ec72d03b21f3435196870e2a01f49f8816d2896116c937416d83b25a1c3e6813700d601a47658ecd03be3b0a03ec1d90f9a1a8cb438137071201ac034832b0b5660240b68ecb1d9a06cc7618779021e01f20b6c389208a2f9c09b8067039a05b41ef8033009e29ca195c1d92d0e1f3409b87150ba61244769802f065605ec9e18747083a11244d9474780d23c0c77f8eb70aaa27f450585b513f10cae0ec96870f9a04dc03580691d963b340ef8ec306563b020efc779031e288c2d88a1883b304dc035806900da1d1c0ec81df1d923afc35191810b9d1d1e3e681372ece44dc38a8ec9236a512cacd802d0e161744034806f018e13c427686050e8e28ba3e6c285026e1f2e034806d06ae3b823a3d39b04ba3b7203ec9ab00fa262a224ca230726313a0c7c9af14160e4c4cb41378e8e063c3ca809107121c5409b84490b522682224d4fd00d601b43e5844913b6266c9b8897a889301ac037875708924f2a3e5c06b00da275c4c9937112e5112638788ad08925bb44b74449915e211c456870f2b2a5bb44c741378e8e063c3ca809100d601bc09b899d1436283c4be8a272b2a0a9c4229659115a4f2c4f44137826e024422482b30f7111262ff86c300d601b499b89d10ba6189c7ca8f9b1f2e1a2c22480548e8f063c09b83892e11063e09b818e8ac7170c4fe418f943e45f420e4137831e1e5409b8a1f083b01ac037806d136e28f44d18a1122fe503a09bc137031e1e543b1808b02e207ce281824e8333211c46b4137831e1e540ca8199026e05ec0a9874702a104de042808b00ce05bc0b881371602615c464418f833e1c54250405d943e017451b407da812565202ed19900ce01ac03483590afe15f4a7e82a703e625ec4fc89c513ca146c02e8cb313365654421884511261ff490c9445031e283c4ed807d126901768cc857d13ca15fc4e289f906b21e6438a806900da28642e785fb0b76) (q (ReplayFast.packedGroup 6 0x100ca628703151e339c67782f9196e493413a84af072e200c151400380ba1c5c2fe873306321c2c2c1800330f60a046264003800604f4286873300ba0afc2fe85830f72154c39a879b0e2e0c643858523060e158c28c860f0c5e1aec381824724ca49ec31385310022551c7b780230a76102c2ce40238eea0dac0118054800704f402e87170bfa1ccc18c870b0b061ee42d38003077201a4932850f000e28b460685d0800704f402e87170bfa1ccc18c870b0b06169c3dc86c12ea202f4a5d82bf0452158c08288f1106a1cd400895470baa0c8c19486e7021e152433d814f028e18444f8804d0a1e13d460690f9176618645ba800314a918665c78d188c23041447d885b08425b2479486c7071a24145b58ba7231629622eac79b2221160e2c1873300ba1c5c2fe83190e1600d653a87b880231cd40088034850308ec140459d996a32bc2e790db21e23c3442f93f88b071ccc2fe805d063261ec38b9381049e044c7694255a39a09522b1c13d00aa15ac2b98d4480bb167436085fd017a0414478883500ba581c912405d8b3a160c0ab8b5f0ac602f439a805c8ac704144788835017a04f42b185830b3a055c19183110e661cd49d791b920fe17f438b8f508b3b02f408288f1106a16743dc82290b7f489461c459d817a041447888350f7208a49128563027a224461f8c47288a01522c1c563017a041447888350af31ee411485648adb041447888350acb489499045638ac602f408288f1106a17f43dc822930ca1c5c399823b189a5c743854563827a02f408288f1106a1ee411492250e661aec94491391722192c3638c4b020a23c441a8229244a1084be445538da61aec2fe8319077215949f04531820a23c4210870d119e3d343ab8d6c820b0414210873d0a621c7c3908d511a9a351409e8573196914c629884210e7a157c082871f0e421b8439a8d51017a43dc5028d45075a1b4c5cb8be72436198c5934531884248bcbdc81048a5307c468442118ada0844377450f8d82131a241c4830dc21bb4906411b91d2149a004c009023512a6004895080af002402b445b8012475a224c0092405107e00490e4883b00247e743f180124f9a053c009014d0f56004954a87430024985437d801247ea1b7c0090f510d9e00487d686570024969432780121f3a185c00911790a7e004882a847f00248df4231a092313a0c4c6bb0c4d00d6399831906920e3421085fd057e0c1c01a868720de19841ea839c806b17f439980350f7254dc1188660806b015439982bf060e0c641a4838d0bfa143c880839d28e5004615f8653064e1a5c1838055006a0044a3940358f721a5a008c60f0c9e194c12d82590e660d6c335921d047e35a478394ef006a013475581890d0221cca028011194e03a46808151275a0d043e0908510924eaa0c4c0d10ca6193ca778733061621ca008c29f01a243242af830b1ca6423cad185310952062403f87c50fba218c008841e86170b3c18c835b09b61134195834106e23d8458d830a86570024864834b210605148948d00864f015418c82bf2766009c38b830702620c9c6c587330b050c9e31786770d2a41ba185cfa1089a3e7a178d5d104b90ba62cc920f22f605844e693d885cf045c95d832685c75b0c3b48990854f1a3c25b8690852f580c1f4429386e24bea139c47f0bd10936246913c8333066499642258d6a3012060c7770181057e0af80c11aca284c6b68c010f2a00ac2238f1506ae545c68d8d611a7a32743358d6728f21094112824d1466312c23d81171556055c67786790aa5093663d83071d8a4192112c3550da22d720afcd6d0f2a057c111c52929f9030606094fd1ac200ac111867d0315088e6b68c010182346c015856d082a183c1088acb0dde2e842198c35155610c40c54211882a1ba43ad8618839b3b1463d40c19f7635b2015cd6d018235ac015805482bf3c5468d40c18182284c0ec40c1842203046258c011ac2057c21987b90452489441e88fb179a34f20afccef1ac2167464882290f723594b218078818308440af835d1802312c63d82130842030468d81cd15565f044f540c19802312c69e8d610ad23dec060415f8422300462580552e2a359c210871f02be1ce2108ca330422084e21081de842308443608c0100aa284cb8a8d6708421c7c39c88f1106a084c53385ff0f722f1c03694bd04524bc419180c906225e9a109cc0115565c546b3871f08421ce447888350f7208a419481cd021e4b2c68d421194661e9c3dc8229174233bc35b8c011ac2167469e85692345077e6008ba12b723592055c0ab107e3d520ecc65529720d4c5c586d10ba1073665d8d60831f09cc912821105ae0e841f88254831b1bcc9f7417b82f60a5c14d8e2482f737c41498df282db38f42bc413788ea1a52095c40b08ea015207ec213065103be396974e8147138cace40a1821e02aa04bc0cd2abe22dc9f64093ad36093404993c101c60fba03ec5bf0d925732037c5a7009a29dc52d80e908e22df2036c6bd0916297c353406b8f7208a41948323021e0c44178882e80d30c64b83959106fa1d9cacc88dc80132844004806b143e4f44501405d845e04c2005c2850226005a004c05d136e002c00489608017002c4c18067845e062a005c00b05f2062a005c06700d201b415188270ffa4f5450f4009946e0024037800b0f2a) (ReplayFast.packedGroup 6 0x18e41e643b18e2a0b4a0f2c7150e2e010c3b4876d05860a3c37b8ded076236b472f8e8319163dcc7a3911d0d46241c0f291ef06623a441ea8e6883fb10dc3b487170dee1c5420b8ae721a206963b6876106a606941818c8f075607f41f644378842105e1a98e5e88231c5455f43e19aea36b21ebc76b0ed2130c38c87150e2e010c14783b1286634cc1dd87150e2e010c38c94fd01fe361c87b8235082e14aa1ddc7151a0d07d64838d75094a07d21d8ce831d02492c6d642d78ab606b2092cdeb1c3a399c70080d505ae04921d7c7171e4a323c12041a58e2e1c5412081a486e71c5457342598e2e431a092c20b04c24c149c2410da4260432019c125023e0b7c0be876d0ed20a3c206937525c661fc12c803306e605341d78055086e11d21d7c447308e3b1a1b9c6f70dfa0d2c72b8da50282241c2318e58846f09fcbfb92a6815715f407740978b6a025a045c10f0155002e3d0838100150216042808b11920c641db9407270205c44e14111824e2dc2001cc5d0e2e009439887b9000608ec34a89f13026443a02bc1ef0e261ad411b96ad1e3e46347a294e710aa0e5c1ca811502221bc43738315079e4b446bd805707410346068829b05f50cae1838ffe832759c420585d0804b064c012810511e220d42ff87170e621ee411480bd244a0ca419183110e1649cc5198a7484fb1aec2ff87350d2a189a0c9c10511e220d4049802519260eb405e83af00f228cc0c7c23529be49cc333416f99ea0a5a066c07500ee4d82046c31f23b100d604685ab0d7a05bc0b88073070629dc96784c527fe26a4aa082890776293438385ca804b024c39a80251466009cac8828914660e0cb8487310e2e17fc01a8372808b1aec2ff871707060c64bd3987707721cc42d5806d0192021c9ff8cdd14a201ba012c045019a055c13e80930bfe1af408288fb10b623e445d88f7102e23c44548835084205f4a7e8777017a18ac114951b0a864894191832908fe15bc6108b5f0de60c5c0878c4b032617a42c685b70b66059c01291e305f25f9465b818f0497092c195427d820a23c441a80bd171a0f4c61f40cd808a024c0668c6d031a041447d885b11e220d405e8c3f244a40748ca418d971a0eb469440cd8e6a13dc02286bd020a23c4420883529fa024c0c6822904fa033483b8c4f01421772066c09329fa011435e818d0452041447d885b11e215bc318810f076203347aa8c7a84fb1af439a810511e21c344e08c4f119e1bac01384212871063608288f1106a10842a18483020a23c441a922508425404191838901220632022c04504fa08a439a84f7020a23c441a85be84fb0f8408288f1106a011411485430ade2244a7e877704fa02f491283230de614cc2518411093a00acb948c4684fb08a48d180bc808b0f84a7e87b9087e011413e875907ad09f608288f11152224468186b30ade359413e8fc2808b10fc3ac87b9020a23c441a870d119e340c571922519fe1ee438688cf15c618c40878235008910fe3dc8c4f187210843728c5087c3348cac2810511e220d439a84f7187e489411487b919be252c69443d7820a23c4a7e974687a75f8c0c54281820a23c441a84210f7208a414043b181261e9a1d7cb8d172e46dc52b43a98bd25b8c689428186d6120a13ecd4d19fe127463b4205a9d2193ca88416982d2081439787970da61e3c1eb83d307523de44da860507620f846cb41d389ee315c4708abe82d356fc0e9835305022b9c1d7843f01261e5c1f58e5f02d21cc413e8737199d10fe049838502d309040b4428183a656fc34741d3ab7e0a9ca7440938502024cb2085ff0f721b0c3cb8bc70452041447888350e6a074c5ae428181261cd400981052a2223c436d87b9106a08a4a478281168d108ea7e8d5d019a348a205c79109e21e3a049c73b01261af41d78b5d06a6038432c4093820a23c415f87770126111c015875700a608a441a870d1f220ff4467840395c64894a9d43fd80a608a441a870d119e2b8c1c7d22518a10d76598854283a70a040e940938126544214bcab9017a058c6944093812659047f594710845024e2728093070a4b7ca6690c48127574c04983af0caa0d4c14b4093875e3fac3cb8a430806007c1ae83fd012612fa1aec38f06b9100e1ae8feb2c82195421f838f86a63cba1b5cd0d244a549a140c3110e8908961c7829e83a71cc41e092830f2104f6a32858080df0e0c5144069846e089202ec1bd059a074c403832a8047115402a40118e661c5c2fe805d06321c2c001828f006a017415f87170e6a1ee400886c10046085c03495910ba901a60118259003a04144788835017a000c2fe87b904520ca408780111e425d44360813d00ba1c5c39983190e160a3c15f85630a3223ec42d88a915be551c4fd847f03225fc44168401071a161c4088cb718f9008e2fe80112ea21b042d3810511e220d405e80030f7208a4194810f051e04f402e87170e660c6438594bb057e158c28c88f9117622a439a89f1009a3c84a43850f08fe13d401180690ece01bc41684010b0e17ac6b0406f8e660ee4a8140698b4e2e1c3cd8b7d077245345164023870601ba008c05d0e2e17f439983190e16148c3dc822900060afc05e8563020a108439a855300221e6c259401191e220d419488fb10b623e445d88a9104600447c8848280230a3c35886b71ede))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c0a384470c5e00e2099c6f70dfa0d44007810f01ee0c1433581350df21bdc0a186650cc211ac94d400f81ee1c5c38a8ae701ee04d402480190e2a1c640a9846b001e43dc723400f809204d422380f702a611ac0d281f5029204fc37c86f70cd6198431783050e2e035c13891d50f6a1ef48ef883126da07f452980d700321db43b482c11c62382c6e38ddf01ca609c20481bb001e38a409989f70a9a38ca0fec28f05920bf20fac62f003236e46df8db5007a04920d2c0190e2e1974ab78dc3048236e46df82cf051e4c920a9c66b00321be437b871508f219940a6814f066210841a98db91b6636f41e38c8a828703dc07dc71706e503de09a80490ed61db43b0876901ee11b407d8a850032392c09f8dd50e2e55bc710814911d637b207dc13501ee11b423580490e2e03ec523930081f711b42358e8b2dc25fbc297810f007a111c31780fb1baa054c2a691311d1d03ee00c81a51c9503de09a844700921dac3b687610ed203dc23c814d150a03ec0a38dd4825f29fc12040fb8c72053c6f640f7826a111c38b871508e21a3c07d812f0c5e1c5c1208f2500321db43b4814302a603dc10a8a7f05ca28ecbb48f1103e903de097815301d21be437b86fd0cd2139407b41f5a52e3a220a1c7172a6a090400c86f90dee1db438c8769028503ee38a87170d1e0904a9a80190df21bdc3b687190ed203ec0a1d56f277e49b43348753042e53c4272941e81f71c5438b80490d1e18bc09a844701f636fc6d8803d003236e419b81251b6903ee38a871700921a3c317813508e2111c38c803921ee374a01cc03900320cdc07d8e17024a390207dc03900320cdc07d8e1d024a391a07dc337028600e438b8241051e006429781a51bc2383407d87b50f6e477c3e192a1275a38949328da0834b050c38c8353066e0ccc0928c6d1c2a0f1c6ee413580aa611c019871709c2291c21e40499c9e006438b86f90dee1c5471d803d0092397c34b868f08da111c3178e51026a000433482652c5626b43da84d323be39548fe86a31c4d04d600c8e3b01ae1f8c9818e60824b099416592b92c55012600c8e3b04e2062a014c49f22a500660928019005203ac2708511024a006489c876b0ed2187c02486f90d5900a6014801900aa1c5438c85811d8d049600c8055308e00ca073c46708be39c2021c03d007637ea019c2c708ae0e6a014d847003300cc00c8075005201c49d494aa8067039c01983531bc604943b6876107da43141a08dcb0376010c2238717054e18bc32786531cc2394409a85550b9e39720acc71502610496092803300861c5c1534125834a18bc0198447024a02c405a80cb075e00041288df6824b07d407381a5024a1db4019876107da010c317815926de132421c8de31c9e395c72880dd273d05663b6876107da1be437b815908de298c9618de31cae39446e594811cb907d6073876d00661d840d283ed00861c5c37c86f70e2a03ac23891cb238205620d2c3530065060e9cf8e62824b00cc073876d0ec20b8496a40338086049416f93750e2a039c22387170df21da4347830d25c6193c06580330306096435440338e2a1c5c01382df25c60a3c78b9375164200cc0d281fd1b4a07d472b41fd86620cdc0a68dbd1bca18e46e641f5a1c6393a0d2ce6706623962019c1f504521c541798717071a00cc0d2853907b907d63b58769098d06963b58769098e014a019c2df0ed61db40198b708307376c6fb8dff1b36382419b83311ee637146fc91ef03760f52092c4470086060c09281f50e321c5438b868f061a18bc06581fd034a43dc70041a5964206920fec12500861c5438b868f08de33aa0fac7150e2e1bf412c82e30d1d0496021818326ea039c22387170e2a0c1c147868f061a4b8c31780cb25ae049412c87172a6a083c0fa8e1f1c6607f46d5420f9c3638bc6d481fd841e0b4412a8f7283eb07d42f18d9921c6379a0fac4cf0e3253f46048d2303fa36646ba84a703e907f60df81fd0952241c6ce82d11b3d07f638c817d022e49b46da8db70f92413c3da412583060c1c18692e32482039c223879f024906961288e1c824b032c37b86fd0e2a1c64bef83492fe20d4409c813f25f605cc0928bfb1525060e37c87692fed039e073923f05c20b7c37b86fd2549039e10083d907c6111c3b587170dfa1db43b087190ed2039c6fb984d048254d4336926d1b4a0a3c4cf86d5120e060c6eb40e787b20f8c37b86fd1642612472c40438086039c0d241858ed61db43b087691bda36b472f8907029a061454241e58cca2b9a0d2c1fd082e010c38b871515ce5a5c0d284e508ed06960fe81a503ca108420b81fd8df21da4bfb830c83cb010c073c0eb08ed010e22387170df21c543b497f703fa490478b88f50192038c0218027051e10846d68e8307c2129473840438df21da4bfb81fd24823c5c06488f5088e038c07380cb0e2e1be43b483cd03ca3d1c114953504b21aa4b61988725ae010c6f68dad1d0638d47108e8f1ee60b4405387b480871c5438b94330086039c920876905e61dac3b6876119160ec462b8165071a0f2442a8835205631e419443b18e2a45b46c841e58e2e1c5402186f70eda1da43cf82c304ea0a0c0f28ae72866315c88e83b11bee09bc07f43cd8ed61c5c38a876907ae130c29c43b18dee1d84bb78331066e1e3c1d88de51b9a) (q (ReplayFast.packedGroup 6 0xeea007c0390066003c00c80491c8e37cc720826f0c2a1c5c38a871931050126019804184e2056201dc52f0a5a585a01cc0330e2e1c5433f80330cd6003c00c876d0ed211ac0218041009200ec3178039057a594c351807500c500e6235803900c2442c38b871501a30afc01340758e2a3192031c0191cf2392468a8e7e80c311ac01c804905da1394007876900c64d1c03a89d100c101d601984210e2a2ec2031c04909ca01042358033060a003c00c87170dee1d8438a8719004a1e44656802704660f146418df31bfa376c6f88e03019603941648271037e136411f8061803205ec6d08d9b0522367a024c46b006619ac38b86f90dee1c5432f8ae6808311ac019866b0076594c2e7403b81f600ca01cc0330cd61c5c37c86f70e2a0792019c033088e00ec238800f008600647258e0501461ed4433826b01ae11ac73d803900822bec8e88e91227638841758a3b090e03940c2829b1b59010623584711cf639c41fb84471d1e136421585551baa051c72f403b8df21da401d84df09ca1a9a01dc033001e1c5c38a80411d163804236803b0d1d010601984470072003c00c80410092010c030807501a203543da80631be658ac6f74063888e00640518e0d04c2018a06ac01910ce477c06a80f704d6035c051982b0f7a09b470540d5803237cc6f78df104ca47f203ac44701ce1ed443391df00ea111c00c80d501ef390c7068e4107ee098409a40d5888e09acc1581331c2e0fdc4b2842d1c3e136c9618e2280c3003c019803900820124021844700c20cc406880e70f6a219c6f180d51ca2393c9cf896509b639749618e6081cf00648ff8de10146376a068c0e918450186175844700321db43b482bd00c21ed40a4844723fe00643b587170e2a1da40518de103a22db411982d7004d028e13581e880c300643b68769057a111c433807500c238ac716896507ee38cc21684db258638da03ac4471bfa37ec1fb8965085a380c26d92c31c1101864338447003201847218e41261e153c1a08dc880c3111c38b871504d6035c164829100c21ef441882fb078a009a024c0410066111c01c800f003211b47258e05008609ac06b80610f6a1edc3f091df0f8660ac71080d105d6381400c8e4b0eda1da410e804901d203946f682c51b5a50f497481811bb1012603a848726de32a47478dd5264e3762020c033088e00e400780190ed61db43b087690c5e010423697ef1c963814021826b01ae01843db88611e8e1114740801f07ea0124542852f0832124c24f8dad01ca0254a0c8e9517a60af2024c02f1d021c64946817d128a36b4a598ded114e4c4c7474041806611e4317804880671c5c38a80330d2e039c745403380aa00e400780190ed61c5c38a87190ed21a5c7258e0504d6035c0198e711212242c578981b12f218bc27080191c961ed43db91df0f8660ac0208e211b5a0bac32e80e51fba3a440648e81059e06dc9e3403981ee00e431780190df21bdc0928143088e11ac23886651cf65a5c7388e4b05da0fdc13580d7270a1ed43de8867106210b47bb84d91d023a3c03b8a3b014637b20a1c12501ee611c72f80191c9639a416687170eda1d8438a814f07de37b401383c7051e3fca099c0191c8660ac70c412581ee003c38b87152816381207bc0390c5e003c00c80f70266111c0a18df31c0a37f40218dfb07ee05243da8867085a136c704864f024a37ba0a4c01926aa37ca0a1c03901ee04cc590803a80c7111c031413f84d6062a01dc4470c5e00647458e471cee00ec13580d71cde01841fb87b510ce477c21684db1d1a193c70e81358416547a099c0f70e2e1c5409986971d1504ce02a845f08aa39aa07bc00f01ee1c5c38a846d0d2d03de7028b211d15039e073805481a30d0c71a40398ec21bdc0688791001e00e4286862d088e1b7c024813e80731d8437b80d10f22003c00c876d0ed203dc16289d1007103de24987610dee03443c8800f0ed61c5c3b687150ed203dc09981651d4204d4223868f027f00647258e051cd23a3c74880d704d600ec16681cb09ba1fd209ac0d1001e006438b87150a2a1a3406580e51c9638147348e8f1b5a3a4401d82cd03960a6c3d641338e2e1c543b488010266015434694af058d04ce37c87610dee03443c880f70ed23a8c4e88493001e006422380491c9638146d6826b14d6010207bc7170e2a138428480550d1a00ca068c6f90ed2034403a80770d59034627185af001e006438c8043009239c47258e051cd2035c13582cd01a203a48e38a3b0a26111ca7e849300c21ed43db91ef10ce21743e18861008236b44e88e8107f2106407b855f08d639ec5b2886b1eee47c40e381c30e4e5be207bc0190ed61db43b087691d1614bc54281a1192e05241f540d180320124725800f1c0a09ac06b8e6900861c5c3b687610e2a37b41f780f701a21ef441892ef051e009a068c061088e4ce2051c0191c9639a41e382cd0dfa1db496392ef01a238d41478dad05ca442c07280a306ed03de0de80191c960b3413580d71cf600cc03087f50f7a136c26988311d223a0496386a31c69012638b87150d1d00e637c8769186e1a9a007c039001e043c07b866b026a012400c876b0e2e1db438a87190ed2085496c82410d3250cc53f82e5084234cc08b8411259e2dc40a784e108f100e600780f7026a012438b87150266) (ReplayFast.packedGroup 6 0x2ac63d40fb8156010c25b8c7a81831a2c0c440ab9802010c1ab872d01f603046b687550056358405586cb0afe19ac0c5874f051a1d8c3b2876719de5c8ca7e8069174202441b28c4b0d0223241da855a8157010c1ab80fb00aa02ac0078043018204946b08d6d0eaa183c01585cf1a7a10042b390b70afa1d0ca7e8d1b00d208445d08ffb086504962e78d6e8157010c6b080c11ada19ac05580ef29fa346c69e84010abe1054a00872508a10466042879e821b41e40c540fb9aca010c01580fb1742057c3bb8d61078a078468e827518960e4c0cc8d3c81f703ec6b6828f078a010c0158d65039a0c1c0c5822f22da312c1ab8fff0bfe5ae4b748a7481f71ddc07ac15f008501e611782f90e2645ac88a4063a45e23ec42d88ef21f623c442097fb22f248e4aac92490102071416a80db09ba3a7a021c0fb1aca00ac0218d6b020a23c441a8d1d0f7208a460092251895010e5d080f5004e17fc35d81cd1ad60414478882300c61ee411491b90e06010cbc540639ad6041407a8119004e23c441a802b021a35b401a807900c6300208cc0f518f504366b5802b0b5603d401381cd020a23ec42d924907920e341e781e318960e0c18c837505160c043dc40fb81f603d403c8235180103ee60080fb01ea183c0138d6b020a23c441a8667244a043c07a802b07121eac35f860f1ad601e46b38c4b2c8618140429351086608dc91f83de81f700ac07a860f004e0e246b5871f244601e460084330d9a0244aaf8c4b06da4d4207ac0f51ad6024c6b6802b18020afc0868c4a81eb03d415f8c4a81eb03d460040f78bfe1aec381946b081e44fa07acd6b084235946b580931ada2fdc25640e78f860c9a06cc5ff0d764cdc381848f003e07543dc40d5870607ecb10408b811626fa051c41500a901d6150922480af23ec42d88f110825fa492498892f8901267ba8381050a1e7c63392e28057012402b8d6118f630044168aab189607bc03a8d6b014608a43dc82131aca0a3c11a810511f223ec2ed8d3d1176216c015856710ae17cc8c583cf0b7a16e427f82248147489441e88fb020901d6625804918f62aac0f7815f0ef634f202bc0d51742012463d8d61155607bc41680751ad6028c2008d3d00ae01542b385ed117e216c76283ce80af1004555882d180235840248c7b1ada1d542238057270e359206acd6100ea35ac39680a31ada0c6406a838d2a5258241ab834a81ab012463d8aab03de0f2c42990fb0efe34f2051c0750eee057c6b5407580ea28cc03a877700561cc4012810511f222ec0248421105a31ec6b08aab03be15cc0f792470bda17cc07a8cef0b5e13d43b3961922ce1a8cb8340759ada01245558d61020a23e445d859f18f607bca068d3c809301246b04063afc6312a024c0491ad6024c20080491ad610840498d6d2b9a1e0c16d87af00c60a3c08288f9117623c4420871d1802312c5558d3d105a0c4c8d384ad073215a4a7c964b1e2605fc06e92bd06d1018e0248d6b020a23c441a8093057e01d403180531f2208a41b5853080eb01246b580931ada01d40518b9f16b6484c56840a3809235ac08288f9117623c442080931ada10848b88ab118922a9c69c85310626469c25685692bb605fc14c836880eb2d2c1d68bfe80c70afc2ff80491ad6024c6b68c010232312a024cc01019e35840248d3d189611ec08b8aaa80c31cc46af404995da346a021d5df174100b6016828b063e598c046404191e223ec41a885b065205fc926403587720c64ac887b9128200d49314033911a0d9a00cc4ef2645003e38a8131009200cc007804300821da400c876d0e2e090453f820904ca386c70582c9051e385cbe587b5103209e2020c04900321c5c0198041001e1c547128e0d26c609a472586971c8200f4223862f00be1ed48ef92a08093003c00c871700920904932828f00c639146d080611c81018e0ac80490e2e090414792650066003c1328e1b1b3a385c030c4a508ba35d2024c0330e2a04c4021c04304d609946f74043803237cc1308e0c808300cc00c87170e2a1a3c5738e4b1c420994098403380321c5c3b687150ed200cc3478ae7293e392c02080431c0a0af41358ad68087006438b876d0ed2085409740418e2e0a3c12080191c9638141488e34807313dc337818a80671c5c0318049048200e4019862f001e01843278043008239d2021c0430032003c9b1862f0e2e1be437b87150cbe1a5c22380751cfa39cc70488b12582028a03ac4d1031609ac6fe939f1bf5018e01c8033001e1c5c329865d1d063a440c5826b1cbe38149ef869906620cdc7388dad1cd2018c6ea4049807200cc00787170e2a012473a8e7b0c9e1a5c73e8447031609ac7288dfd0d320cc419b8e6b1b4e39946e88063894a071c1d040498066003c024864f00c3613c24d4049851e00e4317800f0e2e1be437b87150cbe1a5c2238041009239cc01e88b110d221c43e187bf271a028c6d786991c1101262668019001e4d8c01c862f00924e7c7274049899a0cc419b8049273e373a024c4cd03060b3c26698a5083d010600c93631d0a4c0c7364039806618bc00780191c963914329864f01b2390c72684531c760cc419b8e3f1b920b6c0e384491c8100ce00780190ed61c5c3b480411c8a00e434c8e41098e00cc6d040398032010438a8df304de04c2019c4a50842))) (q (ReplayFast.packedGroup 6 0xac56d8ced0eae0ff201fd0010c0a1ccc0608519020a23c4454801100921cd400380cd007e149400c85a702be00ac10e8ab1044a0734119808f2f224e5a119c01100921cd49bb82278d2e1882112c6970bcd08762d383890122044201fc6bf0c0a1ccc0608519020a23e445d88f1115201240128cf504360e242d58091001e00ac9bb8423226600fa10dc0491925033630280cd0166030c13f8ab6841f041447888350f7208a41b584210502083a10bcedf04ca3bc2109cfb9153108465388cbb1881082e9388631189d07de05e846514dd07962ed8c3c83a348bc4788841106a12b4050918e83475af40e841918b6200aa0c7c02500321cd4008812f8d2a168a07fc38310de456201ac0352e9501d629187050d7e1dc4306404980921acc03a80bd2c860642040c6bf057a07dc1614057825e06c2024c04900ae020415f8c68810302040248c391a1202f4909818a8103015c024809318d1015e04080491872041447888a900ae01241088b9b02ba339c0ad8cf8810302f4210804919ce33e4390856905424c6202bc0491a12108404080bd245e484c189805709590206040804918710206024821111920e346738a1719f101d6210807501fe020403a8049031e30e410886bf020a23c4454831911920a14a03838d02ba3414363820b0d55063e01282110d7e068c0408075020a23ec42d88f11152108402486cf1876063c18c940702ba079476a8a91013e082ebb0802a83cb08445038644834701d40248081057e108461c82bf0dca313a040c08129fa0d6c08288f1106a012430781a3231e100a0d1c10511e21c3478c40818eb201d408288f1106a0094024870d01021b3c46785a117ca489411a8b16831f0094646408180ea108407f807504461d6408288fb10b623bc87d88f1106a0124108828f0c1e1c3463495592fd2492404088cf09ba036c0df82cf053e537c57140ff8b4226ea03ac04919be0124a9e810511e61c340f24049817a0414478860f009208a4333810f2a6a01d4108838106320a146339667128e40aa03ac60f042202f4024810511e208a4a9a8667021e2d54015810511e202f40248229106a489407f40498422068c02480bd042e04144788835005601d407fc213017a08440c78055020a23e445d88f11152108407f8a6f188e61bc131856b095e082a10bc21114e6068e0c787350c1e1a5c05e842106a60a8480c418f831e0a8405e418f8422063c04781a30d8a183c10b8381050a0afc016824503e9085e08288f1017a199c41a922503460064939418f8422068c307818f07020c64142879f2cce5b1a0c7c019034602f408288f1106a08440c780fe8347006401282110e6a085ca1a82010b560e2436281a2842f02f4082845911e1084e05e810511e2199c11a80ff04230eb43d8810511e220d45bf82bf16be489405e420f8e1a233c7a698028417302441a8c4f0a86185c4e041f395020a1435f86ab2886293a045cc910452022a092c1250489027e0b8828503e6093c355809f0c0a3caa104c713120107f628e859b116507d61c08c671df507a6257802a82b7495401540d58b56024406a838102b60dd20f2c92b0055077e84b90910b0a3e7a0eccb4f022e2e320eac26503150286912919504520282007c00f19b907460079710839b003c4e541cb801e1e4a0e3c00f0941070e0078fde820f003c08341b1801e29020d2c00f1341068e00795888343003ca844199801e45020c4c00f0c0d061600789868307003c8af417f801e4cfa0bdc00f19a505960078d9482bf003c48f4159801e432a0a9c00f1ff5052600781a2828f003c8dd4101801e04020a1c00f2e6104d600791108267003c1f24131801e0ffa097c00f288d04a60079148824b003c10d4121801e1dd2060c00f0e1500fe2c988df22c217b200cc00f0b4e15ecb9192cb024215045a681290e021c1438486bd019a272c01f89f3097a122c00c92650d460a0c10e96fd2db615448a1802706a608b200cc6bd007e4b2c094857b169a169c2a08121290614f400c847c807f003c96581210b4e15ec2a08705019a04a4380870913961af4b91850b007e5bc425a8f1c807f003c284850b259604842d3857b0a821c1406681290e021c244e586bd0a32043cb91949508fe04bc1148217042a520c01f813b02623fbc1b08357105a19340158833107a45ec47d8587020a19ca01fc00f25960484097857b169a169c2a08705019a030455286bd02521c0438489cb042e520c10a94950a16329c48c82ef0e8200fa060c00f0d7a4b2c09081290b4e15ec2a08705019a1c0438489cb042e520c10a85090a165c8c12080c12e2a4d64092813121f255040d8879b07164b9a098c0c302761b7c9138350825f003ca4a850b259604842d3857b0a821c1406681290e021c244e586bd2dfa04bc1438283043a309c368813b004e0d5c7f7412f801e272ca418227180e0d1412b85c903b24dd49af82bb06ae009a092c3530756436201fcb4d007d03ee35f987b11920a1422589f7218103d630f84e12e6902aeaa3949280870ac4a46402b808600ac05597710056010c05583870f32049451a8cef1ac203ec02a80f51a3617ec69e4125824a18bc02180fb01561a44a7441258056010c05588c5008602aca7481250cd6033c07d80551aca3004625818b19de10cc11a8994824b010c3428d668157) (q (ReplayFast.packedGroup 6 0x1b7c2778136806b0414478889100a6560439a800b0082347435d8383057e1e6c01a8121048e1644ab4853080a702140038041020a23c444880530d7600443dc85ff178e111c0c5804900fa3f0c23f8047266e50145888ea324ca1b7c26494a5093e125410b4085821e02140058757008234743dc80ff0b2216ac2d495692269021604287350016010435d8383032e09dc09040858e6a002c0208d1d30ca00443dc85ff0d760e0c8dc808502ca0f7cbbb806d14ce1e6c9329108810b002c3ab80410f7234741c180d905160adc180866b0b2216a4ab495a280fb043c39a800b0082347402980110f720d6c0be800703163f0c02384212d9623c445493cb0bd205740e280f302ce478c03e879b02ca036404292650355021668e816501b20a243e386bb0bfe2f1cc32817d029246e46158085280a413436f814f20863bb403f8ef6810b132426f88db029e0004776824b085d01f6005820100160e0c046810f00821ee468e91eb0355014e02087b900163474c329293255617fc35d97f7019203ac91b9201000e073c751404180160e0c00382bf063261f403e8053008101f639a82bf0f45014e1428085280e319c9a8817100f900460058383000e004415f987d00a61afc1428119010a319ca9a935100fb52347958f1726ea140c53b951280a70044020c2bf0f4d0046003827c8017004405e804100160414478883500d602f403e8053045204144788835244a23e445d88a9002200ac19481f7188e313c2b484ae801701f40298229002202f402086bf000e009400580cd01b65b2c4788835244a082a06dc0410d7e001c0088025001601f40298229017a0c3c8a88b1917d9033602086bf000e0044012800b00fa014c11480bd25fa0094b6588f1298630fa03ec0110bfe619405e80410d7e001c03e87b92ea20064114866b0226009401596cb11e220d49128c4f0422042461f407d800e1cd434a81ed002301246a68041002204144788049146631444548d7315726164015405d81b60172008c0110092041415f88f1080a086c03e8a8d07f901f602086bf0092001c39a80190b4e015434990d500fa353402484251b0501f621083532149004605e8049084201f400880cd157634b4a208162802304144788891017a0124008811514da30b46214115820a00444788835017a01248ca982f177a05bc53c407d820a23e445d88f1106a108402480071a9602f4020828f0e6a0454202814d031a321453c8c1f18e24894114805304f6006402a88ff18fe538c03e859f0b763ec450b86b9281a53e416d837c831b041402480bd02de176c628416f820a23c441a8421017a0104147818b009229b4912822b00c5053605e800700921cd46c28abb18a632246a79195244a043c114805300324fd402a8693088215ac21290a521da053c6bb81ef1fd904560248d89019b0104464838d07020a1408288fb10b6012435f8d050d8e2f9c53f82f30792321a020c0bd0082030608288f1106a062c0248735004e2ea415f97e318a10106003818b0e6a17fc060822f0082033401f810511e220d49128c3914de169414040cd8082062c060822f0ad90106060818b045e041447888350652043c1918315062e1b9c37988fb10b623bc87d88a91046108415f835b0bfe1aec0038735019a0534249803f005651b40208ac114f6430c17c8cb7249a0e541cb880309520a8c3f985c48083062c11788f1106a0c8c18a83170de60ca447d885b1152001c08b81151a5e31b469a8cb7249a01041ca839703d616342c7884f0c7d0536060818b045e041447888350652043c06683230de61bb447985ff0d761c347c8802b0a5207c48618cf8819b1aec2ff80070f722f1c18c80250e620ee41a8960904fa5c243b997208183001c0608093019a014c1148d43176612b415f8b5e819b17fc003818b0e6a1ee45d78a57007e08a494f81d92be903065b38a57174a07bc5cb8613005500fe00c86952ea100460248d2d18da2fa40f28a96800f00fc18c8311020a23bc87d88f1115220d4008860503161cd406086bd000e0d7401380930056033437a8109017a06342d3962e800f03040038605007e1c2439984210022012439a81ad02de1a5c10e85a70a82173c9bb90bd065a05349fa9718843b108402487350ae20a5c39a831b02a61e6c59682452abe4b7c41b416f820a23c44548421003200aca7e804926ee343c23f8bef02dd06b60088735004a047600c8226819b01245d6971b18250306008821d007e0c6408288f1106a004402480c1035a08a41c7811c818300fc18c80110092041447880c1044a10141fe83890d7e0c4442088350c0a1cd43868c510f36233cb2c8ae300564894114808104ea0d8c635851d0199089601f83190182041447880110092400418d8709004a31443ac83fd0b5220d43868759119e2b8c5ac922923290306008804919d900fe008803f0182087639a8a43004d057e2e1802a8183057c00c94fd004a00fc30287330182146408288f11152004402487350056583c9bb85870b1211fc0ae94c12d02009a0afc007007e1ccc21080110e6a01540af8233004e1a5c04985cf21bd023e06093811ac6093a01fc6bf0c0a1ccc0608519020a004401f808f004a53f4066c8ef21f623c4454804900564ddc2c3847f274a1b1cab28d88811f181439980c1020a23c4024852300ea) (ReplayFast.packedGroup 6 0x119208dc03b02361acc00185ff010e1dbc01485a90b5600ac27b81490152004406d806d03c20e4c1898275265a1e0442286c7115a09cc353403b8b5200442d4802b023613dc09a85911b1e021c3b78029017a087c0ae875703fa46340f1806d2c2e00ec087835f29e904d601587570b2216a46c7890122f6021c08d80110bd2125487b96a0823716ac0664087805602f42d880f280530afc06d80290022011404384f680530afc12380290f35044638984f681a301cc06840d589223b6204fc2251a8d021e18c838300560f142ca8757010e01e603c818a810f00a435b80cd0f3604d2041c1fb06750116039800a805301cc1c19591051261f415f802905165c240b8873106320734bd380452c320e7c28040458db255040418110805301cc022961900520e0c39883b90632050cb848171023500a61c194fd2e120574015873100e60ee418c80452c32050c28c87571b1e027c0438149120622b42c688e5118e1d7c4148a2d2b2209d427b800b000605bc265911f00521822043c38330fa0c64bd395412b221a8c04384c4808b0e0c039970900565644144815d0b5e0354022812704f103560a48278813f0c64bd383b90e621d940c94073946600ac05487551a3a000c387838300e6027c142940706f21c1c1c693e3017a04dc3638390813f01cc0b282990f3501ce05e8d1d000601cc04f80a90eaa164c38796ee813f057405493fd08fe1afc15f809e80e701cc066816530d61e6a039c31900e602a406681650f360e8c06a80110b265d5c04b42998402434a14bcc4d2a4109de13b90a8830f1ddc03681ad01b61f9c27b4179a2f643ec30280bd01e609b423f86a725521b1c90b80a8816305d40bc80b1229e061c0134291992201b2143c7570055031606280b501762f7200bc6c31d42005a140c2e9106509f6060806d239e03ca13dd09b048a429a031c2451e69014e031811700a509e610f8010800b0fcc09080e30572001213bd0b10b0a3e92138d17b04db02f463b80f284d3000c11a84f684c7089431a42598466062a12bc0ff010a16c404640c98b26165c06442558b760894c104251888e106a02fc44700bd0936223842c80ab13fc02a424b89f20152122c44d00a908fe229805480b3016402a405b80b6015211bc45700a908ce33b80548463118402a422b88c60152113c42500a908962b38054822316a4088421d8d12173210dd8651539082e2ff820a842f1af42f742038ac2080a108c60b0c01083e3ab89ce841b309402a40098b360022105c6bb1979041e18e81068407166c57b41f786a62efa0f8c72f1721044ec32811283d700ac2cc80c0825f006409741e79aa22b3c59284cb15c107967e987491fd1074e0f3805483a320d442080a08007000c6c341cf8006074a0e0c0030dad06b600182d2832f000c678418f800607020c6c003040505be0018d8a82cf000cbd541638006572a0a6c00315d505260018bd0826f000c29c4127800634fa092c00318b5046600193b2822b000c933410980064b6a082c0032d5d03fe00196d881ef000c51c40f38006355a06dc003191503660018b84819b000c68340c9800633ea060c003157d02f60018d7c8153000c6c840938006342a046c0031ab502160018d8080fb000c69b406f80062d82036c00318ad018e0018c1a80a7000c561404980062e62020c003165100d60018b50804b000c54d4011800634ca005c0031761001e1b89638800702f401a802500161ee411d82290d7e012402080030a8e12b2001c0250016010401a87b904763174c328011000e454423480250d7e002cb2c80030e6a00d43cd8157000e0044286869504620d4c8594041809210840208011006a1ee411484ad187d012601a87b90452000c0088c59244a20f447d8041006a009400587b904761afc001800703165b2c94f85471a61010639a84f7006a0414478883500221ee41148003244a316408288f1004a00d441a80110f7208a42a185ff0d7e04240154035806a009400180110016001c024873515ce362462881d109ed00d601580350082004400380490e6a2b9c6288c87072657aa020c025051e0044003818b009235c46278c7f181219d48bc84ad041a018a01ac04900063622012c035000e1ee483f800300220104015800b045217fc35d8025020a23e445d88f1106a014c00e804f009a331c86e84f5018646d42a194fd0356078c2f9912b153d014e00887b9000600ac89f847f0452041447790fb11e222a441a926310e61b1c2a18c772a563562020c01100061ee411480250842083c001801129fe02f42568cf2804b009401ac0c1017900960018011000e1cd42ff87b9007e46e407b40038e6a024c0018025004e1aec2ff87b9031e46e49318702804b000c0498735004e00440c784128007002c01280030e0a5e7a001c00b004a00d400885f9000500d60058f690049000e005802501260e243d580350006001c39a86950e621afcb2c818b024e01040928bc70e1201d4921943480830e2435f808116463fd415680a880071afc14787350bfe000a01ac0252e46002a008c03500160044b918024806b004404980070e6a28cc13e8026802300440208735001661942ff86bb006a0594126806d14ce1e6c1d28b2d00dd00d601580350abe004402087b90e6a002c68e85ff0d76001c06c828923720adc46d94051d46)))) (q (q (ReplayFast.packedGroup 6 0x53f401284f702ce3242023c02500221c44004806d29fa055c3ac84f70ebe20f403a40098022009401d80a9017a0024079404589ee011c02280c101b607ac01281632c2e5b9c036802f017a2e74adb404789ee009c02280c1002200945fb828726950116012801101b60114054803b044613dc014806d0116011a014c6bd0051011e27b80110446009464884f700ce002a022c4f701b61ddc3aa80110e220094022806d035a011c06685a11206324444b822900e5011e03687e7021a002a022c755008a00a41c183190d7a03342d08078804b011c0128148810f036c05e81ef010d009601584f7008e025c03680cd026e00940548011017a16d40588465002220ec44b90f71f8502c624e87b90bd208a43be4097808e0c8409b4087821200943cd80c1010e069203dc47f2be600aa035c0b100d9011e02386b100f6049c070807b008e049c035807b01b61ac402384f70022049c05e80f308f6043c0c6943503a2078c0ff8855025223041e7407b808e049c05480b100da011c09380f300221d7405e90f700f6025c01540b1874e00ba04fc06d017a036c0c381150ef50256358802900d90206405829522d901ee05e801100f613da023c02b21ee02f400880f30a3617fc30784930eba1ac42d880812e2a5bf40b78727012a034c2ab8427008e55348c8888f09ea45ec2c3847f0d5a499425f40478b62146c04f88b7112222a4a178587008e1214a8e8250813f17b42f580dd265e221c442886310f209448f680471ff102562d8851b113a227c44888a9117250bc82f84af0181020605e80f30b6243dc2ff875d0d621604ba880ab0d2a05e445a85eb09ea04aa03dc16308f501d61e9800a80e7004407990f704ce1ee4001403b805602f427b8073032e00943ac83132306043c389890122f603ccc2c80c100760264084820f0abe43dc03a97a080e701ac03680cd07a203440398307001613dc0c580c10e2608bc754807b2d0a37d2039c3d1023101ae519806c804b00ac0358011010220ec44b8025021e0352012c09f02920204035801109ee1ac41c4802502d204dc039806d062645bc0aa815d106645ec2ff80b103564994356847f04d90096040883b112e01ac00884f70d62027c0a48389026e01cc036831322de05540ae85ff004a03b408780b1035e06cc0ff81f924ca0252076c01101ab43dcac0409f810220ec44b87fd106601ac008851d019a052409b84f70eba03040c682e90a6e01b4255844f0381020604f806b00221cc40a4813709ee03042d683e7022a0204757806c813f13dc068809e816304dc0a480b10e76021a058c5ff0d62071c0d7891b03f204a404ad57b0d5101ae0668137029213dc04a806b00da0c4c0b080c1017a02c45fb8322816303cc2d885ff01ee1d743588833107645ec45d826d08fe126435685eb0506157c14b406b8bfe093c035847f04e220ca04ac0f30a3e04dc2ff814909ee1d7404a80b1049e139c0354095ae460252058c06d01e6147c09b84f701820a0427b809f80da0c4c09b8bf70e89025605e814d013d023e05a80b3015a0e1c04193c4811b09dc044c78703bd021653f82151a4d01f689c80530979018e8518fa10b0a427202bc35700ae018c85282452131018ea8b87650ec60d5c02990b30f0e426202bc05706ae08c4076909280af545c3b2876306ae08dc0298231211d014e07a850c809b018c799402f805e4d44142879f0632501c08980731e2e54d4058402f8632501c14283812cd201cc017801b02e900be039802f0632501c142838118ce1afc3d0804d0216040c02b85072919013618c9407050a0e0463396690d7e1e844e1948d21f2015a017c2850702319c35f87a100e6013400d802f00a6025405a80d480a71afc3d0804d005e0c64a03810b003606c401588c902ba0e34142807303d602241db848b0d56139497685a7020a095c2c488ab115a224c48b881b00fa02340428053285d01361428073070201340168b7329a1013618c828511920cd435f808f138601340fa411382260c820adc22905cd050e8418245210904d68498245213d01ee03d83070232050a04cc149019a1c4c0058197026a009c0c5830702321aec1178c9100da00a4060809900f6050e6d18ea8826b065c0a4800b031608bc15f829082531d7405e80f3025200ac2d485ab0b62004487b80cd1d0e464424e9728825303dc147804500da13dc1c480bd04ea03cc0a18129026a004487b851b08f6043c2ec81b303c607e40489541026e501423f802b0b6220320a1c15d27b22114456815a826b021cbcf807500321e72068c0d10d7600a2040c5ff011e59dc3dc402582920094142806d04ea04dc27b802b0f72021c11495dd02c20302012c149026e021c3b9876f10e64cdcabf86d9010200942e9849130261a5409a92a7272a046a09ad489023715ec09540818bfe0202012c1370bfe1cc40a4802500da0c640474025826e08a499b847f09ee021c2c8876500564894419917b06b61cc401285af0f220e340e740258bd2162c0b08024810f16443b7802b0b5616a40148087007613dc09b806d02364cdc23f87b90452489408292c8823700ec2d5811b029209fc13a876f005201b407b813709ee16a4398808700561d9409a838d081603340088c2b0f7208a415992252bba20cc0ae917b035617a4087849d21fd04d6996884322de) (q (ReplayFast.packedGroup 6 0xc11387270a3646642af85bb308a227444f8a65112222a445c81e90a69011600184b700060d640228c09007653f48cc855f17f22fac532851b014614cc44a888f118e43ec023818b22e62d3caa7802b1832557403d892e808f000c1ac8c0900762fac05180470c1e0a9a023c00300762fac5fc91990abe1e648ae94eb0e9a306460a871b0b76089c6724045800619ac32d94eb1829010601e927e80772bb400140359932000a017d7370a1900a622182a88017002c0ef4027a24a4ce4154402180421e1c11f90ce8043435c12290e6802f11041544015800628ac64e401380061cac09885270331002e12280628013062c11a8c508007004cc3280030026002400a800a8007004c0058009002e180c6268003004e1ddc01784f70af61514015810f01fe09f200bc0270eee005c286814d004200ac07f85cf21e202f411280f28043008400995c30015008600b814d0a1a000c01387770f36002c27b8013001208a411d8c4d008a00a40a793e1062200ac19180ff0b9e20f47f88021004e002c27b871300061d540f580870ebd00a6013877700ea00aa00bc0030016009c3bb802f002d009e0048027003200a2013c013001600240138035200a617c62691b1043604f201ac03b0125009e24980288017002c0134029807602a2005c02b00521ac40a4800b0152004c004801903da02ac2d3800302321a5418381f10da60834b0c802d981a5e02005c013001200a40a4800b0f7208a42ff801909ee1d7435880f30102025406080352aba1b1c353847f2ca222a445b802c806b03cc48b88bb005b095405e40298052032427b802901e600ec01685c3015100b628f87570e26082487d803b130200b4aae80a8805b11fcac780128053002c0168029006a209402084f70e260024079851f03d6004c36080190b4e000c7a98119060e08a410682a5156a09d4262847f2d86525c0544041801204bc00940358eae00a40f5941b09ed00b60168593017900b601680a9007613dc03687570626004c004918328563242016c02d00da03cc088896a805b1ddc0018013001207ac2cb802d00920364037818f006a1c942e1940323120c4c114970e805b01b42cb81eb0026002427b80410452500c0664017813e03ca009c017001200b400180130b521e6c0e34041a44a20cc87d83130726623c020872502be4622016c013008e01ac01680c100564714079406b808e005c00181ac808f005c035402d8152005e004803b003200b40b78047002e00b4004803b00321a3405280130b4e1b1486a90a500f202441c48a69151101e6079803b002600b400480190d1a02942d386c521aa429400180bd022a08947f6814f21d900b6004811d0075009e00180da802f00ec00980090b4e0e0401483bd050a00b43a587092cce43e41bd4013804e000e00b803b0012169c0c2801900061884009869680cf164c11282632e524844363847f0d624e9201cc0250911005e15f818b002e00e436086c3032e049435884f70e261d7c41e806d2fc6002a01cc017001200ac12b85cf00ce006436286970cfe00e4120902480cf13dc35f8098802f049400b806700f1020e2bd916280f300ac06481372aee000c0bc890080eb095c039c5cf2161019e00b800329c217f431383530a1a000caa382a8802f000c00485a70032005c7a9807d04360d4c004801905521b4488b802b04ae428c1229096807f425412290a0802f002400c867f0d2e0d4c01582570b9e42f2001c009000600fc0398385008a00643018067002e18b436f98650f720adc4399405189a0aac26f8a4528de1d948ee4067800600fc039804504160ada00bc00300e6019c00b8009008a180cc3285ff2b9e350200bc009000601cc01f80450c0661946268019070a16a400b821117e1019e0018073008a002430185ff30ca573c033857b1d59019e00480670a7e04aa033c0730012000c01f84f7008a17fc9f1802b04ae1ee4439926504ea08a4c3294f700ce048c5528211010642040ae95dd00d9019e087827c808b1b0c0b7869504b2204c022806680e700240018073003200fc03c80750d8e1ee410594052372234c08d407580e6000c01f807500f2082c0048073003200fc00187b92372619c58886df023501d600180750f724994439407580061ee4039803f000646e40048019280a00ac12b85cf11a643d48708f0f094a01d203cc2b7000501d60048019019901ce00186950c521a5400191b9088201140b782590d2a019e286814d21d2011e11380f2808b168c004403f8006002401d87970d8200fc2d38019053a1c1437f81a32c79000e0048ae7008a00ec2d38185007213dc0b780030bee00ec00485a7030a049c30d88cb107a48941e8806c808b02a402281eb0eaa05bc573868f09ee000c2fb800901e602f40c585bb051a09a4a5b80cd0d62169c00c90d5044e407c85290ef02660094a478c62808b1d540b78ae70d1e011427b8003001202f40c5828d30d60332022c0030bee00e4120812709ee381c30d94b7119607ac41e80d1244a01b2012c0c3233500461c286c528ae323ca27400981ee0114023837f0012431405440098012011c01480bd29fa004438880250eaa240c44b80f3031a50ba023c4f700da004402380c10eb200947be404780da1d64a7e800900221c44012875f107a211c02380a109ed011e023800300da) (ReplayFast.packedGroup 6 0x1412081a7073a0c1c8034017844e3562008c0831a21001600183590316000c0218067096e011406794e90cd6018c00280550496005c27d8003096e008400891990abe00ec41c88331076233487d889b112e50bc69795931a6a30fc39385bb242e1dfc2ab86430aba0b641cc80f906dd005e0018043007653f48cc855f002e20ec44b8d132c3614d2002c003096e033c01794e9008646642af800505e9005e0018043008a033c8ca8c46800b000c25b8021000a00ec946801680c7000c067803b29fa46642af8d2300c61772021c021000a01d455e800300ea01ac03384b700d2000c0678385007612dc00280450e2646642af804300da2acc54c92730e4a146c2dd82270eaa0c4c03785570aca2274114832f11cd01d60228117000600ec691806700d60e1425b806900420014022804300da34bcac980cf0af201be00185bb2332157c41c8833119a43ec44d86430efe09241c681f680d701ac00184b70076008400280452332157c067806f022e010c0368ab3157a1594392851b044e16eca09883280df00ec0028a990076348ca7e8005008a010c9398c910d6201b402287130bea00aa035c045007608bc0ec800514ad01a60108005008a00ec11995fd1a5d019e01082a700d500860018005008a00ec7c3947729d619ac0c5802129fa348c5598d73014610c2010c003004253ac33594771f0e019c01d94fd031601140348d4d01460f6a034c003008a11ec07e80cf0011019e001803b29fa00840c594eb0cd651dc3178011008a46642af8d131a6a34a42dd8755046a0a34194866710662274489802b22f61dfc90b83a9248a0b6c17f4021800653ac33594771f0e00eca7e8011000a011438991990316010c03687550b7601bc4f78a991a5208d40348c05171a1ac4a9e802b0b9e019c2fa901709ea30fc52381f31fc20082037c0030eaa010c01d818b29fa01148cc855f022e2ae411a80690146295c10182130d8e226441e85170ac901b60088005008a00ec69a81171581010e01d80451546045c689402f805e03a400291c70a2a303427084df00d900be001850d005e3c6c66483850d8a01d4a13402f800600bca3b803b29fa13d400891990abe1e6424083e904820e340218047034e2cc43f4904a80872d8c6958052805f010c2708cc9283a34ac5b1802e8087000c396800300ea01bc28680110f321d3434886c116fa02cc07583f30bfe010c3dc4075981a143400284b1005634ac0bb8339001501be606850d000a12e425d89d101ca00bc89284e100db05dc030c00b0055011e807824520190046008806f00da00ec0308045008e2e3461f831303165c6c419917b005600ecc2c8d12808f000c022806f22ba19ac01d94fd00c246642af8117297e011c37886f306220c4c29a9511085222543638249040a23343208c54808f000c022806f022e46642af83251076225cac0802a802301b40088047043201d2008c00300de00ec03080452332157c95b80b7017202ec4f789df134a00ac008831302b501d603a800300760114037811713de0d5203ac00300ea0e14037806122ba1ca400291990abe1e6403d848107da0ecc17a8fd7284a3e940c08ef900e2323c11c813480f7000c03a919902963cda03cc6b10c6501d6001915d233211c44e38f2706a901be001806d22ba19ac01d8061000a01148cc855f00de29bc54c83130a36011c03a8ab928ee2af40c58727044e01e452b971b1066226c0c8855680f3000c002893d06a901d6001803b153224f4a7e80452332157c051954d112a231c9ad835514ad01be0028aa280db00145598003008a00ec0308c4f1a4653f48cc855f022e60bc031c83b112e14d428d8d4480b31c8c3928d50800b080400240499212424a002c063008e14340c58003008e0e1c3cc83f3000a012402c805b00c60ad477c8fd707da0b840be82a9227201ac82190a92a2a417403f8001216a1f0416c84d70616076c0db90b109da1742024c003070e1e641f98063000a0ad402383ed05c205f48cc806b0092050406792fa80d753a4001404980060aa489c87992a2a4174000804926724ccc2608a468093016c3c38fd121223d8484d909709ae06ec16c85e308b50016001804700c6012428683870f320fcc181857707da0b8403680050056067c0d481510272000c19f803b29d20aa4009806a80db000c02483870f320fcc1f6806d00de0abcb24819b00060e1c3cc83f300920abc015804700c61434181857707da0b8415494e900d641749e6406f80920e1c9a0406d836a06ac0a882930a41012639d8003008e00ec031806d070e1e641f9938b25560fb48e1804504a60aa402491391212410c32880af20262ce4808406d800651dc00183870f320fcc9558063008e4e2c014406b855201aca0e808c80c7000c3cc838707da0fcc170806302ca4aac18492931616023c08f91b480d74ce424382a8809309048068fd12126292484b4045800612dc022806b009213f45f1406b80060d64022850d18125f1c849404580062314022406380061e640a94045808a011e25b8002808b01140238c0f1d62000a024c03b17d5011e01d8beb008e012400191990abe2fe45328c150e4e089ca5c85af0f0e3392024c22300060d648ae866b181252e42d780490d8e5442024c0032332157c5fc8c15044e2142023c03b17f253f46048c151832))) (q (ReplayFast.packedGroup 6 0x363402f80a500de19ac00b818b183236246bf8d59046a158469a801900761b3c020806480bf005c0528d7f044a02946ac403d80de008a01bc001006e027201dc0a503160024066850d0c5a020c36f805f007600f400080f308da02746c680378c7a54c2019c50d0106033405293b10066001c74d83fb0c7a11fc01b854b1aa1017e03780f28077029412081a7007501062f2801680731b1c23f80318046020c83681d50062000201bc023010602949d8862d20da1b7c85f80310002003606b800c8063527c018400d8c7a093443890970f7e099402040078066008c0418017014a01a4006812b276218b443b90ad0126329c4e88e9b059e032c0748efd007200dc02f87b510320c2c1f881bb037242347b2800701460d0482d835b24420002049d0bf215a1a6c34f86a3013501fe85e806f0482038c5bf9016807302947ed8fd5004a13a4014c2530052175a006d06720da13a496b93b1007203e412985d700123f34838906103ba0b6c0068f5e80d300cc00b854b00a6419c034800909be51bc7e685e11a89014e01180830066005c2a58d5101da014c00480698bbe3512029c083014a18b436f803d000218f404e818a807b527ca4780871a4e01aa019c02301060294832803300124ec4316887721461b7c8538e9b059e00f484e89d1194e3bd406580e91fa600dc0df8052807b02949d890a3010601fc31686df214e0b3c74d8069211e035c01e85c10b7a33a2041c075011d01fe67c862d014a1b7c85382cf00d3135443b908f01ae127c77a80e5007a06fc0e28fd31f42065403f403d807a014e18587b500bd00ce00b80a50066177c2e790a28067008c0c5906501be02946bf8cf91a8a01a417b80531fa6020c26785c700662132041c0a51ca6428c96b8039213a034405b80ef092a125c24c8d730f0a35e2029c0230316419403482f70ab2037c05281e30dba014c85192d701f6024a029c4cf014e220c426402380a602fc00b8f810045014e00b808300d61d8c3b280f70012014c01140d38aea419201fc54b01d9005e00b8083011e01ac03a87630eca034c07e800900a600fa07ec08f00ea062c11f906b0ca64282069c017011e01d406c80bf81ee0022018c6ab0d5e1d8c37f806a802f029400b85cf216d00a60ee80d2802f029421780fd2172005c0c580a5004202bc8354021814a527c3dd82ed010e088404d876300d5005e2d780a50062428405f801721165fb4110808700d61d8c1a2401781fa42e4052801700421d8c0144021814a0084014c08700d5005e037801680431d9ca4f80210052526c042403181fa42e42d780a51e8e021c03587630eca1d9c0818443088a03fc0378031148e5fb4014908b0041040e84a90ab014a138400484bd092a33e467385bb1a1103fe84a8f472156110c222806f08da291c004901505b903f633580f281f30094a1040f784561e1c84a40238046090c84740f5869a0d1c18c80c081e7021c03640578d821a42001c057000503be0778002800b00148d940ed800a3db2003c005000d03ae00294a881c7001483e40e1800a3c5a06ecc350005036e002924081b300149c440d5993a000a069cb79000503469c38002819f001420640cd800a55d2064d4790005030e0028c96818300147ec40bd800a494205cc005256902de75980028167001456440b1a98e000a057c0051e5502a6b1d8002814b449c00140a3800a58da050d6870005027eb5c8002813359140014097a2ba000a04ac00526e9024e002919c81234604001408fa25a000a046c57f0005022e3ca8002810f1cb400140838e56000a040c005078501fe002820680f71a1400140758d12000a039c005060d01be345800280db1d44001406b8e9e000a034c0051901019e3a1800280930d5c00140158006085402782f10e5a0402004c003002a019c3458069202615fc893818b0012012411a8d888093000c00a857f224e3064004c003000a062c00a857f224e019c34480692026002411a806d009242d479586bf20d2097c035800080db000c002801500ce1a2c0349013060e2b245c190688093000c00a806903161b1c2bf912717ce0124001801500ce1a24bf6825d004a5f52004c003000a062c00a80670d161a24034901300da3a9c6078c8717522f9c03790691eea097c004800107265fb4844406f80060054033868b00d2404c7538ba90d7e1a24c2e804880db000c002818b002a15fc89380670d161a2403490131e5641a412f907d00021afc035c7bb04420d12033c067216501a600180151d66000c00a85f100e6000c00280150afe42bc03390b30d16291c034854b213e11140638f17291e41a4b67818a80d33564ba48d4480cf000c32b801480ab2dfc67b4049aafa0002014c0051645005609a80050052000400a84c909da42c4849803d0092107478b9068809301540e481bf00cd00560248015088604d2024c049148e10f415440679ec605147eb4029809200a4031c00300ae194c1544029a91e031c01440498f72062c0029013009209ac97c4049a026012409f9068809300140248ef901c6062cabe923b000101261479013009209bcabe90b300021a4432981348093000c02a857d0092124cad24055a15e090c849404580061e54395905d043a1e343c7843b2625010e001855f03a61d240f282451fa100ee002839d065500be2be80028043) (q (ReplayFast.packedGroup 6 0x25a001c001012e002407882a900060394005400380120aa40028001244e009c001400b800a00240098001012e004431182a90a1a015c04383bf291e465c1dc83c10116003c06e800d02e63e0c0e1940500561e2c005400f810e00041df948f232e001c8dc800f02820052009c08700020efca47919705520ee41e080eb03fe007a007c007005e0544293817e801b000404b8623006a1434003802f010e591c55280dd2a0e04b400780eb2739002600082a9006a0014000808b01aa0aa428683b9071a001c01794fd012e00240098047001a01e4059805502d90036000800d0a19004e000808b01aa0904006c6c52551002600083c10552137c2e880a8800b000404b809120ba0aa4000802d0131000e27280a08003062c00d8007011a001400080eb0186018c00e40018036001c046800300f6002400086530085002600d8007011a000c03d802f000a021c00086490ca6002401e82a9009e0364023802300410026003808d0006006c03d80010ca60544006804c8003001c046800104c2004c00b80090f0e006421e8a472019005e009800104ca036428685152a7203945238683002d004e000826501c2418c3c3824500121384832400d800e023402d801b001a132407080630036001c04680030ca6193c1a081390276016c03d80670a1a1cfc249827b028606f416d83270f864dac01480250d32034a006c01b000e023400186530c9e0d0409d85d70032143428a849301ca09ec0a180291d3606f416d80e726d50016003808d0006019c0098005001a00c4003814100360234001807b010e0aa43298fef02b200dc0eb8032806f006cb4580bd045900c62868671181a0594040400d800e004c002814100360234001807b02fa021c058834f0ca6056402182a90286011c60680d9222e003446c90648027006c003808d0006021c0a281f903fe004c058834f3022041c329825b013e007e15491c7194e46d403040138026001c0a2801b011a000c03d806702a605941208073003e0cf411640138036001c046800300f6021c28680090552578c3298647003a0b845508a472a710016003808d000600bc00d8151027200c419f80050a1a004c154400582a200c41a08007067e52b409c813b00360234001807b00ce50d40b282410102001402882ef0c3a0622018c151006206ac003808d006614344e8873f0b5612ec03e8060806700ac003808d055244e400485cf011100c60a881390276006c003808d0006021c018850d0552194cab891b48063001c046800300ce054409c813b02ca46d2010c021008d00a677982451de900961228ef31fba12e425d8061024206740ba4023848a09ac832402184d6418a00dc007011a000c00d80f0803f021c1a6834b05d6030200dc021000e023400180ab000e023400180210c46019c04382a90a1a30343389117291e051c00d83192e26008c04381a1005605d4005401b800e02341548c0d0ce2523c043850d1e4e006c04097f118521234203401d810e001c0a280f480370084003808d003e110400c867100061894311823d0036007486e8023800e00bc293809e8043001c046869100050056283808702f600547f74019800e02341544017a0ca091483140118d22025a006c24520c6425c26c805c800f008c0528019000e003400b80f300de11b4120818b00220084807854f0a963d5c39f901680433a9c37d4019801a01ca003c0070082023a003c00700450046006824100e6012c0768ffe800f0034043806b00da1d8c3b2806f000e15446aa8011086a00642a087050189006601594fd08e60034120808700da19ac035876300e600643aa956b018a527c38383492a720e34b2781e68023021c0358763014a017a003c00d010e01b4037866b00e600240038011004201fc8364021814a00940144011801a090400b80730bbe2cc4807803f1ffd001e05d800d010e01b4037824100d61d943b18073003201640038319006e00c4363802106921b8c1c6801108e653f425e8d55224500c605285cf09e5001e063808700d61d8c0068073006224fc10b847f000d00c60528005010e01ac3b1806d001a0084275931f02d6060a006c023001a00c427284ef08e900c6043806b001a008c04187650ec600c42848550806300c42d7800d01c2005c01d80010072001c029847f20e200cc2794039801a008c21a8083010e01ac3b1803b014a55ac0628285000a05aa018c00d01c2008c04180391e8e13b40184039814a00e42e790be8073008c03280a5001a001405a80390a1203eca6c4039801a038405280070b9e00e2032c08700d600340708763007605ac353803788fe122c003400d810e01ac3b1803b00ca003404a82e102d602e2006c08700da008c032846d0076000400681d520c9003601d8001002e008c041808700da0194236806900ea00342a58d51006e062a006d0a3217e425c83683f71d360032034c02301060294057806880eb00ec05293ba80d3021c036802300de020c03587670ec600ec05293171d424c7c0e54065810e008c041806b0ec60294095805f8a0a111201ec101025900ee01d803d01b603848e9403d80be021c03587670ec601b401e808480bf021c02f806c8077021c035806d002e1d8c3b3803b00bf527c020c075004500ee06782c30582036c07089532936002403a822a803303cc02f8083014a) (ReplayFast.packedGroup 1 0x92001c046800100e201dc05680bb1e4e145482189de8003000400180c9008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40568 : (runProg 6 (evenMask 217) (s40568,get4 s40568 0) p40568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h112 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7513,(R u1 Z4 1)⟩,⟨(R u76 Z796 76),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6386,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z3675,Z7727,Z270⟩,⟨Z1054,(R Z4994 u109 109),Z1054,Z1054⟩,⟨Z1873,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1873,Z1873⟩,⟨(R Z2689 u56 56),Z6666,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R Z5125 u84 84),Z1210,Z1210⟩,⟨Z2052,Z5741,Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R (R (R Z4302 u56 56) u90 90) u120 120),Z654,Z654⟩,⟨(R u126 Z1535 126),Z5262,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z5852 u112 112),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨(R Z3235 u64 64),(R Z7299 u98 98),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,Z7561,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z4666 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,(R (R Z5518 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2586,Z6442,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z308 7),Z3722,(R Z7750 u28 28),(R u7 Z308 7)⟩,⟨Z1095,(R Z5024 u107 107),Z1095,Z1095⟩,⟨Z1934,(R Z5663 u107 107),Z1934,Z1934⟩,⟨(R u117 Z2758 117),(R Z6891 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z470 76),Z3967,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R Z5155 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R Z5769 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z7069,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z689,(R (R Z4410 u56 56) u120 120),Z689,Z689⟩,⟨(R Z1579 u27 27),(R (R (R Z5289 u56 56) u109 109) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2365 62),Z6058,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z7355 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7602,(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4904 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5550,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2635,(R Z6502 u98 98),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),Z3775,(R Z7769 u98 98),(R u71 Z329 71)⟩,⟨Z1126,(R (R Z5055 u56 56) u120 120),Z1126,Z1126⟩,⟨(R Z1973 u98 98),(R Z5686 u109 109),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u126 Z2815 126),(R Z6922 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4118,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1384 91),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2183 u98 98),(R (R Z5796 u107 107) u112 112),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3104,(R Z7148 u98 98),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),(R Z4478 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1598 91),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2411,Z6162,Z2411,Z2411⟩,⟨Z3372,(R Z7413 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3633,(R Z7688 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u4 Z973 4),(R (R Z4943 u90 90) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R (R Z5595 u56 56) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z6566 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z362 71),Z3825,(R Z7816 u98 98),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z609,(R (R Z4243 u56 56) u120 120),Z609,Z609⟩,⟨Z1464,Z5233,Z1464,Z1464⟩,⟨Z2243,(R (R (R (R Z5820 u56 56) u109 109) u112 112) u120 120),Z2243,Z2243⟩,⟨(R u126 Z3200 126),(R (R Z7249 u28 28) u98 98),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z754,(R Z4554 u107 107),Z754,Z754⟩,⟨Z1646,(R (R Z5366 u90 90) u112 112),Z1646,Z1646⟩,⟨Z2461,Z6306,Z2461,Z2461⟩,⟨Z3422,(R Z7463 u98 98),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7519,(R u1 Z12 1)⟩,⟨Z811,(R Z4618 u107 107),Z811,Z811⟩,⟨Z1713,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1713,Z1713⟩,⟨(R u121 Z2548 121),Z6398,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3692,(R Z7736 u28 28),Z289⟩,⟨(R u117 Z1064 117),(R Z5004 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),Z5642,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2700,Z6690,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,(R (R Z5751 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z670,(R Z4310 u90 90),Z670,Z670⟩,⟨(R u126 Z1546 126),(R Z5268 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2318,(R (R Z5861 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3255,Z7314,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R (R Z4684 u56 56) u120 120),Z864,Z864⟩,⟨Z1782,(R Z5525 u112 112),Z1782,Z1782⟩,⟨(R Z2610 u98 98),Z6458,(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨(R u7 Z316 7),Z3735,(R Z7754 u28 28),(R u7 Z316 7)⟩,⟨(R Z1102 u30 30),(R Z5031 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1942,Z5667,Z1942,Z1942⟩,⟨(R (R u117 Z2767 117) u125 125),Z6895,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),Z4067,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5163 u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2136,(R (R Z5776 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u121 Z3045 121),Z7075,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z696,Z4418,Z696,Z696⟩,⟨Z1583,(R (R Z5300 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u126 Z2393 126),Z6082,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3324,Z7364,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,Z7614,(R u1 Z45 1)⟩,⟨Z917,(R (R Z4914 u84 84) u112 112),Z917,Z917⟩,⟨Z1819,(R Z5560 u109 109),Z1819,Z1819⟩,⟨Z2643,Z6522,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z333 71),Z3782,Z7787,(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5060 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5692 u112 112),Z1977,Z1977⟩,⟨Z2842,Z6926,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4155 u84 84) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 Z1389 91),(R (R Z5199 u90 90) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2188 u98 98),(R (R Z5801 u107 107) u112 112),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3117,Z7158,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z723 7),Z4494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2425,Z6190,Z2425,Z2425⟩,⟨Z3378,(R Z7424 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u4 Z980 4),Z4969,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1839,(R (R Z5605 u56 56) u120 120),Z1839,Z1839⟩,⟨Z2665,Z6594,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),Z3837,Z7825,(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5724 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),Z6979,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z621,(R Z4263 u90 90),Z621,Z621⟩,⟨(R Z1472 u30 30),Z5245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2248,(R Z5831 u109 109),Z2248,Z2248⟩,⟨(R u126 Z3204 126),(R Z7265 u98 98),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z768,Z4567,Z768,Z768⟩,⟨Z1653,(R Z5376 u90 90),Z1653,Z1653⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7525 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,(R Z5406 u90 90),Z1723,Z1723⟩,⟨Z2567,(R Z6410 u28 28),Z2567,Z2567⟩⟩,⟨⟨Z293,Z3708,(R (R Z7742 u28 28) u98 98),Z293⟩,⟨Z1077,Z5011,Z1077,Z1077⟩,⟨(R Z1919 u109 109),(R Z5654 u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6710,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z446,Z3881,Z446,Z446⟩,⟨Z1235,(R (R Z5141 u84 84) u112 112),Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z5756 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7045 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),Z4382,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1556,(R (R Z5278 u107 107) u112 112),Z1556,Z1556⟩,⟨Z2348,(R (R Z5872 u56 56) u120 120),Z2348,Z2348⟩,⟨(R Z3260 u125 125),Z7332,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R (R Z7589 u28 28) u98 98),(R u65 Z33 65)⟩,⟨Z877,Z4702,Z877,Z877⟩,⟨(R Z1790 u3 3),Z5530,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2616,Z6478,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z320 71),Z3754,(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨Z1107,(R Z5036 u112 112),Z1107,Z1107⟩,⟨Z1952,(R (R Z5673 u107 107) u112 112),Z1952,Z1952⟩,⟨Z2772,Z6899,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z4086 u107 107),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1372 91),(R (R Z5172 u84 84) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2154,Z5782,Z2154,Z2154⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7115,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z702,(R Z4439 u109 109),Z702,Z702⟩,⟨Z1588,(R (R Z5310 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2402,Z6102,Z2402,Z2402⟩,⟨Z3337,Z7378,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3613,Z7627,(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z941 u3 3) u27 27),Z4927,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1824,(R (R Z5574 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2647,(R Z6542 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z337 7),Z3799,(R Z7801 u98 98),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z5065 u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u53 53),Z6933,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4172 u84 84),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u91 Z1393 91),(R Z5206 u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2200,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2200,Z2200⟩,⟨Z3121,Z7195,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1634,(R (R Z5354 u90 90) u107 107),Z1634,Z1634⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z6206,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3385,(R (R Z7445 u28 28) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R Z7696 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u4 Z989 4),Z4978,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1861,(R Z5619 u107 107),Z1861,Z1861⟩,⟨Z2670,(R Z6622 u98 98),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7843,(R u1 Z389 1)⟩,⟨Z1177,(R (R Z5108 u84 84) u112 112),Z1177,Z1177⟩,⟨(R u71 Z2023 71),(R Z5730 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6987,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,(R Z4274 u90 90),Z631,Z631⟩,⟨Z1487,(R Z5249 u107 107),Z1487,Z1487⟩,⟨Z2256,(R Z5838 u112 112),Z2256,Z2256⟩,⟨(R u126 Z3208 126),Z7274,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z778,Z4582,Z778,Z778⟩,⟨Z1657,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1657,Z1657⟩,⟨(R Z2479 u64 64),Z6354,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3445,Z7480,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7529 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z4647 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1734,Z1734⟩,⟨Z2581,Z6422,Z2581,Z2581⟩⟩,⟨⟨Z298,Z3715,(R (R Z7746 u28 28) u98 98),Z298⟩,⟨Z1083,(R (R Z5018 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1927,Z5658,Z1927,Z1927⟩,⟨(R u117 Z2746 117),Z6887,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z460,Z3886,Z460,Z460⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5148 u84 84) u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2083,(R (R Z5761 u109 109) u112 112),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7059,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z683,(R Z4390 u109 109),Z683,Z683⟩,⟨Z1569,(R Z5283 u107 107),Z1569,Z1569⟩,⟨(R u62 Z2358 62),Z6042,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3303 126),Z7337,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,(R Z7593 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z887,(R (R Z4724 u56 56) u120 120),Z887,Z887⟩,⟨Z1797,(R (R Z5539 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2629,(R Z6493 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z3760,(R Z7764 u28 28),(R u71 Z325 71)⟩,⟨Z1118,(R (R Z5044 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1965,(R Z5679 u107 107),Z1965,Z1965⟩,⟨(R (R Z2795 u53 53) u56 56),Z6911,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4099,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1376 91),(R Z5181 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2162,(R (R Z5790 u107 107) u109 109),Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7133 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1592 91),(R Z5329 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2406,Z6126,Z2406,Z2406⟩,⟨Z3353,Z7392,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3618,(R Z7648 u28 28),(R u4 Z157 4)⟩,⟨(R u91 Z958 91),Z4936,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1829,(R (R Z5585 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2656,(R Z6554 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3821,(R Z7810 u98 98),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1148 7),(R Z5071 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z5709 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2865 117),Z6948,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4182 u84 84),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R Z5226 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2212,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2212,Z2212⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4519 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5361 u90 90),Z1640,Z1640⟩,⟨(R (R Z2453 u107 107) u109 109),Z6286,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3412,(R Z7449 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3663,Z7713,Z247⟩,⟨(R Z1046 u53 53),Z4985,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5624 u107 107),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2680,Z6642,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z402 1),Z3863,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1193,(R (R Z5118 u84 84) u107 107),Z1193,Z1193⟩,⟨Z2035,(R (R (R Z5735 u56 56) u112 112) u120 120),Z2035,Z2035⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4282 u90 90) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1497 u125 125),Z5258,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2282,(R (R (R Z5844 u56 56) u112 112) u120 120),Z2282,Z2282⟩,⟨Z3231,Z7293,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4591 u107 107) u109 109),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z6366,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3452,Z7499,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,Z7515,(R u1 Z5 1)⟩,⟨Z798,(R (R (R Z4611 u56 56) u107 107) u120 120),Z798,Z798⟩,⟨(R u65 Z1703 65),(R (R Z5396 u90 90) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),Z6390,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z284,Z3689,(R (R Z7733 u28 28) u98 98),Z284⟩,⟨(R u117 Z1056 117),(R Z4995 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1893,(R Z5636 u112 112),Z1893,Z1893⟩,⟨(R Z2691 u56 56),Z6682,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5127 u84 84),Z1222,Z1222⟩,⟨(R Z2053 u56 56),Z5742,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),Z7006,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R (R (R Z4303 u56 56) u90 90) u120 120),Z657,Z657⟩,⟨(R u126 Z1536 126),(R (R Z5265 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2308,(R (R Z5854 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3242,Z7300,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,Z7562,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4671 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨Z2590,Z6446,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z309 7),Z3725,(R Z7751 u28 28),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1936,(R Z5664 u109 109),Z1936,Z1936⟩,⟨(R u117 Z2761 117),Z6892,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5158 u84 84) u107 107) u112 112),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R (R (R Z5771 u56 56) u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),(R Z7072 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z692,(R (R Z4411 u56 56) u120 120),Z692,Z692⟩,⟨(R u91 Z1580 91),(R Z5292 u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u62 Z2367 62),Z6059,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3321,(R Z7356 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7605 u98 98),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z4907 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1816 u107 107),(R Z5553 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2637,Z6506,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R Z7771 u98 98),(R u71 Z330 71)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨Z1974,(R Z5687 u112 112),Z1974,Z1974⟩,⟨(R u126 Z2816 126),Z6923,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4139 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1385 91),(R Z5195 u90 90),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2185,(R (R Z5797 u107 107) u112 112),Z2185,Z2185⟩,⟨Z3114,Z7153,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z719 7),(R Z4482 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1603,(R Z5339 u90 90),Z1603,Z1603⟩,⟨Z2413,Z6166,Z2413,Z2413⟩,⟨Z3373,Z7416,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3635,(R (R Z7689 u28 28) u98 98),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z974,(R (R Z4945 u90 90) u112 112),Z974,Z974⟩,⟨(R u4 Z1836 4),Z5596,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,(R Z6570 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z363 71),Z3830,(R Z7817 u98 98),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5716,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z6973,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,(R (R Z4244 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1469 u30 30),Z5234,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2244,(R (R Z5821 u109 109) u112 112),Z2244,Z2244⟩,⟨(R u126 Z3201 126),(R Z7252 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z758,(R Z4555 u107 107),Z758,Z758⟩,⟨Z1649,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1649,Z1649⟩,⟨Z2463,(R Z6310 u28 28),Z2463,Z2463⟩,⟨Z3424,(R Z7466 u98 98),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,Z7520,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4619 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,(R (R Z5401 u90 90) u112 112),Z1714,Z1714⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6402,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z290,Z3694,(R Z7737 u28 28),Z290⟩,⟨(R u117 Z1067 117),(R Z5005 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R (R Z5650 u56 56) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,Z6694,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z431 65),Z3878,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1232 u120 120),(R Z5136 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2069,Z5752,Z2069,Z2069⟩,⟨(R (R u121 Z2964 121) u125 125),Z7026,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4311 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1547 u90 90),Z5271,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2319,(R (R Z5866 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3257,Z7320,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,Z7581,(R u65 Z30 65)⟩,⟨Z866,Z4690,Z866,Z866⟩,⟨(R Z1787 u3 3),Z5526,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2611 u98 98),(R Z6462 u98 98),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3737,(R Z7755 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1103,(R (R (R Z5033 u56 56) u109 109) u120 120),Z1103,Z1103⟩,⟨Z1943,(R (R Z5669 u56 56) u120 120),Z1943,Z1943⟩,⟨(R (R u117 Z2769 117) u125 125),Z6896,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z484,Z4074,Z484,Z484⟩,⟨(R u91 Z1368 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2145,Z5777,Z2145,Z2145⟩,⟨(R u121 Z3046 121),Z7079,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z699,Z4419,Z699,Z699⟩,⟨(R u91 Z1584 91),Z5301,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2394 126),Z6090,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3326,(R Z7370 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3609,Z7616,(R u65 Z66 65)⟩,⟨Z924,(R (R (R Z4918 u56 56) u84 84) u120 120),Z924,Z924⟩,⟨Z1820,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1820,Z1820⟩,⟨Z2644,Z6526,Z2644,Z2644⟩⟩,⟨⟨Z334,Z3783,(R Z7798 u98 98),Z334⟩,⟨(R u7 Z1135 7),(R Z5062 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z5693,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6929,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4158 u84 84) u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1390 91),(R (R Z5200 u90 90) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2194,(R Z5802 u107 107),Z2194,Z2194⟩,⟨Z3118,Z7163,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4502 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,(R Z6194 u28 28),Z2426,Z2426⟩,⟨Z3380,Z7427,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,(R Z7693 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u4 Z982 4),(R Z4972 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1849,Z5611,Z1849,Z1849⟩,⟨Z2666,(R Z6602 u98 98),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),Z3840,Z7827,(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5102 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R (R Z5725 u109 109) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),Z6981,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z625,(R Z4266 u90 90),Z625,Z625⟩,⟨Z1475,Z5246,Z1475,Z1475⟩,⟨Z2250,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2250,Z2250⟩,⟨(R u126 Z3205 126),(R Z7267 u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z772,Z4570,Z772,Z772⟩,⟨Z1654,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1654,Z1654⟩,⟨(R Z2475 u64 64),Z6334,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R Z7526 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,(R Z5407 u90 90),Z1724,Z1724⟩,⟨Z2572,(R Z6411 u28 28),Z2572,Z2572⟩⟩,⟨⟨Z294,Z3710,(R (R Z7743 u28 28) u98 98),Z294⟩,⟨Z1079,(R Z5012 u107 107),Z1079,Z1079⟩,⟨Z1924,(R Z5655 u109 109),Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z6884,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z450,Z3882,Z450,Z450⟩,⟨(R u57 Z1242 57),(R Z5142 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7050,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z679,Z4383,Z679,Z679⟩,⟨Z1557,(R Z5279 u107 107),Z1557,Z1557⟩,⟨(R u62 Z2351 62),Z6029,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3263 u125 125),(R Z7333 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨Z878,Z4706,Z878,Z878⟩,⟨(R Z1791 u3 3),Z5532,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2619,Z6482,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3756,(R Z7761 u28 28),(R u71 Z321 71)⟩,⟨Z1108,(R (R (R Z5039 u56 56) u112 112) u120 120),Z1108,Z1108⟩,⟨Z1953,(R Z5674 u107 107),Z1953,Z1953⟩,⟨(R u62 Z2789 62),Z6900,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4087 u107 107),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u91 Z1373 91),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2157,(R (R Z5786 u56 56) u120 120),Z2157,Z2157⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7129 u28 28) u98 98),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z703,(R Z4443 u112 112),Z703,Z703⟩,⟨Z1589,(R (R Z5311 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2403,Z6110,Z2403,Z2403⟩,⟨Z3341,Z7384,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,Z7636,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z942 u3 3) u27 27),(R Z4929 u109 109),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u4 Z1825 4),Z5576,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,(R Z6543 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z338 7),Z3800,(R Z7806 u98 98),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5066 u84 84) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z5700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2862 117),Z6937,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5207 u90 90),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2204,(R Z5809 u107 107),Z2204,Z2204⟩,⟨Z3123,Z7199,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z740 71),Z4510,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1635,(R Z5357 u90 90),Z1635,Z1635⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z6218,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3386,(R Z7446 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3653,Z7698,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z992 u28 28),Z4980,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1865 u98 98),(R Z5620 u107 107),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2674,(R Z6626 u98 98),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z392 1),Z3860,Z7844,(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2024,(R Z5731 u109 109),Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R (R Z6993 u28 28) u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z646,(R Z4275 u90 90),Z646,Z646⟩,⟨Z1490,(R Z5250 u109 109),Z1490,Z1490⟩,⟨Z2259,(R (R (R Z5840 u56 56) u112 112) u120 120),Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z7275,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4586,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1658,Z1658⟩,⟨(R Z2480 u64 64),Z6358,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3446,Z7483,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7537,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4651 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,(R Z5417 u90 90),Z1735,Z1735⟩,⟨Z2582,Z6430,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z304 7),Z3716,(R (R Z7747 u28 28) u98 98),(R u7 Z304 7)⟩,⟨Z1088,Z5019,Z1088,Z1088⟩,⟨Z1928,(R (R Z5660 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2748 117),Z6888,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u12 12),(R Z3903 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5150 u84 84) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2086 57),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R Z7060 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z685,(R Z4391 u109 109),Z685,Z685⟩,⟨(R Z1574 u27 27),(R Z5284 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2360 62),Z6046,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3315 u112 112) u120 120),Z7338,(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3569,(R Z7594 u28 28),(R u4 (R u1 Z38 1) 4)⟩,⟨Z897,(R (R Z4726 u56 56) u120 120),Z897,Z897⟩,⟨Z1803,Z5541,Z1803,Z1803⟩,⟨Z2630,(R Z6494 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z326 71),Z3762,(R Z7765 u28 28),(R u71 Z326 71)⟩,⟨Z1123,Z5046,Z1123,Z1123⟩,⟨Z1966,(R (R Z5680 u109 109) u112 112),Z1966,Z1966⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6918,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R (R Z4111 u56 56) u120 120),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1377 91),(R Z5182 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2163,(R (R Z5791 u107 107) u109 109),Z2163,Z2163⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7134 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,(R Z5330 u90 90),Z1594,Z1594⟩,⟨Z2407,(R Z6130 u28 28),Z2407,Z2407⟩,⟨Z3355,(R Z7401 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3619,(R Z7649 u28 28),(R u4 Z160 4)⟩,⟨(R u91 Z961 91),(R Z4938 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1830,Z5586,Z1830,Z1830⟩,⟨Z2657,(R Z6555 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z3822,(R Z7812 u98 98),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5072 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z5710 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2866 117),(R Z6961 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4186 u84 84),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1447,(R Z5227 u109 109),Z1447,Z1447⟩,⟨Z2213,(R Z5816 u107 107),Z2213,Z2213⟩,⟨(R u62 Z3181 62),Z7220,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4523 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,(R Z5362 u90 90),Z1641,Z1641⟩,⟨Z2455,Z6294,Z2455,Z2455⟩,⟨Z3413,(R Z7450 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z267,Z3665,Z7714,Z267⟩,⟨(R Z1049 u53 53),(R (R Z4988 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1869 u68 68),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2681,Z6646,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z415 65),Z3864,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1203,(R (R Z5120 u84 84) u112 112),Z1203,Z1203⟩,⟨Z2041,(R Z5736 u112 112),Z2041,Z2041⟩,⟨(R u121 Z2952 121),(R Z6997 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4283 u90 90) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1498 u125 125),(R Z5259 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u76 Z2283 76),(R Z5846 u112 112),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3232 u64 64),Z7294,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z787,(R (R Z4594 u107 107) u112 112),Z787,Z787⟩,⟨(R u1 Z1672 1),(R (R Z5389 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z6370 u98 98),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3454,Z7501,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3471,Z7516,(R u1 Z6 1)⟩,⟨(R u76 Z801 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),(R (R Z5397 u90 90) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z287,Z3690,(R Z7734 u28 28),Z287⟩,⟨(R u117 Z1058 117),(R (R Z4999 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1894 u53 53),Z5638,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2694,Z6686,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R Z5128 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2055 u56 56),(R (R Z5744 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z7016,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,(R (R (R Z4304 u56 56) u90 90) u120 120),Z663,Z663⟩,⟨(R u126 Z1541 126),Z5266,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z5856,Z2310,Z2310⟩,⟨Z3245,Z7301,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3531,Z7564,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z4682 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5523 u107 107),Z1773,Z1773⟩,⟨Z2599,Z6450,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z314 7),Z3729,(R Z7752 u28 28),(R u7 Z314 7)⟩,⟨(R Z1098 u30 30),(R Z5027 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1937,(R Z5665 u112 112),Z1937,Z1937⟩,⟨(R u117 Z2764 117),(R Z6893 u98 98),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4058 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5159 u84 84) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),(R Z5772 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z7073,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z693,(R (R Z4412 u56 56) u120 120),Z693,Z693⟩,⟨Z1581,(R (R (R Z5295 u56 56) u112 112) u120 120),Z1581,Z1581⟩,⟨(R u62 Z2368 62),(R Z6062 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3322,(R Z7357 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R Z7607 u98 98),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4908 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5554 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,Z6514,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z331 71),Z3778,(R Z7774 u98 98),(R u71 Z331 71)⟩,⟨Z1128,(R (R Z5057 u84 84) u90 90),Z1128,Z1128⟩,⟨(R Z1975 u98 98),(R (R (R Z5690 u56 56) u112 112) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z2818 126),(R Z6924 u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4146 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 Z1386 91),(R Z5197 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2186 u98 98),(R (R (R (R Z5799 u56 56) u107 107) u112 112) u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3115,Z7154,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z720 7),(R Z4483 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5341 u90 90),Z1606,Z1606⟩,⟨Z2415,Z6178,Z2415,Z2415⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3641,(R Z7690 u28 28),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R u4 Z976 4),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5598,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6574,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z364 71),Z3833,Z7823,(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5720 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z618,(R Z4258 u90 90),Z618,Z618⟩,⟨(R Z1470 u30 30),Z5241,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2245,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2245,Z2245⟩,⟨(R u126 Z3202 126),(R Z7254 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z761,(R Z4559 u109 109),Z761,Z761⟩,⟨Z1650,(R Z5372 u90 90),Z1650,Z1650⟩,⟨Z2465,Z6314,Z2465,Z2465⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R (R Z7523 u28 28) u98 98),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4623 u109 109) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R Z5402 u90 90) u112 112),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3696,(R Z7738 u28 28),Z291⟩,⟨Z1070,Z5006,Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R (R Z5651 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2713 u120 120),Z6698,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5138 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5754 u107 107) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7031,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),Z4375,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1553,(R (R Z5274 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2320,(R (R Z5867 u56 56) u120 120),Z2320,Z2320⟩,⟨(R Z3258 u125 125),(R Z7322 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,Z7586,(R u65 Z31 65)⟩,⟨Z873,(R (R Z4698 u56 56) u120 120),Z873,Z873⟩,⟨(R Z1788 u3 3),Z5527,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2612 u98 98),Z6466,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R u71 Z318 71),Z3739,(R Z7756 u28 28),(R u71 Z318 71)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨Z1946,Z5670,Z1946,Z1946⟩,⟨(R (R u117 Z2770 117) u125 125),Z6897,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),Z4075,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1369 91),(R (R (R Z5165 u84 84) u109 109) u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2147,Z5778,Z2147,Z2147⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7097 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z700,(R Z4434 u107 107),Z700,Z700⟩,⟨(R u91 Z1585 91),Z5302,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6094,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3328,(R Z7375 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3610,Z7619,(R u65 Z67 65)⟩,⟨(R (R Z938 u3 3) u27 27),Z4923,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u4 Z1822 4),(R Z5565 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6530,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3784,(R Z7799 u98 98),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1137 7),(R Z5063 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6931,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4162 u84 84) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u91 Z1391 91),(R (R Z5201 u90 90) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2196,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2196,Z2196⟩,⟨Z3119,Z7167,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4503 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5352 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2427,Z6198,Z2427,Z2427⟩,⟨Z3382,(R Z7434 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,(R Z7694 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z4973,Z983,Z983⟩,⟨Z1850,(R (R Z5614 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2668,(R Z6610 u98 98),Z2668,Z2668⟩⟩,⟨⟨(R Z386 u68 68),Z3854,Z7828,(R Z386 u68 68)⟩,⟨(R u71 Z1174 71),(R Z5105 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z5726 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z6982 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z626,(R Z4267 u90 90),Z626,Z626⟩,⟨Z1484,Z5247,Z1484,Z1484⟩,⟨Z2253,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2253,Z2253⟩,⟨(R u126 Z3206 126),(R Z7268 u98 98),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z773,(R (R Z4578 u56 56) u120 120),Z773,Z773⟩,⟨Z1655,(R Z5380 u90 90),Z1655,Z1655⟩,⟨(R Z2477 u64 64),Z6342,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3506,(R Z7527 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z840 65),(R Z4642 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1726,Z1726⟩,⟨Z2576,Z6414,Z2576,Z2576⟩⟩,⟨⟨Z295,Z3712,(R (R Z7744 u28 28) u98 98),Z295⟩,⟨Z1080,(R Z5014 u112 112),Z1080,Z1080⟩,⟨Z1925,(R Z5656 u112 112),Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),Z6885,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z457,Z3883,Z457,Z457⟩,⟨(R u57 Z1244 57),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5759 u107 107),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7054,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z680,(R Z4386 u107 107),Z680,Z680⟩,⟨Z1562,(R Z5280 u107 107),Z1562,Z1562⟩,⟨(R u62 Z2354 62),Z6030,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3291 126),(R Z7335 u98 98),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7591 u28 28),Z35⟩,⟨Z879,(R (R Z4722 u56 56) u120 120),Z879,Z879⟩,⟨Z1792,(R Z5534 u109 109),Z1792,Z1792⟩,⟨Z2620,Z6486,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3758,(R Z7762 u28 28),(R u71 Z322 71)⟩,⟨Z1114,(R Z5040 u112 112),Z1114,Z1114⟩,⟨Z1954,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2790 62),Z6905,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u27 27),(R Z4091 u109 109),(R (R (R Z518 u3 3) u12 12) u27 27),(R (R (R Z518 u3 3) u12 12) u27 27)⟩,⟨(R u91 Z1374 91),(R (R Z5176 u84 84) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2159,(R (R Z5787 u56 56) u120 120),Z2159,Z2159⟩,⟨Z3071,(R Z7130 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z704,(R (R Z4458 u56 56) u120 120),Z704,Z704⟩,⟨(R u91 Z1590 91),Z5312,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,Z6118,Z2404,Z2404⟩,⟨Z3351,Z7385,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R Z7646 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4930 u112 112),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u4 Z1827 4),(R (R Z5578 u56 56) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2651,(R Z6546 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3817,(R Z7808 u98 98),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1145 7),(R Z5067 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2863 117),(R Z6938 u98 98),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u91 Z1427 91),Z5223,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2207,(R Z5810 u107 107),Z2207,Z2207⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7204,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4511,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,(R Z5358 u90 90),Z1637,Z1637⟩,⟨(R (R Z2451 u109 109) u112 112),Z6226,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3388,(R Z7447 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3656,(R Z7705 u98 98),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2675,Z6634,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z395 1),Z3861,Z7847,(R u1 Z395 1)⟩,⟨Z1184,(R Z5116 u84 84),Z1184,Z1184⟩,⟨Z2030,(R Z5732 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2948 57),(R Z6994 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4278 u90 90) u107 107),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1495 u125 125),(R Z5251 u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2264 u12 12),(R Z5841 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7283,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4587,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,(R (R Z5384 u90 90) u107 107),Z1659,Z1659⟩,⟨Z2507,Z6359,Z2507,Z2507⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7547,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨Z2584,Z6434,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z305 7),Z3718,(R Z7748 u28 28),(R u7 Z305 7)⟩,⟨Z1089,Z5020,Z1089,Z1089⟩,⟨Z1930,Z5661,Z1930,Z1930⟩,⟨(R u117 Z2749 117),Z6889,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u12 12),Z3931,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5151 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5767 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z686,Z4399,Z686,Z686⟩,⟨Z1577,(R (R Z5285 u109 109) u112 112),Z1577,Z1577⟩,⟨(R u62 Z2362 62),Z6050,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,(R Z7595 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨Z909,(R (R Z4727 u56 56) u120 120),Z909,Z909⟩,⟨(R Z1813 u107 107),Z5545,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2632,(R Z6495 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z3763,(R Z7766 u28 28),(R u71 Z327 71)⟩,⟨Z1124,(R (R Z5048 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z1971 u98 98),(R Z5681 u109 109),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6919,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4112 u56 56) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1378 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2166,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z2166,Z2166⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7145 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4467,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,(R (R Z5331 u90 90) u107 107),Z1595,Z1595⟩,⟨Z2408,Z6134,Z2408,Z2408⟩,⟨Z3357,Z7404,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3620,(R Z7665 u98 98),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R Z966 u84 84),(R Z4939 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1831 4),(R Z5589 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z6558 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z3823,(R Z7813 u98 98),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z5711,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z6965,Z2869,Z2869⟩⟩,⟨⟨Z599,(R Z4222 u109 109),Z599,Z599⟩,⟨Z1459,(R Z5228 u112 112),Z1459,Z1459⟩,⟨Z2214,(R (R Z5817 u109 109) u112 112),Z2214,Z2214⟩,⟨(R u62 Z3191 62),Z7224,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4531,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,(R Z5363 u90 90),Z1642,Z1642⟩,⟨Z2458,Z6298,Z2458,Z2458⟩,⟨Z3415,Z7454,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z268,Z3668,Z7716,Z268⟩,⟨Z1051,Z4991,Z1051,Z1051⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z5631 u109 109),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2682,Z6650,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R Z5121 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2045,(R Z5737 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2953 121),(R Z6998 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,(R Z4291 u90 90),Z652,Z652⟩,⟨(R Z1499 u125 125),(R Z5260 u109 109),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u76 Z2284 76),(R (R (R Z5850 u56 56) u112 112) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3233 u64 64),Z7295,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z4595 u107 107) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),Z6374,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3456,(R Z7502 u28 28),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,Z7518,(R u1 Z7 1)⟩,⟨(R Z808 u112 112),(R Z4614 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1706 u98 98),(R (R Z5398 u90 90) u112 112),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 Z2547 121),Z6395,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3691,(R Z7735 u28 28),Z288⟩,⟨(R u117 Z1062 117),Z5002,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1895 u53 53),(R (R Z5640 u56 56) u120 120),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2695,Z6689,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5132 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2056 u56 56),(R (R Z5750 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),Z7017,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z667,(R Z4306 u90 90),Z667,Z667⟩,⟨(R u126 Z1542 126),Z5267,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2316,(R (R Z5860 u56 56) u120 120),Z2316,Z2316⟩,⟨Z3254,Z7309,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3533,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨Z859,(R (R Z4683 u56 56) u120 120),Z859,Z859⟩,⟨Z1779,(R Z5524 u109 109),Z1779,Z1779⟩,⟨(R Z2607 u98 98),(R Z6454 u28 28),(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨(R u7 Z315 7),Z3733,(R Z7753 u28 28),(R u7 Z315 7)⟩,⟨(R Z1101 u30 30),(R Z5030 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R (R u117 Z2766 117) u125 125),Z6894,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4059 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5773 u112 112),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u57 Z3032 57),(R Z7074 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z695,Z4414,Z695,Z695⟩,⟨Z1582,(R Z5297 u112 112),Z1582,Z1582⟩,⟨(R u126 Z2391 126),Z6074,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3323,(R Z7359 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7613,(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4910 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1818,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1818,Z1818⟩,⟨Z2642,Z6518,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z332 71),Z3780,Z7777,(R u71 Z332 71)⟩,⟨Z1129,(R Z5059 u84 84),Z1129,Z1129⟩,⟨(R Z1976 u98 98),(R Z5691 u112 112),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4154 u84 84) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1388 91),(R Z5198 u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2187 u98 98),(R (R Z5800 u107 107) u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3116,Z7155,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z722 7),(R Z4486 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5343 u90 90) u107 107),Z1614,Z1614⟩,⟨Z2420,Z6186,Z2420,Z2420⟩,⟨Z3376,Z7420,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z194,Z3642,(R Z7691 u28 28),Z194⟩,⟨Z977,Z4968,Z977,Z977⟩,⟨(R u4 Z1838 4),(R Z5601 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2664,Z6586,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),Z3835,Z7824,(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,(R Z4262 u90 90),Z620,Z620⟩,⟨(R Z1471 u30 30),(R (R Z5244 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2247,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2247,Z2247⟩,⟨(R u126 Z3203 126),Z7262,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z762,(R Z4562 u112 112),Z762,Z762⟩,⟨Z1652,(R (R Z5375 u90 90) u112 112),Z1652,Z1652⟩,⟨Z2469,(R Z6318 u98 98),Z2469,Z2469⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R Z7524 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z4627 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1720,Z1720⟩,⟨Z2560,(R Z6409 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z292,Z3707,(R (R Z7741 u28 28) u98 98),Z292⟩,⟨Z1076,(R (R Z5009 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5653,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6702,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5140 u84 84) u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2078 u112 112),(R Z5755 u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7035,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),Z4379,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1555,(R (R Z5277 u107 107) u109 109),Z1555,Z1555⟩,⟨Z2321,Z5868,Z2321,Z2321⟩,⟨(R Z3259 u125 125),Z7326,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨Z875,(R (R Z4699 u56 56) u120 120),Z875,Z875⟩,⟨(R Z1789 u3 3),(R (R Z5529 u56 56) u120 120),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2613,Z6474,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z3741,(R Z7759 u28 28),(R u71 Z319 71)⟩,⟨Z1106,(R Z5035 u109 109),Z1106,Z1106⟩,⟨Z1950,(R (R Z5672 u107 107) u109 109),Z1950,Z1950⟩,⟨(R (R u117 Z2771 117) u125 125),Z6898,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z493,Z4083,Z493,Z493⟩,⟨(R u91 Z1370 91),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2151,(R (R Z5780 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u121 Z3055 121),Z7104,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z701,(R Z4435 u107 107),Z701,Z701⟩,⟨(R u91 Z1586 91),(R (R Z5304 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨Z3333,Z7377,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,Z7623,(R u65 Z69 65)⟩,⟨(R Z940 u3 3),Z4926,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1823,(R (R (R Z5569 u56 56) u112 112) u120 120),Z1823,Z1823⟩,⟨Z2646,(R (R Z6538 u28 28) u98 98),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z3789,(R Z7800 u98 98),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z5696,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),Z6932,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4163 u84 84) u112 112),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u91 Z1392 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2198,(R Z5806 u107 107),Z2198,Z2198⟩,⟨Z3120,Z7176,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4504 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5353 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z6202 u98 98),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3384,Z7437,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,(R Z7695 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u4 Z986 4),(R (R Z4976 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1852,(R (R Z5618 u107 107) u112 112),Z1852,Z1852⟩,⟨Z2669,(R Z6614 u98 98),Z2669,Z2669⟩⟩,⟨⟨Z387,Z3858,Z7830,Z387⟩,⟨(R u71 Z1175 71),(R (R Z5107 u84 84) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),Z6986,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,(R Z4271 u90 90),Z628,Z628⟩,⟨Z1485,Z5248,Z1485,Z1485⟩,⟨Z2254,(R Z5837 u109 109),Z2254,Z2254⟩,⟨(R u126 Z3207 126),Z7273,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z774,(R (R Z4580 u56 56) u120 120),Z774,Z774⟩,⟨Z1656,(R Z5381 u90 90),Z1656,Z1656⟩,⟨(R Z2478 u64 64),Z6350,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3443,Z7479,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R Z7528 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z4646 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1729,Z1729⟩,⟨Z2579,(R Z6418 u98 98),Z2579,Z2579⟩⟩,⟨⟨Z296,Z3713,(R (R Z7745 u28 28) u98 98),Z296⟩,⟨Z1082,Z5015,Z1082,Z1082⟩,⟨Z1926,Z5657,Z1926,Z1926⟩,⟨(R (R Z2718 u84 84) u120 120),Z6886,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u57 Z1245 57),(R Z5147 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5760 u107 107),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7055,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z682,(R Z4387 u107 107),Z682,Z682⟩,⟨Z1563,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1563,Z1563⟩,⟨(R u62 Z2356 62),Z6031,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3294 126),Z7336,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R Z7592 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R (R Z4723 u56 56) u120 120),Z882,Z882⟩,⟨Z1794,(R Z5535 u112 112),Z1794,Z1794⟩,⟨Z2623,Z6490,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z3759,(R Z7763 u28 28),(R u71 Z324 71)⟩,⟨Z1115,(R Z5041 u112 112),Z1115,Z1115⟩,⟨Z1960,(R Z5678 u107 107),Z1960,Z1960⟩,⟨(R u62 Z2792 62),Z6908,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4095 u112 112),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R u91 Z1375 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2161,Z5788,Z2161,Z2161⟩,⟨(R Z3092 u64 64),(R Z7132 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4459 u56 56) u120 120),Z705,Z705⟩,⟨(R u91 Z1591 91),(R Z5327 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2405,Z6122,Z2405,Z2405⟩,⟨Z3352,Z7386,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R Z7647 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z954 91),(R (R Z4934 u56 56) u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1828 4),(R (R Z5584 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2652,(R Z6550 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3818,(R Z7809 u98 98),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R (R Z5706 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2864 117),Z6939,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),Z5224,(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2210,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2210,Z2210⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4515,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1638,Z1638⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6254 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3390,(R Z7448 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3661,(R Z7707 u98 98),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z4984 u112 112),Z1044,Z1044⟩,⟨(R (R Z1867 u68 68) u98 98),(R Z5623 u107 107),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2676,Z6638,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z398 1),Z3862,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1187,(R Z5117 u84 84),Z1187,Z1187⟩,⟨Z2032,(R Z5733 u112 112),Z2032,Z2032⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4279 u90 90) u107 107),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1496 u125 125),(R (R Z5255 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2266 u12 12),(R Z5842 u112 112),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3211,Z7287,Z3211,Z3211⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4590 u107 107) u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5385 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6362 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R Z7491 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z7550,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨Z2585,Z6438,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z306 7),Z3719,(R Z7749 u28 28),(R u7 Z306 7)⟩,⟨Z1092,(R (R Z5022 u107 107) u112 112),Z1092,Z1092⟩,⟨Z1931,Z5662,Z1931,Z1931⟩,⟨(R u117 Z2757 117),Z6890,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u76 Z467 76),(R Z3939 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5768 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7068,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,Z4402,Z687,Z687⟩,⟨(R Z1578 u27 27),(R Z5286 u109 109),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2364 62),Z6054,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R (R Z7354 u28 28) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7596 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4730,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,(R (R Z5548 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2634,Z6498,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z328 71),Z3764,(R Z7767 u28 28),(R u71 Z328 71)⟩,⟨Z1125,(R (R Z5054 u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z1972 u98 98),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6920,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4114,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1379 91),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2175,(R (R Z5794 u107 107) u109 109),Z2175,Z2175⟩,⟨Z3103,(R Z7147 u98 98),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z714 7),Z4474,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1597 91),(R (R Z5332 u90 90) u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2409,(R Z6138 u98 98),Z2409,Z2409⟩,⟨Z3359,Z7409,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3632,Z7668,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z971,(R Z4941 u90 90),Z971,Z971⟩,⟨(R u4 Z1833 4),(R Z5591 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z6562 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z3824,(R Z7815 u98 98),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R (R Z5714 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),Z6966,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z603,(R Z4227 u112 112),Z603,Z603⟩,⟨Z1461,(R (R Z5232 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2242,(R (R Z5818 u109 109) u112 112),Z2242,Z2242⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7238 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4544 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,(R (R Z5364 u90 90) u107 107),Z1643,Z1643⟩,⟨Z2459,Z6302,Z2459,Z2459⟩,⟨Z3420,(R Z7461 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z269,Z3670,Z7719,Z269⟩,⟨(R u117 Z1053 117),Z4992,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5632 u112 112),Z1871,Z1871⟩,⟨Z2686,Z6662,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u56 56),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2048,(R (R Z5740 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2955 121),Z7002,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4294 u90 90),Z653,Z653⟩,⟨(R u126 Z1530 126),(R Z5261 u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u76 Z2288 76),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3234 u64 64),Z7298,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4602 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),(R (R Z5391 u90 90) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6382,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7512 u28 28),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40568 ok40568)
