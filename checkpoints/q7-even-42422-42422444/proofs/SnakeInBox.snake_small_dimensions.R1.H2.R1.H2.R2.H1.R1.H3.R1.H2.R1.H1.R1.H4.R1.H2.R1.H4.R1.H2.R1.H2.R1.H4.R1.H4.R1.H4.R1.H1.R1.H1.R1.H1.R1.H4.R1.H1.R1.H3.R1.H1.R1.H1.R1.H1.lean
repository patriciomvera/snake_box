import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34870 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10200743947) (lf 155653) (lf 155653)) (node (lf 88521156264080) (lf 128651317035048) (lf 88521156264080) (lf 88521156264080)) (node (lf 8486466157489772093574) (lf 8634112164368642523208) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1117020816129425608) (lf 8781695095570539806740) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 900803498022609030) (lf 116556688949259) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90067113590792198824411146) (lf 15435874356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 9150593986731289870426) (lf 5704933443) (lf 5704933443)) (node (lf 1859763) (lf 7453223284083444187168) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 126456051843126) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905995) (lf 7453205256490795139080) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 909828290939273254) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 900814488306286632) (lf 84122774184073) (lf 84122774184073)) (node (lf 483373) (lf 128657088397396) (lf 483373) (lf 483373)) (node (lf 128108474425509) (lf 91268860657676) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 909831583300091966) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 119855827861556) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 837764097147093036) (lf 12013887651) (lf 12013887651)) (node (lf 127556839325832) (lf 9150566957436944203852) (lf 127556839325832) (lf 127556839325832)) (node (lf 130857655943338) (lf 93468555034646) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017453136196747268) (lf 8264843990133075312664) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1417261) (lf 963886874261880884) (lf 1417261) (lf 1417261)) (node (lf 5704818709) (lf 1080989263351119972) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 10737975328) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 8486529178191163850776) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557072917) (lf 1116992771602710582) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 93467615510536) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 8781650069469870669862) (lf 3277089) (lf 3277089))) (node (node (lf 32437673631771) (lf 136347495333928) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819284142) (lf 131956025983066) (lf 12819284142) (lf 12819284142)) (node (lf 131407277777123) (lf 8191246158425383026700) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 1071965570347876420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 102263910547514) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 9150593983432754987092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192058063) (lf 108861718052886) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 1008889885857579032) (lf 253969) (lf 253969)) (node (lf 95119165653132) (lf 1053962166686400564) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804653068487) (lf 8559919828922833928200) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563509310) (lf 7453250307880231714852) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 702645114753925252) (lf 954848888547082268) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015642841239) (lf 8265096210403906191418) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708973774) (lf 7453376393276635529224) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260715) (lf 7305766433879904206896) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 15301640232) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150531) (lf 136354877866086) (lf 55530505150531) (lf 55530505150531)) (node (lf 1908841) (lf 8559964871516177481748) (lf 1908841) (lf 1908841)) (node (lf 3457387) (lf 130855440597066) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 15704342539) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 963870381587218484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 16175194345) (lf 101165405077530) (lf 16175194345) (lf 16175194345))) (node (node (lf 927837190414745734) (lf 10201579544) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11745452199) (lf 1117019159478976564) (lf 11745452199) (lf 11745452199)) (node (lf 8120885321) (lf 6124994647185017716744) (lf 8120885321) (lf 8120885321)) (node (lf 3211529) (lf 111061680865316) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 126454307012636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 13422805064) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 6493929530858903093260) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 111063023042628) (lf 3473719) (lf 3473719))) (node (node (lf 4228128799) (lf 116556688949288) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 8043744296414825070664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 909828289731313684) (lf 66528037642313) (lf 66528037642313)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 954857684640104492) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 9150639012831959007304) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 84672461881366) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 117656200593419) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 1032244) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916739) (lf 1117012562812010586) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 8560036935707285307424) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 8412679151501408124952) (lf 10134659219) (lf 10134659219)) (node (lf 131953275027600) (lf 12214845494) (lf 131953275027600) (lf 131953275027600)) (node (lf 1558297154224209946) (lf 6493992579054663139336) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 7453340380972290916390) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462601) (lf 1026915279751708712) (lf 101715094462601) (lf 101715094462601)) (node (lf 368669) (lf 119861129461846) (lf 368669) (lf 368669)) (node (lf 15369781412) (lf 7010528436916257636364) (lf 15369781412) (lf 15369781412)) (node (lf 3490125) (lf 108864402407486) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 128651921014836) (lf 1597587) (lf 1597587)) (node (lf 55528088969251) (lf 117659287601196) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979623499) (lf 9150666036628746534988) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 8781442895090918227990) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 1053925882802274328) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020251173) (lf 1053958868151468084) (lf 3020251173) (lf 3020251173)) (node (lf 14295908500) (lf 9150666050922397696102) (lf 14295908500) (lf 14295908500)) (node (lf 1117028512710705334) (lf 108862389141536) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46732801122309) (lf 774704900767809564) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161703) (lf 117660227125306) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701911) (lf 8560081958509419560968) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227941) (lf 12349423658) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 963870381587218472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 122055186694156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391845) (lf 15972810820) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 14227767307) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9150611997831264501844) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080995317913796814) (lf 8781695096670051434518) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647199) (lf 8633913979596758794264) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1026943867054456884) (lf 3288719399) (lf 3288719399)) (node (lf 999917328870719638) (lf 6051198663690790535176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1974497) (lf 855785095276511268) (lf 1974497) (lf 1974497))) (node (node (lf 954848893111279748) (lf 100066027552796) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 7010591510958326464662) (lf 8855491099955487916090) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177982670) (lf 8560199052099731406856) (lf 122610177982670) (lf 122610177982670)) (node (lf 3211569) (lf 11811717168) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 16643981352) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042054213) (lf 15704506474) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 828750302298767380) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375473) (lf 130856782774366) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79790579942186610048679940) (lf 1032203) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 954865381221548084) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 132507124957360) (lf 7453340374375221149722) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3288473613) (lf 8265042148516679974936) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1117024657037197364) (lf 16040452263) (lf 16040452263)) (node (lf 8120967253) (lf 7453160220494521352200) (lf 8120967253) (lf 8120967253)) (node (lf 3326217) (lf 130852890460196) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 10470015004) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 123158993305676) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772475619) (lf 6125012663782550487052) (lf 15772475619) (lf 15772475619)) (node (lf 3277119) (lf 13289062470) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 1117010363385823272) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 963880279876485192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404901) (lf 8781505944386189901844) (lf 132506789404901) (lf 132506789404901)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 11543085063) (lf 1138821) (lf 1138821)) (node (lf 3422904355) (lf 1035922479140732972) (lf 3422904355) (lf 3422904355)) (node (lf 4899512329) (lf 7896161338824648720460) (lf 4899512329) (lf 4899512329)) (node (lf 1630361895557480490) (lf 7453205264187376533526) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 1053962166686400523) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1008916274136809524) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430134419) (lf 1026943868799320160) (lf 14430134419) (lf 14430134419)) (node (lf 8523800679) (lf 855785095008075808) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 8265123213309972791320) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 8634040096878999814198) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 8560027915313891016712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 1071947978161815590) (lf 3162395) (lf 3162395))) (node (node (lf 101715631349897) (lf 100059182432296) (lf 101715631349897) (lf 101715631349897)) (node (lf 11732412989545260630046) (lf 128657222615126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616103) (lf 7453277316283856453644) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178841) (lf 8560199081786545356862) (lf 3178841) (lf 3178841)))) (node (node (node (lf 872488965) (lf 12214951990) (lf 872488965) (lf 872488965)) (node (lf 55528088969221) (lf 126455380754476) (lf 55528088969221) (lf 55528088969221)) (node (lf 129206509478091) (lf 8412679184486756958292) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438324327) (lf 7305766419586253045782) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112710479093893) (lf 8043555118842196099096) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 981902372551442484) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151175) (lf 1117021358905032810) (lf 5839151175) (lf 5839151175)) (node (lf 16712130793) (lf 8781559994178788212768) (lf 16712130793) (lf 16712130793))) (node (node (lf 83418980840614172431630340) (lf 1080949679992406044) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 126456320278586) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 12349145096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 122057199960106) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 12482723880) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 15033417824) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 5903633724897170210836) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 8781560015069509140550) (lf 3539301) (lf 3539301)))) (node (node (node (lf 738671712145571973) (lf 14362435670) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 88859811120685952352403462) (lf 963864886713696300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524098199564) (lf 1035944470984310868) (lf 182524098199564) (lf 182524098199564)) (node (lf 1076488969238724782) (lf 7453223280784909303834) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 117657945423896) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1117015860944044084) (lf 4228243499) (lf 4228243499)) (node (lf 9076798001593970114710) (lf 828743704423596040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1044936279626416164) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546404981246148614) (lf 7896044218846057807900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321377) (lf 130851011411976) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 111062486171696) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 1117004865827602472) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 9150503904843137646664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500754985) (lf 7453223277486374420500) (lf 66527500754985) (lf 66527500754985)) (lf 3482023))) (node (node (node (lf 79791760605869320014209030) (lf 1117002667811340360) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 102263037575220) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714443) (lf 8634103164865969160278) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 108861986488346) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 900803496814116888) (lf 9731940489) (lf 9731940489)) (node (lf 62125695688745) (lf 8633913996089433210934) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120868889) (lf 6493947543058389352456) (lf 8120868889) (lf 8120868889)) (node (lf 3293453) (lf 93469628776486) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768329) (lf 8855392004271011168284) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 131955086458956) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 84671790792716) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 13557497930) (lf 3178821) (lf 3178821))) (node (node (lf 53328528777241) (lf 1117015860944044072) (lf 53328528777241) (lf 53328528777241)) (node (lf 118211393167559) (lf 981894678385999944) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 108861583835156) (lf 132506789404873) (lf 132506789404873)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 1105972) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 15570903238) (lf 8043744298613848326220) (lf 15570903238) (lf 15570903238)) (node (lf 131407411765419) (lf 90170020102166) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217674757) (lf 1080987063388209163) (lf 42334217674757) (lf 42334217674757)) (node (lf 6862972516324592599178) (lf 954875276826345524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 1080987064327864416) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 7453340377673756033056) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 8486511163792654336024) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 8855473083357955145782) (lf 12550824099) (lf 12550824099)) (node (lf 122060489244826) (lf 91268592222216) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293467) (lf 8560199068592405823526) (lf 3293467) (lf 3293467))) (node (node (lf 828746454143238280) (lf 123151745187880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (node (lf 108203214782563847118798918) (lf 7453340366678639755276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 130854635290686) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 12483387450) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 11543756844) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 8265123246295321624660) (lf 120410416439491) (lf 120410416439491)) (node (lf 110620845065368920025317422) (lf 909809593067536406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 10200973336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 1080981565829988404) (lf 97318390243469) (lf 97318390243469)) (node (lf 47834326425623) (lf 6051162634893771505672) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708339384) (lf 6494001601647080685604) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86321931657349) (lf 8264916049926136627228) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802505339063) (lf 12483280954) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195735) (lf 104462731952136) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522857) (lf 909828291610361904) (lf 3522857) (lf 3522857))) (node (node (lf 981870491076804746) (lf 14227767336) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 828744804740546580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 8560289158177139441734) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 15301640203) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 8855464070661142249516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758972044) (lf 9150666041026793046100) (lf 13758972044) (lf 13758972044)) (node (lf 1657386792662138928) (lf 93468823470106) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695883) (lf 126454038577176) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1117018059967332404) (lf 11879702699) (lf 11879702699)) (node (lf 5839167513) (lf 8781316786604770230280) (lf 5839167513) (lf 5839167513)) (node (lf 3449251) (lf 8560145024297365651492) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (node (lf 16644513974) (lf 126457259802696) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 7453151215494289850380) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 130853695766576) (lf 3522869) (lf 3522869))) (node (node (lf 86321998758028) (lf 1026937269984591912) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630151028807) (lf 8486457146985404858440) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 7453250299084138692628) (lf 62129454227497) (lf 62129454227497)) (lf 3424627))) (node (node (node (lf 684626317392527492) (lf 112158642372619) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920940888539839889416) (lf 14362001460) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1071978770998051014) (lf 9150639020528540401750) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023651) (lf 122056126218266) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 8043735262827291246616) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 117659958689846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120770585) (lf 8781343808202534502408) (lf 8120770585) (lf 8120770585)) (node (lf 3260687) (lf 96768163708966) (lf 3260687) (lf 3260687))) (node (node (lf 2214797333) (lf 8855419025868775440412) (lf 2214797333) (lf 2214797333)) (node (lf 104466155454618) (lf 119860995244116) (lf 104466155454618) (lf 104466155454618)) (node (lf 1603338648727339076) (lf 6125057699778824273932) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211591) (lf 15570763880) (lf 3211591) (lf 3211591))) (node (node (lf 88521223381137) (lf 1053968763756265512) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023109831) (lf 8855446071655795523656) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 122055723565076) (lf 136904835899593) (lf 136904835899593)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 10201686040) (lf 286725) (lf 286725)) (node (lf 123156108116120) (lf 131949851967528) (lf 123156108116120) (lf 123156108116120)) (node (lf 8486466157489704943750) (lf 8855473093253559795784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465800) (lf 5903651740395191353366) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1138699) (lf 1008923970718318603) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 15704342580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1026940570264436826) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 8560027928508030550048) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 954846692342661144) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 128655075131446) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 87970057289736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 12349390886) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462613) (lf 954857684640038952) (lf 101715094462613) (lf 101715094462613)) (node (lf 483357) (lf 131955623329876) (lf 483357) (lf 483357)) (node (lf 15571132642) (lf 8191102043237306908684) (lf 15571132642) (lf 15571132642)) (node (lf 3375437) (lf 12751241278) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 123154362794036) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 109962706092076) (lf 15235113123) (lf 15235113123)) (node (lf 15570903176) (lf 8634085144969901506636) (lf 15570903176) (lf 15570903176)) (node (lf 129207784521898) (lf 792716002353086486) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 86321394720901) (lf 10200875032) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055131685) (lf 981901273039798324) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 1117018060370149476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 1044923081460056096) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 8855464059666025971736) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 109963645616186) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 828759097586614280) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293473) (lf 8781695105466144456742) (lf 3293473) (lf 3293473))) (node (node (lf 32437673615379) (lf 8456142888) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015844192430) (lf 136354072559706) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108608643239) (lf 111060070252556) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 13556596804) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 13422878792) (lf 4630814725) (lf 4630814725)) (node (lf 125355399856260) (lf 8265096202707324796972) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 1008922873220038740) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058031) (lf 111060741341206) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (node (lf 96768634421388) (lf 1080983764853276724) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976533143) (lf 5534689829625983565832) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884026638398) (lf 828759099465662500) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954848893111279762) (lf 963856087936040988) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 100617327796375) (lf 8265105217603160948794) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373654) (lf 108860778528776) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309867) (lf 7453340386469849055280) (lf 3309867) (lf 3309867))) (node (node (lf 2214830107) (lf 15435874344) (lf 2214830107) (lf 2214830107)) (node (lf 55531042021443) (lf 15436071014) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454243941) (lf 8781325800401094754324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506539) (lf 8560289160376162697290) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 15704612970) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 1116992771199516724) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 8412724221582542372950) (lf 5302214727) (lf 5302214727)) (node (lf 132507192074417) (lf 891813891624452122) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 7527172385566955733016) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 126452293746740) (lf 12819226795) (lf 12819226795)) (node (lf 5839069209) (lf 6493929528659879837704) (lf 5839069209) (lf 5839069209)) (node (lf 3227913) (lf 8560199067492894195748) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 128653330300956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228341803) (lf 116561923440716) (lf 4228341803) (lf 4228341803)) (node (lf 15772459235) (lf 7453160222693544607756) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 1507396) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 1008923970718318632) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 12349243412) (lf 66528037642281) (lf 66528037642281)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 963864884029063212) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1053952272424058952) (lf 7047028807) (lf 7047028807)) (node (lf 1630363545429098570) (lf 8781343815899115896854) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 117657073336406) (lf 614411) (lf 614411)) (node (lf 102816082665643) (lf 918844280247222324) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7453250305681208459296) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 8855401009271242670104) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 9150503894947532996662) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558295504352788506) (lf 828752500516749320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 104464745218086) (lf 3277079) (lf 3277079))) (node (node (lf 88520954912905) (lf 1035922479140667432) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 15571132580) (lf 7453250294686092181516) (lf 15571132580) (lf 15571132580)) (node (lf 3391829) (lf 8191246185913173721150) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 9060728884) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291179273090748661770) (lf 1117004866230616140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 855785094336987158) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 94568200896536) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 1080980466318344244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295908500) (lf 1080990362862747750) (lf 14295908500) (lf 14295908500)) (node (lf 2039929) (lf 8781541979780278698016) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 85765396955164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578662) (lf 119859250413626) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 8781442887394336833544) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 7453340383171314171946) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897477251082) (lf 1008906378532012072) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570601027) (lf 128657893703776) (lf 5570601027) (lf 5570601027)) (node (lf 128108608413863) (lf 8560289126291302236172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 1044957166320730180) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 14228217940) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 8043744281021662281772) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 1026937271729553492) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 7010483408616565243930) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647215) (lf 109961363914776) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1035951066443415604) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568553951382) (lf 6124985639985762959368) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16644964576) (lf 891813892295540772) (lf 16644964576) (lf 16644964576))) (node (node (lf 1237015) (lf 8633895967397272535068) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1080966173606936634) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 8781559980984648679432) (lf 1843297) (lf 1843297)) (node (lf 3244337) (lf 1071953475719954480) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 1032232) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042086981) (lf 136355548954736) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 7453205263087864905748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408241) (lf 130857453863016) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79791760533807327459983364) (lf 1138814) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 963872580610506804) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 9150593984532266614870) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 104463939911706) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 8412616101106624823320) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 131949851967540) (lf 16040583343) (lf 16040583343)) (node (lf 6510256153) (lf 82472499068936) (lf 6510256153) (lf 6510256153)) (node (lf 3178765) (lf 8560289139485441769508) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 8412670146501176623132) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576050203) (lf 125358016593996) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 6272586616372495335436) (lf 15504007363) (lf 15504007363)) (node (lf 3309887) (lf 999907981276201030) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 119855223881768) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 8265123239698251857992) (lf 113812943986883) (lf 113812943986883)) (node (lf 136904835916005) (lf 909808493555908628) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 11543830572) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1053936877918650412) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 8265096220299510841420) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164155175485482) (lf 87970996813846) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1663115) (lf 1080983764853276683) (lf 1663115) (lf 1663115)) (node (lf 129205167038635) (lf 1035937872303685684) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 8523800663) (lf 909828290536620064) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 8412697165899917639704) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 9150548930943806783542) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 6494001586253917896712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 8191246172719034187814) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 426024) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11732696719070832476190) (lf 131955757547606) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 57731273252903) (lf 96766418878476) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 8781560010671462629438) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 128654404042796) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 8486466160781729382484) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 7453340372176197894166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112711552835717) (lf 8264916047727113371672) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 1008923970718318644) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376054855) (lf 1117024657439916144) (lf 6376054855) (lf 6376054855)) (node (lf 16712130745) (lf 122056528871456) (lf 16712130745) (lf 16712130745))) (node (node (lf 86321931657363) (lf 85770363011100) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 128655343566906) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 1044936277747367944) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 127554758180906) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 1035930175722176552) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 122059079008326) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 8412724198492798189612) (lf 100617059360931) (lf 100617059360931)) (node (lf 1495237412451287052) (lf 8855491114249139077204) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7453232287984164061210) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 119856968712216) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 123153758814260) (lf 7449468971) (lf 7449468971)) (node (lf 6510272597) (lf 666607516205088776) (lf 6510272597) (lf 6510272597)) (node (lf 3293443) (lf 1071957877390688292) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279848181766) (lf 109961632350236) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 119860189937736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101313184) (lf 8781695088973470040072) (lf 15101313184) (lf 15101313184)) (node (lf 3424565) (lf 8560199074089963962416) (lf 3424565) (lf 3424565))) (node (node (lf 720662262378037388) (lf 963886874261880872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904068) (lf 7896161336625625464904) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273269289) (lf 90169885884436) (lf 57731273269289) (lf 57731273269289)) (lf 3506545))) (node (node (node (lf 110510650499205) (lf 109960223506504) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112224777) (lf 13422362676) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 1026938371241181270) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 111061009776666) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 7822338305145354944536) (lf 10805715085) (lf 10805715085)) (node (lf 26941055115281) (lf 109963377180726) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120967241) (lf 693629113969360904) (lf 8120967241) (lf 8120967241)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 9150539909450900865052) (lf 2214797335) (lf 2214797335)) (node (lf 105015911211163) (lf 136353133035596) (lf 105015911211163) (lf 105015911211163)) (node (lf 8634112179769926238370) (lf 8781343810401557757964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 999910180299456586) (lf 3195205) (lf 3195205))) (node (node (lf 10625473221738958618640) (lf 123153758814248) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127007486189767) (lf 8412724213885960978504) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 8781541973183208931348) (lf 136904835915977) (lf 136904835915977)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 425995) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 7822257251347178405932) (lf 11476983971) (lf 11476983971)) (node (lf 13490503816) (lf 8265105227498765598796) (lf 13490503816) (lf 13490503816)) (node (lf 129207851638955) (lf 7453232285785140805654) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 123153758814219) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 963882476215304244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933445) (lf 1117015861346893920) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 104464342564896) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 8855446045267516456984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1035927978309894198) (lf 12550824083) (lf 12550824083)) (node (lf 122060489179290) (lf 8560036922513145774088) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 122056931524646) (lf 3178785) (lf 3178785))) (node (node (lf 828750302635278472) (lf 125351036878888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015844192430) (lf 125358956118106) (lf 105015844192430) (lf 105015844192430)) (node (lf 108203214782563847118798886) (lf 909804095509397516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 8560289153779092930622) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 900822189115768890) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 7822320301741961707564) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 981901275455766612) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090855) (lf 10066886678) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7527046280383705464964) (lf 900803493190074392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1117010363385823284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 6124949611188743929864) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525703317) (lf 8412490002516081475612) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 8486403096093294919738) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 8560145008904202862600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 12349472816) (lf 3162411) (lf 3162411))) (node (node (lf 981886983751221386) (lf 14362001448) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1017928978064261315) (lf 15301853284) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9076843046387410583718) (lf 675621312529612820) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359083) (lf 8781650087062056714310) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 15301959780) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 1026915281496997932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972044) (lf 1080980467258097748) (lf 13758972044) (lf 13758972044)) (node (lf 202317723713584) (lf 7010555466210603302938) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433735) (lf 128653061865496) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 125352782102580) (lf 11879702695) (lf 11879702695)) (node (lf 6510272585) (lf 5682272789415183171592) (lf 6510272585) (lf 6510272585)) (node (lf 3482023) (lf 909817289648930852) (lf 3482023) (lf 3482023))) (node (node (lf 118209782161559) (lf 119857237147676) (lf 118209782161559) (lf 118209782161559)) (node (lf 136351858475160) (lf 128656283091016) (lf 136351858475160) (lf 136351858475160)) (node (lf 6778806307) (lf 81373255860236) (lf 6778806307) (lf 6778806307)) (node (lf 3359031) (lf 909831590682116158) (lf 3359031) (lf 3359031))) (node (node (lf 87971467526284) (lf 1035944469373550632) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687899719) (lf 8855392028460266979400) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 7453277320681902964756) (lf 66527500738633) (lf 66527500738633)) (lf 3473779))) (node (node (node (lf 7379382255801213173892) (lf 963886874261880843) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940892388331913224) (lf 14630469684) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1728595) (lf 1080981566769725526) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 127553684439066) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 8265096191712208519192) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 119858981978166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691792315561036808216) (lf 6051252706886319079432) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3293455) (lf 8560081975002093977638) (lf 3293455) (lf 3293455))) (node (node (lf 1677893641) (lf 8855464061865049227292) (lf 1677893641) (lf 1677893641)) (node (lf 104466155389082) (lf 123159530176596) (lf 104466155389082) (lf 104466155389082)) (node (lf 1603338648727339044) (lf 7453223273088327909388) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227975) (lf 15973417070) (lf 3227975) (lf 3227975))) (node (node (lf 123705863938201) (lf 1080990361923141672) (lf 123705863938201) (lf 123705863938201)) (node (lf 7896134315035445444742) (lf 9150593976835685220424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 127553281785876) (lf 136905372803273) (lf 136905372803273)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 83572212875288) (lf 155659) (lf 155659)) (node (lf 123156108116112) (lf 136347898544168) (lf 123156108116112) (lf 123156108116112)) (node (lf 1646665) (lf 1035937873914544200) (lf 1646665) (lf 1646665)) (node (lf 1117024664621449416) (lf 7010456384819777716246) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 106507) (lf 1053959967663112203) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 16107044916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430150867) (lf 9150621008329054142554) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 7453232291282698944544) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5570256915) (lf 8043744270026546003992) (lf 5570256915) (lf 5570256915)) (node (lf 97318457409680) (lf 131953610063926) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558297154224275530) (lf 8560009900915381501960) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 1044936279760633894) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929289) (lf 963864884028997672) (lf 88520954929289) (lf 88520954929289)) (node (lf 434221) (lf 136353669906516) (lf 434221) (lf 434221)) (node (lf 127558718603428) (lf 8560036924712169029644) (lf 127558718603428) (lf 127558718603428)) (node (lf 3391821) (lf 1044939574134472766) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 126452897726516) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 7453277321781414592534) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95117487743109) (lf 954846689523728408) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288703019) (lf 1008922871206674484) (lf 3288703019) (lf 3288703019)) (node (lf 1745106) (lf 9150639029324633423974) (lf 1745106) (lf 1745106)) (node (lf 16577781943) (lf 1071944679626932256) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 1026904286380720152) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 7453277314084833198088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178789) (lf 7453277332776530870314) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 12214255656) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 14630764634) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 8191264172823892541452) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 14898937924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 13422911560) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 8412670155297269645356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 8486529211176512684116) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994831) (lf 122055857782806) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 8412535036313332006936) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1117012562409111604) (lf 1433647) (lf 1433647)) (node (lf 135804653068439) (lf 5682263782215928414216) (lf 135804653068439) (lf 135804653068439)) (node (lf 2040049) (lf 96768029491236) (lf 2040049) (lf 2040049))) (node (node (lf 954846693886673028) (lf 1026906483658752028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642742935) (lf 1008908579568877626) (lf 105015642742935) (lf 105015642742935)) (node (lf 123160269373646) (lf 111059801817096) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326251) (lf 104465416306736) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 15704342568) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 131957099724906) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755045) (lf 7453178241490100633620) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 8781650089261079969866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134925950981) (lf 16107044875) (lf 40134925950981) (lf 40134925950981)) (node (lf 22542605918217) (lf 100064014286900) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 909828290133966874) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 7822320290746845429784) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1080992560946430004) (lf 16040452267) (lf 16040452267)) (node (lf 8120885273) (lf 828744803935240200) (lf 8120885273) (lf 8120885273)) (node (lf 3260681) (lf 122056797306916) (lf 3260681) (lf 3260681))) (node (node (lf 963870386017198214) (lf 131951865233436) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4228341787) (lf 117661435084876) (lf 4228341787) (lf 4228341787)) (node (lf 15369789635) (lf 82472767504396) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 122058139484228) (lf 3211583) (lf 3211583))) (node (node (lf 4228112411) (lf 1026938369496236072) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821732469624815622) (lf 8855401035659521736776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 7453340371076686266388) (lf 62129453998121) (lf 62129453998121)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 1053928084040663068) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 1008900880973856812) (lf 2885984291) (lf 2885984291)) (node (lf 4899528713) (lf 1080973870188331080) (lf 4899528713) (lf 4899528713)) (node (lf 1630363545429098538) (lf 828750302432985110) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155211) (lf 1008926169741606923) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 954873077803057204) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698602707) (lf 8855464099248444571744) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 7453277327278972731424) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 9150548914451132366872) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 954863185017077814) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 7453223270889304653832) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 8560145025396877279270) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349909) (lf 1080958476085461032) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8191120057635816423436) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 111063425695806) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 8456142859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 8043744303011894837332) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826572574823) (lf 909828289865531414) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552868493) (lf 7822194189957278826520) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251149) (lf 1117009263874179124) (lf 3020251149) (lf 3020251149)) (node (lf 1745044) (lf 1117019159881777254) (lf 1745044) (lf 1745044)) (node (lf 8121147497) (lf 111061412429856) (lf 8121147497) (lf 8121147497))) (node (node (lf 83418980732527781374738436) (lf 10469310492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 123157785346106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701855) (lf 855785093397463048) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 108863060230186) (lf 3211559) (lf 3211559))) (node (node (lf 85232590957989897410068490) (lf 1026920777309929512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 131956428636256) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 8781650055176219508748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 1071984262045827140) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 8265105209906579554348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 8634112170965712289876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913600174) (lf 7453205266386399789082) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81605370723245044590002182) (lf 112160387203096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1053965465221333044) (lf 7449485359) (lf 7449485359)) (node (lf 1108003719927611542) (lf 6272559592575707807752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 909828290805055524) (lf 3162371) (lf 3162371))) (node (node (lf 84022336846697872777953286) (lf 102265050841116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338081) (lf 122054918258696) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 7453376415266868084784) (lf 3260721) (lf 3260721))) (node (node (lf 88521223397517) (lf 963882476215304232) (lf 88521223397517) (lf 88521223397517)) (node (lf 97926090784102505085681668) (lf 16107159664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 87970862596116) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441009) (lf 8781695136252470034526) (lf 3441009) (lf 3441009)))) (node (node (node (lf 79791760605864921497911300) (lf 954873081225707592) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 1026922976333217844) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893198023) (lf 1008923972731666518) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 10335322138) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 8633977029991542095896) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 136347898544180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120868937) (lf 6125012661583527231496) (lf 8120868937) (lf 8120868937)) (node (lf 3195149) (lf 8781695104366632828964) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 8486457122796149047324) (lf 13745439023113) (lf 13745439023113)) (node (lf 32439015923739) (lf 126457528238156) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 6493947545257412608012) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 1044943977549987910) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1026943867054456872) (lf 6375858207) (lf 6375858207)) (node (lf 118210990497987) (lf 8855419050058031251528) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659657) (lf 9932668948) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 94566456131628) (lf 11476967587) (lf 11476967587)) (node (lf 7047028745) (lf 8412670172889455689804) (lf 7047028745) (lf 7047028745)) (node (lf 131407411962059) (lf 6125057705276382412822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 119855223881739) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 1117002666804314164) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 1035951068054077536) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 12349341728) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 8634058094784834912280) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 981884782781349942) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 828753600028393480) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 111061815083046) (lf 3244315) (lf 3244315))) (node (node (lf 720660063086346376) (lf 116553870114856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11732696719070564040734) (lf 136353804124246) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 61029808365607) (lf 909828289194442764) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342681) (lf 122058542137406) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 12482723847) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 131952938975276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206375243971) (lf 9150548947436481200212) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826438291535) (lf 104463671476246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552966797) (lf 9150359763266782461976) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1026938369496236084) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376054807) (lf 5534653800828964536328) (lf 6376054807) (lf 6376054807)) (node (lf 136905775456441) (lf 127554087092256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108257235091) (lf 94568469331996) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 131953878499386) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451359) (lf 1071957875511640072) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408169) (lf 8560289142783976652842) (lf 3408169) (lf 3408169))) (node (node (lf 120409073868947) (lf 13422362664) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 128658162139236) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 6272568606372032331796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408231) (lf 127556637229126) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8486511174787770613804) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524098150412) (lf 9150639019429028773972) (lf 182524098150412) (lf 182524098150412)) (node (lf 62129856913457) (lf 91269800181786) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 5839167561) (lf 7453151213295266594824) (lf 5839167561) (lf 5839167561)) (node (lf 3318163) (lf 7453340379872779288612) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279781031942) (lf 112160655638556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136901614297241) (lf 123158724870216) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 122057602613296) (lf 3473717) (lf 3473717))) (node (node (lf 87971467575444) (lf 981901273039798312) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 7453232284685629177876) (lf 66528037642341) (lf 66528037642341)) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 981896874993221643) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128457) (lf 13690830900) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714439) (lf 9150621006130030886998) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 8560199061995336056858) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 8412634115505134338072) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 112162400469046) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510157849) (lf 7453178234893030866952) (lf 6510157849) (lf 6510157849)) (node (lf 3211535) (lf 792724798446108710) (lf 3211535) (lf 3211535))) (node (node (lf 1677910025) (lf 954848891365916700) (lf 1677910025) (lf 1677910025)) (node (lf 102816351084699) (lf 13691240524) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 1044946176573243466) (lf 3227973) (lf 3227973))) (node (node (lf 87046200935750735069642768) (lf 1080989262411497512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127008023060679) (lf 8486511190180933402696) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 111060607123476) (lf 136905372803301) (lf 136905372803301)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1138740) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 127556839325832) (lf 8412679180088710447180) (lf 127556839325832) (lf 127556839325832)) (node (lf 130857656139978) (lf 91269531746326) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 85772107743256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 1008918473160097844) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933397) (lf 9150621013826612281444) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 8560145022098342395936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 1053942376819408950) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410617757850) (lf 6494019600652427411464) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 127554489745446) (lf 3211553) (lf 3211553))) (node (node (lf 828750302635262088) (lf 126450682724392) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819316918) (lf 126458467762266) (lf 12819316918) (lf 12819316918)) (node (lf 108203214755541699262988326) (lf 7453376395475658784780) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 8781695118660283990078) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 963872584167505978) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 7896107278036934131756) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 8412724220483030745172) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 1044917583901917206) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7527046286980775231620) (lf 954846689523826712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634470564) (lf 117656200593460) (lf 96768634470564) (lf 96768634470564)) (node (lf 122609976631495) (lf 7453115184498247565320) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640414) (lf 7453232293481722200100) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108257235077) (lf 8486276978811053899804) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 918836587021303866) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025162959) (lf 909801896486141960) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195179) (lf 1044936280431722544) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 14630469672) (lf 1286173) (lf 1286173)) (node (lf 42336097181763) (lf 128658296356966) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076870068535266164902) (lf 7453160227091591118868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391851) (lf 122059347443786) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 15435874315) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 12214255668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758972044) (lf 1117009264277127252) (lf 13758972044) (lf 13758972044)) (node (lf 1657386792662138928) (lf 7453277323980437848090) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695879) (lf 131951596797976) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 1053968763756265524) (lf 12819243183) (lf 12819243183)) (node (lf 8120967255) (lf 5903633718300100444168) (lf 8120967255) (lf 8120967255)) (node (lf 3547567) (lf 1044925280483311652) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 123155772080156) (lf 118209782145171) (lf 118209782145171)) (node (lf 136351858475160) (lf 131954818023496) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 6124994649384040972300) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 12752191550) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 1053958868151468072) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 9150539933640156676168) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738601) (lf 96766955749396) (lf 66527500738601) (lf 66527500738601)) (lf 3539315))) (node (node (node (lf 900799099506311300) (lf 981901273039798283) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 15033172020) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 1117010363788755030) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 130852219371546) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 8412670144302153367576) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 123157516910646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12691900401952093700120) (lf 6125039683181291503624) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3522835) (lf 855785095410728998) (lf 3522835) (lf 3522835))) (node (node (lf 2214797321) (lf 1026906485403975708) (lf 2214797321) (lf 2214797321)) (node (lf 102816283967642) (lf 125358553464916) (lf 102816283967642) (lf 102816283967642)) (node (lf 1603336999258325028) (lf 8560027917512914272268) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 1071978769453793374) (lf 3260743) (lf 3260743))) (node (node (lf 123705863938193) (lf 126452293746728) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486430125394151096454) (lf 1008916276150272072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465828) (lf 130851816718356) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506559))))) (node (node (node (node (node (lf 548875) (lf 85771235524636) (lf 548875) (lf 548875)) (node (lf 123156108083344) (lf 11543150636) (lf 123156108083344) (lf 123156108083344)) (node (lf 4899528773) (lf 8855491107652069310536) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7453178242589612261398) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 1117010364392734806) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 16643981364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698586323) (lf 1035947769519194202) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 91270202834976) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 8265105198911463276568) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131953275027628) (lf 136351656640566) (lf 131953275027628) (lf 131953275027628)) (node (lf 1558297154224275482) (lf 6125057697579801018376) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 1071957877524906022) (lf 3211543) (lf 3211543))) (node (node (lf 101715631349911) (lf 1008900880973791272) (lf 101715631349911) (lf 101715631349911)) (node (lf 434205) (lf 14228111444) (lf 434205) (lf 434205)) (node (lf 127558718603428) (lf 828755799320117260) (lf 127558718603428) (lf 127558718603428)) (node (lf 3457357) (lf 7453376422963449479230) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 126453166161972) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 9150611993433217990732) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 96767089967126) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 1008889885857480728) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 1026937269984591924) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295908500) (lf 1053968765098475622) (lf 14295908500) (lf 14295908500)) (node (lf 16577650871) (lf 7453376406470775062560) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 8855473066865280729112) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 116560715481146) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 96766150443016) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 909828291207708714) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 954863182198259752) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 8781559983183671934988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375461) (lf 15570108484) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 13690830859) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 8855392013067104190508) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058123378647646346) (lf 8634103163766457532500) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411994799) (lf 130851950936086) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 119855223881780) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951430) (lf 5903624711100845686792) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2040033) (lf 8560081973902582349860) (lf 2040033) (lf 2040033))) (node (node (lf 954848892909928580) (lf 1035913683047710748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 8855473085556978401338) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269340878) (lf 8191264170624869285896) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 8191210149419573297200) (lf 3178801) (lf 3178801))) (node (node (lf 1946378253) (lf 16107044904) (lf 1946378253) (lf 1946378253)) (node (lf 55530505183301) (lf 136355146301546) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498697) (lf 84672327663636) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342703) (lf 127558247841886) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926016521) (lf 16643981323) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 12482723892) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (node (lf 16175145137) (lf 12349292570) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731789) (lf 7896107267041817853976) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 128651317035060) (lf 12819226791) (lf 12819226791)) (node (lf 6510256201) (lf 675614715459846152) (lf 6510256201) (lf 6510256201)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 136349911810076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959775259) (lf 119860458373196) (lf 3959775259) (lf 3959775259)) (node (lf 15369789603) (lf 8781325796003048243212) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 130854232637508) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 1035945568885194792) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768226848774) (lf 9150548940839411433544) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 104463537258516) (lf 66527500509225) (lf 66527500509225)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771236130844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1026915279751774252) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 1117002667207360584) (lf 7047028805) (lf 7047028805)) (node (lf 1630363545428901930) (lf 7010483406417541988374) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 1026940568519524363) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 963880277192015924) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134467) (lf 9150612004428334268512) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 96767761055776) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 963853891597418520) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8265105215404137693238) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 90169080578056) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326231) (lf 909818389160558630) (lf 3326231) (lf 3326231))) (node (node (lf 101715094446217) (lf 94566456066088) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823216672799) (lf 126458199326806) (lf 69823216672799) (lf 69823216672799)) (node (lf 61029942616135) (lf 8781415867995595816972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 8191264200311683235902) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 12214255627) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 125355869110316) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 8265105231896812109908) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 12349259798) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95118293049477) (lf 7895981166252251250712) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703013) (lf 116556688949300) (lf 3288703013) (lf 3288703013)) (node (lf 1761367) (lf 9150666053121420951658) (lf 1761367) (lf 1761367)) (node (lf 206716307161192) (lf 8560199065293870940192) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 83418980840616371656237074) (lf 954848888546983964) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11437512780695877238806) (lf 125356808634426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 909828288926007304) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 111062083518506) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558611) (lf 1035927976698888232) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570650179) (lf 136354475212896) (lf 5570650179) (lf 5570650179)) (node (lf 131407143526567) (lf 5682272796012252938260) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 111063962566726) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 14362001419) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 8855401020266358947884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199620) (lf 8855473099850629562452) (lf 182524098199620) (lf 182524098199620)) (node (lf 1080995317645164718) (lf 87971265249306) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 116558433779736) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1080987063388209204) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553853078) (lf 6493920521460625080328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 12349374500) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 7822257242551085383708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 127552476479496) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375413) (lf 8781541988576371720240) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 981896874993221672) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 16644030584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 6125057704176870785044) (lf 62129454243881) (lf 62129454243881)) (lf 3457393))) (node (node (node (lf 79791760605869319544422404) (lf 1008916276754251848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 1035930175722176564) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 8486529212276024311894) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7453376403172240179226) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 9150485864056349065240) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (node (lf 5704851481) (lf 6272586614173472079880) (lf 5704851481) (lf 5704851481)) (node (lf 3244301) (lf 7453250308979743342630) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 8634031075386093895708) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276715) (lf 128656551526476) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 7453178237092054122508) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 1071965575314260038) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1035951066443415592) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 9150566955237920948296) (lf 127007083520195) (lf 127007083520195)) (node (lf 136905372803303) (lf 7453376399873705295892) (lf 136905372803303) (lf 136905372803303)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147913) (lf 9150539935839179931724) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962027) (lf 7453223278585886048278) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217707533) (lf 1053965465221333003) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167022243) (lf 109959619084340) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043744303020015894674) (lf 9150639026026098540640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 999900283084193824) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 981868290106933272) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8486511180285328752694) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244874) (lf 7453232278088559411208) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277083) (lf 8191264187117543702566) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635278484) (lf 119852807651368) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96114251522628260181950494) (lf 14362329174) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029808136231) (lf 12349177868) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 127556100358206) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 12482723851) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314784459) (lf 963886876946251860) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438291503) (lf 8191210135125922136086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6346382602072256233604) (lf 774702707247513624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1053959967663112244) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839052823) (lf 5682227753418909384712) (lf 5839052823) (lf 5839052823)) (node (lf 16712016057) (lf 130852622024736) (lf 16712016057) (lf 16712016057))) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 136351925076026) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418591) (lf 7453340364479616499720) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457321) (lf 855785096081817648) (lf 3457321) (lf 3457321))) (node (node (lf 837755303000948874) (lf 13690830888) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 6493929535256949604372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 130855172161606) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 15033171979) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 9150593961442522431532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679562) (lf 1053958869493825620) (lf 1679562) (lf 1679562)) (node (lf 202317723713640) (lf 7453250302382673575962) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1433739) (lf 125354526933016) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1080989262411497524) (lf 7449600047) (lf 7449600047)) (node (lf 8120885333) (lf 81372987424776) (lf 8120885333) (lf 8120885333)) (node (lf 3326211) (lf 104464611000356) (lf 3326211) (lf 3326211))) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630936) (lf 125357748158536) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 127555160834096) (lf 3506485) (lf 3506485))) (node (node (lf 87971467575436) (lf 1008922871206674472) (lf 87971467575436) (lf 87971467575436)) (node (lf 56629748359235) (lf 8412670170690432434248) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227529) (lf 91269397528596) (lf 62129454227529) (lf 62129454227529)) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 1053954470104891403) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940892388331929636) (lf 14227767348) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040845519) (lf 1035945570495938646) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 8781559990880253329434) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715081) (lf 7896161310237346398232) (lf 10805715081) (lf 10805715081)) (node (lf 62125695639569) (lf 116560447045686) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967193) (lf 84671522357256) (lf 8120967193) (lf 8120967193)) (node (lf 3244303) (lf 7453277330577507614758) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 8265105201110486532124) (lf 18143619751945) (lf 18143619751945)) (node (lf 104466155454634) (lf 117661971955796) (lf 104466155454634) (lf 104466155454634)) (node (lf 55531981545509) (lf 87970325725196) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 14899675230) (lf 3162439) (lf 3162439))) (node (node (lf 10625756950164884619280) (lf 125352782102568) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127008023044291) (lf 8634085142770878251080) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 8781559987581718446100) (lf 132506789388489) (lf 132506789388489)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 112159246352436) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 8486340038001930223660) (lf 15235080355) (lf 15235080355)) (node (lf 127556839325832) (lf 9150548943038434689100) (lf 127556839325832) (lf 127556839325832)) (node (lf 130857656139946) (lf 7453250300183650320406) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 7895909108658213191704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695749628042) (lf 112158642372660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 1035953267077333092) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 909815090625675296) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029715) (lf 1008889887871205400) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187621) (lf 1080963974583681078) (lf 3557187621) (lf 3557187621)) (node (lf 999919527894007962) (lf 7453250292487068925960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 8560289140584953397286) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 131948911951912) (lf 1269787) (lf 1269787)) (node (lf 12819316910) (lf 128657491050586) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118569510) (lf 108861046964236) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490139) (lf 13288128580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 1080966174479351866) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 8486403088396713525292) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 8486511196778003169364) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 1071939182068793366) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139275) (lf 963853888912785432) (lf 139275) (lf 139275)) (node (lf 96768634470540) (lf 1008926169741606964) (lf 96768634470540) (lf 96768634470540)) (node (lf 118211661586583) (lf 76974940848136) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 8560036937906308562980) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117108525670533) (lf 10469408796) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 7896161328929044070458) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245099727) (lf 9127362568) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 1071957878195994672) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 15033172008) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412128323) (lf 131956831289446) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870067985174806694) (lf 82473304375316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 127556905664586) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 15436177510) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 954863182198259764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679500) (lf 8412697199984778100822) (lf 1679500) (lf 1679500)) (node (lf 202317723664432) (lf 96767358402586) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1695919) (lf 136349643374616) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 1080990361923141684) (lf 16040468655) (lf 16040468655)) (node (lf 6510272537) (lf 6051207670890045292552) (lf 6510272537) (lf 6510272537)) (node (lf 3178761) (lf 7453376408669798318116) (lf 3178761) (lf 3178761))) (node (node (lf 819738705199775878) (lf 125354795368476) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 16644513944) (lf 136352864600136) (lf 16644513944) (lf 16644513944)) (node (lf 6913024067) (lf 6272568601973985820684) (lf 6913024067) (lf 6913024067)) (node (lf 3424567) (lf 1071961177267748926) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 1117009263874179112) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 954873080621727816) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139051561) (lf 8781442893991406600212) (lf 57731139051561) (lf 57731139051561)) (lf 3252619))) (node (node (node (lf 900803497552822404) (lf 1080980466318344203) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 58827831877675) (lf 15301640244) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 8486457120597125791768) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 125356540198966) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 828750301493461000) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 891813892429758502) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 11543085096) (lf 88520954929301) (lf 88520954929301)) (node (lf 483381) (lf 126458065109076) (lf 483381) (lf 483381)) (node (lf 1603338648727093284) (lf 7453232280287582666764) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342663) (lf 1071984267011932264) (lf 3342663) (lf 3342663))) (node (node (lf 123705863905425) (lf 1080992560946429992) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486466154191170060422) (lf 9150611991234194735176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 8781650059574266019860) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 837753102903230488))))))
set_option maxRecDepth 524288 in
private def p34870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38946c8836b041e040c0728031050e1cfc39e87df0fde1b44384872f0dea003c0aa8251019a0e941ee84af0b1a11847a6914b80c2100a8a2c2d503ca021c8a2914986d6083c8a3c2870e7a1fbc3b290f8a28b0b540f291419c3e347c1349140877b3c247a18e691e5634dc7198d9900ae0b24043820f04d203b40818031054e0a0c39f87430fbe1e8436886e30de2003c036809f077a3e02848ce5319ea39746b78e5700ae0b541348085054e42428a1d0d1050d4506076913f82ea1cca89ec5450a8e44ee246851ca1a3434438b5139864e390a3b5c7a10ed51d9e16a805703ca43e4829872f0fbe1d9a89bcf3904d234ba89acf01064e38b280bc049202d444e0239112a2671fb43885131810a03a4158803b013544be07f816b029944b61178fe6a257084c121512982ae046a893c3f5099944961728650a247016c024807ca2430e044a6511f8b9a407a88ec0451fe11be637c80cca2370624852511980923fc287ac05721e9445e20b807ca22b057c00990b4a227060403c51118eee1b7a887c1bd0401443680985bea2170a8417c50d3a1a607da884c2cf20a51e063f78780888b024c22251078606038283dc0cd20f6053a501c0f522091126049844893ff27ec4ff86311405441602f82db01c1440e1438009034d440606a8308a1ff427c39f50fd80a605c40a746f38de603323ebc7f10fae19da87dc05304ca00d403450f986d60e4282ec17101d609a4164873380a6420c3d08733049a0024001905ca107014c373870d21051da63e28768a1ef0a8418250f58206078c044836b064e069c87090f3a0fa1c52878c7a10e8543be12190ed842a0afa875c10921591dfe3b6877ea1d3013415b90e7842a08f2872c6f50199428685081f2a0e7084c83950e3a13e1bba870c10302990a061b58280a1bf120c2918506a1bb148c648504b80be412a86dc2dd073d43660448280a1af1cdc3f44b4995ca0dfc5a450d586fe2cca869d07d0e3d43463e28740a19f0a0c866c09b21971d0c3d086f0a19303d415c8304a18f023407a82b92129431616d82588e6f1f4439b50c38c4e16fa825c2db2095430634486aea17f0ae40ed50bd8fee1e663f88798a17741f439f47e58fce1f9237dc6fb01991e2e3f8878a8e8f1cec3a382f8a123083c8489052a1731a4c29486c0a16f17147f3504f81e6413a3f9c7f50fe640f2380c7010fde1b8285ac0f7030a01e2859c4770a8942c6078908aa15f084c11e50ad80ba0cdc0af50ab832203dc100504583224112831c283019a418c39e50a98fda1cea853c37f142942960788078a1471f7c39750a18e3e427e3ef86e2a137015c134909aa13b1cf484082faa00f011c803509b806601a2376c7ef0dd90696379873b019a069414350999fb61e9a84bc57b20af19dc82b87a6a12b013405b50938112015c107908521230a0c396908f8fde1cf2846c0572109422e0468045016d4226022804703b11bde37b80cc87c703341f186f70ef71f7c3bd472b8e564212843c46f0a914216107824ea10701a4000814ca1031fbc3a4507fa0f6033283cd079019941f63ef8708a0f71c243ef86f6a0f31be4801814ca0ef013411e504f811a074482747058fda1c1283ac16900f1414603480cd20a21b7a839c2e700be0cd412c50718f8a1c5a837c1e3029941b6173834ea0d717b412150698fda1caa833c05b00f141963f787128eef1fb43bb50638fde1bd2830c10902bd417e0c780788e171c2c3e28730a0bb0534034905b8e0a1fb436f50598fde1c0282bc7f50fa93fee0498ffa8dab1b543995055808a01e23dec7f7048f1fc43de423f847e005412341bb811e06ea829c20f049906ee08881baa0a31fb4379504f809602da826c05f05ce412e109825880ff016c03f504980be0b9c109825a8f9f1fec32c86db8db61f3a823c017005608f2822c0f700f13f7604781ba8ec71a247ee46dd8dba1d8a821c21d043e1a12820c15b069d40fe055845ea07b1a24360503b8fc61d463f88750a073037c2a350379ffe00b281ac6950d811d6e3fa875aa0671214818c13b094d40be187824b06551f663ec86768f1b1f9c3c647978fea1e5a816c7970fea1f82815c0fb06091b6636c875f065940a61bc837b06320a6a3a9c7e70ea5409e01380290ae5409605581fd03ad408e11182e505350a6617182988ee30b8414d43cd879a003c3b887ed0d99408621b8456a03f1af432b901d8fe61fd43e4501b842e08541be501986f20df4048821505c60a6a80bc05b01f201e280ac10d0281133e1d884cea027024c23683b1089140460a080270485403e36386c90c091d1e3f68746a01b03542a2500b88e6130c2a0500980c20ff435183faa00f016c07b818b00f540163be90038f8a1c2a800c0d901ba00b27ffc21704321a127fec06108da0fea7fdc46f08913fe607b818504013fde23b80e09feb19e433f84ca9fe71a7435c454f8a4e153a7f8c0f700b6064403c4fef80b603e403e4fed81f60c227f5c2df0c9d133e049846d08811326267867b09913fa610d82989fcf1abc2bd8fe58fc61ea63f887a89fc710a42854fe1821e04640ea4fdf8d1216ec2df85c10c4e3f7635786bf0fc23f6e3fa87f29fb304640dc4fd78912122c0164fd584360b841304fd38a46120c2824fd19fa213742708b549fa32d442798b8a9f9f2e545d784db16bd) (ReplayFast.packedGroup 6 0x3c648408e72a21f1214252508180ba0f5c830908087af0b2c044820f06d60a1c39e87ef0dea1cfc3ef872f0dc61b440f28057020239dc0df8d0101da09a401980cd210a003c03684610b1a0e941eb840507fa3a9a840c2cb0112083c1b582870e7a1fbc3a486f50e7e1f7c39781e500ae017466a80ed04d2033484282ff08c21634329862f1bee193c069908102bd3c66165805d1a2e394c74280ed03ca0dac38990611ba91c4e0bb81bf211607ca120c0890596070c03c8241041e1c4c0b4818702fe3af43ef873f050e0dac7324ebd8dc634bc6f0871781da426a389c20f059601740af80fd1ce60bb6079910f1ced09060e180791a2e394c12081871e01090602e815f0212375407e8013004e0dac0f280ed00a603cc04482cb011a450c13a826f1e323af488581bd034e1c4c38b87ef0f8a1bd43a080cd050a118415082f501c2090417685810c4619845e25143806603f41b581e501da014c044910b037a069c38a87df0dc605ec034510b81e60802840c0fd00260dac04482cb011a0a1c73b873d037a1fbc05b87492215070e03c805d0386397477b8f25010e07941b582d5041e0a1c3a187a10e3242046c89103229e3a340e08e770202450c6ed514f80ba06140af5103810e03f408481a7038a376a840d0811e71070e03c81c322063cba89cd0811e4d440e88191391ce6083c165914f1b2a3a4c07482a70382451a8a7c2cb041e453402e818902bd453607e81091cee45268a481c1037e35628a4cd75038a372a8a3c08906d60a1c3a187a10de239dc000809aa22b0b2c88a5139a27245168408e64a273083c16591391cee03f4080908100ba37848a1c18102bd44e6078805d2102444c88dce93037e378288ac0ef05f1440e02e8185222943e614187430f421bc4887809aa19b0a9c1518d7a9cef02240f2836b2286069a0e1c2cb1dde394c04481e506d6070c74280ef219a35fc15381c1050a1d0c3d086f10e3239da866d0811e01422e04487210e3a1f143f787410e26440a840c04500ba446a3bad0810e79070e044805d030a057c0138021002603f40848dd5038635fc07482a7007207141e7d0cd0509070e02e818501ee01ec7fc840501ee02240de81a70e2a1c5c3ef87c50eea1d041438285001a000c10682a11d7a02ec22582450aea0f3c7874079838601e47c6505f9b320a9c0e082830e861e84378809b05fb00f47c042fb841e040c0f180870592015c17e8d9901d20a9c141873d0fde1bd406682fb208b3b5402487099fe23d6a17dc2c9010e083c15382830e861e84378873d0fde1d2439f87df0e521b44074805704c600ec84982fb0136003c11b81c507ba170c6f28f871f22105c80342fd80b601148228f5a80f301e472e8ef71e4a389404381e506d60b541078327228d01e638f80791e5e0b2c044820f05fa381c6b181e506d603a415382870e861e8437887191c5a1c2470881c11cef026c00081a68e1306441ab42fd841e022402b82cb03d20c9c70d908b1ade393407482a705061cfc39e87df0fde1c2439786f50e921d948978251019a0bf41ca8dc50b1a118431a8653008e399473b905f01a6193a845c32703d2083c04482cb06d6451a829c3571d25386e193820f0112015c1658e1b1ade0a9c141873f0fbe1cbc829826320ef42540248e509c3703dc0f4820f01120b2c1b58103050e1cfc3a187df0f421c2438c872b034e05a488740798596016c7778e531c3635fc04481e506d6040c15382850e861e8438c81a7038207147428dd501ee011c0c580788e3f3c5479790771c0e41d4870871f01de393283ac04501e2016c83a471f864e07a4107804501e20b2c8708e4d0e3e1f7c82f8e648e3f0224078871f0e7e07cc14181bd0542422a82fc05700b61c24897905f1b894386022909580b641147325077841e022416581e506d60a1c39f873d0fbe1fbc384871d0eca41dc0779095064e43e284ac04500b638b48228e10a0ef0114078805b20ea079402280f100b61cac716911d1c2207cc0df905f1b791cae0f28057064e43821dec1910401070e1de81c31e123d0c7348f2b1a6e38cc0ba80ed041e021c13482c900ae1cac1348057037a14bc7a6c10303c6021c78bc6df0fda1c441b381a68a5f03b4297472b8e560a0c78b873e8e57023415082a31daa013422b80bc8807015c29784030dbe16343f6872a9e2f1f7c371852f80d200dc7c041c3877a3d3477b8eef1a2e394c70d808906d607940819077035a069c29781c31d0914be0de84ff01da014c04482cb01e6425439f873d0fbe1fbc38486f50a5e033478b846102ea053c25785488a5f1cf43f786f50e7e1f7c384852ea12b02240468287050a083415090951d7941de1b5808905961c5c3e28741050e0a14104820d054241dc75e4f4d877a015c16a8f4d064e381c7128ce91c3e021c134836b041e0a1c39f87df0dc644e28a0c1011b7944e60768e39006e10440364f4d85aa015c7a68cf51cba395c70380ed04d2022410781e920ba414c3998e4d0e5e05b43ef8dc50e7e413c15082829e9b0b5404381e522923d32848c16906ad3d360f282d522823c921dec3bd1e9a44e478a452f81da014c16580cd0a5e05d40a74f4d877a42441de808703ca3d3477b8eef1a2e386c6bf82cb06d6014c15382850e7e1f7c384817521c13d360f2808700ae0b548a28d251e4a)) (q (ReplayFast.packedGroup 6 0x14ba3b2c20f05920c943f7826919ea0dac39d8287211e1d923f7c20f05920c94397872d211e0a1c1b58e728fdb042402681408e3f083c16483250e3e34dc134872f0e5a1b5484786e705060a8482787ed1bc91c7e10782c9064a1c7c3f78269226e33d40c3910b03a20bb40808cd48fdf083c164872f0e5a1b5484786e7050e0a0c1b582a119ea413c6e287ed82f61c5a38fc0f3041e0b2438f826919ea33a41b58103050e1f6439f81bd20fa1c640b482008e3f083c164872f0e5a1b54847828705060dac1508cf51c0e413c07681e9210605b46e243519e2a0d4438f8f431d1a397479282d106d6083c143874120e21c4c6ed86f5031e3ce238fc3511e2a1c7c89c9145041e03c437a87ab031237847498f5b037e1f9e08087d88e3f1c7c7c64351808a01b47f884c506930d2433e83508fbf05d438c40bd88ae02f23eec7410ed20e42297c0530a5d033616380cc8fb70b448a347d985a239da140c08905011f5602790108fa303ec10247c79fa23f3a3e2c1df225d1f0603091168f7703e482a47b983be43f23dbc1df20b91ece16790928f5b013c11e406980a601a2037c05300dd01ae029806a80e3014c03841a7810e069a126c0570499027e042809e81430214050428381120a0a0d4c087035106b604381ac87cb01641f2409b810a026a215c08b08550f8602c83e087d301641f443e780b20f9a0d5c0870355094602b8250849f015c127415580aa05520a7c055029d054602a815082a701540a9414d80aa053204ec08501390a1e04482868f57017488947a58fce1f623d0c7e70f6d1d7e3f3875e8f0b1f9c3d5476f8fe21e12368c7df0da11ca63ef87288e071f7c38146f38fda1bca366c7ed0d99041e3b781068eb31dbc3ac47398ede1ce23cfc7a50f3d1e3e3d2878e8f131e943c447958fa21f023c9c7d10f711e1e3e887868eeb1f443d646d78fea1b5a3b9c7f50f751dc63fa87b28edb1db43e347478eda1e523a1c7c50f251c863e287208d9f1fbc367473d8fde1dca393c7ef0e4d19de3ee86768dfb1f6c33b46d78faa19da083c6fd020d003e36b800e8da71b4c00746d18da2003a367c6cf001d1b36366800e865303ac02983288e770dac0f282d107211cbe02b91088e33040c02a906e8e27077478046f581e2011483346e380be4312262c05b2169111e0489022888702443b8429981220a62220c04f202910060498440817b023405e40bb811a02ea12cc05f04b10ffe049844287fb024c223426180be098212ec05f04b9096e02f825a84bf017c12f429f81220a7a14dc09105350fee0488fe8853b024414e43d780c20ff20b3c05d02cd01ee02d807a8103016c04040b9811a02e205bc08d016d058e02e816282c301740b0407d80b601f21e7c08f1fb106e604781b8836f023c0db42ff80c20ffa16ac0610801090603083fa83cf060c875415f87623ff2064c0491fdd01e602f8fd480db01e40368f091e8639a479582c9010e083c0648e9901de417c7a180c91d3239a40af8d37034a379438981831eb506960ee83d682bf057c0b2c1891eb5057e022805d21490326795820f1cd2021c7a182c906ca37940648d9901d20a9c01c81c5219d032606481871eb503261b28de51cd2070c69b8f4301da3cac10780870592015c02e815f02ca009c00981150226442c0de851d048203240f38f8f098a1a140bd909b0dbe1fb439d81a50506245415082a30ac6091476a424182f603b408080871e2e426a0e1c05d008a42d2036c07900ba070c120806d1cba3bdc7928d91010e079416a836b041e0a1c3a187a10e32440c79c82851d1a3c046ed818302bd0a1602e818702bd01b6165806d050a394c67a8d6f1cae39341348085054e083c141877522290a160f2828500ae0bfc68f8d8b1d1603b41348031038205f4194d0a100d10bfe165805d041e0bfc8a6815e850b021c1658eef1a2e3a146bf836b01da070401882a7079d01b60368e571b163bbc68f83651bb205ec0e280ed03ca021c080832880db0b2c044806d1ca633d46b7820f01da09a415380cd8e8e0a0a036c08906ca0b2c02e81e506d60a1410782870e7e1f7c036815f02d2061c75e406d859602241b5820f050e1cf43f786f50e7e1f7c39786e30da2015c0f2802901fa39dc6ea80ed04d2033484284610b1a37bc0e28033001e01b41ee840507fa36726f7c58d08c23564018800f00da0f7420283fd1bdd375666a81c519790a160448d7f1baa0a9c08081c5050a43440d3436580ba05fc830424180f2090472e8ef71e4a021c0f2836b05aa083c14387430f421c6479c83651d1a3c046ed81831e021c4c6ed4f01810e04040df81a686cb01740c3815f01fa0bb2120c1c300f2090472b8eef1a3e07941b28e8b07ae3764389876783063c9a3a4c56f00591c4e084871180ba057a1ebc0ed02ee06fc850909a86cb0d941c9c1871e4d0d96777910b00ba057c0848dd9037a03f40bd80ed03ca021c194d09b0dbe1fb43888365034d09060e1807904823c643898e7305ff083c02b816901120b2c02e81e506d60f5c143873f0e7a1f7c3f786e30e5e1bd438e87490eca0ca40c18e931a5e44dc07582fe86530dac0f2805702d202241658cd51b9603b413482ff83ee0bfc066876700e242141c98329082a18bc295901e8e270b2c68b8e531d0a03b40f2836b0e2637540c18f009e33) (q (ReplayFast.packedGroup 6 0x5ec6ac4f0f8dd603b41538031013607146fa4ebd81da0b1c48a86df1bb301a40188da2922b083c83490a9049a376414346e78e7603340768f15041e0b1c03686e7122a05a40c68d950fe30a9c01887f0922b083c75e89151b2a079c753c1751ac524561078ebd1b2a079c6b189150e151b9e39d80cd1e2a1b9c0b48ea702d203b41078057058e02240c38f09054e35646b1810100661c5c0f186df0de61c1483486cd08c2053c84683a5095e12dc2c6914b1b393c2610782c705063a1639f909f1d091b9e036873b019a3c541078ebd1ab23c24192872f0daa1b9c38b8d9502da0cdc6b14f099e2a083c0668ebd0e760d5c6ca4ebd81da0b1c04482a7006243e2753c20f058e36546f082a70e2e43fc141473b8e763a9c7494eb19b220a1a753c73b00da0334753817b1b96079c0ba8e109d4f1cec0668f1500da3af474980ed058e079c708870b064a040c0f1820f00ae022474f803700d214bc36f8eb10e0a41a437986cd08d2053c8468461074a3a9c257858d22953c061b08edf834e43441434ebd8e7603347778e81009a3c5410782c700da372c080871700661b7c3709069215241641268283050e0c9415087ef06c206f405b80d307451cee0668f1500da03cc39d81691d7a3b7c77bc1d104013b7e0bd8de09d7b05a4079820103a20bb40bd81751b791cee75e8f710e7601340c680f3041e0b1c74286df0dc242a482c8283050e0a8405b81bd1bea040401987ee8e773bbc7668eef01e603b41078057058e02240c681871af61cec6e88e17037a0a8408087170066078c05b86df0d9a1bcc00b870520d2118476d814f211a0e9c257858d22963b7a777c0ed058e0a8c3fa4ebd841e0b1c75e86df20d242a41268287064a3b061b0839c9d7b03cc10081d11d0b1c5c6fa4d7b841e0b1c39d82a31ba2040438b80330fab1b7c37090a920b21d963f782868e7703b410782c70fea0a0c6e8873f213e1c5a066cf15041e0b1c06681690eca1cec6ba82a705061cfc851824d064a414a39dc1690e7603a465e8d95041e0b1c88c90cd05061cfc8518e848e7705a410782c70e7632f415387d48e7705a407b8d7b0e760124833473b858e43346ca873b1d9935ee07b820f058e446485590cd037a0a0c87886f120ce00bc023809b1ab21ca46bd4765819a1d9483a8d009d173efc2c985911f5e3a2c7e0476580da03340b490750eca3354697816902de33a4176c33705d93a1648a824c8fab0a0c39f90a3049a0c941ab8d2e8e53083c16382a3007e0a0c39f8729064208d2066c0cd0faa03a46d147d58faa3ab2712c52f0c41033678a820f058e38940668d751a020a9c141873f21e2428c378824d064a394c74290529ca735d48a48e531b9503361078057058e02240668cbd054e1ecc141858d0e7e43c483e90a30de209341928ebd06ca33a40f18103029e1bec25783df08c235048a583a50da634f601e8d3c9d7b32f46ea8e5319a91cee0e387ec819b1cec88c8d95054e083c04480cc9d1b00e40e2809a9d170bac23a80e08e77083c044873b019a0a9c6bd4e538072026a712ce251ca6340437a8e85831e3a4a729c0f303a208040c5818d1a5d389678a820f00da1f546808e251ca6395e163909d0505389637a8e571c4939de11e8e5d8432188a72bc20f01e2016c0468057058e022415087b3050643c472b86fb03c638440c48e929caf118431780e105d63ac2729c2a11c4b075485847d58faa351270fc2eb073d386e22b80ba8e171cbc38587189bdf0bac07047d5a23a3dc235ac7970a0911063ea844102821604087868506721ad41ad4ddb8136000c1414dd9864a36461b0839a922b0c941ab47f5841a00d43f8c28321fe01a23f6c03b041a1f7e04d8767a1960a0a39dc08905460834066471f80d61044787452f85d60e821c9c18d0ec90bb6856811306fa0e72036c06d064a3c541768f431cba3c94168836b03ca083c3ee828686a303dc0c58329808e419a17ec1c50fcd0bb679782ed1ce50bee20b912285db3c540368325041e0b24176832921e21bc43a0876905f60d4407482a70e763a640e082fd01350d4639d8d9886530a0c19482a71add0bee7978f1505920bb40368325041e0bec1a88d6f054e0a0c39f90a3049a098c1348e511cca446467a4351841e0b24194873f0e82428c3b4824d04c609a439d8d371daa012426242fb9e2a083c16482ed00da0c9417d8e691ade381c1538e1b050633d439f826921461cba17dc20f05920ca439f874121461da412682690e7634dc17d8e3286530a1c141836b054e3662176cf1500da0c941a883291e8639747928d2505a20dac10782870e7e1d0483e90a320e209341368f391ea60bb474687131bb60e4c71281830d6e0d7a1c9c1710e310bb61928f25041e3d0c1688e5d1e720e4c0c387651bb6040417643939e4a0dac168820f050e1cfc83e8d250fbe3892194c3511e2a01b4192852f1cae3cac68f81e507263a2c3db81a51c3e37643b3817d064a1edc70f826905921fb4126800304161c7c19447ed864a1edc70f80ed0e621b5439086e703e643ec38fc1bd0fda3b021c9c0ed04d20b2438f83930eca376488581bd02f600cc0808f2b03ca1c5c36f86e1226641640d387ef86fe04aa3b2c1d122151c7e79581e5064a44fc70f452f9e2a0d4403683250e3e1d9469b8e9904d21cbc36a86e702fa) (ReplayFast.packedGroup 6 0x1cac7fc852586a236f20facf15059e083c044805700da3d345788fd51dee34dc65e8d0106d643d4046908b050e33a40fa8741211e01742a5907121ca06ac23084ff0a4a351c80580e11a820b7c2348d4a9def3c541078fe91e2a01b47c6820f0fb243d40808ef71fde1eac6f04fef80b606243dd4ef79b7a3ff47164af19e9a3c541078af11a6e32f43ec90f5020233a466a817f1ded2bc67a68f15041e2bc47f4cd990fb243d40808d630f563562578cf4d1e2a01147f88af11fde3fa2578c0451fe23d3478a8af11fdf07447e8cf5b041e1f640808de09e9b3c54167820f0112015c7a68ff71faa3f4469b8cbd06d63fba7e8c2cf041e40547e88d98a02b3f540de82cf041e022402b90b105420a0c847901521c93ff602d8ffca02b016c046901188c203827fec18f0f753fde7a681bd1e2a0b3c107808900ae3fa469b8cbd06d607947f7c08d050e1cfc847907d21ca1cac2308f2b19d13fa678a82cf041e022402b805b1fd236641b581e5050e1cfc847907d21ca1cac2308d63030a03841bd87fe9fd30b3c10790b1008a0a84141873f20fa3fe47f88f5b0e5638b27ecc1e503c638ca7a6c1bd1e2a0b3c107806d05be2bc47a68d371a020dac0df828719aa1cfc1bd862120fa23243958ce9030634ba7a6cda3037a3d327eac1e503ba3a627e8d14906d61eac1438d631f9f1cfc7a9d07d0e552bc6100806d05be2bc27a6c04508ae02e2578cf8d1a8a0dac7fc8191069244d41bd8af09e731b241844f2b80ba0382004c0090dbe01a400080030fb100261b582d1226642a47938009050d3c9e1b581e5034d3c9619283a09e330b7478bc39f1e1f0e84784c31306f93bbe160830495e318845784ebd8c4608642b182429d63193c3268ea78ad2188a742c9150e31395e1d383e09ca718f4070471d8dda1c7270dc4771d5d35ee1758ff68fdb11cc26182d48f73158c31147658ad216ea0e3c473048101b60368f70819b1eac716406d80da3d4205ec2ab0fd901b605e806d1e2a071c7398f2f019a1d940b98e1b0f711d9610782c90eca05cc3dccd6303ce05e46ac40cd841e0b246bd80cd0f72386e01c803d1bea079c71c47b99ac6079c3dc40cd8592083c6bd800103ba03346d14d9b864a0e726bdc7651b451ee63dc8d58819b0a9c0e082831dbe0d8406647b98082366a3d9c18f06ad1d9607781c1054e1f7a0e3ce73038e3cba05ec0bd1ea11cee08081bf06cf0d9c76f470b8b4e452a220cfff048502f605e8f2e8727034c1d042ed8a3a15220f7c0d3073d06960c382ec819b1cfc1ce907d064a1c6205ecf1503de35ec739839301e603340718f1500da110439d8169034a079c3d982a10096390c05e8fa3037a00dc7a68068819b033472643939e2a07bc6bd8e7307261d940b48f1500da11043dc804b009a1c2a3dcc169034a079c3d982a11c351ece0ee80ef041e015c163808905061ecc39f908f0b1a390c84f907d21ca040c03887b908c20f6420284af05aa3eba0d2c1a51be91d960b48f15041e0b1c0f780cd19ea3934777818d030e39446e28e071e120134019871701fe0a8436f86e1016e42a482c81bd0ec90e4e78a81ef072635ee1348d4487270e4c73947d58e2e1b7c85487b7854a0a0a1c9c3931e2a01b4220873b8e76004c025804d215a1c2c0bb81711b791cee39d81e71c860d5c19287b68e7705f410782c70e1622a47428283054239da385ceef1af606fc6e843939e2a083c16381ef00da033467a8e4d04020e4c0de8dc505da00cc703816d01fe1f5438b41ef9ea23cbc73982c7011201140788f15038e015c10781ef01de1bd40b4818f03121cec0ee8e528883071c07781dd1e2a083c02b82c7011201b4220804b1d4e034c0788ebd02d21c2c72b86fb21e23ac272bce5705420a8c68683a31e03406c11e4ebd8096079c674810303ba083c1638ebd02e61c2a75ec3a306c20df476f831b037a0502753c06d1e2a071c2208ea71a89395e230820f0f66395c2c686530c5e352c757c2eb0c9d3a9e0258d3d831e419a220c1dd041e0b1c22081691d4e03c466a81bf02023c0469e4ea7888205a40ee820f058e3a9c66a870b037e04047608ede9d4f05a40f7820f058e01140c48ea70e770a0c150873a9d4f03bc0ee8057058e0224729c73f0e82423c83e90710e4243940ee8df5037e04040fa81a909fe14942a584611c863ef40a784af0a8111060ee820f058e110406980f119aa06fc0808edf06c234f40b58ce91a930cdc1cd4d3d81a60e6c385c325066e1c2c6744915864a0e6a220c20f058e110414182a3054207bc37a8d0d009a1cee0ea80b68883083c163873f0e82428c838824d064a1bd466a8ec10e25071e78a820f058e01b4066826304d209ac0e3873b1aea34047408e931d5e0a9c0748049050643c43788e53031e11040de809b007a3a7a39dc26b04d2098c10782c70e760d4468691371a9232f40278915031a11040748283037a43c43788d3d01351cee163873b1b2a378415380e9038a00e43ef4915854e433488c8cbc8e77351488c8ee0838f3ab40e38f708dd70744373c18d0401071e13481c7032235120e3c6f51a89033678a820f058e0334076873b0dce35d41538031050643c437881c68dcf1cec0668f1500da1b9c0698ebd1ee23c3c07682c703ce24543758ea7054e00c40e3c1c701353c3e16389151e1e)))) (q (q (ReplayFast.packedGroup 6 0x3e34167820f06d60a1c39f874107ba41f483882650e56068a000c00103ca3e32000cf8d00da3c5405e800904ca09b40d082cf041e0dac143873f0e8241f4838872b0002068e0d18e431dc23dc40eb804f0212060c0a041a3a2923c9c0808df480033c5402b82cf0112083c1b58287211e4394230873f20fa1cac3a0876920e2428c84f806d017a0024132826d0342068c17e805d06ca05fc1008325037a0e5c1288f2703560dec2c68635000214cc3ff806b01c210141ec82df1f621fb47e242fd9ac600c403584111c71068e0d182fd03b2059217ec6e71b29068e6b182fd1b7906860d08ed51f220ae4333830a83430b3c107836b050e1cfc3a0907d20e21cac72181a103463c9c0808df51dc20ae4864830b05be0dec31088c90306199c7ba41a3837a431c7668e811dc606fc6e8818306f6199c464830905be18820d0c1a1037a3c9c08081d11be906868638ecd02cb061c1004009817a3c54167820f0112015c03683df029600240f28fd502ca366401880690dbe1b8483490a90dda41643978287064a06840d18365013a1b346f2812d077e3e020b2c1e51faa0b3c107808900ae05948278de5020200cc03486df0dc241a485486cd20b21cbc84682870abe1a641b681a1025a120433b86dd0659002678a80bd059e083c00483dd050e0dac7c643dd8e7e427c6ec400980da3c5405e83df00123d6c00482cf02ca0f7474c84031bca060c3998ed50f5a39744544733859e0aa43fa4403859e083c39d43dd811a0174167820f0112015c8278de5020200cc03486df20d21bcc366908d08c20e941ee80e11f0e0b7c2018f93098611ac7c74009859e083c1b58009050e06f439f90c7213e43ec03480371db51b9e17e8de087bf0b3c10786e71c660dac0048287037a1cfc84f90fb00d2385c01883de8dcf0b3c7ec8733064e3e321efd0c71ac5059615082b90fea3b5205ecf1500da059405e8cf501f21b9c70383df1cc91b9e07c82dd1a8e03e402d82dd059e083c0448057060a0a84141873f211e41f487284611a7a1b9c7268dc5101a0c943e2480d9b8a3934070839b011a0df46b781d30d020724311880c9a7b03e402d82dd1a79351e0ef8e4d1cca42ac7f88525015e0c1269ec0e100224252373ce650dab03e438640bd859e083c05e80f901ea03ec65e8d010382077436a8ce91a5e079c69e8cd506c2040476f46d583ba0b74167820f02063b7c1b0839e817b02f46a2436799d234bc155c1e71a7a33541b082870e8241c438981a51a0107d615681bd0dce375205ec2dd055602546a381f507be1b543d581d3017a077474940bd859e02f402d820f0112015c7668049060a0a8475e8283101a0d9a6a4c63d0c411b566a583df831242b4009906683eb351c10782cf07be35246a580bd00b607d4716801100460b74167820f02063b7c1b08ecd047a0a8414186d50e7d07d61ef81f49b23158c2c14d4b83823a4a6a4c09505ba1c34182914905420a0c87886f1013600e401e8dea9a8f025429282dd059e083c1a8830505420a0c87886f11d1a37823edc1bd038a08040c58de08a4b0b7488c8eee85570b3c10782ab0a4a1f6c6ba81dd0f5645246ac81011dbe0d846ca8d3d85ba35223edc05b05ba0b3c107808900ae02347f780e108c23a4c0ee86fb21e243dc1414525859e083c1ef85251ac6365408182dd060a0a84141873f20fa1c64192870d2292364476f470d808e34f236ad07d1d09149604683df00b607d616e82cf041e022402b81f506090d9e847836687bf07740f18e1086cf404487242ab8556070c6ca81851fe2004c85642ab855606f41568d63008a3fc471642ad85ba0b3c10781e302063b7c1b0839b064a0ab438c42ab85ba42ac71682cf041e015c0f182ab1b290ab63838305211e0a8414142ab80b6022404690b103eb0384150846120c50596036816501f235120b2cf15059e01b40b28e6919ea07d472683671ade0aac70382ad017a394480b81891cc90ab60e487ab1b890aae1b38d6f03ea39341678057064e0aac6e281c90f8a1c1c376908f055a376a155c32706ce35bc0fa8e4d03c2011c1558e51202e063c73242ab859e083c044805705560a0c39f908f20fa428c87281530e5e09441ef82671cde1b5403e436783ea39341b385251cc91b5620b8e748a4b3ff40ea403f859e083c02b87c5007e03fc383870d20b2423c36a812b050608ac3974367859e083c85882a105061cfc83e83671c0e3fbc732436780ae0c9c3e28dc51ffa39920fac2cf06ce06f48708d6f03ea02f47038e51030a405a1b3d0e11ade07d47fc8e0683eb0c9c0f481f506a237120fac2cf041e03fc0a68707211e0a0c155907682cb3c54107806d03ea14946a081651a6e0ab43ed4165859e02f46a38ed5202e05941678fd5041e38cc08183669a8f0b3c05e820f05fa43d46a387ab1bc237440c490169a8f36f470b9017031e38b26a0c095059e083c0e091491a023a641b582870e7e41f439587ab1c211496167820f0112015c57885251a6e0dac0f282fd0fb643d41438cd5054233a439f8741211e0d94851876921ca0c9412883970c6a352c16f83048a4b0b3c05e9045041e0bf487a8525030a405c1a88dd095e30254167820f037a07143848d371baa0dac143873f20fa1cac674817f04011c265788de5008e1c22578c2cf041e0dac143873f20fa) (ReplayFast.packedGroup 6 0xb7471343ab8e0204b2163c04d0d0619f47ff808d073a0c6c3944105864a1a0c33e81870996376c266806108e606340c88169196a0b1417382e3058e36cc6aa8db5198609a407681050aa20812082c3250a5e370c186838b039a36bc08280371b75041603486e10112083c02b80690dbe41a484686990b2a0cb43ae87d7020a1b3c1d58dba858f0c946ed82c70739127608b8fdc875f00cc02982690e2e083c36f86e1215241a482c908d0d320cb436e87b70112181c2ae9013093a1824705867702020ebc366449d9c0e19dc080849d02590b1e29782c6996b14bc340839b06de3782163c31906360dc41b783610cfa1a0c0c384cd00c2132c239818d032205a43408de101ae0b141738cb51c421a0c33e84cb099a1ca40b48deb058d1ca60308473005a0ec46af42c7809a0b1c39f909f1c22338466f82630e51384638b8e1c858f0a1c163820f1c2937ae33e8683099a132c23986071abb35746afc5512279357603084730762404c1ff802d0a7202c41024cb5996a359c6af8d5d0e2e083c36f90a9050e181c3048d632026379629c81d9040937861b680e11ace218e6af80930c4a358c30488629bb70c941c94dd98c0e18248098d6e9ba3015483d4dcb81fe07146e2c1e3034e43cc0a74dbd8ad6367635286849b2b0354069864c9ab302b415f42c7858e083415182829a97037c06a825b002a01f26a3c11102cd1fc623687f09a83077c83f815285330dcc14c4d3d8c1a2ba61c5827d06ed2b5e3cf87fd0f3a1e54315860b0cd61af24d0c39f06e23c5a185c0f501750c1e18580d3060d267e05a81da9337267c4cd89a10bb22b624cdc5e30baa266a4cfcae9133e177456b4a719a8229c41bf8d3c94e329c46a0837f0d3e29e433d84a709a629da6a0ca711a8e1a7c594867b094e134c5934a718d3e35045388387129a2ca409d8b2709a6351e3638b2c94e335045334a2194e20e145104d4186fe0e0c34f893f14f204ec53b84d31a7b1b1c53e4d378aae15ea697c59b0ee21e9a680c7a90af52bc62ab90968293123428c41438292004c0a149158c561afa464c76d094922a617183a0901b121c25247f588ee193a3f8c3b107ad1fb63c287be8fcf1e1c229450d8a6214323efc48709551f6e2fb85828fb306cc0ec47d58c4e1af23e2c6a709a11f06353834c8e671ccc30747bb8f2a18423b6c67f0b051da624284a68e93148481e474585260df2307c62b0c1d1d062b1861c8e7710dc28b47338ee61e0a395c6a702b6132a38ec1b30a311c2629385088de30b8c1cf46eb827e12aa373c5670aca00b2369c4870a2d18e618091068c6b07f4070455f89061432292c2930c3d12062b1858488070a4c1bb43df8f0e1e721eec08b010a11421ecc08b01120ef21dfc7e50f7d0ef62ac8610874711fc285439785c60dcc1d1436d811a03cc0704367802608f20f9c1f30e3a026a182c04f04850bf61658390855b15a430e42aba22201aa128cda70b2e36720fac0450171079e29f81c3891a145a0d2c2cf041e1f520b2c0ed04d20b3c10787f0819b123429c8516818b0b3c10787de818712d40aa40c180b61eea036c5710e9100fe1da83b30d0900067978e73000200fc0728da3000200fc07580e300da3ab43758f7080db01b478c8001007e03ac75680011e2a038c061820f1f1a37d41b58101050e1f6439f81bd20fa1cac72181651ee100fe739800101c63c5403680cd007e03040628cbd01ce340469781e703ea33a2062c6d506a20692060c03f1a8a3ff47b8403f841e030c071803f0182375415683668183030406281a59b2a039c74940c5818203140ec8ff8818b038c6ca87db055a38b2060c2dd041e030c07180570a4a0c148a483df05420404141873f21e21c0c06080e71b45030637880bf1aea00e4050812d0da60efc74f403f81c6031466a81a506da34bc07180c3018206946808101041e3b7c1b082dd055643246748d0d122a00fa0d2cd2f05ba069467482ad037a070a062cf71008a023416e820f018a030406180e31fde0c1418482a10ca60a0c39f874520fa1db402d8e4304a2040c0a784b50c723ef46bd8fc084a3016c7218103029e12dc74587c11f5d070e79c8204819b000478a806d0386094417e83970806033465e80e71a01033636a80cc872f09440e18f15000201b46a28ffd1eb6033607190f501990bf60e1806d05fa0d4469742fd8daa3512128c06d1e2a00040e1837b05fa34bc06180e3023a09446a081bd0f560e5a17ec0c30daa34dc1ee836b0306231a128c1bd15e21c241ec8d2e83873c5410780010186038c03681c305fa094424083bd1fa112061ef81010fb2100e6cc80e71d310f7e6e580e71ab10ef67f78f8d041e43d48a087d884a33c54036800101c6030c0e18fd11e2a083c036800101c6030c0e182fd223a076412842fd9a6e1f9c66a425181c60ef20e1c20f03864524128836b050e1cfc83e872b05fa0db47f7911a838706f457883d9072e36540e18d2e872f083c1cb83dc87b3083c0b283dd223a36641ec8d6287bb083c69b8ce907b30dac39590bb050d0e5e6ca90b105420a0c39f8f5b1ea638b21b6ccd5037e340217ece11037e36f2128cde5037e3a62100c2dd205506ae23f85048347406c12141a1894223ca000cf2f00da3c6400040bd88e6452a004c2dd0609000673980bd1e2a01b400080f501f6)) (q (ReplayFast.packedGroup 6 0x15e26b6c6a7099519be2ea866f0eea15ec33586730d5e40ec191466f8eaa1fa4191866f0d5d359e2938d670ce219b46b4c60b0f7a1af26b3c52715ae357224fc671093e15f268bc5611a2d35863c487ae9abf1a9c2634d5d8a4e14126abc6290aba182a6aac0b5057d34d604980911d4d34ae177865888133d9c69a84091edd3496113857a9a431e143e64d1f84963c1268ec11d0645345e2f685829a1b024c047851a99f30f147b14cf59fb61afa679c093011a1172678c08d00420044047814503b133be31386be99db023400880910046090c1604ce9811a024415f4ce78eea1d52671c08d011e0762670c6a3224d337e1c6876299b715642bd4cd98bc61aba66ac4290c15334e2ec857a999f10a42824ccd8126023c65f4cc58852184265fc4870a3932de0468091058132d60088807804608f2034c03100d116862d086848fe70afc06b80cf06111fbe008802304851b6636c87f88e8f1d1c41c838306fe201a3dbc5270a0d1e06049808f22751d9e046808f03f6075a3a3c08d011e1c7c1b281d88e53189c310471f811a023c0eb4717839206fc6b847018f4a1fe2376c2e10436096a374c2db08551b3611082230d09165618c84fb8d0a088c1be442b8426096a213c05704161b321dfc1031ba10ebe34886be873703ec07042f388ea0b52169c7f30fc10b1e2ac8fe6855717542bf82a79fca1aba143c3ed0059025e02e809684ff123438e41a78ab215f20d2c86301c2023c1be409d813a0d720b2c3bf0c1904b632c81058db61fa2050c3ad08c6103415583e0813f42f4283409d8d8e081a04cc7470dd1025e03084c880030c940008356801b013c0a2400981a6081a001c1e30206069a000c6810cfa1a0c1928191031a061c26584cd08e601846ed852f0b2a218c08280951bca1edc0b2800119ea33146778cf900720b4c304800307420b9c16e8ced19e2083c07482a70ece027a001c44d19e500060b48191031a061c341867d099613346ed83250a5e165408280951bca1a04239806110c61edc0b28009095e078c081814f0e0e423c8328cb50002000c01c8ccd19b233541698609001a0264141400183c6040c0a787070dda0254239806110c60c942978097013a335468f8dd51b9602841b0827f07360b9c000409d83c6040c0a7870720b20c940068dcb038a1fba006c1e30206053c3838781211e02146668cd905a61824232842b1ba200340748287199e0d8416e839a812f11cc0308863012e33542268cd2812f040c0f180851b9607141b0839b058a0b9c16e80971a3a347c07484271ba1025e0a787070dda423c04280970136374415384271a49025e04b80e91a4a344c214820f050500266748cc319b600e408081c5025a00242268ce68013027405080e905420024671412d8dde1c0c09684a119cd05961928ddb020a06940b286830cfa061c26584cd031a165404a8de507420c94297847300c2218c0c3818d061a0e2c16282e705ba389c0b48dbf1c4238740e283ae82cb1a0433e8683030e1334265852f08e60184431818d0b2a02546f287b702d205920d2c32502d20634341867d030e132c2668ddb020a0694340852f08e601844318595012a37943db81658a5e39cc72c8e7d0742182417382dd1caa059472f42a3831a07620d2c0e500a60214239806110c614bc34084af03c6040c0a787072006419465a84ff0f6e06941d082c505ba1be47a884651eb1069601880e50206078c0a790030dca01a413782690e0e1bb40d28dcb038a0d8404d839b054e0b9c77841a59bae41cc6e941058cfa1a0c0c384cd099611cc0308ddb064a14bc0c6819102d212bc08281a5010e078c081870106da0b1415182c705e613ec0768dd108ca37f227dc06108e60db416e8ddc85e705a4030847306da0b740a790030dca1c3c3a3870720b20bcc38b84fb1e910bce030847306da0b7417382c502d2053c38787470e0e416429784fb1dea0bcc78844fb80661284208812d09f606f42a5820485e703b42328dd0858f0a8c33e8683030e133419284cb1bb6069408281e3020605a4257814f0e0e419465a84ff031a06442ca8701073a1a04297847300c2218c3db836d05ba0b9c04681690206078c0a790030dca0c6c18c8729005e3d446fa80ed0e2e1c7a151c3250d0619f40c384cb0a5e133423980611bb6218c34081a5020a078c0818169095e053c3839065196a13fc3db8625031a06442ca870106da0b7417382c5211e41f41798d251a3e345c107839d06c2436416382a31a1932d676081ac85e70184239836d05ba0b9c16281e3010e015443183250a5e06441798d131a3a34ac107860905060e0414342f380c211cc1b682e7058a218c2978191196a1bdc68c8d211aa2083c304828305e6271265ac52f08ca3542431c09105c60382380c1690206078c38047b78c3e404a380c4af07420b9c16e8d93029e400c3728cbf1ab61c5c6c041a5864a1a0c33e81870996376c266818d0322366c18c81a50dbb0b9c12c41a59b360dbc19285950a5e05a436e8de5034a0b7479246dd86320c6c1b785950a5e11cc340808d0c3e35721d5c41109420eac03541a59ad635b46ab8cb71ae635a46ec81a48b2b0dc41ce4105864a1a0c33e8187099614bc6ed84cd00c211cc34081050b2a359c6b082dd073603841b788628b2b19f43418187099a0184265847306da) (q (ReplayFast.packedGroup 6 0x433c2c485f70cfe19e487d83a10f8a1f1a87dc31b06f2044426887c68f8b12440ae87c4a19f0c6c14590fb06f20e84867838b0b8242b41c3895b12ce449c4b44127824e048c44e50cfa11a444c08781090f8a433a893c52705a543ee13e819f210643ec889511ba236447615a845ea2372aec22483b92236162415b845ea2370a3c55d8449002e090c55d8449003e0b0c049828b015a038288bc3871291434686890ad070e259c26e8958a22b257c0938de2a227423482a8a7ca2231564885c5dd225944265528aad220f137455051038326415427888c0a1fb005c12150fba0f60e1c856895b12d2257c3dd8708a05b40b435750f98f2e0e8a87bca7b14fe0e8c3ddc5590f761e7255dce5f157543d653b837f164d43ce09c8206a0df0e840c6834ea0bb18a46284abba0de2aea309c55d0c62184a55dcabb129a2aec82e4c078b7e16dc2f982409803300460350b98be616da55dc5190d0605241bc8abb21721b1c846838712ce135c4ac50b984fa43cc1c38963084a25741c5896912ca256485c87bd0c1d43ce362908d21c30e1c4b384e912b92aee28c868306f20e2c0a4827d084a438486886c715062a24542860f0c561e543fd86bf0d121a4c55d50f18ff642e2875c79521cb1fec35f50e182921b24868d08d219f29f4866c4d314f1432e11d8588a19317dc20e50c58fca430285dc0ad08bd42d631683aea15f29f4856c38712b9350602a8d40a157048c09388a0a0df41bc22f50a58fda15ea84fc4e709d22ffa84ec6890555025e27484d3012d426e3448fe6a12f0b641845095929a4172849c1f111ad21b6749886ca11b29dc40cc38712ad20264048818a117139c2698a8ea10b086c170829ea107042c0a34be789ce13a42698be6a103139c26988e6a0ff137447b506f885e10cc05980ad20dd253e1bf8387129d41be8378093129a0a2c0708809870e20224a6c38706fe253283dc38712c541de172864ca0df41bc0da905ca0ab41547d2854d1d4141d63448a658d1e2992837c093103200b4147905ca0c713a42698abaa0c317744c9505f89ce13a454a505d927e0e0c5335055894237e4829c54d1b9904c602081309a5f170c6974daf8b8a36ba2ccc6910b31347e2e88d1e9e33023478c4f8f81f6081a76ac0571da9359e3158d66818707ac061439b85ba0e6a6e2c1031b891436241850c85030b44140421d843a3e3a822c5c31a6d372e0228dca888f185c22343fb85c20fea7fecffd207602ea14ec44507fe00ac1db871d053940ee00a801720570a6c06f83fea047157430850158366146a808c1b320171464341837c9ffb034c06a829b00560ffa7fcc4771fef0b940704ff186fe20da7f7c3851029221604588851fa622427f4c67d06ed3f963f286ae9fb306cc78a4fd5842609627e8c3130695334e1178cd28fa71e142bd47898f121f4a7dcc5c9045a34da7d8c2db04bd3e4e3d48734826312840984f91804e004c1214f8f866209727c3c21304b93e0620087b89eeb1a042dd4f678d060d3a7adc049215d0f961d383e49eb30dfc45c4f53809e051a7a8cb270706255a7a6c3cb034d3ce634b868d0d2632b20bbc17719ca05dc0b98cfe9e5f03ec2a94c05980230143148c0a980318b43158c009e4f1a942b085b49e4b03e41844f2186fa0acc80c4f1f8afe37ae6908658823304646f54f1980b603c46bd41f581e207d278ac4870a313c4e2b6802c9e23169c70544438436110a77bc1190a2a3f7277ac46f0a261512325c56f086a1872324c64901be192a778c29305793bbe31686bf0ff21d7c3d0832b0ce6166a697c5571a6e18b46974ee385b6096a770d0f303593a7e26c84df09ca31026d7c68b0aae36bc3574e7d9cfa1aba127c72d049d150627f854083e7077c0778dd0839308f42c4403980720724073c0e703e53a4e74f840d1d253b6e33d868306a53a7e74f806108223e7a76ac089041e1b3a443c6a706a5025e04b88869d9b19fc2554ec18ac2160a2ccc62d0b313af6030805d0cfe19e42684ea79ed210346984e9f80c2016c6a14e99881a3da2749c06100b6350c02d8e8d880e34fa169c2d321813a2e0b981df03ed3a160d98e1c9d0309947674e7d8dae1f82002c77d0ef6400c37b8005029d34a633f86790999346e6948d1a9ceb19843274e738c0a180c2dec5610b1116e62de86790b7139be00383e89cd31a2435e4e65886e187272fc0b508bd0efe0f183be9cbb155c2bc4e5980c2016c20d484d9cb2213272ac0dd00c201742a38e550a89213602e8e4500c2213425b8fb2909b017403084c91099396606e806100ba151c2a2869f1cab12342664dc982e633920bbcdc902e205dc6dc4dc99b9205b47064e519ca23c7c789858f1e4139467288fb90b223eea728c5930b2e3f32694c2631a5139360d981d49c8709b475a4e398ac216ea719c6190c3616d217ec1e105f938b633f86830449388608b810d03a9387618983789c2f0e9c20383e080f70114078807a9c2b005c00f8025005638467eb84a89c1711d41eb4e078c8a15a42da4df581aa034c3284deb8a223f726f2d04304b137861dc86849bb705fc0b04dd98a26133a6eac42f03cd372e078807c9b77013c2c44db583ae076c0858fdc8c2b11c430a83b907fd36ce3ca879c9b5f1f8c3d485789b3712146c9c6a70d093606023807e9ae719cc1914d718ab2) (ReplayFast.packedGroup 6 0x318a0e4c02b002e072214ec55d0c62182a110d02b20763ff42218093053a06cc13f81d701be10e4800851903b240a4110867b028a376c8375183870a289a49dc385127544fe1c28a32a22b064c884c38722070e24503502b804e00a481541c987720722497c5dd125d43ce02680b8a1c308bc4e44fe99abe25ee26383a11fd110b63468b968327064c362897b085a4232868c0930bee160c2c583b9047600b24bdc19312f61b2421690e0a19315842f48582a18f15842f4858492f71b244bd505f845e34da805c5c50d5d3c3e117892c9ab31a8c2da4aed862636f2437c5dd125520261d8846d07fd1f163418378885b06cc28c900b092a0edc14783ff0d92035480080af03b243cc0eb4193885a404404bc19310de0e2c40486c9085a1b1404b8aed0f8a43844368b7b16f22e1c5c2830105d6149c33485c105a52bb636486c51ab20c4c29783a106022bb26acc6c506fa06e4014844908e2117c3648f0f15db19a42fb87c68f8b404c01487c508922a5606f83a08327423443788090d9210b43628097202635641be86830cfa1a04189831b219614bc1d0814701a60c0410282bf0cd217dc6e584c702ce064a204caed15c2102454a4d5990de2024364842d0d8a025c8c183cf0372461484183710052044422480df08e20e8422f86c91ab23c3e33390c70b15356615e86690bee16046e5868520be0ce48818ad090df10b404b837706f60c6c0dc419386b2064c8849055227d21b60dc8f0e90131b24216809710120dec1be831906260e8406f8301089243f415e48098d8a10b404b9013037200a418d844906ee037c1d087c521a10b1e0dc837c812f10b40498433085e402c0da82c70d92202402d8061219221bc04b886c90df3a4c4374097812610cc217900b036a20243628096901318e48c7823905790b1e8468809012610b4217900b0d9246440da85150d8a10cc31c8d59231e0af410b82271ea60ddc1cc82eb06b219a47ff85c10d0e45441c39115058e259a8c8d08d0d8a25ee4bd8a7ca31f18e4016918d81660afa6acc6391ab20382416d1731059462e0498c96a31304dc0164add8c622b728c3c5310a09424e06e8bf7192f3f5c2524c79828212aa633c22f13693026849895e97ef02cc22f48ed9812319c5fb84f711d930266048c9709b631e28c2c20503720354014844898bf14a462f5183802606e28bfd17f14e546063df87851ae145fe1bf8b2298cf13cc2708c6690e33a4c43848439d26210a739ce730b1545f635586caa2f70dfc59a51798052005c0a2517786fe2cb28bac37f166d45ce1bf8b38a2e30dfc595516f89d22eaa8b6c30f064545ae0fd855281bb007c06e51698cfe16d28b3c4e9173110b672f842c95b3067c1d147bb95b22bb43dd8ad081bb03742245165877211228afd11d0a4e45663cf87fd0d7910b62169094a0f71a8c2634e7d8aba1a2c73e4abb89da2fc23d7c78f0f5d25e61dc85828447088c10a8584885b2aec13e842512f210b4846915722b20e1c83d914512b643944b084ed1a2e254a8acd15715062a2453d90e51502345c2768a72a2af2fb454351558b962aac8a6d0c50ff1451e248802ca25b056c2644bf989d213b45fc50f78cfe19e426350e58d2218c43098fe50f2a0e2c8724fe588fe157434886130f7e1f0c3d2879f061a455c1d14c03822206e2561c4e914f92ade0a584c8885b25e42168abb04fa10948a88ac115862fb41c39145156e257a5f6c38712cd2b0e8468a890c1e18ac3df87950ff62a1c34486bf07162b0a572c5d50cb12b0e53f8a7b21ee156423f819f22b12b068a38a84956f1754307868915473f943df47bb8f7644724bdc4e9150d25e62168abb202609f42128ab708e21b1c4bc897b15ca2b048b18aa3211a25ec856914d158644743ce87950c26139c6014ac389ce2fb2551caa3225a457c8aa8ac2a2c745145444ac1a02625ec363842520f62b028b0c38b22af067c1bc497b8bd615848a949798d8e09f4212915122ae42b48469145229a25e41c3897aa2bf2a4456585cd159d45762f58ec0a2b7067c1c591598f4a0c341bc512da26644b45658acf1f76184a896d1331586183c7ddc24715cf1f2c32b4ac3958644b456f4ae58bf2106256ec5311f752b065668ae515ce2aa45608add0a4e447485e8aab8d2218b435e4aa395462aac6b38aa4a29f1564669512da23a36cc30949798ab218441c387c3225a25e2629d0450cb2098c2cd4c4d989a314a55bcabb085a2ada88dc69f098d2ade3638425229e404c22483b9084a0edc55b907722a61b1c88d4ab78d8e1ac42638ab7229f453c8abca7d15122a148aacd6714f52ade83d8a7d211a134c55b51538d3a16d28a8d07b1505453e8569145228e45366b39149870e256a8a3c38712c93eee1ed8fba989b18b462644098c6210228a2c38712d1446e83d911aa28718ac3188c02a283092c197513f91822acc26c8aa4a273419c20d51378c5618c46494c4f8c5618c462751358a4e14a4616508189d64202899c62b0c622b7a88dcae515ce2b745608acd0c5a149c7e4442d957610b488d512f89ba13cc5e9512d8f3e447623f8d5ca05b29ec53b8a7d150e2a2423f8d5d0d1240b2889d08b09aa2aca867c4910d0910b6238842d01aa037488e90cea1f7135c55950cf8d8a0a3c14590130126109433486c9040a117c15b80b3005a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aca40fc4f709ba22fa204c6cb0a86037486491df081217dc2c1858b0cfe1a042b38565095640641fe8137027e023c016900101b62084415881f1052208c41286510a4e18c42148fc48813432406e91b3094a12b433f84890b060bfc3308acb1b020d7c47691d908112b2e2a18abf15662b2c5668ad315ba2a428efc96b08ad47761bc837b0122473a8edc08f01220dea8ecc4f709ba13cc47351d7819e081c38f51d5a39e00b40d7829aa3a7474c27284f917c5474e47484e1120d47467ca854d1d35473e18c831b005947360fc81db01e206528e5c567044947265828b031aae2c028e1c1d503b203cc103444786ee111c34240dd901a03728ddc62b1cd1465e2148d6681bb03744bd4a4b8aba18c469e83ae81bb40b4525919b01ba470c1c2913f232e46ea8e3c5eb0d71465e22e84a5232e12b28e1c6c52339292e06e919b2386471c8e4838509ba443c52551c9870a44fc8ddca25085246ea8e3c0dd08ad470e22b90c9227e470c81651c58a522e228e1c527070a2894518842917dd46268c484aaa32b160c8ca858aa38311ec25251bf8b823b028dec12d2181462e31685cb0cad037606e8fd988de151206ecfd901ba46dc1fe802b002e462a8ddcd67146946de25284ad08be465e0e7919695af120c2988ad70a0946d629886bca30f3ffc11e5103833e142a62fc483230d02de02580b692d7317c881896a98bf025c5418c5f1cbe025c89f51b3827612b262fd151012f1b1404b4bed8a4e317a4c3c233045e261a04bd10312d6025c5438bed1cbe025c8ce50938d4a15b43424bed812e2fb249dc5310a4e31aa04bc097220624ec1fe895b876e129249dd1032126009c015844901be24ec1478e5f10d924ee8819093012e256c49d8319151200ac224847101be404c22f91b3236e19ec33f91b5150146e62218376a36f024c25581cf205216541d086a5150146d62df91af08862a8a8d9c093084a40ec1c584ad039e40a28d7c67f0cf646ba849c097220646cc0499092a367025c88180dd1276462c862c0b108bd0a6e1be837905c60a6a49dc93b12b7440c4ad896b87fa005c01580dd2316025a4aecf0304d234c24adc95b22060e1c4ae8e5f0d9225aa2edc5db136925ae8629013084a25ec4b591b322c217c420c51b389e6467e1c28a22a2c30e1451850c58ab22ec4344919e92bb15648b0896892b71b241c3910312b6397c8c28425219225ec816919b0a4e0e145f78a3092b7256c4af896912ba149c8648961184224b43fc85d1218946c61898d9aa35f09542df440b881e102c7cf51ad8a62318a8d5cf9110d946a63408376a34f138463151a5845a268a8d1c6a30d09468611589eca33f442c4df51618d1245828b4c31307320dda8b0d10b1259440e4068096a1cb013c25550d18a4e1e6c3fc87090327458481e4097812e064c5c0503b8c620a743de83ae83271b140c94c8586261a8434241938d92064a551c3a106ed25ae34485c515460a720c9c097190a064c81d896aa18f13cc5a7503b812e42341c28e5f144d3fa68b484c69fcb0a9c6b8496ba026109422283fd01be11c401583b707722de45c38b8516f6149c5f78b7f15da0724351896a990b025c53b4bef853a1ef461047bb8f7624ea570c233045e25fa52ac3b7098d24ee881893e8f770e1c81d4613870e24ea0e4c2590b7d025e36286c9012e2eac2748bc6812f1b1436481930f76025c80981c9089211c48158ac5084a184c5d18c85175d184e2128ae109d22e641c2868914aa184c3f190c10ba2261a309c55d08fe1e6412387d70746431c3094ae194f629f488e852709d21e7c57087fd1841025e3dd91151fca2ebc0c980dd2026109404b844507fa11c40158029205643445f78c85a23a149c3cf87fd1782308631886910d792fbe6428c2117de18c41e28fa89fcb13a40c980dd2026109404b844507fa037c238802b00520edc81590d1173213b426b8bf517c6439413e8fe88f771eec0c98fe4a33b0e1451b519b870a28b27f2c4251fca0e14870ca2d09d228da816c38514553f9653f902d20c22a1a562ca8912f70e1451c47bb832644543dd80972026109422283fd01be0edc4bd8baf17722e8c88e879b0f0a2dcc8708f4c92f713a45cc84f111aa13b426b8b55171610643958fe9074217c413e8fe517511eee88a81930f76025e72f80968f77404c212844507fa037c1db897b158a2b443dd827d1fd2418a4bdc4e9157e13b426b8a91156610646af897b074217c413e8fe5159544565e784e91761431e13e90c6a1e31a7c34250c7833e42de186837c90db06e4436837a955308ac4ec498f84fa0ef24bac22f131d25ce29486bc928b0e244a249418aae1a2c85b492f861e1a6436b41938326431c4979199211924be36486c5084a431c88a894103262e04497827f16f62e144b5c4dd16ed24be4ba893712d625cc11985590d1224ba4a0caa912822abc5538aa5036609fc8088519154209f434183bd06f21e541c590f0930708bc4c15199836614648cbc67f0d0640642c451958d0240628c9c48d1abd464628a8684a18f431c0c986c5231f28dc1c28a86a18f431c88a8193207609fc1c284d7145146161c28a2ea18f1b24561506f8d460fd4263503b870a24d2229c4531ac215f2805c68b201524be4978fe69bc30edc6f0502b8bd2431c2dc86691e4e412a7fec4d709d2) (ReplayFast.packedGroup 6 0x18ac2ec86bd102f426466d422184420e148d2422192ea28520bfc5950f7a1b0a06ec0dd24360e1440b40dd81ba05fc562902d044222ec1c291f6844328948cb8a3281bb03748c286c5044240a2157d13f1425088656280dd0d8a088434f817f055e40cc8168a611466281c91f8a270c5611fc5678d3d0d7217cc11f8ae10c923b4a69ec55906aa2b8450b8cdb0d2a0c3c82b4acf8bb225fa530c8bb0a4e18ac1c28a61054a1f2469e8fdb062647fc52e4a618bb2264a157c221055e22ac88784eb144d0abe45d817f04422b145308527055e15643158acf070a29741898d3d054a17641c28992959f11fc24c85270d2a47fc3fb87990fae1edc186819f159d22ee1c28a82855f443c8db42a58ab2196415282af214a1652110c221033e1b140bf8ac5117640a69218a84917722ec85b8a29145640a451950b7917629841c28a79150640a634990df0c564562530c38514f50886916822102fe40a40bf8221158a298436290eb07160de418688bb070a285c5148a35145628cc34a90b6a1d705fc1108ac514c21b14921913f1176156431586c30fee1fe4123859504fa0df41868385142e28a4515869509061e92530ca6120530c4c35091b32421298641586c520520e2c1bc830d14c229ec5418a5d150a29e485bc55923fe120c380502990561b148148a8294c31a4c34a8a60a053156453d8a5d150a29e434a90350c56120c3fb82470fae42dc2ca4ad78a4e14a448248bb8a4e4712110c22123860c6c34184a5218a0512221d0eb0b29088611088bb070a110a2cac5590c19110e51484db144508860bf829b08ae00ac00a90130892035489c417f83661654110869f0f0209fc246853f0a3a13ec40483ff06260c6c00b902923d6443c06981450176075c0bf84cc844306cc866867b0d06121c24a829b06fa2b5c00a844323d608842a3920501aa0d5405d834f1bb6075a27dc4fb053508860d982210a3543360d9871d1cab2b2c28e4ad783662b3a2cac1b315ae49142ca869f0f0209fc2468e550a3a10cc8e784fb23a9165656b91b30b2a0e148c184d3145116560d98ad72366466418986a10536165424690cd14ed46660d98ad7248a466434f878104fe123472a851d240a10cc8e75245827202c40ec519983664914341920495af06cc8eb9199094a147438e9245159e10cc34f868123862b5c025845ea333121c8cc52458366147438e842f0a8d490e1c28a34a47f48fc51352419a42197a91fc4e7144548f607b81daa477157434c86292473092c2cd52378306061c0ea4acf959e0a6a91ac015004e0512919c4711bc21122918c3a3245f36cc305522d81ba461265fc1b3197d48ae214844ea30b461453f5229a33e29ca913c0f7010140b68168a7aa44b44fc541521185360df40139210a4471e5c3d35221807e452a908c02b092e1b32907c7af0afd480e26584cd08e615123f3c7e70f3947860ea81d7009605125e9c2e91bc9037606e91e09027483c5e984df11c9037640980dd14f946569088be309b223a25f3c0d50a8d037606e81b310262f9c8ca85f92405487e27a8bdca43b10946ab51e7891e0fb41dd40dd81ba204c54140dd81ba204c53d484d85ea26f2412c6590f9648343e440dd81ba204c53e40dd81ba204c90e90c517ce17e48ca8583011e20948f3882b109948765f3881323ee486e3628a84a43311bc2225217891e1a1290ac62b23792b662128ad8a427109422b520d848e3f6c52540dd90260374906521189aa13bc483520f89b613d447b520d94fa29dc901c4e714e546660d992029027466440981b32329204e8cc919b17ce0e144bd913f1456204c51284291ace205e3628a349027204c40b90c523ce160a905c3550d71482619a8376a333466c5f385c10bea17ac1c2897b227e28d4518862b0d22407c2908527233228aa903c4291aad48161be88a906f12b3e00a8027159d480e34184950536005456752018c52325269ec7cb0f92091c7ed86bd0d8619ac69e51ff8c561a5435e5029874240a28fec46f07fd2f9e5f38a8717ce03748fdca7d23f313a453b51f79512465c53a51ed8d4647b28facd5905d209628f9c3f5084147c61fa8d58a16f09f485b51ef8396066a8f6c3f50b7546760cf81d297cf2f9c8ce51eb83aa076407980ba910f056c44351e988fe3f8a8f2c62b0cad36762b08d9c97cf2f9c8f247b788fe1eda8f3c5670aca47528f2c0dd23052fee5fd88eea3c713a427684f111d105960b286aea3c303748dbd18314ed2fee27584ef17f544be62184f317bd431e62184f71205406617a91bc9f8b0c641bb4eef8d2a3bba75ec62b0ec520960d781b3011e159c2b29001104a47525f3c4e923352b768638b7a95af1a1472a91ce959f05148e14acd8ba22a02477c91d11de139c4804acb88de151a54ec09308b50066047801923b92a3e54e8be7225e2a3a563d1cf06ed2a765658ac715392b2e6178c4109c22f52563c4d709da2f8a558c08f00460a6a54ecbfb09aa31aa547cc3509b62f7245fc6890d1e1a2c58d482382c20d22204c55d0c52183206ec80d081246dc8d9910f0d8a037441184a50cfe22ec2fc8582917722fc45d84df151d22fe27a84db117d23b62148fbc905720a45638523157920a62948527156110268878408904b151475e4823957e2acc54e8acd15a62b3c410c42915ad207e40f88c109ca)) (q (ReplayFast.packedGroup 6 0x8e400d85630c4611c404980db0c7e0b7c00f843f005a1b2c0d884950bf21ac428c8f110d0a151c08984cc803f35542b1862301a210042a28029076e007c2b186231aaa133c06886cb0bf20c7435b8d5f094a138c4148f770a4e14a489a8c1919f22f82414cb5517322ea45c5853107b63daa271c4e316c2139c5c344e386fe2d1218ec6b71abe129418e84e310523dda271caa522262a4218ecad3152e139c557401f84720c7434286b10d95006e2b185830ac6188c23886c909b20344271823b0472006c3278d170126007c21f88430c6a00b407081b10152075a00fc0930802007c35ec63501c202a46da46a9892a146200dc5630c4611c436484d901a2138c00d823b04721b1c06d80d30c8e0ba417586030d7a1aa2411ca7b0a6229e23fec35f10451d3e3458c768d7b024c21f802d0362125428c85390aa2452c0ea841b0266419a354c4cf080200a41db8fdd094a1aa41a4835f03f60754386841a8d531aa40ad89831abd1aa62a4916b02c1138e05a8d55086e0b7c18481fd1b69136616082bd0152067616f83088037034436385630c4608e411d801b0b0505de1bf89b080c309ac13a8d1480bf29741c68a6680371b2423880930ac605dc21f801b0cf61254016805f00c2036c749864f0bda21c4439883310760e347ef401b887e11c40498563033a191c2d28685063a388400d8634833b1b2423880930c9e036c01681b10a3214e42a886a91c421a120bbc5c1044e1b2423886270ac6133c2008029076e0c7434286870b4a193c30180d31fba106c83381fb0aa60754290811d02ee06741bf8323061e2bba0cec74f0eb23f6c3f586bd0d5e2f3a0bbca8718762a22068c5630526187c06881b306f60bac78b40d18ac60a4c30f85830cc2138c2b182930c3e188c23880d108020edc2c19265002e133c3138b150d9619f48ae85f90d6e193c7f58eaf094a034c15f837b00fa15140cf81cd039e131c0ce8d470ffa136404f817711ce241c27388f689b3067426c47fd833a05dc488905511f1138e2b182930c3e188c23880d108020edc2c192650b12089c00f84e30126109431386c70cc22c54186890505720b7c184863503b6075c08e819f17463cbc2908bcf0a121e6c3cf87530ffa0c8c35e869514c5241606884e30ac60a4c311861f08e210041db858324ca1b1c58a867d003e133c0498425057e02a431389eb06f6067c5d18bcf013e2c1c34a8b95098e148435e90bd0a1103462b182930c46024c30f80b52196355421a82c105be199411c830901a203ec01681af03ad138e2b182930c3e188c2388093084a189c200801f076e16242c182270b82499427186c9162a0c3448282b905be3fac18486350bda076c0eb811d033e1294797852118762aec284879b0ea61f941918a650d5d30ee8a68e6895772aec61d49058526158c30f862308e210041db858324ca138c35583590052007c2678093084a0afc05484a512092c562978376920b170448289eb06f6067c0e680e10c8e22fc35787e30f32154c290850893d70bac6bd86350aa5241636485c1120a191c07049058c4e22fc75786af06ee0dec3f0830d0cfa07340e78fdb0eb624140cb814b1a8e131c2908e69162a27ac8a08c86920b49844825265803e0a4c1898dbd06ee0e6475781a50cc602a415f44e38ac60a4c30f85830cc245f226cc4e309b213bc26a890e89c730dc48184e317bd29065208b84985b499426b926509e22342482cc2d09ae13c448244d997d2136447852678c56407a51ec0dd0d9228f2812c531226d2ba65748914947b48948128a3d0ab228e45038689221625fa932cb7709ca233a616c8f909ca30b2520cb9509b2237a51ecac5054a0e14542498d8bba263251dca3b09da135c51e4a3b9482138451d5263969e13845bb525b901a496a930c7110999497e90c8096a4bb1a243468c7aa4b71294256848908be115c0e88ffb0aa5184613e8610a4b306cc28e52578cf6129285bd0b71fc518462128610a4ab1564305525385ba0e82928c6c901b92ba65748594a49f1a942db524d8bba271a5e8c3cb17a1260e2a891e0846708cc4c1524b8a7209fa573c7a915cd4096558918e96271a4c34a8b12803b0e6400e4ab18d8e037204fc6930a62120c04f86bc853703542a4401d956203740d9829b204a0074070842f0a7640525e8c3c917a1492623f8483186936ce6d98fe29863137461852478d061292922c62b0bae407a921c6a30d0a3c4e2b58f12a47f135c636522d83660de2453c4f1114d486e2988192a3ef139448f40dd81ba284a89bc5d5229a46ea06ec0dd09ba47dc89b8385221e28a2908c38512fd0a9631582a4a40311fc0c9c7e30fc21e647ed81930a0d47de06e84f723ee47e481988b8a3f3137453c51f7a3f203728f5c4dd09d229028eac1b32409471621490d0a13317c484c51b9861e1a543d251a587ea10628ccc48f0ad6468a8c0c48f1b790aa629387b7217a40d2152c5d5054a1f2c3d4824719b60aa42ca513fa306282289cd1810b2927be2e285dd13dd44de50991b709d2037606e918ea1d713c426b8906a16f488c0d350a591f630bc2718bd48d6b1ad43d34cf594a60e1456447c999ea1f2284cc3f50b7134f618991b91fa12b3e34984830a62027c3604a618162076a509d19b14f9037606e919b1425285689b92011931284e06e8a7c92eb) (q (ReplayFast.packedGroup 6 0x18ac80c530f85ba0382986d1dd051e2b1a8eec02d036a4772985c56300520a4c18d85250f720df423881b508014c2604880930f714c1e1498ef1260b0b0407a80b8a607159c11c8588a3430f2c6b8509f88e23aba6b0c3f109992b2688285b694a703fc0a8499993322b241168a0c930f261c8d08a5288ab11546b0857ea0af415c2bc4c8f980648125f9cc49213e323a5edc4ed17b52f5e5f9909f17ad2f6e2798c3c92332f5c2ea8bda91ff30fc27b88fe922313a42788918920b2444482891ea6030fe42644817902e245297fc5690c3d48e634c923882cb157431485cb02c94bf605482c2a5370bbc94d450f876e143c22452fb905200b297cc34f022a366c0b052f58d0a16fc82192f4a5ef0a3c1be52f585ce0cfc12c4c41988200b2979d2410afd3afe21b90149a3712348524d119d7e346c6884ebf9d7e09a41328ec69d7f3afc1378efaa5e328e451890b514694bbe1098304a5db149c73440bb808a02ea35ac47f0ab20f2c2bc84290d694bae315860ca32346441be526988ee1d32851c56924d11d2e851874b05f14ba62e1862d0d22407a973c63b05592aee33d8aba9e7b2f0c598838d16011b7610983450db93bce7798ed11e7a098c7824ef3a5ce09c41338ef2a5cf3b0c1358ebaa5cb0f1c2bc47658c9a1d943274105820a197a8c3c049230d1d36175864c8e431c843a64dc982fa3722971c25f04b64b8619e9042a5bf009c0a0403b806200ec688414f8206053a96ecfff06094b6e27f81b89c0b078470252d98112021c6b5424f859e093a869c1df21a6053296bc0490b06090a96ac5610bd61612170c21b05c20962969cfd50092034c83352d181f20b6c18452cf808e051264ec0f7040d31166458c4509d23272966c46d0762452a665c27319954b2e5d888e103e225a276ac2df22023faa127ced5049d4b2621b851ca58f04240b142e985d2097a962c15b03354b0e34f86b894af19fc28c851d077247f2380c7010d812926341867d099522b696188b309d222b245aca4914ae13ac45a52c389ee13c452152c18c562b9c66d4d218cae34842bc52bf8d4a4af62b485b6a5771e4c3fd52b9887e145a8c5c49109991f7686083698fd21b6c8c5421186d208443ee90d8a53715643ba8795253615ea7ddcfbb0c15017602e91dd022200b27b6c5970b223db295bc7a90f1615fc19084a28db31a5436c9034a56b08748a5922100560cf412e511383d612d488952b388ce385a958c463075a0f82957c10103ba06a21d5c03307554ab630c9076a557158c30f52a98d560d7a953c5690a491f160d987c4a54b109430e52a38a4e4802950c5d515ca041608286aea53f0c4c201529d8f52091c69b929b8b2a089c13e82bc98a7155c3fb87f90ff61ea43d086db18a53b367668588a533149414991a8a033178c80c52978cca0b0a94ac5b317a934be3488d2e82d705ac94a4ddb8212376a83cc05520f1001602a8004a52b077c88943bf810e0efa949c049206d4a463d4857ea51f0a2c1bd528d8a4e40d2945c61f07f616fa944c08f01261472943c15d069d310661c8c40a4e3056c39586830f810066047809101ae3c5c00c40f1a39e00b409981af092249c205dc0f101754a16340867906994a0e23f84a2a5031a942dd527f890e122c7ee527d99c604ec8eb4c818ace08e42c2422384460a7a5fdc1db03ae042c006493b92762fec6404d238f02348a93dcefd04ca34b293cc6a724ef056c2665275805a06bc8ee5273891e0eea938c1590235485e1898adca2531a9c90b4f39826644a23a7cf390e9d49be36487c6a4c7498c26b84ed16a149b629c81488f8f2a4425284850f8d49ae03e8194967b0dfc59e52698c76187a867c6a3219d4996047809106f9487e09c8050a41730e46c951d986fe2ca28e9c5650b051aa60d886a89b2712346c95195a27a146a8c4c2d905be187a8bac6810b0545ce088871086cf009c1b3514d8f2e1c228a0c3fd226b15942c450a78702429a897c54d0d763ada889c0ff029d42f6171829ea14b0edc200508b82c20d3a840c67f0b11006e2b1801a98c312b409d8c60a083056c56e87c11fbf0b9c12d4f6b85d61942749c47307ad39d625d83be9c4310cc22b4d23805a33e624a81b119f247f428e4cf98a2e14641ff81b12001321e3528c390d0926c64d889a498c347648e94115869e04543424c418d4e433a61cc3151871006e00d861e98730c5c01649b1871a26c25eac2e904b523a647488e509ee2f52474c4f109d223a260ccb37071a2c1a5fdc52918c1245e89a891691df2fec477921f188129066168a40981f34cc79e82691e092d163538491062e1a1258ad08b1542136c5464b139fae46220bbc1771325298e7ee81d893d7298c4f5912e95bb1a9c8204ad7816a116a1a4c15b06912aee341834a952329945af8b8509ce2eba532cadd09da13a45aa4a63981e31742738c9a93d713b42748bfc930746548524917985e14c461c491195ae24442988906902742044094905922e23e6291890e91ef45d454348e783f61b2a439cb27071a2bda438cba30a4e2eba41dd173151120ce3af87f890530434087868489c71a2458944d981aa081a18ec1f901c101860308ef304da348a06dc6a12415006e2b1801b0b05007e2e78bc28037006c15e866309b1006e00d801f22ba4324365401f8ac6188c2388e750476) (ReplayFast.packedGroup 6 0x7da3e0c6a720da1f02034c0e500d14e5e08d8f12a72b0c2415d53939fb60eba6d9c6811b654e4619984cca71f2dfc3188b80a71b0e1c4aa538b82b234a29c4c35f1b654e1e33e84cc9c1b38345dd49518226059a4a1c95114d60e0c4a14951870e0dfc4a8469b89c61a6c59053858a622ec2644c93b19114e0e09a813d005916662e185988b8f17342e3532b88ce4caa6e8c1731ba125ce349897297e3009c5f850e185424382501c08d14054b660c28c9ca55b11c4956511382de444a959c4b325654abe0df92ae8e9f1aac3a752938396326a849c08525b139d602d929299f3119c73a4115862e045252ac3b114a9301e34e8c0697e3004c67c474f8d121d3a5f5c3152125025e303809697c32f845f8852917d53fde30e862308ea3fda81bc04f206d053e0f1814ea703144c7fd4f678cf63d9a9bfc64107e640aa746d37f081a3a329bfcf9f0822350a4fac6790d0227d29bec13f026e3c4a9bdc2e704bd4de670d82c2a31b0dd48c691cea6ef18b43e453758dda0dda9b9c2550449314e3168c5315554dc60fd81d4a6df300c1bc412d825a1aba7f4c6a307ea3fa25fdcbfb058532be2ab9238995317cc7f94ca5994a32a43188cae994b18ac3168ca4a6db32b4659862919611d2e18981b681d3098c15880e90e954dae35184cca5e306440404deb85ea37aa95dc69f1a361a1214fc5690ada0a7a93bc5630fb649ba2ccc55715564aec2cc4ae78c562b9c6b852718c461874690c2e50c9d1f263e48656930718b469048139026260a91dc3671ea544862e7923aa03b0a5c1124db3869a0d3c1738d4a849f083c127460b885236cc30548b5a03a289c890854b1169448689085f3144544862698a29146213ac89088aaa27f123439d51218b82194c51185f9145e25fc2ab912114721a443168c5325e22aac1c5852124e2195c50b87cd0f4248e2890c355142e281c125822f1a5e28e2877c3d509994076273913e99df15543358cef0c3d386e877823e969701b431146c38f9e1b0a575caeb06fe2d2a6ecc6c3203a34aa3a6c2eb03ae0e7c0d990b30e9a1b2470d474d85d6075c1cf81b30a5e11dc2a481db06e60c4c3a685691b36188c22f86a7214a3764200927722f11d3617581d7073e06cc85984770d921d32546c5a905d10a1e6b68d5f02ba0a1a49ad1211269090601f824095172a2c1e58a8ca6d318ac2ca5367899e106a9b2c38d16c10eae08083aaa6c7075c02581d4a6c3013c02681d8a0a3014c13482c920a13f3e1078fcf05014d7e29e8552858f0a4c98580d1058d4d768928f6b06ed3ab6756844d1aed326e08581b893eb00fc17f45d39276326a2e3c5c70ba627d29adc5d50ec53ee61b9811880ff012403f4deb8bb218b46f58fb8a6b30a4c160535787720ff26b9c7a90ea235cc2bd4e33a5ce428c2678e32a1d71a8435c50d78c764a9a66cc5e319b2435c13c4e538c7e394a83fc3cb0af1161e2b085ed0b0d3e4e3448ba49d3f3e4c66d4db9891e0fdc2664199809e01240cc4ce587ea38e2617c1ff0aa5244601480170281243674f890d09e213dc61748ff922223fa48ec09308de0382486ce9f18d63a7c2758c349203149c63448fb91f6247448084d3121933466688db902f63392668c17502de334247dd07f21d623ea83fc4e920fd4d5633d8683069937265ea861e87b70f6c2cf4d218b86155c6904cff9b9233fa9a9c6272555486e241921aa6a310fc30e534f865a12d481a4ad98cf219f4149934715b20df29a6c42515ad4d2e2ee89e2a6934bfc15e86271a554d1e1498622a68b0ce41d05343886e188a9a0c6810cf20d2a99ac0ef26694cfe324864f08e2188a99ec43105594cee1598306a673034c12c533789ba13a45bb504385c2412c160419d8cc606726a5d04304b534ce03e8d4b1a654cd616686f6a00b158c2c4415582aa4014958533382324bd2002c00507c14cc6387877f07cd4cbe02482430ac24b5a996d00502a54cae25d83e6a65311d48a55327882e16ac6a583d6a64b016c07c80e0a64711dc326450f88de143a95ec5132025478e1b090d88b4316942d048ef8152076a474c8ef11d2478c27c84f311f544565d384e916f9438675c838114cd383657f838d165d33fe67f81751c19306660c8bcea0f32bf41c68b2c9da344545c34db182ea05ec0be8db0916b438451348ad915a22d23e0cc390f813aee241922e9d730e141bf8a18918f3d644634e7f88ea4a542d9802b229537460ef84b702a534ce00b83d69a2b022483c40b9802a02e263ac04b028d26ce4ce837f1365279e63a85dd13cd342e1af87c09a1318ec95e400b9ba2001400583e0981f303c7688f0504ca34ca607cc0f04da099c6854c0f9d7609cc68a406180c2303a67ecd09114533ee67e8e7f04da33ea67ec27304ce33f2688c2271de134264df81f11259341e2a2919501c106de08b81b6907334446838eb9107234446838eb91a11344e4c98ae11381341e688827104e6099c689483984d6341a00cd31f004a004400c8838a643035c7849312a63f0dfc40e51a3890a468a98ec0d7019e02340488309057d48be214922f0a09465606c8093011e465283cc2d120f14c6e674823ca63319f434085b4a62f3ac43104eb984da09d41398eb89eeb19f47ba531581b2024c04786c723293c26048808f1e114c4e1d091daa623024c0488622a033)))) (q (q (ReplayFast.packedGroup 6 0x15423484b71cae4cd475042ed8a8e3dda0aac18f02964a141a88325080a016c1dd802d01fa042c0f282ed0a8e0e547d981551f790e960a885af031e07dc0a5821327b23e1c7ef83e2868f0e0c420433d8efe4aca10ecfb707ca3ea20a8c21315be3e1c024825b01a6419c121857502d20c947ef81f7080a054419e84b708d208741d38e570ef21df439e900327be054c0f48de6843b2b7c024821304860ea42fb85f90b8205441a38bd50dda4aac0318ca50e9e084c7ef8227043a3d8a19ec347074a0cf46998f9e874b05441a38adf1f0e0124109825b01a6419c1218169064a07dc0a58063074a1c641d485c11a6617e42fb821317aa1bb47c38243255632943a7825b01a63f7c1138249043a065c62081fb1cc628043a58376843b1bb4124821d0d5e1fa439b8cd90fd60ddc26243a9868e0cf21d2c34704262b7c5ea86ed0092096c12192ab01be0e9419ecadf1f0e084c12d80df1fbe07dc0a583e30832087419e9220874b1c1c39e8575080a34cc6f884a100824f7c1e983a50752112c1ff8fae82a3084c56f8bd51f0e012412d80d320ce090c2ba8169064a3f7c0fb840502a234cc7db84b70d5a0f447d446ad94a6054c0f48de887a30e9c383873d27be37f20a8c34704262b7c5ea86ed1f0e012412d80d320ce090c955857502d2037c06b83251fbe3b8c0fb814b080a016c9e380db07c6446410e92d70cfe1b9c25492b501fa046c0a88ddf1e963d3c25084b7167e0dfc550415182a237cc7d08eab094203bc3568b8482a312dc0a887070e1e1cf43bf92b107a23a940778b950d5b4cdc86943d1874e4acc9ef8df71bfe144c8b2434784262b7c5ea86ed1f0e012412d80d320ce090c955857502d2035c1928fdf1dc607dc0a58405044e0924031805b095e08f467c82fb278e036c1f192d727320d1c88c939d1fea03f495e81510e0e1cf43568fa91bfa3f0402084a107520f42356cca50d5a3d5c75a8fbf1f2e3ccc07784651a291ab635684c50ba2172c4ff4cf98d4e133469486831219336613c89fe9883065c473820496930e3459a4b47874e0162486d129188123ee48688fa95d7021c67c4adf8426012483593d8872b12dc25a8fb285fb12d425b8f8a83ef084c2d781f705fa4cbc109804900b63e1c12d81570486035c37392d685fb07dc2d78213072a3e1c7ef82fd031e0f8a17ec1f70b5e0e547c380db04262f5477182fd0092089c12480630486364496b867f09522b7c5a48b471c462bac6db4b499c7a2bac6e04b478caa2efc9eb8bca95d72bac2508b7e95d71c8c5758bcb0c522f1a391c723138d2bae3458cd909422e0a56fce3f1c92370c2508b7f27522e12500cca50e9e13143f58aeb0c622d223f5ccd90e4718b43148a00898b131466c89b2898b2d1c1bf8ade87c74a1496b439583ee4f6202cc05908d20f8a1a3c2131dc62f5433442fd83ee084c20c92950cd24cbc37442f9a70612a20fbc1f70426012412185f90bee152c36541f784264f7412d80df01ae3e1c2d785c10092016c12185f90b0217dc0fb84c5068e0d0c0ad93db0a92154c5d68ba9175e1f745d841f78b5e4f747c380490426090c2fc825b058a0c947ef8ee30b8205a4113824900c64f8411e82a11c4e38d407781e105f207dc13c87230e721dac3f582fd072a0dfc8608a86a7c338bc88c8e12a7bf128402083d0a7bb01249e05085a10a0afa9edc685092b12549ed514799c2123c8a353db892600b29ecc213265d4e5e33f9396a783084c83552d3899212342a245af8092419c069842b04264b4c2d485af25ad4b4e9698d3327b14b4e969804920ce034c21582132782090a9ecc04920ce034c21582130b624b5a9e3c2131fbe1bb49e353d78ba2271a9eac4d709d2278a793c2131e4e090a176c2ed0aa54f4e5c984d717054f464dc84d7137549365db924d17954cc623493309a2b07a468a53cf83024f360848160a797012412153c983120cec96953c78426012402d91db158e474c12153c58bf236429cdd39b24e105963458164a71b4d1c23885249c9701341214d1185de3442707d38d14e90a0e10782cf050538166a786551a4d380e2b882910c3d07960f281e303be07a472541e59c0607740f28e0e9c07381470153c385260afa9e0c5ed1e4d4c9e0da8ff9892a046a699c417264e16ac0158d3301a6096a569c0911ff106de1b881b695672b4c2988ab2a35b46b464853bf8a4e148c5f446d392d61b4a749ce931fe94ce62a68eb4a5f74ce403e4f7f80b6011c97d4f6d891a132a782cf7f1eda3c12557cabd09ae2aba651ccad1966170c65153bd873a473c902536d9b3a096a523c3071e7522d652188b5148d3296652936ca77717dc9cc53b985264aaa718c4b3096a38c29dbc67d0d0216da9dac43705594ece2458140a103420425253b1852215c411253af8d22149c36053ad830e080a0a3c15b032e051c0138491021a338482053ab81ee448a9d4c5d113714e9e1ac8196a74b11c420053a3823a1da2661c17319854e8612d86ed05b60aea9ccd3990b053c461d887f11e224bfa9cfc28d0c414e76340867f258b057408d506d8d4e41b20a3c15b032e4b1402381468bb7176c2ee85e716ad176e2ed89c09d273a4c694539b8c8e0ab29ccc6e726ab08ec2c54729851a1ca2836c4cd0f834d541738f668e43035c61c87c085f3078407782f90e42) (ReplayFast.packedGroup 6 0x3f92286c7c516ae1bcc3a58b5716c22bcc347917f2182184c3f1879916ba2d4c53983851446370c1c589190a1a2d6a48cd0c10fd21b6c8f2450d85261ab41bd8377084a067c34185090a1a40c42908b5122e629223a5cb5716c22bcc8bf874b0c2624642ea8bf909ae492c5f2461383661a3c86087e3048e2d7453983851446370c1c5861306f6109413e8293077a2d6a6e1d0c10fc23f6c3b190b5122a189c5ac92a716b51d2e379868f21821f8c3cc8b5d16a62d3c539847f061e0e1495b87d714460f2c2bb8b4d0e9619ba6e0c5391ed92f8e5f085270a622f8a6dbc0b503ad1c3e315870e8e9704743a54da98c8a191c0704d9f95e64d9459142ad8c8a381c23682ac8eff1dfc1564d7b857e3ffc7254a3f870a28fa6bbc31b24c135be3d387730b2935060698204889b365c7b8844d1ec5348e15e8d158582341e07a830883cb07947084ad383ca2b4a67cc1e519f134160f293da892b079424a4cfb83ca4e5a486c1e512190be60f282f899b307948a34c9783ca40da643c1e5270531d60f293ba8e4307943904c4183ca4ef261cc1e51fed2ffe0f2937c97bb07948c64b4b83ca2d2a48ec1e512392f4e0f28f1297a30794921428783ca0a1a5a3c1e51ca52c4e0f28dee95bf07949874ac783ca4c3255fc1e5190d2ace0f291dc8dcf07943734a5383ca341a521c1e5192d286e0f28ac694030794691499983ca49d2078c1e501e10c760f2831c930b0794905498183ca2c4a4a2c1e518711af60f286bc91c707948e7486383ca218a0d2c1e503490e6e0f2839a8c73079431c436d83ca0db231ac1e50c6923260f28d7a81c30794070402d83ca00b2421c1e51fad21061e588e2905701b429247eb92a60e2451147c592a61f061c38a728eff057c2df477d8ce241fa3a5c0b515ae076421291028e7b15a4945471b8e2a1c0c0954719816a0b02387c6db25361962379cb5d0baa2d7a36ecb230702288a053c1e5259206d439d843706e62d2c3108d7b014e116a356c29323524d1a309c7c524b117ae34192588b5f11dc89e45a397ba2f445ff44c583ca125495c802c89771a14036c1e500d911ae0f290110e3a0a3c24a4465866a0b821f2c1e5011a325c63a43e38282050c08784a487a703ec84b43d184aa493a1dfc683270d0ea612585cf1ddd0e9667d8e831a0a0994744439586a61a0c266436b89fe100217ec2fd1c6d0d0e05a82c2859b0b34765433f8c4e1f22166c5971da50b2e3148656843b399433f873a83ef155c2e1857883cb396442141df852e0df20e0c2930e8a0dec34083130a5e14920d6c613128a283a0aac487079d0546340867d0d0616ec5e99318819717e446440c7a3d6293426b8a42817f261c4cc405b80b607140e08dcc80b7356c0df8d7680b320ac5598abe80ab2614270898080170dfc50d40078092084c003807d01a610ac0058d33265d002e003804900fa002c069842b0b524f62005c2130092001c97d807d01a610ac03f93ab1b96016c79385a3017e055402a80cf19f21a942c68169064a038c06a80cb1c263a846bb8eb7096e0e9c203808508d2002c02c83bf1d660dac727854725ea1b1c06381188197033c67c86a50b1a05a419280e301aa054406585470d8e031c0d684b71ba21c3c3bf81df08d239bc6a041df9f52101c10e41ad8b1a391c6b28e3b010a101c5a381e103ba38d49998e088197154c06584b308ce2f8c44184071a8238ea0a8c3250a9615342a380cb9c8a3f246d484b708d202146a0405580b60124109800725f601f406780d308563c9c0aa8cf901aa4eac75480550a9615342a38fb280ab0124003807d1f6e4eac754805b01a610ac03f80cf04264bec79381551c8233e40b4832501c6035402a846b08ca3ecc7d785490a26434c0818e7080ab0124003807d01a610ac10992fb1e4e055472093ab1d52077c6e58d9f010a015405f80e30de61c6c74540bf800e032405f804900fa034c215805b04264bec79385a31eb61a949d58dcb225617ac06381ad01963edc16b82cd1e81032e1098049000e4bec03e80d308561a949d5807f0dba41cc19f81e5032d031e06a80cf06264f6c342890d02a102fe024800700fe084c97d81f7017e032c0638169064a12dc0a9870f0efe385c7d440bf83ee0124003807d01a610ac03f821325f6031c2c68169064a032416684b7017e101c7a441f783ee0b3400380c91c4e0b3416b800701921b747a241f7800e03240fb8e2927923cfa0fbc2cb1c8e1b749e48f5e82ab0124003807d01a610ac2d1821325f61a9406a80cf275601fc02d834302b6090c9ed86850bd605462a48fd70aa62a3a003c04904260e9400382c520d610aa05fd33102a5002e0f584bb265a4caa003c3a50092084c83585af074a34cc0fb815502a2063c1a8840504263b8c7c38bd5064a05a47bd8f3b1ed211ac0f584bb000a054c05f870f20fa1dfc1ca40058016001c002436b83be07a474d42ed810a022c6b741e581261a141db8f7e82ab0e940a885af031e084c024815527822f547bd41ad8c3a42120aac3a50092084c83581510b5e063c7c381f702960e94699821304b641b43e080df01ae0c947ef86ed1dc605a41a884050092055417685530a9213fc28981e51e7606b47388e6d1c9e12dc23483a701de00120d6c08702061c64383870f20fa41943bf81ad072a3cb41b58f88872b)) (q (ReplayFast.packedGroup 6 0x1f6c1f8938a9e6712a44f980df0b8229bc1d08d170c820fcc703931905c20ddc71e40b981be1904703866904b202e48214f138052004c50d828b01c139be2548f3d0ba226c24f9c6c913e63bba111c2230c8619a2111c223057d30c64b5851a93e729bc61886c913e6345c45249f394de06b400c8c3118ea056425486ab13e60c6c102920502164e9a4f9c4a914de30c468b86ab06b20e747ae84a91e7a17444d889f293db05644f64c31835a29bc2548c311ab31b244994c3187ea00642e0863901c2190c6ac85b90ada0b8470b49ef9ffa30c20d6c6c9035a49444f74ccf88fe333a0d6c6c9035938265bf84f111b1325662884e9192924a618d9326835b06b42e888a79e7e24a41c2892a835b06b445349f393e613a478949ed9fea1f6a499ce090d5627b449949ef835a39bc2e888a6926727bc4994b2d81ba3d3a536c381165928868538a20835b1b240d680dd21923cca50ec669209616e2507ca1d14da0e045074f4f9d7243845034f339d72438473785dd141d38fe71f84a9136217747064ce58d460fd469485ba92ff0f2c5ba41ada19206b2437c6a319c906b643781ad0bba25fa765c457101a3cca437c385035a0e24437493d9d960af2453c8a712791fae06e87ea9c43115c710854312d53b4e643876894df3b4c5374f4b8a4245aa7a0c993070e24b279fc38912fd28761bf838514393b8e5e985b6987f1bb461f4e71809a013c0ed4df3863a076a537ca6f0bc237ca6f7c02d0dce44a25a0ce711dc529be6f985e7138d287e0ab813317f128461898a4a928f03344048dee927b28441c0838914de03744a348a7870a0dfc1c38a1f01ba24f2254c8a7168212a47384f33a02610625a0c8a71dc62d044538df31e5b17844e3498b870a262a771c9c70b96270a75bd0db0de20af2752c029002e275a61fcc3f04b539c62f185d1177d391e9ea8e70895346fc2544df3936a178c5ae4dc984ae1932453c6c9114d31962b18b44983713a426b8c1a959b1bb46e449d78032170447fc6e70b05229e76984a90032170447f89d7114e1f6c8e9867f0cf237cc25548a7914e23fc8d98acd1c8e274a566c8ff09523b4c75280190d4e056c7318c650952398c72388ff01ba39bc75c8acc9cc717046c84c6598ea00a45f88c338922480a4f9cc950ba227ca4ebceb7095123fe7238ed309521aac61988ff0fb619fc33c89d71dc612aa4ebc5c122ea4e2247fcc33114f391c452c8ff0ba2229c4eb84f71149229e27488a6986712a417c8e471da6274c7318c3293a731944e984dd13ad319627484d718ca17444f14c3389523b4c7528eb70b8245d435385830cfe30cc353918708453c9e994841c9cc717041f88418987f0b6c15e4c3380321704211807703ea001c731863910c60afa4ebcc3f0ba2275a4e9cc330ba2274a789cc510ba227825a0cd1709512cfe59f84dd1681310e8ec8a78986f310c26e8c369ddf4cdc5c584d716f53a9677785c11d4a108a777c7db0cf219fc2e08d910b16345c8ba84230832001c731918708be0ae433484751ed53b8e0848141009e3ada769c6ab24dd3b2e87982be85f317048e980190b0619fc2b382f89d6f17042c54eb580fe162a755c52319293a4e2b28e929ca703541024e47a19212a2622d027168928661899375110d12a62548c451431279649984dd13c9311625485c50bba270a4d1c9ef09ba268a4f6c4e913da3112704c5c50bba27bc27489da94332ecc2e889c0926b24d41c18389143131fe376842b057927b62e889d8926724cc4f649e593ca174463749e7a35a31fa4d1c6ab0b8a279a499c5d11915176e33f85168b6324cc1c389a28b5b121c34244a997ca176c2548e090b6200642e086691c8e16b420c4e478b82006472386691c0e4c942114e478d4a00642e082570ad616da2d8c6410c8600642e080e100ee108a2d6c25504ae0fbc1f985b1190e18e450193251d1608fc02844a98bb6170420c801917ca1a942ed8e090d56443c25486410c86391c1af83ef1cfe16b475581ef1e56394c1a74eab86264be2752c6f508bd391e2ed8e09221e12a47528e7f1c8d3a9635585db1c120d7c35280190b820d2c7e88f7507de394e6fb8e3c89531aac2ed8e09221e0d7c35285c10952394c35580190b82176c704910f06be12a412a83ef0b623a2474544a98d4a17042db93b70cfe0d3c0b0810909513a2e4218abe9d13108c02384ac9bbf377c2564e598c7615a429287ba9c132f942ed8e091cb21b2461e4e63869606241a94c3d9cc639c42ee8c31986230f2738c9d309ba275a737ceb91325398e7fe84d709d24d2a72cc0190b820fd40ad8d292502095466c8e5780ea107a729c5b50b621062724c39901c138267248e090d5623ea725d0d5150539262ed83f51c8f170420c4e3d929a38f271fc9cb0bba2eea71ec9930bba29fa71bc4a50912321c256456b8ada15aa714c67f17fe129a2b5c67f0ad60be2711c4890949385e15e8e4b057d384633f84bd0b6938263648be49c0f19041f985b89bff37fc63684f7121d37fe26e91f697cb2f942ea86ab249937de34186eb1289246e6fb8c6909ca246a6fbc4f709ba242a6f9c137192d37c60ae8cf89bdf14e48c94de9a6de0d4a6efc13f1301370e12a928097f306c47fc4be5976e178c4e04bd1870e29fa08ac11521151d2e2478bd08de70e2c67746138796) (q (ReplayFast.packedGroup 6 0x304c26e8c1093cb279455084dd1549282609d8a089c1304ec9329027190d2fb65f68e09211a135c7c54d2da0a20e1c6968a849c1338245f688c1017212b4252811d027a19fc34786af0fc61d443dd8589044e08e48b6881d148540de2418b529f7b4b3420d4e099c122fb405c81ad0d1e1abc3f185590d1e40dc7de4e0991822fb470450118ab2470436b4e09817212b43dd868f027a06b4808830f1c122034252881d204e210a828c92d12ca44844b05037861e0e1c3eb908d08fa2562813c319051e326e64d837c9f6f144c8434d2d932644845404beda04e230434780b90d5e1f8c3a88d2d1f6e07ec3558bed0ece047409c813309ae1b9c53c916d044e16227dbd1b30d1e1abc3f487930d56498c8d981fb17da04e40999037236d34b646080b923663edc34786af0fc6091c3d48d2d09ae15646b88cdb07962d947cf88a09f6f02e446091b316fa1a3c35787e30f52336c7db8a76a04f409c7774a6d94da28b281bc84b0dce31d42c18b83137217b48908b7ea04f46cc460c8c111b623042788b81221e13945c888c1a04e2304461502789e213944608af9221e2bda460c8c1204d287637a841a918313c450e88c1236d287650e902791823fe27d0c38514f1287627288c1221e228653c83851451227e45084dd113d230650e8fa1113922f645e84e911813e8650e88c7143a22e4187868f01721aac7d088cf1cde290427488d52496234c470847f218239f43f188d90fae156404088d69f43287434780b91f421b2446e86af0fd21b6c8f288e09f43235426e910f11a138261878fa0943b13dc278868f01721aac81b8a1d14ee39bc5208b7b0d5e1fa43c9911116fa02043648e0922422e0a50ed03709ee13e4272868f0172409c35787e90f2641443648a1d221e2d4250ed10f1a2e28748908b8ea0a3443c5c550278d1e02e4813503789e226e4272910f1375409e813830f221e29e2813d011221e2e32808c6af0fc615648e087d6942f285c52e4ffda22e297250ed10f14393fe6455838511713fde17a8a288c87267c1a183d30e3102062f6864280f7020403d8d812479049e093908c913b22741c388b89faf04fc09b86e69f83092c5404f0f870e3c3a570cae11a2608b45034fbd94f2135c53b4fb7845e4f42695cd2b05793ece5b1842916f13ebe4998a809f430c445334f9f844e18427c5ca791eeb0e1c4ac4c0998122e9a1d9c2ff07661292596cb2d0f753c4e0108f129d271584749450d8d561432708c6a31c2111ae686846a8d371a3434d4ab38d222aca5f8c5f70b1521be2f6886e87a315b41e8495180522fc2176c08705d90d061a089509ebf1a4c9a740e9859203a2629c0ed20a12b7e0468ade9567176462943ab82f60eaa168d1db15650846168821080bb476c02e47dd8ba21f7252ac69f14a92b1e8ed8ac69437476c50d4a17870a285a308c7190c222b5a793c93f117207c453e4ecb8e1e458a737ce6f09e213b44654e6f919e13e45a74be589f22f924abca270712255a71fc3f724e538f6860870f0fd123ce1e483c711e5240e27684f912052f9627088d096830fdc2df4a6f972229a626b8b80941307ec5f64381a422264a05cc0b916822f9468b8a6e8017002c504838114d1002e1c2800a9c4345845404ca199422cba5f2c0b917c9381e8bd8a849ab32cbc1bf8a7e9a5b2e3426b8b7c995703745074ca18706257a61ec62b12e52fb69d38d4703a92f4665085c51955287646e84e5172527ce0d8926c86170ae4185416382c64b1c24584a693db123429c906e93cb13a487d49d395020e1c4b049a385c20dda321c3f5190215848fa886e85f338ac0ba8d2c8447175456041ad97a2257a05cc0b9035a17041118a6f0032190c63a82f90b16004c4d190170845268e8e986691bea443c8338f268c8702e411186c9221e268c4f240b994de345c25486ab06b202e471f839d1eb902e63218223035a29bc68b80b9095217043328e890a5e386c12182b71f89190e05c81ad0952274c53740b9895206b453780b90c860e7435583591a2e38fc7ae4643803227b432086431ebe4a5a4f6c5c1003219a418082591c0e18e212cc2e104b20e847e249d38b8200643348a1d06020c0c1f980e0817302e45378d171c7902e64f68665035a27b418082230d92170425489e70172443c22b8e2113a502e62e081ad095227b41818a6f003202e431c49ed835a088c5378d170b8227cc76584a9003227b45218e1b00560a3c8798393143527ce0d6822314de0af41478019148627b62e08e8893cf1a0c33e8de5276d194602784ac8447088c3288e5f0359274e4b59381240922965f689e6844719440d68a6f09521aac00c85c106b2088c4f98c751902004c01488a501be0e844cc8e6f1eb922960d68651044627cc537801918ea00a45f881ad14de1b2400c8c750a8a22944f689d293e73564111c1ad14de00644f9937f0c7229bc0d6801918ea1704640937f095219443348643187a088c7afc0a901c130f6014801313320e4c61e4f5b809e074a799c213057927ce53786c913e539be737883a987b00a40098f13035e310261bcfc51c2d24ce1bf8b3091f730dc274923e8ca324cc06a80d3035a29bc2e083030cd2194436484a90d560d644f98c8104b221bc72388fb00ee01824f9c5c1234a30f2499c1ad14de27cc00c8f330d92229449989d318ea) (ReplayFast.packedGroup 6 0x2e2895d27b1d91444631d90a325ce0b8426785b89a0b1b9c6824225844a1a12881c091011a033c06b9394804b008c0128572844b08944214ca399460e0a80bc6f5202e0afa87dc7f11c161882601c3cf1806132a3bfc5690efd43c696690f09adf35bc66d50f1a6521882870cb73178e10a45d150dd8be219a286ac9d10bb230a2185c04d0615391e31484291f7533ee4df8c2589d226e2600c2e125fd29363408cfa92ef17b4600489f913e13dc4bb496792ce30924bbc4e512ed22ce45984f709ba22ba459c8b309ca293212fc25f107127c672389f113d2134c4ef4b378dce1f6a4b3c4d3183d0e0e4b38383166d309e6f0845c8b47309c2d1493b927630a21ddc3bb005942de1e590b6a1a7187c310856f0801433e983804b26b112565a3861e877712541dd50a7805a10fc5a5509797c20244036935100593e7e5cb84d7170d33366668f9e9f7b11dc9384b439f7a115a59fcb3f09ae13a45a15079a0f22ec282ec63b1f6b15a48f84c21984218c494e87f6946f429c51b4f9f80da16b262dc8df212e259a472d1732409098606f82609083239442088ea8c2f15c430b4c5795ea0e34592461780da185c0488be0989f343424a85188a7314e42624c4d886a115a5f9c48f21e12f6e62b8c4f1899193e06980d50c9d185e324806d0c2e035c7cf4bd797ae2f6c5f94c5798b6417462b440b88163e9c2038fb4877710fc1dd4f5198b218ac62e43eb87620fac9384ca39ea2135c4a14c49a60a0af2613cca3184e3122439c873170d309e1e283c9184d328e1e383c9182d2f465e88ca2a14f0e244b3509783e22eba64fc67f2622210a5e8cbd10b96175464f4c83a1ba320a312c46d0c493f3634893769f874c444864f9f8ade2f84800864e9edf10d43114f4b88de188272ac4f1123d322672a851883cf10f40f3493b879631622e9c93b0ba632242918c7c9e9300fc2664f0d8c5644e2783c4350f713bfe23f86d69db338bc7ae83271e053b2e3518bd30b7d379669384111e9136f616d8de49a7f36f420a840f1a7d1d2e2b490cf0e9600b26e0c7f11c161d026decfa70822353a39ec63b0e7934ee1128ad30b7d249676c8f0d04ca34ea179c15f05e61d02460c9251181163e2c785910b263dba2c7ceff0b1e3c1a606d0a325561802602d33f0c3d30060af85a70e812f8e5f08feb267e15bc8004be18c3e1884049806c96332f8c5f093bf17f9249660289248c133f3479a86091f85282631587c8924b450c60649098a522aca1a7cfdf069d23066008c0a907b1a9c0ad8dc08fff20f427287fe917f0a6c2a9450198e6139449242a789f21384484429d848e484c92a40819b7a2f4c55f400b8016020458140cd8c5618c458c40818016285c0058ffd1cbe002c14e82a7118203340408af309da2bda066c00b1d96140415380b9117e1abc3f18247019a28248e44ecb8d921402504caf508522bea153c8c100162bdc26b8af8853b02e400588c1054e2bfc7fe8a17053a1a2458442a795fe2bd45848689054d2306460800b0a023ff435590331411140600588c114ba445c57e84e915ee40cc26e8af88017140400592248fe702343f945798f521e2c2bc8bed8ce2128a280c50100164542534c1b314ad140672f800b17da29a44608bc920662e042808bc50d1e02e476586af0fc23f6c2768b5b01022ef47a58aaa9d97002c4608a6920662e045b78bb50796002c34780b915061abc3f187a90efb1df495b4bed801623045f68a6980162e4426e8bab11821aac5048a689a5b3b34981823b03c91406364800b118214045f6d03322de2e02280c00b17221b2400584dd17550a7635787e3048e1ea4536400b80161eec005829d118214047cf400b97da0a7405c8ecb221e002c34786af0fd21e4c6969097211934b668b8d2c9f3f1aac14e86ca9d970a7405c800b0d1e1abc3f481ad1d962b02005ce5f001529b62ac8f9f19b50a7614e86c91659184e8a48a7a853b1b24536800b1cbe42bc274908c80170a743dd88c100160a7430985018d1e02e456290290a021aba83dc55d0c6248e2309c6c900150a7614e8a6d17da002c05c908d1c1e184c0d6907b212f13b43e2507b81021b2434786af0fd21e4c6964613a11a1a3c05c8612853b002c5368bed0d1e230405c86ab212e0a7493786af20f61404843cb8709da2d8283dcb8309da2d72280c7e11fb64352066c0cd0a721234853880920f50a7634786c901021abc3f187e1053a091c7ed8a7516ea2dc45b690a71aae47fc1878b670a0239f214ec6c90fc61f841238fdb214e0a74869908721ab3d2c8ff5087950a2e848438bbea1a72e945e692071785429e92580cd1c0e48747d7509794da1a3c05c909716d629d45b186af1fca156418787e309361f5a84bc00b118229b405c868f0d920a9c5dd8bb720e718ac7a58c3a854f0a9c8d0909694db443c5f6400ba0e61eec8398bed11820374819800b09d229b2839d07317da42bc2749085a21e4232839c8c117da40cc3558a910d1e02e485386af20e602043f0829d09d229f48428ba8853b1f8c12390331f660a745bf50a78d1e445435785590fc61ea484b84e920fe2da284bca77222226e2843c55d08fe24ba842c55d125e11fc5cc50738f02254463a86caa0d70dfc5925051a2e229ea609ccb70c724bf40704c1198ea49ba14ec29d170d014603a80509543)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c86285530e3e41d488784570862152229eceaf0a79178e4cd83850bc514f645985530446002c72c8e6f218a3134616853d07ea287422f4e5980163134111800b116633cc0fd8aa50aea08fc7a78e591262238c01683a105ce3dba757c00b044633cc8628c4d1e9e238c85692048a7b22cc616853d001633cc1118eaf1e9d431e25681d108bd091612282151ced42b60e6845e9d5f238c75781af240902ae22d861d0c4602ac5695085835e0df283ac4370a76116c05580e1273619fc03681b125913abe036864b1d5e24c27decfbd0c39418621a802c9167088c72f88ad915a418488788b2915b22b4830c2231cbe088c8d98ebaa0bb43d480ec4e91ffb45dc53e4ebb942613a48db45af917a19fc2d744c58d52131272ace55218d39660d7813303a90fbe218845687d70fbc1f54dd5908612ea5eec6050bfa0fcc20d464b8c96187c14b802c954b04e453048bd886e4962456c6ab115a0e1445e84f109ee2a922d7c4371cca3afc0d985ae931f00ac87e498d844e0e2c677857a9263263c4cc4659a2e61c4418d83788447196411190950016396432c85c513a51966498800b131a425432c8ffc95bf0a4c77893591be602cc50d8a9515bd19668b1868f0d5e1fa436d87bb15820a4c6f98d9b26b619641c582ef08062f741bd4d9b8f76189c31692a713a526363dd86c91b3624c44c69095215a002c6ea838b22c60b4c29391489bab0a4c6f9929908060dec3328bdc931b41d435787e11fb642548b18a7d001629ec4c68a5c9b371b2400589310f7625bc84a473b886e46542468dd50e76116c0568a53168e4e7a4c7c29714350876290821c92e310944c7496fa32a029a4b6c627254d25a697691cf1ab9029e21b93470d5a19fc05349318aea24c24a7c293254e191c551494b9a6e4e4c3d349319c1e24c41c3906112620e1c54489310bb6089c00583872182250454087e3221242543d492a7052615fc32383cb1546491c846493192d21a242ed8227126202e48608fe70fc615643a88a83129645b43be811d095a25ba498c5db044e25044a785d50bba24c44b087bb21ae42524a7c5db044e250434490c11fce1f8c3f487e10ce61ea43a886db1fb615fc1e5893f0646047425683850aaa24dc4b6894f0526149486b8cef0c4e25c41c58ae506ee0bbc10b8e1697d70c647b745db80e606b470790950f76176c7c584d7211a34f45f584dd215d2fae8b184d7211a1b2456091510ab218ac47a880d0c2523d62988eba8bb742543dd88f50bb642bc274908d1a7a458c84a8313095242bc274908d1b3615542428f090d1247247f3918117d63c3c7698fd68bb742543dd88f50952176c8a891630d123f941e590849faf22e427b8a7c89470f2c25145db86264d64983874508063bc456f801303724e3429d843d0bb532be2b48abe91eb23d470748fd8c5a32ba47ac00b0f76425477882931a7a0bbc84683cb1b5e274c97f90d722c6189c5608689254116ce2d98420916722cc1c2881e91e7189c3bf48eb91ea23f41e288ea908323cc4204caf8b9232ba7b7c57120393cae2b6918c9cbb17c482e469b895e1a6a6f9c56f1edd338e6718df287cb012c1f244c59a1a13125eec08f17b92b7e07a8ade994f35c472e8ca69d9b15649174d3da60e433c00980170fbe30cc34081b90e8930ce9a3938d08011df63d4877c985f08bc9484b0d8d1e2c3252cc2930a4a36a4602498da51a4bb41c586272531262631686568bc7178c2ea898c8bc726242f18a588efb0f2c3be4bf1879615fa4bec97d070e2b6a3e3c43d12d50a6e184829b1e5d1b9e8d987ba80e716f403944fb8d4e057461940738d5601cc3658bf10d5601cc3e34157815e487a039c6c900e6055c7eb91031d99055e7a78157228640148d48efc82af443c039d0051dfa1aac039815709f616242b3835f235913ee7eb807302ae47d435586c91dfa290467886a70b1219fc8b5835f237e4d040ae83990dce47ac057855105820dcc8f041579fae01cc8fa86c9200a3bf43b391f122d6055a039cf4f200a47d47eb8efd22861aac9908c2f14820c4c35385890cfe13ec0d786e70cfe1a9c1af91bf1a7a0e648f5853d09863cac039841aa3d7154c6af83f10c6930be61791a98e9e1abc18991eb158930be0fd932126be28641c58e49185e14841698ac482af16242b386790d020144373815723510146057813900a145ae8b58c3ea3e307ec8fb85890dce04e48f851f7862606bc09981571fc2046a8fac6ab0d9239ca8f8c1d503b606bc05786e6a3d71f847ed87e3048e48945258e20a3bb195c22791cf8c4e4a9244fc81f070e227a8e4d0c10fc61f848a89095241a274a7ebd1631dfa40148a18fd6a37f0d7c5fe4fd79fae43028d4d1a906a546b661f9341235342f486d82bc9faf1f8c3f082471fb645448b190951422274a6d9c0df073d31b633f8fd709552ff633f8db297d32ff426e84f317d12ff66368bfca327004c09f8a62a31b0c549b9518782b6065a636c4e118d945be1298c049d9b16247eb8ecca0473bb41318f22967f0dfc59f4a0d8852408a1c4c389070e283279bc53d01c13bf6802800a9d933b2477e82631e6d39562748e54a2d71bb41298d22a2cb169c2678740a12f36a484b5161a6ba451e31c866897bf0b7418448e791ce076a481c6ed241123c64818bdf09e223c28a1c5c10902) (ReplayFast.packedGroup 6 0x19a40a48333a4c620ea142c11106b105263248bc1194a0a140a48dfc850b32943248fca829305242508fa8829331642e789de82234b0c34f81110292462c0ae920c829304440a48d290b05052696181490312162c0249067019e23fa0a4c41f02234b0c34f83ed12522fe47b68149262a12340888333050a162c0888e331ffe471c3dd433392522fe434f8f6d0292044498a83ed0d8e4b0c1998d930ac647245964bf9991e2fe2906c15906ad323e6c8892907da4b0c3638c8f06263c2491e815d066e0de40dc92852419323e96183571b2224a41f692c30d8e48342c186811fea49946478159250b38cc06e523d9fea160a91bc3ed097e1d1c0ac802d1ffe4a125fcd0950b1624a43638bf901b6475c2c1867f1fea159c14381bb26c12fe649492c306ae160c7fa81bb246d24a61f886c70a8a12f434f92c317f20d542c584c109860fb494484230f6639d496b923d125206c484a4bf98b161b1c6c88bf904762cb25fcd2c30b16364406586c7250e2fe41f1800d1cbe2544806870d08452fe62c592870d3e12f42c1868109861b1c90192891a0a2fe44949094a50f162c260823ca50b159c2c44ac981a60b7c5644f6b88ee3daa85ec3732179112627f8448a4f70b7c7924aad899e131a4f2c9e5155949d62398546a4e711d43345271a14a1292936c52124c5499e0d981c0a4c712a416945af8b5e0372682c23904763412930c5b70b7611d483b507585860af40579074a4b308fc1838ec692cb259446e4f0781a23c1a92bd189127949468598fd90c4104561af8114a49f0a2c15f51cf88060a4c3408c04a14f1a54293926697db06d485345f7a4de17dc8e7478f8afa1e3c5f651b58d2618ac8da524d983214f470652439a6a36a207bc0f725e148fe26384c909220a12590c6990d222c8291ec67f0d02046a91cca7f0b862a12919c01525bd48be464808d0e99485627f8542a38f39c411e51b1827e210a888c0b90ec5196e32d865f26a602e2886c69d238d3c1e2b190cb014e0a4c29293471e0e286c471909f0e8a253c1e78caea137263c20048338d2a0cac4199034929718c44a55049931e30ca75fc0b921353a2e05c921497bf0e4c5ef4ac784762b1a436c29310d917d62fa85f724dd399662b8a9e9c6708ec11c802c9bef0d5c350835e92cf259c60b4d1386fe2cea1cac6a7072927ee76b80071e1503a6105826301d20b2412646558caa164413589fa98c3076c0eb810b259d2b865708d1314fe08ac5174aa9899a1324246900c954f0b041618a4585b23c924b2c96503e22eb24adca4515522a9a1fdc3fb09591dfe541822f13890fee1fd800b0d5612942448485027604fc1af811504aa260436491d681033c24040473da46644321fdc56921464c4471986a507f60a5c18986850b5a210c39e90c519051cf61fd85691c661b248d88c6087f738cc973895b07f61a942b493110e7a37dc2d68c828e7b12943528569262218ec24384851d161cf21fdc569262218ec97390a31cca10d475f8e8b07f641242f8877ea0931bac6574e8b8ad2380c7454ebfa5ce10d42b4863b1cca4c4482483d11d17386c745477f8cf612143bf4e338ad218ec97390a305c214f440684cf24ae16fa641c5f11c661a9488848a59906229463948bd8d8a49ba459c2391166321c69640ab886e22f475f867f015545be7f1879d0f0e48aa718c3cb0bb22b9a6d8c5630fb6345c1f7927099bb17242ab859c8983130425e8ffe998f1f8c3f087991fb625a2566c6ed22de2b32661c4c31a8d12761b8849c9907229464148ab9c6222aa0b7cdb1198605bc0bc8cdc998736c46618cc6a43f2e0c17a8a269c630bd446e42fd9c620bf290ec28d058126c64d889caa42726ec7fbcff71725440606f9100a4233e3c0ed4de19bc21002906c6b70b15482e79090daa41332740ed41158cf604528fbc4a90ec53df62a1864911822c647be51f58de2436c15f51f1a60647ae8df84a497fb19e45fe51e1851e3caa8e7cc6d0b051c5e02d8e4f00b61c5c6e34fdf8dda3f7c1bb51c999024d540164e73847639ca8dfc67f2196210a644cfff191146063539180a35b4864143506d862e41b24c4c5cd131146a62b18c0493eb27d42c1511f8c5a447a8cac21315992f8e8c48be2a27710fc7de84c4969710945a54cad940a1724656497183660df44b8913aa11742c45a150498d4a428c1fd8d08869b422c82481610699464e27a84e7119d18962b48da901c218942df47cf8b861f3c1d7518d8bae4b028c0c317250d24464888e14a0c737841fe4bd197a2329a08ac67f0d0604526efc3c915312b467118dde955b2b448318aaca2ef30ac1e58c5c99131b346244c1b890e3222550cc1b154145266d485b6a287056c6708cd904aa3d9a216c6890859020618980808e7b4b9c0af873c95c315d457051099b52187a87ed1331505433e5f0862308e22c4a863c6a50ed20fd409f8bff0b7642b612a8a42a0eb0a442624d018cd63402836c49125893dbe6e5845e9d5f123c0164e1187ea3384896848d2166384272cc28f1f89386e0579192989b3e447a94a1da5fe188c32290a493370f241e38b62853b18ac14e48b39be610d415b845c8e431c841f6906c915b1a0c486471f894a4ecc256453d8446397c29e4343816a0d0c8628e1a8a7b14f436488ac8a7b088c72f853d0446431c29e82231166)) (q (ReplayFast.packedGroup 6 0x29be11181ac850b0d641424a0b805624862b88920925f02441a7492784860864490c291069d246e01688e325ed244e12a87b0916f2f1c5e790e117dd22c60499060869f187c9d28622862f057418b80270d4e0d3c68548af9cbe425244fce5901b91ffe024841a8f631a8c1fa80150ada32ec76585f11b291a6e3418d76899b0fc48c58eaf0999138e271869b18f91e3e3c785c90b9e248a3c7c9210bb2249a3b8cd4d1e3609a47aa4697895a011c38f45af8b5e1a5c65c826d1af11a5e13986968eb3099c665475785c23ec415e475582861bd41a88c608e9f1bd41a8927f03ad1ce614783768da741fc33884a28c5f12341e742d7845e0f2c19187550eae1dd43c741e99afa2fd42758bd882db0c3c34c875b0ee224bc197859d08f6052c877400584960c3c34c8557045e334c3d387b10eb61dc439c875906560cbc2cd8cdd04ee09e48b681e905ae18bc17b816d0009098617f82d500560982302c3cb241e128a108c24b1a5d07b630286010c7630320b2c1ed0da61b9c36981650e9e1b248408239047608423a7c1ed0da646cc0d6915102ca02e48b18e3d0d922b02369c6d30e9e3dd453c874f89ae4234369c1650d9207b405c8a6f27a641cc7cf40c7870a031a0b2ceef02ca002a280c48b091238cc84042a596ae13cc752416583da02e459684ad0276454484a8f0902ca2b04152828f1c6d0a9684a831306ee326c1c5916324da1b4a0b2c13b212a0c4c0b2837707163af48b1416582764254784813d04fa0a3c0b28c8710862bb44e941ed985a3b0c05c81ed054a47c4990931f0ffd0a962528683054a139445042a591720e1445b88af1162231c90d90c083db07b42808ec3001631b45c68d5909ca244a108d31d148507b60f688db09ca2e420f6c2a5054230b43a7855900160c9405c8ed30d12430431591370fc61f848888247202207b410892ea854b1d3c44f82a51da5227e05c8ec3185a1d3c44f8a0b09ca22c481288b6913f0e1451484e50d1a22c445b88c70d5e207e923921a8e9f156461680b91e0a246c44f83fb1bfe1d3c8608ebf0fc2404418f881e913f227c782c559185a02e4364925d0d5e3f9c3f09011063e2a12769c8e109ca2e5a761c80d18593a968d38b569d033a046984e8b8ac6187c8d4864f24ad17ae0d985ea9bfb2a0c05c8cda9be306bc6f9806d143614bc30f409d866e02726f4c4a90d5d370e3b88cdc9b5322e411788a29b0b2e0c4dc85d921821f8c3f087a90f323f6c53b90f5211a334c93385550ce225a45bc4d7d89ea13bc5bd4d3b8a624ba245fc387132502ae98488be803b02ac00e402180260082696c6071d15346e18b8f388f8f11bc3e34495a6221252686c5cd0595339e752898e99ab0c9429e456d8ada370a289c68b0a2533066798d2c8c8b191499e4cbb8ada34ea3c0c48f1e9114e63c0853892070cc448143eb8ade0faa30bc5690c2d323e2ab83cb20ad31b625490c098330c6470b4bf98aba335259bc6db0f0e1dd497283c70aaa4772590ce49253d2c7e64b876893f30c0492748bf93f2401205bd10f094a117c24380b7209e22fa17ac2f5139522ae45588a2963b2f4c930457f8bb208bc2bf8ce706452c2e197875b0f4d172e31685cb23790d3e1af834e824f049c49f49138626486c48941118bf2044256dc5ed1b212ab68c48d0694b70b8482682bc93ef008c008931a8d2f099c65d45af9afa36141328cc08b1f0c4c6f445138d221a5c63e4433a08e439c7c0434b8d4e0d2a168c58f1e0908ae36482d10b5e1eea110c22113ee296c1158ada86970d2c443835e85a3115c21780930c720b442198aad0a26024c585901b17ee00b2585c2c3057a02cc147802c85a32ab4219842f0a26009c009831b05a20df485d8862955b343405391de94af06cc315936924aa09f421285eb8bd60df213fc53f04fd28066d492a693ff160c6798c6c93f3158c9a3823904764c2c21f802c803b397c0058313003a3a124efc47f198d274654180b91fc924a672f90288217012c08581cf028123fe1258f0290df346c5564747963e2c6c3148b1c883f107c4ff45e3815e0afa082cae120521d1c8c785e3230a0e143f981050cd649042bd48078f96197a3f9c2f513251d1e5709029230a463c5038747236e19bc250909d14711d1e11f918f2052461457083810dce0c1c1af8ec31156281c272866f27463fda2f1c5e3231d0ffe211811b8236162a0acd3391f8d046e0ac811b00922cdc0ac86c90092023c04980cf01b233cc984906707fe1f6c33f86810cf2499452b913d24061cac91b43ff8d92036406b8093011e44f4264912d26261d1a0acc3ff02b1124623a841887ff012404887f3100d056608d804911fd05263458b20804300840138df0823712440148021004e001c4378049022236440a4918107fe3b4c0ac807700162f0449487db0d0219e46948ff51ac2046c0cb81332476001c8c08f031ef216447bd852f1e2630647ae411b892200a401383510236154495e820508ae28042a249298222001c4378149230236440058649194a3dea20fc62d0c5627e21ffc007029246046c8802910de012408886f520ce035422f83ff0dea002c142cbc11e0611344e8824b161505266c8849100520084013800710de0124088841907e20a14353815d128a0a1c1a9852107163dac1af8ed300ee063c0708e4905ba) (q (ReplayFast.packedGroup 6 0x21640b88387101505c60688ff0810f01e4417868f0016058443280870116088c2ea86af0fc61e64268926710a60e8c28588490906443c42741618d92215c0b0880b032e01e40b8880109d205948198848832f215c0b0880b00f2065c42c8a2318c2205440d837f106e0c4c933840310d2214c1c5852724c5065e40d816110160dfc41b80d11fdd05c627b807980f2202c0b0c3871035045e4b6885c80f3219c3638078810b048c5bd407980f23fbc40d40838d3a42e203cc4d11cbe045c042808b1b460e6c03c829324320ff44b58a5507360be203cc0790736045c849808302c2094490c83fd12d6295417c4161893a2a541764083810a02241aa8d8680f30584041839b022e01e40cb9093093a05c4176c4451bc24f0c350925282e3045c0b8419786e60a4c0e984d9088901e608b839b02c2065c26780850106356c128935707fa111453283b708e213644348c8514aa074c176837520c61a7442e8079111e241448b812300b10bb604280891b1e363435d8d8884a34d6406892990c2a41220cbc087010a022490c8ef5052635aa0b0c117010605840b8c4d903b5058608b808501160bb40448d8b06e63664149839b0d8a0582041c39b022e022c042808907ba362c176837305263664362808302c3021404580891b1641dc2a28da71b4a1aec0cb4083822e0bb4362808b010a0e6c94980891b160dcc0d7828b051e0a4c1ba808301aa05844cc813f22022fea0b0c0850116020c00b816117a60ed442e864904a2096c6bf41618116021417692931aea2fcc0b085431ac636944828171065232f21eec39b022e0f74237842f07fa29541cd86c505f3215c17c8846885f4d64068843b009e249a1eec44526b2282c06883048737045c0418087010a022426881b30fb2499c17681d71ad60a3c145842f12a210e426c83dd010606cc1768087011202146b5828b085e020c3ec81b305da075c0438089010a35ac147828b12a210e48bc91fd073510e618e813908724002217c1b303ae10bc18e83dd073640fc529439b8366075c3ec86a90a32003434182c307360de21eed10f18350f660d886170056425c89d41178d8a02d41ec8197022e215c045808508a1065e043808b1136225443c819707ba443c3c190f91101045e08b83d910ca02a405780b510ae020c229874505261a0418d90cf06f5114e045845310ea359c43b43d990ca02d41ec84d1906e0dfc40d43d9a4ce211c430873310d1045e362811707b206c425381b3016a35e2253c0a9015e185c30e862305222b4c26243d9816a022c04283d910ae1146253878308a2211a253c8530f2e021c045870910590f6608b86c5015e06bc1ef83d888a7021c045808508a21ccc3c1914d11210f7e30b934687b31b14043808b01120f6444b889911362234307862b0f86027c3cf8883074631f21ecc0b5010e022c042884705f2443c1ec8895110211441ef83a287b30f64448873311250f66043808b0e121e743c383dc832f021c0458085112a222422883df21bd045e36280b51dea045c42b8847032e0ff452a82f990d22194045808508a21ccc3c187971109065e42381b317a9045e08b82b71dea1b140e681cf015202bc05a801b10ae0f6435481b30a2a131421f843d0c2e2f8410b8fff24864aec35886a10d6621748788d4702b2065c2e3901708320be21ecc117056e006c1138ef50d8a07340e780a9015e02d4229882d1dea129c1ec8858894f06ec267869f1dee13421ecc1bb1416133c362808307b221740f284a70be61062253d26b10250f6611383d9193e129a1ecc3d9108d114e05a8a0b039e02a40578083035e2804016885d03ca295442c884710d20f6604580850aae114c1e5887f10f634ec43e41178d8a020c1ec8401022e215a200c0a9015e02d493381af05263bc45008a0b0c2e2f8a08bc3d9022e00a421f8fdc822f020c1ec8ef50d8a02bc05a8117057a1dcc262910108011dce05480b51242380c21e92431fd5045e0e680af05220ad4146861b005a0e7c7f081170d0a1ac4350869d0d6601e477989b123a10f6677a86c5039e02d442b884717aa211c0d983fd2282299452a83d90f060f721ecc7970ee628b41ec88849af3211c5eac86510c21ccc4164a6589561f7c24483fc911f360c6d685971b410f661ec888e945b021c04583a31fa621ea399c08b010a022439984508b5316a45ea4a238446002c29e8a651af231845168c61197613cc5114d79a4fa35de68584a49a5f0a4c71286ac9a1719fc24584870912282c6198e1b005929965328cbb993632ec7774cdd86fe29da65dccbb0446137427291b311a9332e1bf8a789977326c7778c9b044646cc46884f71715326e8878c9b19732ec42748b869937002c6308c9b16f6289c6c28c9b0d12002c72e8b7f0aae29dc8858cfa9937326c00583cb1b5e32e42748ba91cba2eb265cc5d509d243043f1877d14f9326e29e8b69221e326a4efd26716ce149c4ef86812401326e2748b6298fb443c5bd4c6198c231f464d9033070a3f5a658c5dd0baa271a64dc38523f229f263ec2a11d7502c622b845f016222c2630c2a10f75315e048809301ae036498b42f9873a367c17c88ca985b282c1214a098d2a282259ece6518ae2cf2606c00b11ed2fd66bd82bc87d30eb423183e897b338bc0ba8d308d7f3f6c3b986bf0b2a32c2576d0ed0585) (ReplayFast.packedGroup 6 0x55a002c1c316fe2bdc002824b137100160e18b7f000a2d3c0f38b83170e26243e687a10ebe2bdc34c911f0a4218b42e683db0b36167c5bb867307aa2adc19742ad85f20ab45be42f9800a2d3c0f3833f1705070e0f38b8305f22df40028b4f03862e1419fc5e115ee1a3c29e8b630d5e1fa459b800a85f3070c1568b84838746dc8ae8b7d0d8e2dec5c381c317022bdc34a8005169e079c5c185d7067e0be44cd8f630d6e3e9a19fd15d16fa1b1c5bd8b8703862e0457b8695000a2d3c0f38b830bae2de4293901f0c4e4a9c87a42f992de4ed4439833e83872bdc34a8005169e079c5c185d70ab2491431590a71f7614842948b79084a070c5bb400583ce2e0c00282f9170a2e1c1b186270c5618b45c08b7f0ac64aac170808286c70be45c2800502222ddc5c386c716f626e457b89730ff21e841b18d1716fd0d8e0f38b8322424f145c042f9800a0ab60058a7706fe2c9c3ab91b6800b2df40028b8500162e1c1568b7f0ad2079c5c185d515ee1a3c35787e90db6088c29e8a77070a289c1bf8b2724ce0a4c619898f26910ab60f38b830baa2bdc34786af0fd21e4c47e89b8800b2bdc5c3869516fa079c5c189b90bb200145bf86c716f617cc34e82f914ee33741178b27236e423415683f502a247544a78b791702397c7d98d66855b2e1c0f38b830bb22dec4258b770a5225d45c08569055a14949338647063a150c0ac42f98d8e2dec46782f909be2dda17cc5f31fe62e1c3638b7b0d3a2bdc1fa82f906c62c9c1ce83110972148436c88330296092469491ec897348fc7cd846b8a9a3a721b1c69d0d3623949b58d2909921234859915285f31a741c588730d3623941bb8d2909922aa45699152800b2df42028af703ce2e0c53b89b9061e170c34c824b000a08bc0b88af105f21e9c25c8dc285a74a9c5c041e7a36e1b245c38b7b05a614842938b7903ce089c38e8b7d047629dc1bf8b2708d620620f3c6c916f62e1c169852916ee149c5bc85210d8a2e1442581e706c601cc5be43638df22e1c9c78b810d8a2e143648b7f1446171480587e30fc2091c7ed85950ec60d8c5088b2683cf1cec2ed907503ce18e2169c6c5170a2e1c37c8b7f1372174461d82d30c4e4e3c1c5929921e91bee37d871c8ecb43d43abc0d121191c7638e86c517091c7637c894116fd1bee1178a768df329dc37c8b8121ea435c8c146f98c0e2e1c53b90c916fa156436286f91d7e2e1237cc22f13711bde7e08a5c850b002c142465d8192162a32dc6c9020914068df84d58472478202ac4d50626345c2b086a50d560594984865b00aa2a3c51d86c909c30a4c9c693471e0e46446f040558cb6059498484d50ac21a9418986851a2e140402a8d170cb6059498484d50ac21a9418986850a021bdc86486f90b12089c0ab87e90db61cdc254919f02ca13849098277049223cc32e46f996ba1384527465b870a1bda26ac6f70cb6345c1bf90f516521354591465b8d56345c7a7926f0ac2162411c86f702ae1f8c3a8822706fe1fa436d865b237e158435286f90d09196e04889f7107e0bbc32d46f98d060c3468e84aa8def345c53c84e114e51b3e4578f4e803b1eec00e8f4e8d1729441c28abc82af055c2168de882af443c0ab46878d5604121a3c4f316f5055e6f4868b095243045e184a92182421c25490c107ea1c742788157091e49e447041578952430438e84f10dee0d1c4708cb707ea37a4343815b225a0efc8c58157005a09549d887b082af01d40ab8bf70bb50d1e254871d09e2430437d86cf1e120d1c4028767101d1b3e11384a921821bec37c8ba50e3a13c437b8de90cda19ac3ab86cf0af61e9c3cb88b907ea008489685211076141c0cf87ff12351b3e3ab8227095243043678bcd09521c7427883f50df61bdc36790c10d5619bc41d9163023a2384473912d0da202a479b47579a2e12a48608bba8e674c74719471d895243045c346fb8952430465c46f98952430441e89ed11e11bde25490c11589183e3b5860e8da30c4c1cc8257110d1b3e36484a90d9e05946f4868b0d1a43045f488fb1bfe222c63b85f10c760f4471b46cfa21e12a46f4868b21821aac4f58e55192a056c2f88e10879b13c4463407980f20f32359c07918a507ce03c81f2884f01e4213400f80f2003a358c0790d9d19d603c86f88c2b01e437b460f80f21bea2ffc0790da10bd65e682f51471171e95581ec8b6b1a949408dc90b690b5e1e5822f05ae19cc33a857d0f5e128a28acf870ead134623b8546893b2d245e64453977625fc5c34451952a151a21cd1ed07ea4e2c5e943c795160f1c6ef442f81a6035435e43dd913e26621dcc84d14550ed696186c50bfd0ec61d883b90b7d0e6e3518e3886eb2bb49e543298d8a0ca41ba8b8286531b1424686a106520fd42f9906f1fe614fc19d85b90eca0b948b490f486531b145c1848d022233741948b270a421c748464375891a04446708d6d0a420ca65be8b8715662dfa17cd04504962c2a176c1af20d90b1e1498bed0e8909463f6914e832f0f2c3f391e882e3172482f41618b9e209208bd07b0f6a1e4c12387fb1495022e05582c6811300847ee408785263c1c745407990363fbc043816110ca01e4045808902e21f8c3f082471fb621a4307886109a24a7c1c591f7216a045a0b8c079010e31b4434408790363fbc03c800b010e)))) (q (q (ReplayFast.packedGroup 6 0x2d5a0e1d17f0c1e127c0e18af314e60c3c5b0869516aa0f1c3628b5d0dba2d6c2ac862b221e2d442948c3d1ad21fdc21287d7197e40da36ec60f093e070c5398b55233e443c4a78b510d0640c42cdc4df1195127e5398af316aa2d84307917f0dba2d5c8cf830f0d2a166c3a9849e8b371be43cd87bf0e022d4c2cd911d0f6e0e2c212819f06f61ab413e8b5b198a2b5c5a64701878e1b149338b5d14ae2d6a24fc695233e1be43c291b918ce127c8b646f98aaa15645ad9267254e4d1c5a98627084a457a36ec60f0d3745741e3459b8a4e166a339cc6716ad183e04f8b588bc31efc270c47f23710eee5ad8b5316aa465c5a6409f878e027c2c6859f118219247bd86b71f96167c2708b5c813f027c5b0408798ae0344043409f8b3e2d743169229013e42d43fb917f0f8a1ea40688b57208a34443e7409f8bc2167c5ae862d245216341c5917f0a96315c1e38293239e100c94c86ad06f60b7c340831b06321fc477a819f1de24f0c02683bb14362d4c52a809e8bc30f1c3638b548ba3315c043459f8d8a0f1a2cdc47f0e0114362ec89b489c3173c4da409f813e2d421e3cb5f09c2055c3f08fdb0fc61ea49148b610f8a0f1c5af917f26420a4c0688b5709c24a7c1fd838b26b233bc11384a90af513863e283c7245245fc0688b5f09c214321fdc0a9015e4a7c1898e490e8a4e340d7806c878f0fec1e387c487f72d7c2cd800b02ae1f8c3d480b9152e302c6338cda878f2d7c2cd800b02ae1f8c12387a901722d6c2ac8cdb044e45fc1e3861114790f1e2cf8b5f22fe166c00581570fc23f6c3f1824716b60c4c5258a930f5202e46b887e90db60f1c8f283fa8b3f166c5af8b5b0ab21a2488589b487f70fec5ae459b96b645fc2cf8b5f0b36059488789ea8b3f2d7c2cd859f16ae01745ae85c5817224622cfc7eb0db9166e5398b5716be467c00587c516be055c3f08fdb16b61b245ae89b500e608e411d931d16c245fc34489150fba0c4c1c58b591332466402a453f8c5614fa2c7c60313fd14fe3df87f915d10b462fa8d9105a113865ab86c9144502ee22b80ba89ab180c2c141df8632077a268c37f15dd0d1e2768346897313a487a4491a0d629d21edc76719e10e6e783808a865f2a844b342d38aca4722168c05d18190a1684a805d8d8a17d4364828500ba443c1ff88e8850b017436485f5050a0cbc16984b90a8e11dc362835f05a205945e0432f87b60a1202ec285065e0e6c02e43db89221a041ed44918bea3204364854708e611dc8158fde873717d4640839b0d0215847ef439b9902161476086ed04b645a47c3432fa64217d41cd86c50d920cbc2a2847324de046c210432f873617d4364853f065e18e410286691d8237d21cdc6c917ce150c06c82050d8a0cba06cc0d90a8d0176142805d0736036424844b989a216e2248c2850d9201742a185f50eda0e6c3e3851d036a124434086791a0a162a248c1b50bea16148e98e3287371b242a342d38d9249d202ec2850bea017408d8dcb0cba0b4c15f84731d82449433442d38bea0e6c14286c50236372c32e84910586002c1ac9123178237d4168405d85a617d43628285190212441ac8c0f00c2066c11d830123a60172248c5f509210b4e2fa86c5050a0b4c1ac84919e120c4c35388870b063b047b5815b0cfe17d47498d61228d0b4e90b800b13910a162fa82d3050a3c242c1867f0aca1244719815d1ad912462fa858a850b17d464082851d820972142c5f5050a162a02ec3a100b90a162fa84b91d820a1406f91d319d208ec2fa88e326ba19a2142c5f51d8225ac24882b70d8a117c14244918bea124225cc5f506020acc248d17515450b4e2fa82d30b050f6e2fa858285a719e42b283db05a6158433f868106ee0a2c6a584910d8a455a248c00b0b1e2b1c03942d38d020f6c1bc926505a50f6e1ed86c5097249bc2fa8490897319fc4b585170d8a0f6c54a868124ca15842fa847913ea115c63a86690972482c0d791570722055a25cc5610d9201cc5e085d3116d0f6e34092650ac217d48b043af84563f644b543918fc23f6c3f1824713a6458c525915086d32e945718a0d153d0d8e3c5847f15aa128c08e8799104e1b1c5e084f1117238844e98faf26e207ec0d7819f03b60e8c8f480af084a2a0c0369346865f397c4a88c1085a706bc63a88bc83cf13542b083131e120154865890c800b079c5c1800506522e140ab87e90db612a487a8b870cae46dc1658b7f03ce2e0c313862b05a50ca684691b71cbe0b2c5bf832f0be6001406d88cf236e26e43638b7b03ce2e0c5b18b8709be2ddc1948cdd16f22c9c8cb8313170246642b48c32865f00145a7832f06aa233c3638d7c865f0b2c5bf8005170e43d41978257236e0c4c0f38a77170626e45a786a510960d8c5be822f231a42345c08569271a4d1c9338a590d0a40fc8524363859644345bf432f8d8e00141898b4f16f6136c5bb8add23262d3a165d1b703ce2e0c165862917020cbc3b28b7c859743d48db800506260d8c5c286a1170e079c1978b7d10960da41d787fb0db60e441658b808723158c27042cb83ce2e0c4dc85cf05950da600281e717060c4c1c58403170215741bb827d0c1a091c3e586570b9e26e21b1cb87000a079c17c8b82867f183c1c8432f970e079c5c1862d0b86195c3e587a914ee05c44dc42f986d2) (ReplayFast.packedGroup 6 0x35841f68521019e1a142b98025043e221c199c38b1c920cca067c81d128902ee0b28417017619fc93c92a88023004406790668177105c0b281570fc61e641b3847b091a123c954815b0322063c26485211ff60ee41ca808d02ae1f8c3cc8165082e0d9c23d848d255206440c7815b099214842478ffb07720e542c480750d5633e41b4825504a617f405d866718fd0e5604184590bb646742834369882e33e42478521077212347fd8a830d0600840ab87e3048e0e54716838b04fa3ee4378926312260da448d80bb08b10ee600383950716498c54443678d4e4e44342435b9f0e23fa179ce6f047b0d6c30982f3009204ec005930923d608f21adc00b0c26085409d856700560bcc955835b1ede0d3a1adc613013e17a42c782170d56121c1dc85a10c050bce09d82f30b4a184c1ad800b26121eec84a823b047246fc9858c7886b7169417986130bd204ec355800b1b22180c1ad8e7307c633021adc6451b2224441b386e306b5169617986130276169400585c7095a33cc45985ef0f59171e30982f3027633cc45989348b4b1694309813b094a203433f848900164c241a7821514851696328861285e746cc179458f8bce3cb2179c13b0016158c2c786130bd21aac6c882f3002a009c0158215042e180c2e3834f0b4a3332179c13b221e002c6c882f30d560d749848613013e1bcc42180491d4d1bce379861321ca08f2379c13b00164c246bb858f827617a4355858f1ede0d6409d861300160fbc4ff8e5f013e0d9c8238ea70dc733cc4bb9009090a2c7a179c97705e51b0e8608b0d0d5d184e77e813a8bd317a404f86c9068d17a609d86ab013e184c36185e90016158c2c490471b821b8c3798dbb21ce20341a746f3a08e158c3ef834f21ce01241ac8ea68dc704ec00586c30bd2184c2b18589208e370404f8f6f1d190d6e04f835b1d4d1b0e09d8d910015184e09d86ab05a113d6344868f161104ee04f813b09df13b4002413b854e088c277813b013e443c5f244ef854e088c8d9809f0ed22f92153c1ad09de443c04f91b3054d13be04f84ed16f9139e933808287730d647bc40aba612029c055432989de027a041c083013e0ca446986c309ea2e62194c3b90d8e2e64041809f0c261b8c81984e706511b8e1dc86c71732020c04f84db1711191e273809e871b0fec9e140838772184c0418855071a191c5ce85f30d8e431c06d8b99065213ac46946478772020c3628ba10de62e6c5d2910f0652191c5b383cb1305191e30983b90de62e6c4de8ba50d8a2e846f58e5f14550e3681686131cbe0ee43628ba10de62e6c1c685d913790e361dc80830d8a2e843798b9b16ce2e94816910f06520f2c4c18b9d0be62bec34a8ae7173e15a47da8a0b23da189c32386e30f923f541c68ef116551bce1dc811101070ee404180cb17120ca436184d31731020e36186f3173629ec1dc80830d8a2e82041cb89174a2e64294869307722e944de822f0bb22acc4ba8b9d173e020c313901e8de72e6c5d283b90de60d543628b89173232a44de8ba10a522acc5ce46f391a62e2426f8b988dbb0a4c94f83fb131a0b02361c6c7077119ce149837715462a5417590d28b970fec9ac45c589ea027a1dcc5c517460ee48878b890d9213745cc45c597460ee436491670009166e068805c87730ee45cf8ba517422e8c2e283b98dba2e845cd85cb07724c745d186c30a7a17547c986af174a1fa43c98afb137a23f433986f30ad2189c3b18cdf07162cac824859a8b972e8c5cd85d517463e4c0968627020a2e942e586f3973a4a9c82846c38d862e6c36ec613205a034482846c38aea041436186131cbe1b743098e5f263a35da36ecba302ae1f8c25486dd045e29ea36ec997139e1df44ea46c394f615d40828ba302ae1f847ed87e30f5212a48b8857b05264a7c3798ba480f3010408e8405236612ac4638d0b089601e221dc3fb1a164d648728c2c8867158c3dc834f0876005c21990048d370c4c7248377052a03821e4c3c9013d19ce57d88fd17390ee61dc8ba0816f02dc256460f8b9e045a2f7c571004e0a5c0ef93430371167e1928a6e8b37002c149837b15be4d6420085da810715a460080828a1b063c0a1411f88ea1c2a03cc123023e01e224fcf5118a90f1e753809e87773a7c13b4251845e27c20f4c28d23120afa0e1c00d14c5027e1e386c714e6027c5ac89b504a207a41dd8b55078e2d845a9852703d2443c5a886c503850eee3e2917f221e4332128c1e9078e12142438b5116320eec2f789b503871a6c5ab8b5d04a2070c4228b610d2625d45ad92290f8a127c8bf43bb83d212145a88b55078e070c06d859a84a30f1c11392d50ce507a65aa8b6104a22d4c3e281e90b3e2d7491482511cbe0eea0f4c3c70d8a1f1429392290c1e07a431392a722fd07a63078d3503d22d5c0e1917f16ba1434149929f07f60afc1c58dd8893f15a4292829307f64a7c15f8b5d0c4e26d41c582ef0bb21b0a0f4c09f0d36127c0f488ca893f027c34d8a93147e0f1c0e1835504a2027c34d8a930d8a127c1bf8b3b010e45ac90b8f7c893f08e41e381c306aa027c34d8a93093e41041898d12893f1a6c04f83c70d8a09445498f7d06fe021c59d4251878e09448ae860e84a31f045ab89b514e6167c5ae8b6112a648a48bf92670e0209445ad41c38f8a183c1e381c322ba)) (q (ReplayFast.packedGroup 6 0x2dc5c640cf82d21aac52080898d56022205bc16905e6002c3559005137605a41ae8af91a2e0d6c5c7408994f22e547c5816910a2033c6308a231452055c25487e3016e2e440448d7306fe0474594829307f6484415f40b7972a033c51181570fc61ea425480b719b504565088b96819f2e54067800b01722e440ab87e30f52022466d40cf822a033a096c6dd23b104567c583851452194c42884a50cfe342c24380b515a22bb40f4829a821712a42ea8cbb019f1b245c940b7811229e2058c0b1172a02dc2ec86c5172502de05b8b8b045e0dfc59487990f52336c1c28b911452435c14985691726188c5cb8cd3084a19c41c38d5d09ce256205bc0b10d8e2e52058c22f06fe2ca43d485750bba336c1c28b911452435c14992a717262e5c21686270ec604b41c582ef186d022611789ba8097022405891b306ae012c058910f236612b409f84a50cf61ae481f85f320ce2d0a058c04b094a122434184ad101a02c405b8ca9212a382406740b7895a02c40c784230d6e012a058c4ad094a122c91983e508bd012e88780b10216012c08a810b01620e0a025c10b095a012c1198135260602da09ac0b101120e741ac924d1eb9012e256845f00961c7c085c0b10112443c8d98163095a117c1ae81d1073a042c9268e911c5605cc463410b895a12948d9910f1a2e1d3c5a140b1826a02c40858cf3011212ac70a867f091604f422f80b501ba24c4297864a827b40fc8d9820714c1042e09a80b119e62b4422f80b5039e077c06e40b1826a46cc92d84ad08be04dc058810b03bd04d64068135095a02dc252845f204e122c1f24135901a443c2a1808919e604d42e9813d06ba316c1018e96827b12b471b9027146d04d6044800b19e617bc71b80891976443c0b1835d0406129438f867f0d2e33fc09a8dbb095904d62cf88c4823f1414212845c822b3ff426e89428113022422f80b31cbe04d438f4089822a02245964115894a045422b8435026a117c37a910f0cfe047c30f4115895a129422f804b08ae186c30c8cf3086a10c409a86f5221e210c5a1821b180e045209ad1b3095a04d4252813d0cf619fc34181592622375412a8297052224d212ac15908be12b409e8e23026a46cc8878be1017642c408fc41b023e108a0acd1b3094a1a0c33f867b095a20340ac823304aa1cf422b42339c4604d464383e51539056605d80cfa366443c845845e8177388c40684ad094a1a0c70491b32129022692d80b680431aac010835e804b1a044a283ed06cd008e33f88ac8043009435580750322063c0c48077095a008c04480bb019e00840638105200a4c248738e7708de1a6a063cf09253e0a4c59088c91e950086290831302ae1f8c3cc86c90466031c93c80211a52364c7e1931108f6020c14b815884670c4c784929f05260df44648ef50c41033e25684c90aa63bba05dc4ad017613241bf800509ae2ca205dc4ad00ee01d429080cf0d92055c3f18799167e397493c80211a520efc6c9931108f6020c05d815996961412067c521019e055c3f08fdb1c0e0dfc5978b391a2e2aac59840cf8d5615d42908063083217f42b481770d4a055c3f48737095208bc13c883b0492430c61d4089804600940c8818f095a01dc03a806302ae1fa439b84a90d56105c6c880890aa61b242908473020a0fac62b8945164205dc067822f04f2092441d8c3b24c6189c1c592bf110e452a067cd911ab102266c884a9011208fc773898709d208cc4ad408981123c24189929f05260e6419c83351c9200fc31283f121e102266c884a9167e1a9c1f6808919da251427d84bb097a0562044d02101120fb41f88985128a15c403680e10486287c1468c48804706440c784ad00ee059401183f507e2033c41e824520b9033e0b28417023601dc03a84a9019e08fc5708ee6819f404c0b283f107ea0fb4353824505f212f42a28457188a033c7ee937119110be6254855302b305647fe42459e12392450c402382ca06248969279004234a4290848f004616243ed80071db60e2c93187331589008e0b29279091a020c896850f091e11ec29080210322063c2568077031201d40ab87e30f32033c01182450a0e067c596891b20b90916011935f01c2094c1998eda819f090c016808f011a074c22b85da81771aac3768edb0716218c931935f1da10226047808d26121fbc0e985da804b009406780bb22324aa40c78245095a0222122d3090fdd022653b84d714f220f49af8077009209140ea869b03b602247a790e9016a133c3dc8c2c848b055c17c85530a420914041909522c642341899200848b10dc1b18db104890be617c883d14f2135c84642f98f7642546168313011502ee9548025200a033c35580bb00ea06440c7818900ee041488184ad05f2190c2a983630d560414881836901be0a348b485491be60af44a290db25a20d2a1b4c6ab020a440c070830926be3bc465143638a42055c3f08fdb107a10dc29d8aaf01c21ca473442f9a00a1aac0829103095a2a142ed937103b6100417c83d90362129c4a2802d1dee4b849d842f9833e40140ab87e30f32020c505849121ea20ec17c836308fe33644118506819f45f405dc0bb1172063c36484ad23f502ee27b86c914f900969548165004a02ec2548191083212f42a9815914f9009605d816502361a9c954927902b601d403b872b19c2) (q (ReplayFast.packedGroup 6 0x5660ab87e309520f2c3be89d0815b1b2425481570fc61ea40568227014e00145f884a902ae1f8c3d48cdb0fc23f6c0ad857520ba383c10e8ced0dba2dba056c6c902b6029c2ed8cb702ae1f9482e83610626172c10e80ad14fa2a0c0ac84e904aa471404142558626055c3f1824712e2441a0acc7e3048e2a6495184d3010625c454d40ad8d12055c0028cfb015a442c2ac8158843b00140568b7482b3056c37d8b6916de277c59240ad82ae1f8c254877d1585029e05680a702b6117c05982550a7a15d410e82930bde090c0ac421d84aa4252056c0a702b6117c12a853d0aea02b484a82930bde385a056c0ad011a0ad484a8b2108623522053c0a704aa14f40ab87e30f5212a40c9ccdb22a1029e12a8f0f0a7a0954053815b032629f48b1821d07164a7c84a40a78d9209540c9853d02b615d467680a72129095672f815a832714f4541815b0952064c5428e3d1511094e88781648327094c29e81570fc61ea46fe8227048e2a0c0ad85590c22064c1159094832729f40ab8083212a0c4c8b192a30a4e42348e0819284a714f40ab87e30f5237f411382471506056c2ac861104a61b245424253853a458a053ca8502ae1fa436d87e30f5212a40ad8293062645a41be80a71be621b41e78013195e30142aa857b044e0af41778ae51b36458a10ec1570fc23f6c25491f7207a449c313821c848b145c04141ff9e2a020a0adc15b0aea066e355865a82b73aec0cd86e702b622842728ff882b71eec7a7924b02b6020a0cdd10f11421374509415b9e9e2b14990819b03fe056c86041ff8baa06e6364902883371eec7a78a231426037425481570626449c293921b0716064c450837908f61a9c0d786eb0975056e7a7910f103e228203cc57500f1051e192887307960c9459e4079864a088c511800b19aa1a3c35586c9020a4c7403c837f150a051c11382ab14ea0f2c6bb90f4828f0c94511800b0d921aac1bf8a8506221a3c2ee86af0fc21d6c3f4879306b20e74544805f19be23f41958627150209240a392fe80f30c9451186c9166a1a3c2ee83250d56088c511800b0d921abc3f187a9020a4c7409d8cd5164a20d45338c2f19a61df411783c10ab643d403c866e828f3b24895828d1e4903ee628824b13c1009627a86ae8043008404f8025221e0d1a078ce710881008607d802502b61aac082910f004206540788139028e440c0cd83f519c2336426491af091a42ca0cdc6ab004217f421141478d560414887811d02ae1f8c3d484a9044e263c3f78305043225146c98a0b222a35cc6fe40f1989a176a010c6ab01f612a48878021020a056c8c38147033604e43908f2519d2450c2fe8f78804b1aac082910f02b603ec9af883d0d4e4c740dc8025062607fc3c080e1015223bc09c80f1051e2bb40ac93251e5e1304067402581f61a9c0ad883d0d56443c98e81b926be36d435e80af048a110475b802504ae45aa012c3490696009404f900f1b9634fa122d31d095211ec7f080231fba0a2412981d51c5a04741138d5921ea181424841b98bb63e444c781b91ea6065400380491cea07d476d891b23e907fe06986d1048903ee12a827902b603ec0ff883d01061a9c0ab909522c6443c189908d240214846018a4902ae1eec84a8ced0e8a0de47249301072103ee13c82551ca603ec0ad910f053503ee13c815704aa09fc72982f30626091407980fb27860e42179c255212909fe887825518c209fc1c484e912ad09fe49b84e9127109e6537825584aa04ec0fd8c9b04f2397c8c2421d843a020a13cc255027607ec64d800b04f21a048c28d5924ce19ca13cc2550276002c0fd8c9b04f246146ac9267268e19cc2a2867d10dd09e612a813b03f6326c0059185271a356212ac25509d240cc0024255a06607ec5bd827904aa09fc1f884ed013d09fe13c81fb20662dec0ad827f010611fc179852109910bce189815703262ec213cc27904aa4c84368831c85370d1c04f8ce107ea4b4a13cc1fb03f209147fe425583f63ff2119c3c5013d074e15f90bd03a5086e62a8c17093e3b320f2c02703c907a6726808283bf0ebc56b41d1835e0a4c1ef93470c42178c2b48ed4839f17049304163817230ea09ecb83026a04f478491ea82b345a4691413d862608e4147916b239504d678483130a023672096cf651ec2140c730410b831e3602067ce8d0836027a058c0890d8a3e2c53c80cf171a042c5c88b93137602c42ec87cb23ca2e5a085c8a10216332c594829324ce282c53c80cf171a2e4c45089bb1c2e02c42ec82ef100d033e45080cf1f16034462140cf9f162e445c9810b16ca02240678b8b188604b42fc81350106465c5cb413594d2160a096cc4302162d945c98b910112027c8ae8b8f0aba173468686291c8e1f2c7dd8083048e1094306811584fa17aa085ca79070a0e1c5148e5f12b1033e363808994f23dd45ca80cf011246cc46840cf819e027c2778b94819f2e5404488d11f1646cc7c58b95019e2e340858a7910a200145cb8385218228a43f187e10f52091c3be8fdb16ca14f4536812d1721033e5cb89bb1f4228a405bca79172a0dfc1c38b2912b2166c0688b9300161f7402a8b8e81631ea40588171171d02260b486ab148202dc0448b8c816f02dc53c8f8b06fe2ca402a8b8f14f2055c3f08fdb0fc6091c1c28a2901a204545c840b7819e) (ReplayFast.packedGroup 6 0x15a4619905c8043002c2b48d932252468c5a286a50d0a007402a8d3518662874505828d121a029c364842f015e008418481c30585029e00e816280ab066c00ec00b0ad24c2400e80550d4a31940538073022a44a43428d931c661db41a7916521ce01240674115803a015400593091a2e15a43418313022a25141fb9279013e13e446341158626432c7a740a7801615a40538589009a117a053c00b003a01548028c65261215a40538315128a22c471f40a7a612345c6c88f6f0e96085495585a7019d007602c8d17013e179c35583591ef2345c11e809f2192002c02c85e709da1b0c3f487370d560d6400e82270ad2029c09e92ab0b4e3a6413d8115243d04f611e809f00b213b408a90e7243e01246f24115847a027c27687650015029e04f83070566029c78887b8814f46247928ea6803b161c309400b803a1aac00580a7022a2cb402e8ffd097249f42fb4115803a002c0538285165900768be800b827a002c00e8e5f22c5002e00e80a7001604f408a81e7107504560ad800b003a1b240ab87e3048e2f245e68bc31aae10248b1883b084a04520adc00b014e0074364815b00aa2dd404181570fc6091c5e68bc3240e2f220adc0a700e604f411d8239003a458c00e80a7221e1aac1ed883b0626079c6f7831702660bb209ec01d158902e669f809e803b06ac00e90950016029c00e80b921820c4c0f38390803b029c36481ab0016007404f815b1c0e13b409e415b8172246400580b921821fa436d8a8306fe26245de81e7166500760d580a70016007403981650d924c7411d823902b60ffc2c08b451c66479c24791ac835706e405c90c10fd21b6c02c81df23ca28ca00ec059035600740efd019117500760d58e5f003a016405c90c10fc23f6c0ef91bb2449077e0ef800b064a020c29a8533055e34b44088a0705ee0bc41bf833e83bf02e486087e11fb61a2448a82ae83571b244944163804a3282053c0ab004a2eec053800b02ae1fa436d802501722ed48f28bb6814f1b240534135804a4612053c00b02c6029c09a81df02ae0c4c3f08fdb044606ac0418e8503660e2c3a48c30844700945dd41ab8fca0094293921b21a248040d5910f183a10a463841ab988e10a460a4163804a32aa09ac025174d02ae01281ac814f00946ac40598702029c0bb805901a202ac2d840a784a6309405340ab80b205dc0d58163015602e402e90c1138e1fa436d8657035605dc02c8163015601744e38223083e18ac4ee8d17026a08f20b1c059035605dc05380830a4e095402e8163083e13cc68b809e84ab020c29393b90c4e398c61d422389d2029a0d5c0a709d201640398f3f02ee029c2a586ab196a088c495899501ba08942fb8083138e149c0d59155013e2b6c4ce422380b201cc0bb80a70a961aac11188a701ba089493b8083138e364429385ed22aa262a112c1b302b1088e04f81ab89e6029a0c9d13f0105029e45f892d004a27044df86c9138e029c1c0817701a2055c3f486db0952272c8f289c482b708ec11c8e5f13e614e44a34159a6c23c02056d2770d95029e00580590702264c0bb838701a224b202cc9c1004b056c0538025035619fc244848700b2056411184a902ae1f8c3d480a700b2176c113819280b3056c12a8227196e06ac0ad8025015a19ec05384870d06087483182230952121433f82bd058209540578843044a3cac8b586c90cce19942a18257150601643044257844606ac254847b045e0c7c4e18e7d138902b613e8255015a088c0ab80250356121c041815b014e08743f182470fc2121423d82570ab21dfa12bccc515060c7c058868d0dad09560d5802502b6029c10e822302ae1f8c3d484a91bfa35cc08e84ac843b121c244867f0439088e01281ab090e122433f80a702b6002c111821d925e342a0ddc2bd155a0b020d5c4a5004905666199094815b02b413f41558fbe020a056c0a7015a0554005815706261f940ac825716e905660538b6f02ab02b40ad8653004a029c62b81551aee088a0aac65302b6009462b80a70aea0c4c3a2815524ce10ea0aac02502aa1292056c0a716e2009488780a70d922da426e80b080f3121c8664025815a288c3648cb104aa0094056822302b6002c0538b7521821f8c3cc807924ce34bc04184cf0ce6109456c81ab0a621a0c29084c716c901e601280a7015a2bd403c89b6804b02b415680ad14461b2465880ad0016056c0ac83cb1a5e109401287e30ede113a0acc0ad0446288c2ba813b0d5606ec12a83cb09ae36bc10e84f106fe022427a86af0fc615e408e8faf117227b40fd815926e1095605682ac837702b40dd82ac843b288c3648cb0837702b41118a23079636bc26b86c90aea04ec355883b1c0e3ebc34485d50d5e13c43f188c70efa15e40fd8a6b023a07544f6815983764e9a056c0a702b615d425481570fc61ea43c580ad000a08740ac8c5704aa1b4c26b8bf109e20c8411385db0b96231c0108a6a84ab0564002825504f209fe053849084f3056c0ab87e11fb61f8c3cc87a90952029c189929f05261d141c5819f23ee33bc3138621084a0e8c04192671a4a176a0acc0a7015a055c00281590fca12441898b6f16e2095412bc6890a7d05660ab87e30f5212a483f866b02b109560568005014e15d42788f9f0042238210ec0ad0d560014053857509ae13c404480211eb1))))) (q (q (q (ReplayFast.packedGroup 6 0x12b413c807504f609fc2f8822517fa19849bc81cd1e2e068c14786ed121a3c0c166825113c909fe20c827b882e49ca13cc1c31ec508ae0e681a28437058c03cd10f00f2088c115854312d62b5a0d8c1b1010501e68878105044601e4041925f0376150c47681348017002c10d42578016127a12ac00b21a9094e0058bb8848f002c46f423d8016138a11cc00b0d7d08960058bc08447002c47b4201801632b20f6c00b22ed079e0058b8483bf002c49d41c38016168a0ddc00b0ba506e60058ca48357002c924419b801621c20b2c00b231d058e005915682b7002c27e4159801630d20abc00b18d504f60058bae8277002c5e541398016307a09ac00b16e5047e0058c28822b002c543410580162f1a062c00b160d02de0058a04815b002c5e740ab801632ca039c00b185501960058c5c80b3002c4f4405580162722012c00b18b1008e94780e0803b0dcc378401b8d52020a009c4870105002e0098065004a01cc11c800b0ac6432c9848a428027006c00990f4803702b405581570fc23f6c3f486db004a019402a80730472002c2b190cb2612004c00e801b1f5e20ec8aa8521098a208c01181148037004c1e680130156055c3f1875100aa00940328073044e002c00d82b7015a194c11c856321964c2402c86ab11ce0474099832309ae20ec1868def016d02b60098e070d924072055c00b004a158c00e8073232a1aac1ac8f0300b202ac125801309a21bda055c01d0d560d64009839d01473cf47ae4025804a004c6ac40659e9e004e02a800b0026019480280a301a2158c9848225015610cc14b90e7238e01240fe87ff26ce30e2055c0d102b24c241f7903f08be1a6c86290e91be1028e355800b015a0192033c2e104ba4dec7e24065826a0194009805500160a4c03380a306022a8c9338e5f0d024d1c29284cf0cc61062051c2931aaa3bc42f192671859019e355801d004a17f4032851500b20d645d98d1f15fd019602a801d00160c4c78480650d92019c933829307f61d148b493c3035e028a033c6ab0cb601960058025003a01540ab87e30f3204d4784831324ce0a4c1fd8745010645a49e1819f035e028c31c863d271a20ac310867f0dd610941d18509189600562938b7a802701540de801d0016016401286ab013e179c05586010276055c78487e90e6e004c15092670526172c1fd9169044e3e444c793c321f60bbc13b827b00ce019405186c91cbe494400a8c330cfe357a051cc051daa440430b90c521a500563039251114a3cd40628daa802702ac09d831300161aac00e8025020a1b2400985711fbe00541a582a4802b02ac09d8313003a015400580130ae23f7c2b786ab020a1b2411f8f090c020164012801502b626045eb4015802a002c009856f0cfe0154055813b0d56041436481570fc61e64189801d004a188487d837d084a067c0d98ef51abe020c4528508802b004c33c867f015604ec1898627088e0e2c08f401380aa002c055813b0d5604147848313003a04f400a80131fbe058c313863f0c7a047c34d838b01460d2c3fe813919c5058e055813b0626007402a813d002a3f7c00586ab020a1b2411f81570fc61e643008059004a187430f84250fe2056c91683790696020c7ec88a5033e39442af8c6e82b7005414c93632112080441c413d801602ac09d86ab020a1b241898025027a187c14b8fc3054904f602a800b015604ec35581050d9208fc7848313003a180402c809f0bce0094313863d0d36047c1c5922d1262403489488a518760884775411f804a47dc5dd40ab803a002c355856324de135202ac055015503266e580c906e9045655589890a420a1c04f405580160154059c5f51b21015600587bb003a174484a402187e2106a00ec01d00aa066c02a801d004a0a9c00580211cba1a1a010c055003a08fc00e802500aa02cc01082a70016176c08a90a3190617c41708d090cf64334507411580aa0452059c025003a02cc02a8a0e8167002c05386450ad24c4402a801d004a008415380590d5608fc1ac8105214618ec2f882e10cd24c9460740a78ad24c440698295221101560058569004234d408f80a700aa4d1a053c00b023e15a486b8293014e009400e898f1866499c0d640a78376002a02ac43517ee238c4a7402180420c4c08f4021803a029c3438021003a002c36486a50ad21a14973842508f6055c3f18799004a01542d680b30105045600e8686814f007400580a7027a056c08a413d801615a4352811f0d0a4e349a3813d2149047e012801d1ab1029e0058021003a0094053811f13dd04f69a382932321047e2b486a50d0a00942d68489043a30cc65040b3914a1412053c00b1a6a00842b486a50d0a11ec0ab87e30f320074355864500aa122c02585ad0482020c0538dd5027a02cc08f413d803a009445240a7852207b42b64055804a27ba010c00b004201540ad813d0c8a15a49888d9301061a94342847b02ae00740708163052640fc3f08fdb0fc61e6401280a682c7002c35590a30d95056e2b4931101a60a34884413d8016008402a801d022b19142b49311004a35640d692a7253e0fec31a874d0aa501560058569003a364c352868508f61aac02a865b004a33d202ac00b0ad2020c0ab801d004a331c5dd40218042007409a40218042002c2b48d93234644a402a40a792fa25a47fe40558016) (ReplayFast.packedGroup 6 0x1e2070c37b06f20a2c34186350492020a011c05d264202bc05480e10492008c99080af01c202a403c40e18036020c10d891a80f3017472f81c10492218c07080ac80bb397c02a8253027a041403c81b3015a1b2c02e889f06f638741bc827d05161a0c33e868104fe020c21288090a422fbc1de82250f2a03140e487fb0d2a1f52070c38b020a06cc1be86830cfa1a04189827f084a2024070852f20760b9c2df8224827b01e40d9829306f601743654079827a055c03c829306f6017409d40799cbe04f4056805504a60414180805d00f20c0c2148134860704541bd827d1c3a15641de80c50bc20012180c13b02af194c36541498642045209ec6cb033e397c09a805d015a0154129813d029204142ac81570f361e743ca8cc504fa0ddc08a80790626079c27080c48293149c02e90d70d5a4a6494f8225084a189c0a491590e11055e214870918be47a463e8156859701cc03281ed05950b8e14981a30cae197c31382ef0127178c41540558126166c06881051cbe01541804097827618ac0564055826a04ec0568055104202c468b809705c6443c11981e68603024c2cd80d1020a397c17bc225037204d42ae80ad11ea02cc17b42f983ce02cc05640e186fa26841bd40938b364c8406881050366024c29086cb049215449b181d70152038414581a306fa0dec48d86830cfa49a4173827f084a0ec41128bef0159005621480b3002a2fba17bc00505e7443c05840b7816e3dc2178c47f03cd024e0d982ed0036020c049867f076e38cc2c442ed83660a120ddc1bb11d50b8e915878923c90ac608f862b00e509566cb8f3b05623b3a05bcf770a06399a02cc5d904aa02dc410805885a3170c4e142cd83660df2165c47f22dd01be202806e80d710140354071880a01c20adc40502b50b1e20283e0856f10141f3409f881a027a15ac411013d0abe2ef809e855b104c04f42ab880e027a153c40f013d0a9620a809e8547179404f429d8bae027a14dc4ff0a910a6627f8496852b13fc2a2429189fe1112144c4ff07f90a1e27f8fdc8107146404142858a36020a13fc51d010509ee28f808284f310dc0414251887e020a124c53b010508ae2888082836b06d404141b38366020a10dc4930105081e246808284034c241cd41f98d3240ba046c08d07f507d669a8a0083a71a8c6dc409d830e027206bc0d7159106ee2ba88408337136c04f41978cae407c68087ca818f203404140b38aba1a445fc842908fe1efc918915b2075025e2e085cf1d82089203cc6c900f102467a18e5b0a063d1a045c0e91e05022620c840b013d0186664826d1b9d017602e80610d92086a030c05d221e1b240488097214608940448f0906260df4045819f04a6155c03093c326b20c0c31c86e9044e031c24a8b470ade18848788425087a020c0dd85091ca21e6c2e087d280c3024402e809701120c4c1be83991e120fec69e81f50572013405981b5058e33345f08213268a1984030805481670174048809701123c241fd8d3d0626022c1cc91aa81131b2402e8097152a0e4c22880890166499c9388d2e816743cc69e408980ba2a54048809713f24d64551868106e2188c78a82d1213501760b1809100ba022415e8cb70b96494a02ec09101120af4160809506020c0c65b8097020a017412980b301063c5c0cf81e7026a10a40cb40b3a4a639240b187c70bd5022604b80910d920e2c04480b3015a428c11282530aae089c348813505960f2c2be81630f4e499c7ed819b0d81022602e8163011206cc80d93610485022604b8227020a017412980830112067c0f38135031711fc85b408982c60244044837d031602bc7ad41a3863642120c5c05d0632090a04bce5f02c5024604882b506e6022404b40f388ca04b2048c2930d9202440b180791521025e0eb816281230dcc04480911b6e058a048c163012e0a4c082805d04a60a3c1b9809104fa1b24044838b01e60b0c05480af00f2062c72486690c4e48bc3208595189e08943df8795027a020c3c287fb275e07b41008ca68317296c1ac8ef300a9025e149805d051e02240b1809701e70adc121804f03a5025e0b18293051e0dcc17186c9058602bc2e0805d04a60414609866103461484627896b08f20fc40dd4089812e494c08a809706020c0c1118f0901c20bbc1c586c90fa2166c129818b00f203cc2e0813d00aa001426985df0b92022404f91a50449062e1898f0905262d1c3a2938d0b9618840d7806d009211b406740f38b36094c0828079015a04f402a800509a608bc1dd8089129609241128a910c82426204bc223012e0d7c04b80f3057e0dcc151816281e7062c1cc86c9012e0cdc19c816319d203cc12980a906da0fec0e680af040e041403c8f1703220a3c54884cd0846170433081a30a42313c0dd418b86b2025a079c6c90316166c10280f3278601720c5c5f50315025e04b82228317387c334409782c6025c171839913f20af42f182d10455025e3648097040e03cc9e182bf06de0e4c72f8135031640345f38a691b25062e4b5844c812f33a418e8a95071a1b2467481f90b360c7454a8e5f0316041403c809704a24054041827904f606ec7b98429065d09ee1f8912c84a3094c6748521119211cc33485c1078e068e86e8225184202b204bc91d012d062e72f86c919d2327418e8a950626166c129818b25b2)) (q (ReplayFast.packedGroup 6 0x448a04fc00b1a664b0c06d826080fb002c3628dcb1b2e089c00b80f901d23cea00bc00b00fe069403e8f63002e011c17f8e0b1bc60ed47bd84a1200a2f6a03fc0ad1ed101ee03f807b011734c415a8f6280ff002c00688b901163a5408486c51fe6443445185c10d8e2594604822f1d9e01fc69882b5013e4bcc7b485ab12b9042600688b901e602b47b481a50286233c6f18647215502b61558f62811703cc1014055801a044c056400d82120034045805519a105d629389ca8117002c006808b221e1b1c0aec3290b8a2dea045c08b03863a52045c10902fa34c2006c1091a6200340be8e94801b002c0848d3102ea0c940b481c50392443c36392c302ba13640048f8f0be60db479d817b1b2e378c91a800d04b6022c76741c9838a070e0848d311bb6070a0e2cbd90213071474a816902e605e47178de302124f3c88792ce838b05a40798c9c82eb05f474a81751c5e0d940e1c17b1bc506e64558a46835700ac0d541af8d9a325c15d41ab91c61ce20d2d10f0765065e46c890911a905fe7d88f02810b021453e40618eb201820b2cf871a2e08fa0b1c2a3055e248a032c06502ae0564156803f807e33da0accfa30a0639b20abcd4d055a3e920a4d1db05264d6494c8ef106f61994200413da2ba002a09dc005016204e626989be8227044c47c891e822714c40894135971e2c5c2948b1a825f12dc5c7412d883e1c8c4fe4091860e0bf490980908247072c101411f8d8a002a08ac00b0be63392089c527120d042e08580b8820b0c4c46340f38d8e002a070c703025d036647184ba818b443c0098abf011e03640ff40ada42a3dda055c013048902963b6802512f209fa005c00b02c5025e29085270325024e23e8c8e811b3ccc70b4081971e14c47554025804a09fa03ccc5700f20a4c1bb831b25321ab4238837b03ea4b6c7f58279127901e6149837706360dec35680a525b60944471407391ca044c38840659cf63f1c2818fbe80bb335c1528dfa80b3365c73381c51bc50156717817502e634c48038e94807f35142818d4c8017002c1114025a3fa020a010c027005615c401040238a4e065a010c02d052e2f84311801b88e20daa005c16500ba1b24990800b035e006c00e8023020a00840128399011a4f0c7f683091ce220ac3a68f2e804b4c84929852f0125008e005801b003a0e2c0d9819f00aa094c01192531aaa009401f910f047a04d421480ad0c5624543de9254807f156401f402580ba1b2409d40238c0e002c00d837100ba00740d986c90046443c353807300b2009423f806480e71b2405a8d55184e116c880844880b3008c887805504a6156400581b3033e00fe165862b026a10a491881e6804702c400d838b001606cc0cf8acf0159006e00d910f001606cc02c801b0046491c1bb402380ba443c00581b3033e1b2402a825304fa0a4c08285591cbe00fc3e187950f3e1fec7f1813900e646d408f401b801606cc00d8403020a008c032c05504a6156400581b3033e017436481e7012e182c918934d0269008e23f80048037002c0d982f100ba002c0d9819f0d92006c3cd8023020a074421283a30009008e3cd8fe3026a4d34285401b80aa04541898253004604142ac801a80471e143a9805d00aa0454186800b0d92094c0108227064604740f3813b02464114123822503f623bc0fa4021a64210049ac401b815a46e4062400b80ba1b2402a82530036002c1bd8e1d06f209f4149830d063604142ac8e5f007e1efc3c68065221e008c01081d480cb08f43d28059890602c2011c1fb0e220c342a88a49035608f43d24021823a079c23f808080170174010800b0aa236da005c05d004201e402a8253038204142ac86c90a42006c990802308f61a0c1be827d051e00fc42187c300161e7c667813480470174010807900aa094c0e081050ab21b24290838b00364c84011802903460164620811504fa346c01f82470f7e1e543c687fb015619b423f86c100c902ae00581230103128c09a4079a64202bc9b09363211201e40fe92051c9211cc067402380ba1b2402a8021038249a4290838b00364c84129891b094a008c9028a95074219f4340829b05ce2d0417b8104804704142ac831301020df411281b904fa00fc0bf87bf015607b43c281f680430084252802280f30c4c1b792530575016609b81e48047397c01181e700aa094c1e581348047017402a801b0d92094c011831306fa1d1413e81050ab200fc3df87850f1a069c0a492830009008e02e802303f607f400d9321240a2a541ae868106de2c4c30f8291025900fe3068cc50561008e2a9805c80431a0c3a2810506fa09f433f867b0716006c02e86c900aa094c9028e5f00460084247803f091201e402c86270562095c2df83cb01e5016612981050ab209f430687bf0f2a1e143fd80e103da077c8da813902b201648d040e184fa04b489c8335039d01e60828253044a06e4289823908861e9c0f68bd08043006c341874500ba4c8472f80230d920154082837d051e0a2c01080af0152246c42181a51fc207ec03c822503720be409a407980f2070c1f984190dea2f72010c67f0cf6075c0ec81fd03f6218c8d8810f1efe0a6401081c300f30d7c0964023876e0a2200dc05d1cbe008c0eb81d903f601e4176801b03fe003496793591012033a03cc05d2642008c0eb80e103fa) (q (ReplayFast.packedGroup 6 0x47c0178ecf0083192476a8f3b04c63c0c2d482e9043e2b3201ac00b023e005c01a89cb006e17cc2e0802f1386002c35089c71f9a0e040bb838b00823f4201ac9a50016005c02a86c7221e12bc4e5811f138e00dc2fc85f3005e1a541c0804f054201040a58f03006a033c03b87ab030a3d8c6f18e9509422dec4ed89d90a9a4ba201ac02f1d9e082c01b800f033e005c00684171ec634c402180350dbe1b8437287270e8608d411b815b061e15dc25083c3093619dc083842680ab002c00b800f1a8e00dc2f985f9023e271c4e58e2f009e26b44d489af096a12dc2cc404f8016047c00b80370be600bc007838100823b641cb9253057900de005811f005e005c7bc803719521ae402a86790b0900de08f802f1d9e09c413982671e7634c49688f02805f002c362800b002e32a4005800f011e005c0178f790bf23e4411f82a100b212bc0348f77006e3da43ff911b08ce090c1038209042a084c1438f291e060d840d582cf21b21cfc3bd82c7056e0eb42cb8f71213e3dea01bc00b00b2443c00b869f005e3de42fc8f91001e105c7b18d31006e090c7ff84bf009e05148f79082809f378c2508004806f00dc00b84af001a01340278d971bc60394250806b0132056a034c00b002e1b1c34f910f095e17e4007800d1dea3dc403484c3098212f47b1845704864b7402681991bc611340d04069847e0a8400780171ed21ffc23183ad04860b1c104821504263ffc3bc8f291e06046484782cf23c501660058017005e3de42fc898f001e01646a386c70d4201a47bb80bd242a1ffc115844080d3002c00b802f1ef217e44c7800d016212cc7b4841722963d8c69880df08c2440401b842b1e763c0c4ae86b30a6e272a02cc00b002e00bc7bc85f9131e38bc02c8069096a02c2034c00b002e3de42fc808b001a3ddc05e8f69096e242c5c792e9121d01660058017005e3de42fc80591f0e3c0c717898f047e003c0cc8243042a08640378f77017a3edc7b484b700d23ef4324406f9e523c0c71782a1001a07ac25a80690c92181c141933f0e7e0bac83e8ed902a501a65c78f7b0c3e01a4125872280d31d1c0668b1080b3002c35080590332110412182131ecd016600586a11f220034082834c805f002c2e090eb0016170496186c719ce003c6a38f871c5e3c0c0178f3b1daa44047bd92530a8e164476c81351eed00be00585c1258619547bd93291ed2164c097400f8016005c01786c51952003c9618f7901b601646738f871e0601a479d826b0caa3dec9948f690b26270a034c00b002e00bc654800f01b601647c38f030d7219f47bc86c5060e3b541598f7b06fa436c2c880a280b3002c00b802f001e1ae433c80db1ef232a43628ecf0b0a0154138826702fe3cea02ac9c700630b444e0400f8016005c2fc80311d9e2b840058031002e32a4362800f1e521bb4781804900aa01647bd86491a424ab43fa82931b6602dc7ae827b157626c202cc00b1e52005c4e586c5138e32a420f862d052626ca02ac00b002e272c65486c5051a0b9420f8f7a80933b3c1318e81148a3cea007c00b054200c47678017005e1b14733820d001e0124781805704c63a0479d8077082e3c9402a8f631ed20b7402183a71eba17fc39f82808093002c018801719521b14020400f80160a84018801719521b140078f03008345ac28a400f8016005c01789cb0d8a271c0188ecf041a1704733800d00ae016436f8725006a34c403b841700aa3d8c7b48043074e08dc127800f067a4ba201ac03500dd00c600580170bf217043628e67001a1fbc4c78f91047e0a84024891b005a082410a82131e523c0c0208d310062271c4e580590dbe01c403480ed1b2e0ae479d4059a15241a4140828314121cba020c00b002e17e43f78f91131e012401682131e06015c10a8f29042e082411f891b054200bc7338077082e3d8c7b483a700aa01042ff86b10e7e1de414092b31eba3ddc1ce839f0d8e2b7481c40419cce005c017807700aa0b3c150800d007a01046cb8de3057206041a88f3b1c5e3a5407784b71f9e2bac0f98f5d1eee11a478c8f7a80ab040c0808e2f0f56378a018c2a1002e399c0068d3112ba3cec15c90db1b2e3d740728031050243fc0354049802e00bc7338075009a013c6988f631b2e01646f180e5075500be0058017001a22e4451807b00fe0a8402a85f9011608bc767901b04860124017804d009e34c46cb805901ca026c871806a8117003446b407f8016003436281b880ab015403f8f7900f60034451874506fa1bb4781826b04ce3cec7908ece80ff002c7bc800d11461a0436285830f1d0156005807b002e003436385f30d8a4b0c0dc805500fe1a0c18980832072070499189e680ff002c34e80170be61b1c73392c300aa003436281b900f60d841bc874506fa01f433f926105c20d141928e2f0206078c770814c80fb020c565827e80f700344634029a0b601ba00bc00b002e1b14886808b1b9600a4553800b002e443404580291d9e372c3638ff30d8a0c1c05f8f3b04aa191c0cd88b5221e484a014c0c9047d005e045807f00f6027c78180ad1d9e01f4192801705aa0bfc54a802902ce3b6200bc00b015a01fc3628017001603541eb9135076902b6005807f0fe2069405686c725861b1417d84571b960ed4327844d0e823dec5ed8647142a308a056c2d501aa) (ReplayFast.packedGroup 6 0x37ec027801700ae37740078053000600643638f8f1b9a1b14880830700c2016c604406180ae37741838dcd0bb208bc4b290bf1ba5006600c80b080a737ec00b80571bba003c030811f003231cc2ec8c7a8033002c6fd801700ae377408f9101001a0d5400780531bf2006434f86c7052a081c6de8dd704da099c66b8dd319ce3e4473a4061801637ec00b80571bba1b1c3628f8f22020c1c6e692cb00b7076c4cf80c114060c2c03040178016014c08f89c7002e272c058811113824ba48d289c280a7002c36285211bf6005c02980571bba003c02d854b20a6017602b8ddd001a3e3c7f6819105b6335c1368dd680b7002c02d85c90bb203cc6498c690d3a0fd421090f725a216ea02dc00b00b61b1c64685cf19163fa493d91f280b703cc631405784d609d41388dd719ae001c6e940539396014c07989be80a7013c0018005001a13ac2a6852706fe228c6e681871b7e01bc1c38dc702ee06cc496404f8016005c88780cb02aa1b140228dfb0d8e48546fc804f00a6015c2ec817513c5015e4808c7a80a731cc2938c62809f14c429189cb005f32442ec8c98802f002c006801700b5003e00586c5001d005e1538dec801f3b0400b8423001d005e00791010236160c340867924421062007c65d00b9000e53b800b001a00041aa88b909d6003a000c00f009e00040018017000a134c53c800b001a191c02f81110d8a014c01784a100ae016e35b8dfa80af48e45404053801604541fa85f302a2268a017ca851502260c53f4017932600bc2578001009e379c0018e3500d222e400680ff008a3e5c00b81911d3605ac383905902623e0a022c00b00671adc006402f8016003c000804f1bce01a445c8b15005e17ec2fc85f3000a134c2508ab5171e260c55c402f801a152c7cb801700ee06448e89039023e0c247a2826b04e227ea001c001009e003c2a5800d0006061c96c88b90cb2017c6f3817b1a71000e0018001009e003c00680052122011400688b90312152c0de805303aa00bc02b8df8805f017c0f4819f0f6e1e643d1854f03c2191c45c800d031206f40178d4d01d600cc850806a805f00340c4802e80a700346f38e9b1f2a05e445c81891a72014c075803300e239ac0ee810100b604ac14a92150dfe1c0c230847308ee11bc25787770c2a3e247cc8f8d0c6e0fa2038cd4719863bd42578f8901423e3202dc1010e364aba022c5210a4e07a402f91d080070004027800f001a29dc02c8189000600342a593ad20aa00be005864709a602c426181110d8a108453f8a850be64ba45404003801614ac29685210a9600349d68169127e47444c9800300e600bc07a87171a8e18bc323912f0d8a41bc327402f8a9a44bc7438d03033a390a001c647225e0ba454685b28003013c007800d00020cdc1d0839324a60b9c04e800314ee01148b981690312016c038852d0a5601cc495854d005d01ce2a68e8f1b9a3a1c68181250d6501c63b8899280b700348b9818900af351c26180ce808b003419b8393013a0e741b083a105d60b9c1628a9510c6494c0a5838b008a016c02b8521240a0c3436c8a5c80b70d041be4057840e020a022c54b0a4e0a5473c8eb31bf23d5478d8f311f92077407781bf0e26040402b820f1dbe41c43198674800700340008337072602741d082e7152a494c1ce838b009e003c0398189000607542a5819f0366149c15482950ee22642001c00d00020cdc1ce807303120e4c04e83a105ce2a54431925302960e2c007854b14be2654017854d0ee21b6414a830d05990006007800100060014005819f071600340228355073a06cc1548a5c808b13ac45c40038002013c007854b14ee000c45c820300b624fa001c00b001a0d542a58393040a191c0ca800308a24152001c00b00ea00341aa83a105d60b9c1ce9253152a06dc00e808f0d3e18bc08886c5022a1e042658295036a39d406c8bf521fa2b847744001809e003c0008a770006134c005854b001a0d541c98205001600341aa838b103a264c52e80b1127e1c5c0ca80450d8a2a141d48a8103a63102001c001009e003c2a582030005016e0f881211b99000e45c816f0a963c9c37a8dcd1c9e016c0934001809e003c2a591c3001606f4027800f0a9600340b48355073a2a541b080010a4e0a546fc8e451cf203fc6e2800309a6038438a400180160d541ce854b03aa4814341807d00022972037c1e3029e040c770404f801e013c036c4eb000901a60b4805986ae003202ac1b306f5013e005800d117200140078647031e1adc211404992620f72020c2a9036500de35b800a802f34e4152827504da005c7a2904b1e1500be7438d0304d23a3a00bcd3900163b5c137826504e63d147858f970be63ec2007c0f314f90036005800d002e00bc76780370bf2003c45c88a3006b08bc46b400f8016005c01b85f9005e3b3c01a800f0082010e1178bba80832a24007c00b006a005c01b85f3023e00bc7678043001e01047bd40438016005c01b85f9005e2b84767400f8016047c00b80370be600bc7678035008608bc89990fd0c4e08c4114822d001e023c701804f1e06015c0248e811e52187c03a8417050601b47b18f690e7e03f41d385fe809f002c00b80370be600bc61f40438016005c01b85f9023e010c5db800b1ef6005c01b85f90be618b45d94043801600d400b80370be6)))) (q (q (ReplayFast.packedGroup 6 0x7340578a4d016a47340c880f3007e16dc2dd880908ea44f4019811f263a29342dd8809050a108c00b4011801a00ac0198187031a4734014811f263a002415f82e1007e49842b0856b011200340158191084600340198029058600ac4c78009057e0b8408f931d030e06348e6803f24c219fc0c880f31cbe00441fc831d0516003a008c809038e09140238b7b17622da4008823302ae3eaa023c19b0c8e2dda01fc0330ad24522015c00d06ae0026006803f01e601741018009005500fe09e800d00520174079811f0406397c004815d114606ec0b18fa680130034079805d09b2080c01480091cbe047c98e8e29094a443c0198683043a09042da4009801a00a4019811f263a03cc02e82031c521364004804b248e1a147448843043a19341e84029805200fc2568351084500fe02380290dce489c01f4047801a00a43738356805346dc014804709d63fe2023c0f3142500a60798a13001a03cc0c8804f23e610841f98547030e05a4023811f060e000c0298001000a04a426992131c4e349c7aa805b0052444a02dcf571a4e09b41398ef902ca3b12029c30705ea389c7aa84b50d15013e023811f001a03cc07b8307009e0bd400080050c8e466a027cf57054a349a023c0f3008e46dc3238a12808f0034079805d040600ae0158422807f0034079805d09b2443c2a384ad024607fc044815f00c900d649f800512aa257c496803d12be0f2c49689d3006a258c0d387a90f96047c56085d923c900f618786950b9205c42ab824b01261e9c058805702d900d600690950f760a4c02e811f254e253c5608627183217641778f1e806302c4017c4d3000900960d98024804f0b84013402b8dea1d549044027811a440450190428043397c7a0401d9766092c57f401981e62eb200bc073056a00fa009c05f151100460088527171500462919384801f0e740078f8310e6191c83c400f873a003c15a8d38801f21cc1e48e0c800f0f241198b6a8007001c00680370216000a003c00d0032001c007801101e600dc6a7813b23e600ba008c00f0006014c006400f800e000c006910f0096003c0c783510e1a011c37a88a301aa0044252810f002612241b5801d002e050200ec1731d523a8425b8ead139900460068003001e1c340c786f501c603541a880f3000e004488793cf008e1b540348e271c26359467e81bd026e290c6fb802b002e390400e86ef0ef6008473a81af15c23862010d10f0026150471d92b31c8900768988e19047e0a8404d803d1c75005e0068003001e063c1ab80470022290c18a802b023e37dc38680d501a603cc88793cf0096105c0278031094a01c41e880c50c9a3b6c010839e801f0064001800f00b633aa007c019221e001c001800d01e6005c0138e7f1aa2003c6a689cb003a1aec6818d39031a002409184651e2d003e8878035001e047c4e38be720720c247024027801a00dc210401781e6443c0068d19002e340c0b988a300ba26941938d39003a11446a6401d896a15344f140179a3203cc887800d031a080c09184d9037a04fc8eb8cf706ae290c08181e3064a3e3c1048d2705920934396873120ca400c0d480c30a823532003c0190006009c00b800701e6007201ac473009d007602d8ceb003a00d4681405ba21e00340c193cc806b34648878499001a05cc01a805b259a013c2398d4d0156020425a854d0226092c02e8b0e80b7003c211404fa21e388c8a5403582e6350c21084b7001e056c5c7879104961c146e8401da21e00340c684d91bee3e3c923804f001e488420d400780060064003800d031e1b5437a801d060a43b411f401d804e0034001818f1bee0d5c00b910f279e004492383530e1a1bd41a880f3008e1b5438f81ef1486075c5f5801d0576037200bc003001a014c00b402780060064003800d25de00d40c7870d0daa011c00886f501a6009c28692cf06ae37dc8bc923510520cd412d8999053e0aec7a74027801a000c01a870d031e1bd406a80d30daa006400392ef221e012c9e780f300de016c1988335023e01c4376825b25c6488415d80270056004c7e28541050e0dac758809100ea2b84772407595c2288435d8ee880e705647d24071800600340c78011008e42b2037c003006a1ecc006403580060064003800d25de343c01a8d2704e200dc6a74035800e00349778d0f05b601bc02e833b023e33ac7f68d0302e600d445c406f85b60b8408f8d15060d002e558800a80d7044400540698196002a031d11b00150186538800a80bb0d54005405b8d42002a02bc69f001500ce34e800a801f17cc0054007801617e406581110066015c10980071a9e339c007405780161b1402b8d4f1a1e09c469382db060e341c64092d52741015e006870d01a6063c9678357246a043c086936c8067002c00680cb0bf200cc0278053831e1d52027cd4f1a3209ac6934033801a1b542114031a21e2ffc910402f80161b144e381110061003e68b800f083900660318017808a108a007d14b01be096a001c00b0066002c363811f0032005c00184af1bf6272c02b805d1bba373400785471bf215340174019802e37ec8808ddd00ae272a00bc00b0d8a002c36380031bf6005c6fc85290032377400789bf174e17645d640198006005c6fc85291bf6015c4df4017809e001400184af1bf640e45f383091bba015c09c40038016) (q (ReplayFast.packedGroup 6 0x392a01fc029000a001c006800f003e0084008801d00620f2c2ec803f04fa3c34541822f1db900fe003800d001e007c0108011003a00c401f8bdf057900fe01480050796176402a837b08fe067c8b780f315062eac11785270a0e00ee9118bf0806300a42ec800514ea124457a8b6f045e453c34a830f0c5615646b78775102e1bf413e838b00b50076006800f003a124414980471de20b7c691401d8052004401080070bb20014006800f0796007477882c3073a02547c280138bb2004c1178454803b06f4150800d001e000c5ef801d20860b0490e83d31e4a0e9449285af03c200ec073401d801a003c5ef81492202440c00f80a91406341c01f82df1f5e00dc7d640118052001c0028021003e003400790950022383c00e915126b23bc45ef8078803b0f2c2ec862b234244e43d4827d0f9634aa008d0950042001c2ec801f001a003c0798adf0022454438787fb003a08bc960401da2a2007c006800f14ba29f499c91fe800f007400380430062162c0d640438d9e1242018c01d000e008400f800d001e00c472f8b6a806312042de8e5f0b0a2dbc5b68af50d02183a00ed1851e9e1eec240800a800f008400f800d001e001c0d69095090216f42c2864922a2019c4e986810c56173c8118160800f00348818021003e003c0038d59073a12042de85850c92392c7d782d30c56173c0998f9d1dda38041908012800f0084003801d0b9e03cc5d485bd174d0076010801f001a003c0798ba715fa12042de858517562ea43408116800f00a422580050086014400e80071f4d007600680210086440c0078031004e00cc00e8f1c806300a401840518052003401080432206001400782a30b9e2ecc013803300bd010e014800509a600ac0584021803e3d041c08177004227042408e5f01e627144db89bf232e06cc05240218052007c00280431386260c01083cb136d010e014800d0aea05dc7a093210702003c0798043053a009c02884390275010e0148993000a05dc7a093210702007c01089b707961df43e58ae705c62712010c021070100ce006843907ea395a017cae1140e1fcc763402b80d6191a008c00d001e00243e88d410022097a00fca89005200145e680f3003e00ac187800d1396003c02c8bc300660024021805d0bb200bc4358bb1228a20ec0348e8300ca267c5528adf0e32009c0998b1c80cb00a443585d908a601945ba4069805203cc4e5805d107645145d8886b003e1764017805917860024015830f00c6114c5ba8ea300cb15fc617811d0f9607a4171854d0d6a2f22031c00d131e003c4cf80b5154a0c140248bdf15d9017600f8bba8087272c00f804280b3007c01589cb0b9e00bc02189cb0496173c02c87350eba1ed413b81f922420bbc1c58bc910760a4c60c840280b31ea48228bba805f0bd402e401f81e6272c09e802f003e2f32017c029176200bc035800509a62e5a017c97b005604f4640800d001e09740148bb11e3a191c07d402b801a003c584400d80b2018c001802b11ba231c47088c311460c4c10088db0c5603cc46a802f01623b04035800d11b219241518eb51e4605841348d52805f00a4017406380063fe2015c0031ff2018c72f802a80c700a40018063005622e4451800511c2235c46685d90efa1f2c4638ff91006479417188da80c7000c46e402b913a000e014800301e600ac002405f89a602c202ec22124b1016e23f805480b30c9402c40298052016c01480bb00b1016e37380588053016c014811f221e2e4a02dc05b023e00a407984df1759016e0148325023e013a014c05f05e603cc01484df137d00a601480f3221e4854063402980ba176417980290d26017c02d804501e6137c53e822f25822eac06385311a76407c7758ba91ffa189c953823e8053017c17980f30051017e00788e100ba003c45185d91b520bcc079869311aa065c294901f12ea231c7fc8627254e236a02ec05b221e2e3400788d701e6137c5d3405b801e01140348eb50171014e08f805309a22972029c627160a18ac50b8b030097380c149804b2531013e582800f11b900de3168037001e03cc08f88dd175a013c88784df0161013e0798bad001e01b446e4037806e18b408f8b04806f00dc316811f1509012e5ef8e16806f0e14318862d0c4e013c01b8591070a012c318862d0c4e016c3ae87f70d220c3c196814b064a40d4290805d0162015c029847b0995014e348805315e101761878f5e80b7012c3d480370b220e14318862d0c4e0c9469b8053844e047c5e28a35008e381a01bc3850096155c18786310c5a189c01b804f0d220cac3ae87610fae1e4c23d859d07aa014c25880b080a7018c2908832806f012c31685c9006d013e08f838b178a28d494c849c80970e14318862d0c4e1634025811f178a28d4043917a80970c945db885b176a28bc6ac92990a4a0a4c54a867f0cf218e45fa40479de2494c94c4037823e271a015c4eb010900a626f8bb0801b240c0064017830e0032008c1910019003e02e800c8013003401b800d01e600ac00780090322108c8468647215d003e006802b031a12b2004c00d005200cc08f802b263a06340c3819100124734008910117be3fb488282d901ae0b7c340856b0ac216e41bb80f31ffa00c41fa800e802300a408f8009002204f40134011801a00ac0c680290066047c98e81870022) (ReplayFast.packedGroup 5 0x2eac7d6855500364d1a00ec0290002001c113801f0016004c0028695001a00444c78003002a06b42ec8387006a007429085290a4e02c40c992c122a100760148013000e0044006801f0016000c4c78695000a00540d685d9203d005600c81b3033e149c8ac87b680270034007801f0022014c0018007131e03cc000800b044e2bfc57e85d9222e006401181b2802304f4014800301e6000400f800b0022004c1c283a9000a28c45d48087177a0e1c4b080151cbe2db48cb80a480270074008801f0016173c7e64011801a003c1c58011142e0034007883101e6000c000800704760e1c0098948803b00340078b0080230e2c00180f30002001c1c280111462217c11d838712c2004e8e98048802300a4002800d001e001c7c3800301e6000400f800b0b9e00dc1258f230c923b540438efb233600442699212800703cc000801f0016001c006800f073a0dfc0bb8ffd15de0074001813d1f0e3cf42e7824b1e39000e006801f000e002c000800f073a03cc1138ffd003a0dfc57781771c1a000c1088f3c800700a400681770016007c0038001001e0e740798ffd003a38342ec837f15de0e3c87a8385000600240108b3d028e0b5c00980391d45008600088af1d710076014837f001e2bbc0bb90f500c23ae44a683a91266002409e8b2f0bb2008400e8db680432cbc59283cb1f090006014801f001a003c000401d88d63e6c08c80f08033406c9b08017a642003c01689991152068a005c00b150900560cf8040801700a45c18019001a001c814800b0aea263c3f7800f0a96017c02b8015003a44045ef933b1582381c024837700aa39c43418295002e132a00ed029001615d4560801d06862dc200ece071582007c00689c72052002c007857500be009c02b854b000e263c7c887ef007a2efc0048e71009214bc77140158006013a008c02b047d002e001804f00162b045db8029001a003c003813d1f0e08ec4e3801f1c0e03445b88bbf0c922f1401b824b1e46275c00880b3170500460d880a48017397c5604007800e40a45608e5f005200440038ac12052381c005801f176e16f42c280f3178a2dc45df867f0aca00dc00a8024802300a40038ac12052381c005800d138e2e0c00f800f002208bc5828bc50d2a0c3c2ac8e5f16e200f416b8f4d177e04743d380091dfe07a2008c0071509002e006800f1de22f7c0a440078052008400f800d001e001400385750bb200441838f4f0f7600bc1c29321001600740798a1309a6191c0588097156628c4053825900650076014857515c20e140028a2507963b72008c0111cbe00a40088007000a008400f800d001e0074018803f1c62))) (q (ReplayFast.packedGroup 3 0x3c008823f1f22002400080138526012c76a93c3183201341bb909f07bd00060148013001a003c00380091f0e00444c7800301e6000400f800b0c9200644e9800516022ea434a8014803300a400785cf0d223c8c125800515fa005488b40138012001c0068011047e000c005801f001e189c01b862b00962ef2004c0290006001c0068011047e263c3f780f30016089c00f800f0012001400986270c564a9c5d58bb522a2176400c80630366067c018803b0f6d004e01480f30002001c113801f0016004c002830f0d2a0024001800d002208fc4c787ef003a2e9c2ec90af0032018c0d9819f16d211fc0c583cb20ae) (q (ReplayFast.packedGroup 2 0x2712007c00d0002003c4d240098052000400180f3003e001c006800f001204b47a08011131e00144d589af134e1a4400a400580521a540028015137d0046006800700023d040018011190208ec8e98016802300041c040098002000c0048087070100260018007001a003c11f8f91002500060018007001a) (ReplayFast.packedGroup 1 0x47c02280011e820024000800301e6007c0058007001a003c1c0813d131e0014313862b254e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34870 : (runProg 6 (evenMask 217) (s34870,get4 s34870 0) p34870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h40 h44 h64 h79 h84 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s34870 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3999 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5189 u84 84) u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1816,Z5698,Z1816,Z1816⟩,⟨(R Z2716 u84 84),Z7172,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4587 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1044,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1044,Z1044⟩,⟨(R u57 Z2091 57),Z5821,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2962 121),Z7405,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5438 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2306,Z6787,Z2306,Z2306⟩,⟨Z3413,(R Z7591 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z574,(R Z5061 u84 84),Z574,Z574⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5613 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2590,(R (R Z6966 u40 40) u104 104),Z2590,Z2590⟩,⟨Z3663,(R Z7770 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4282 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5234 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5730,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7233 u40 40) u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z272,Z4744,Z272,Z272⟩,⟨Z1076,(R Z5373 u90 90),Z1076,Z1076⟩,⟨(R u44 Z2151 44),(R Z5861 u127 127),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3048 121),(R (R (R Z7463 u40 40) u98 98) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z453,Z4889,Z453,Z453⟩,⟨(R u30 Z1305 30),(R Z5508 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,(R (R Z6824 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3472,Z7631,Z3472,Z3472⟩⟩,⟨⟨Z602,(R (R Z5086 u84 84) u90 90),Z602,Z602⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5629 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2640,Z7019,Z2640,Z2640⟩,⟨Z3756,(R Z7802 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4420 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),Z5268,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z5772,Z1919,Z1919⟩,⟨Z2857,(R (R Z7273 u40 40) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),(R Z4792 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5393 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2232,Z6729,Z2232,Z2232⟩,⟨(R (R Z3234 u61 61) u64 64),Z7506,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4942 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1379,Z5544,Z1379,Z1379⟩,⟨(R Z2449 u79 79),Z6863,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3522,Z7698,Z3522,Z3522⟩⟩,⟨⟨Z654,(R (R (R Z5121 u32 32) u84 84) u96 96),Z654,Z654⟩,⟨Z1718,(R (R Z5645 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2666,Z7051,Z2666,Z2666⟩,⟨Z3806,(R (R Z7836 u40 40) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4455 u32 32) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R Z5318 u90 90),Z969,Z969⟩,⟨Z1977,Z5794,Z1977,Z1977⟩,⟨(R u128 Z2909 128),(R (R Z7354 u28 28) u98 98),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4837 u32 32) u96 96) u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1167 71),(R Z5410 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2250 44),Z6751,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3352,(R (R Z7552 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4986 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1447,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6906,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3577,(R (R Z7742 u28 28) u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5156 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨Z2683,(R Z7131 u28 28),Z2683,Z2683⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4070 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5198 u90 90),Z811,Z811⟩,⟨Z1822,Z5703,Z1822,Z1822⟩,⟨Z2735,(R (R Z7183 u40 40) u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z1050,Z1050⟩,⟨(R u121 Z2117 121),(R Z5837 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z7421,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4870,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5442 u32 32) u96 96) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6795,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,Z7599,Z3425,Z3425⟩⟩,⟨⟨Z580,(R Z5067 u84 84),Z580,Z580⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5617 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),Z6973,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,⟨Z3677,(R (R Z7777 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4298 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,(R (R Z5238 u32 32) u96 96),Z868,Z868⟩,⟨Z1879,Z5750,Z1879,Z1879⟩,⟨Z2826,Z7247,Z2826,Z2826⟩⟩,⟨⟨Z287,(R Z4764 u84 84),Z287,Z287⟩,⟨(R u30 Z1081 30),(R Z5378 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z5866,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R Z3069 u127 127),(R (R Z7469 u40 40) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z460,(R Z4904 u84 84),Z460,Z460⟩,⟨Z1359,(R (R Z5512 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2407,Z6837,Z2407,Z2407⟩,⟨Z3491,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z621,(R Z5093 u84 84),Z621,Z621⟩,⟨(R u1 Z1666 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R (R Z7028 u40 40) u104 104),Z2646,Z2646⟩,⟨Z3776,(R (R (R Z7811 u40 40) u98 98) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4431 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1923,Z5777,Z1923,Z1923⟩,⟨(R Z2872 u127 127),Z7292,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4822,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5397 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2237 u108 108),Z6734,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7522 u28 28),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4953 u32 32) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1388,Z5581,Z1388,Z1388⟩,⟨(R (R Z2453 u79 79) u127 127),Z6872,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3546,(R (R (R Z7707 u40 40) u98 98) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z663,(R (R (R Z5125 u32 32) u84 84) u96 96),Z663,Z663⟩,⟨Z1726,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1726,Z1726⟩,⟨Z2670,(R Z7072 u28 28),Z2670,Z2670⟩,⟨Z3826,(R (R Z7847 u40 40) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4467 u32 32) u96 96) u127 127),Z162,Z162⟩,⟨Z976,(R Z5330 u90 90),Z976,Z976⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2927 u104 104) u118 118),Z7364,(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4842,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5415 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2254 44),Z6758,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3359,(R (R Z7560 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z546,(R (R (R Z4990 u32 32) u96 96) u127 127),Z546,Z546⟩,⟨Z1458,(R (R Z5601 u32 32) u96 96),Z1458,Z1458⟩,⟨(R u121 Z2544 121),Z6919,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3610,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R Z5163 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,(R Z5679 u127 127),Z1791,Z1791⟩,⟨Z2693,Z7144,Z2693,Z2693⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4201 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R Z5203 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u44 Z1833 44),Z5708,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7196,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4635,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R Z5356 u90 90),Z1056,Z1056⟩,⟨(R u121 Z2125 121),(R Z5842 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3029 57),(R Z7444 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5477,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6804,Z2334,Z2334⟩,⟨Z3441,(R Z7611 u98 98),Z3441,Z3441⟩⟩,⟨⟨Z589,(R (R Z5073 u84 84) u90 90),Z589,Z589⟩,⟨(R Z1574 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2620,Z6986,Z2620,Z2620⟩,⟨Z3725,Z7785,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4320 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z880,(R (R Z5242 u32 32) u96 96),Z880,Z880⟩,⟨Z1900,Z5755,Z1900,Z1900⟩,⟨Z2836,Z7258,Z2836,Z2836⟩⟩,⟨⟨Z291,Z4776,Z291,Z291⟩,⟨Z1088,(R Z5382 u90 90),Z1088,Z1088⟩,⟨(R u44 Z2191 44),(R Z5871 u127 127),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u128 Z3102 128),Z7478,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z464,(R Z4918 u84 84),Z464,Z464⟩,⟨Z1369,(R (R Z5516 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2413,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2413,Z2413⟩,⟨Z3503,(R (R Z7679 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z632,(R (R (R Z5102 u32 32) u84 84) u96 96),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7038,Z2655,Z2655⟩,⟨Z3783,Z7822,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4436 u32 32) u96 96),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z943,(R Z5284 u127 127),Z943,Z943⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5782 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R Z2877 u127 127),Z7314,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4829 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5401 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2241,(R Z6738 u28 28),Z2241,Z2241⟩,⟨Z3321,(R Z7529 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z517,Z4970,Z517,Z517⟩,⟨Z1392,(R (R Z5589 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u128 Z2490 128),(R (R Z6877 u40 40) u104 104),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3564,(R (R Z7718 u40 40) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z689,(R Z5146 u84 84),Z689,Z689⟩,⟨Z1736,Z5661,Z1736,Z1736⟩,⟨Z2675,Z7089,Z2675,Z2675⟩,Z3830⟩⟩,⟨⟨⟨Z166,Z4506,Z166,Z166⟩,⟨Z983,(R (R Z5339 u90 90) u127 127),Z983,Z983⟩,⟨(R u71 Z2019 71),Z5803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R (R Z7378 u40 40) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4848 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1189,Z5427,Z1189,Z1189⟩,⟨(R u44 Z2258 44),Z6768,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3378,(R (R Z7573 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z551,Z5018,Z551,Z551⟩,⟨Z1485,(R (R Z5605 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u121 Z2551 121),(R (R Z6927 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z771,(R Z5176 u84 84),Z771,Z771⟩,⟨Z1796,(R Z5686 u127 127),Z1796,Z1796⟩,⟨Z2698,(R (R Z7153 u40 40) u104 104),Z2698,Z2698⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z5222 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5717,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2761,(R (R Z7210 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z266,Z4663,Z266,Z266⟩,⟨Z1070,(R Z5363 u90 90),Z1070,Z1070⟩,⟨Z2136,(R Z5851 u127 127),Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7455,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4884,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5500,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6813 u40 40) u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3447,Z7621,Z3447,Z3447⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5081 u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1590,(R (R Z5625 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2634,Z7003,Z2634,Z2634⟩,⟨Z3735,(R (R Z7790 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4372 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R (R (R Z5246 u32 32) u96 96) u127 127),Z897,Z897⟩,⟨Z1908,Z5761,Z1908,Z1908⟩,⟨Z2848,(R Z7266 u98 98),Z2848,Z2848⟩⟩,⟨⟨Z295,(R (R (R Z4786 u32 32) u90 90) u96 96),Z295,Z295⟩,⟨Z1114,(R Z5387 u90 90),Z1114,Z1114⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨(R (R Z3121 u108 108) u122 122),Z7490,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z477,Z4930,Z477,Z477⟩,⟨Z1374,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1374,Z1374⟩,⟨Z2428,(R (R Z6851 u40 40) u104 104),Z2428,Z2428⟩,⟨Z3515,(R Z7691 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z5117 u32 32) u84 84) u96 96),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1704 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,(R Z7043 u28 28),Z2662,Z2662⟩,⟨Z3789,Z7830,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4447 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),Z5300,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z5786,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7338 u40 40) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4833 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5406 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2246 44),Z6747,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3333,Z7537,Z3333,Z3333⟩⟩,⟨⟨Z523,(R (R Z4982 u32 32) u96 96),Z523,Z523⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5593 u32 32) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),Z6895,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,(R (R Z7726 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5151 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1771,Z5667,Z1771,Z1771⟩,⟨Z2679,Z7112,Z2679,Z2679⟩,Z3837⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4551 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z994 u28 28),(R (R (R Z5343 u32 32) u90 90) u96 96),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z2024 u104 104),Z5812,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z7389 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),(R (R Z5434 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2262 44),Z6778,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3386,(R (R Z7583 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u44 Z559 44),Z5033,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5609 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6946,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3644,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z795,(R Z5183 u84 84),Z795,Z795⟩,⟨Z1808,Z5690,Z1808,Z1808⟩,⟨Z2706,(R (R Z7164 u40 40) u104 104),Z2706,Z2706⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4000 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u79 79) u96 96),(R (R Z5191 u84 84) u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1817,Z5699,Z1817,Z1817⟩,⟨(R Z2717 u84 84),Z7173,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨Z194,Z4595,Z194,Z194⟩,⟨Z1046,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5827 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7409,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4867 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,(R (R Z5439 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2310,(R (R Z6788 u40 40) u104 104),Z2310,Z2310⟩,⟨Z3415,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z575,(R Z5063 u84 84),Z575,Z575⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5614 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),Z6968,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,⟨Z3671,(R (R (R Z7771 u40 40) u98 98) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4286 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R (R Z5235 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5734,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7240 u98 98),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z284,(R (R (R Z4755 u32 32) u84 84) u96 96),Z284,Z284⟩,⟨Z1077,(R Z5374 u90 90),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R Z7466 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z456,Z4891,Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5509 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R Z6829 u28 28),Z2402,Z2402⟩,⟨Z3473,Z7632,Z3473,Z3473⟩⟩,⟨⟨Z611,(R (R (R Z5087 u84 84) u90 90) u127 127),Z611,Z611⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R Z5630 u32 32) u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2643,(R (R Z7022 u40 40) u104 104),Z2643,Z2643⟩,⟨Z3759,(R (R (R Z7803 u40 40) u98 98) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4422 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5270,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1920,(R Z5773 u127 127),Z1920,Z1920⟩,⟨Z2858,(R (R Z7278 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4800 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5394 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2233,Z6731,Z2233,Z2233⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7512 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4943 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1381,Z5552,Z1381,Z1381⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6864 u40 40) u104 104),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1720,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1720,Z1720⟩,⟨Z2667,Z7052,Z2667,Z2667⟩,⟨Z3808,Z7840,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4456 u32 32) u96 96),Z141,Z141⟩,⟨Z971,(R Z5325 u90 90),Z971,Z971⟩,⟨(R u7 Z1990 7),Z5796,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2911,(R Z7355 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z334,Z4838,Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5411 u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2251 44),Z6753,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3353,Z7555,Z3353,Z3353⟩⟩,⟨⟨Z543,(R (R Z4987 u32 32) u96 96),Z543,Z543⟩,⟨(R u30 Z1449 30),(R (R Z5598 u32 32) u96 96),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2538 121),Z6911,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R (R (R (R Z7743 u28 28) u40 40) u98 98) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R Z5158 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨Z2684,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2684,Z2684⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4071 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5199 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1826 44),(R Z5704 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7187,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R Z5352 u90 90),Z1051,Z1051⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z7428,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4873,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5462,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7600 u40 40) u104 104),Z3427,Z3427⟩⟩,⟨⟨Z583,(R Z5068 u84 84),Z583,Z583⟩,⟨Z1553,(R (R Z5618 u32 32) u96 96),Z1553,Z1553⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),Z6976,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,⟨Z3708,Z7779,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4310 u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,(R (R Z5239 u32 32) u96 96),Z875,Z875⟩,⟨Z1894,(R Z5752 u127 127),Z1894,Z1894⟩,⟨Z2827,(R Z7248 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z288,(R (R Z4771 u32 32) u96 96),Z288,Z288⟩,⟨Z1082,(R Z5379 u90 90),Z1082,Z1082⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5867 u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨Z3071,Z7473,Z3071,Z3071⟩⟩,⟨⟨Z461,(R (R Z4905 u84 84) u90 90),Z461,Z461⟩,⟨(R Z1363 u28 28),(R (R Z5513 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,Z6838,Z2409,Z2409⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩,⟨⟨Z623,(R Z5095 u84 84),Z623,Z623⟩,⟨(R u1 Z1668 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2649,Z7034,Z2649,Z2649⟩,⟨Z3778,(R Z7815 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4432 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5277,Z926,Z926⟩,⟨Z1924,(R Z5778 u127 127),Z1924,Z1924⟩,⟨(R Z2873 u127 127),Z7298,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4826 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R Z5398 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2238 u108 108),Z6735,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z7524 u28 28),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z493,Z4962,Z493,Z493⟩,⟨Z1389,(R Z5585 u127 127),Z1389,Z1389⟩,⟨Z2454,Z6873,Z2454,Z2454⟩,⟨Z3547,(R Z7711 u98 98),Z3547,Z3547⟩⟩,⟨⟨Z679,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z679,Z679⟩,⟨Z1729,(R (R Z5650 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2671,Z7076,Z2671,Z2671⟩,⟨Z3827,(R (R Z7848 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4468 u32 32) u96 96) u127 127),Z163,Z163⟩,⟨Z977,(R Z5331 u90 90),Z977,Z977⟩,⟨(R u7 Z1997 7),Z5800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),(R (R Z7365 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4843,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5416 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2255 44),(R (R Z6759 u40 40) u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩,⟨⟨Z547,Z5015,Z547,Z547⟩,⟨Z1461,(R (R Z5602 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6920,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3611,(R Z7751 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5171 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,Z5680,Z1792,Z1792⟩,⟨Z2694,(R Z7146 u98 98),Z2694,Z2694⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4202 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5204 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R Z2745 u61 61),(R (R Z7197 u40 40) u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4639,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1058,(R Z5358 u90 90),Z1058,Z1058⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3030 57),(R Z7447 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5479,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z6807,Z2336,Z2336⟩,⟨Z3443,Z7615,Z3443,Z3443⟩⟩,⟨⟨Z593,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z593,Z593⟩,⟨(R Z1577 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2623,(R (R Z6987 u40 40) u104 104),Z2623,Z2623⟩,⟨Z3729,Z7786,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R (R Z5243 u32 32) u96 96),Z882,Z882⟩,⟨Z1902,Z5756,Z1902,Z1902⟩,⟨Z2839,Z7259,Z2839,Z2839⟩⟩,⟨⟨Z292,Z4777,Z292,Z292⟩,⟨Z1103,(R Z5383 u90 90),Z1103,Z1103⟩,⟨(R u44 Z2194 44),(R Z5872 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u128 Z3104 128),(R (R Z7480 u40 40) u104 104),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z467,(R (R Z4920 u84 84) u127 127),Z467,Z467⟩,⟨Z1370,(R (R Z5517 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2415,(R Z6846 u28 28),Z2415,Z2415⟩,⟨Z3505,(R (R Z7680 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z635,(R Z5110 u84 84),Z635,Z635⟩,⟨(R u65 Z1700 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩,⟨Z3784,(R (R Z7824 u40 40) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4439 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z5292,Z954,Z954⟩,⟨(R (R Z1949 u46 46) u54 54),Z5783,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z7326,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4830 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5402 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2243 44),(R Z6740 u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3325,(R Z7530 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z518,(R (R Z4979 u32 32) u96 96),Z518,Z518⟩,⟨Z1393,(R (R Z5590 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6883,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩,⟨⟨(R Z699 u94 94),(R Z5148 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1738,Z5663,Z1738,Z1738⟩,⟨Z2676,(R (R Z7090 u40 40) u104 104),Z2676,Z2676⟩,Z3831⟩⟩,⟨⟨⟨Z180,(R Z4510 u127 127),Z180,Z180⟩,⟨Z986,(R (R (R Z5340 u32 32) u90 90) u96 96),Z986,Z986⟩,⟨(R u71 Z2021 71),(R Z5806 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R (R Z7383 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4849,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1194,(R (R Z5431 u32 32) u96 96),Z1194,Z1194⟩,⟨(R u44 Z2259 44),(R Z6771 u98 98),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u44 Z553 44),Z5019,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1487,(R (R Z5606 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2556,Z6931,Z2556,Z2556⟩,⟨Z3633,(R Z7756 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z5177 u84 84) u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1797,Z5687,Z1797,Z1797⟩,⟨Z2700,Z7157,Z2700,Z2700⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5225,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5718,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2764,Z7221,Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4671 u127 127),Z268,Z268⟩,⟨Z1072,(R Z5364 u90 90),Z1072,Z1072⟩,⟨(R u44 Z2138 44),(R Z5852 u127 127),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z3034 57),(R (R Z7456 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z436,Z4886,Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5502 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6816,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,(R (R Z7624 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5082 u84 84) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5626 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2635,(R Z7010 u98 98),Z2635,Z2635⟩,⟨Z3737,Z7794,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4374,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5248,Z909,Z909⟩,⟨Z1909,(R Z5767 u127 127),Z1909,Z1909⟩,⟨Z2852,(R (R (R Z7267 u40 40) u98 98) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z296,(R Z4787 u90 90),Z296,Z296⟩,⟨(R Z1123 u94 94),(R Z5388 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2207,Z6718,Z2207,Z2207⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z479,Z4931,Z479,Z479⟩,⟨Z1375,Z5527,Z1375,Z1375⟩,⟨Z2429,Z6854,Z2429,Z2429⟩,⟨Z3517,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1706 u98 98),(R (R (R Z5642 u32 32) u96 96) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2663,(R Z7045 u98 98),Z2663,Z2663⟩,⟨Z3801,Z7831,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4448 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R Z5302 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5787 u127 127),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z7344,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4834 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5407 u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2247 44),Z6748,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3335,(R Z7540 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z529,(R (R Z4983 u32 32) u96 96),Z529,Z529⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5594 u32 32) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2516 57),(R (R Z6896 u40 40) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3572,(R Z7735 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5152 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1773,Z5669,Z1773,Z1773⟩,⟨Z2680,Z7122,Z2680,Z2680⟩,Z3839⟩⟩,⟨⟨⟨Z189,Z4555,Z189,Z189⟩,⟨(R Z996 u28 28),(R (R (R Z5344 u32 32) u90 90) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2083,(R Z5815 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z7390 u40 40) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1205,(R (R Z5435 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u44 Z2264 44),Z6779,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3388,Z7586,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z561 44),Z5044,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5610 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6953,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3645,(R (R (R Z7762 u28 28) u40 40) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z797,(R Z5184 u84 84),Z797,Z797⟩,⟨Z1813,Z5691,Z1813,Z1813⟩,⟨Z2709,(R (R Z7165 u40 40) u104 104),Z2709,Z2709⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4048 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5192 u84 84) u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1818,(R Z5701 u127 127),Z1818,Z1818⟩,⟨(R Z2718 u84 84),Z7179,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4607,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1047,Z1047⟩,⟨(R u121 Z2112 121),Z5830,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7417,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),Z4868,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5440 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6791,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,(R Z7595 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z577,(R Z5064 u84 84),Z577,Z577⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5615 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6969,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3672,(R Z7774 u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4294 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R (R Z5236 u32 32) u96 96),Z859,Z859⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R Z2771 u125 125),Z7242,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z285,(R Z4758 u84 84),Z285,Z285⟩,⟨(R u30 Z1078 30),(R Z5375 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5864,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7467 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z458,(R Z4893 u127 127),Z458,Z458⟩,⟨Z1341,(R (R Z5510 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2403,Z6833,Z2403,Z2403⟩,⟨Z3488,Z7637,Z3488,Z3488⟩⟩,⟨⟨Z615,(R (R (R Z5089 u32 32) u84 84) u96 96),Z615,Z615⟩,⟨Z1659,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1659,Z1659⟩,⟨Z2644,Z7024,Z2644,Z2644⟩,⟨Z3763,(R (R (R Z7809 u40 40) u98 98) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4424 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),Z5271,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1921,Z5774,Z1921,Z1921⟩,⟨Z2863,(R (R Z7284 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),Z4807,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5395 u90 90),Z1129,Z1129⟩,⟨Z2234,Z6732,Z2234,Z2234⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7517 u40 40) u104 104),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4946 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1384,(R Z5571 u127 127),Z1384,Z1384⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6869 u40 40) u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3525,(R (R Z7700 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨Z657,(R (R (R Z5123 u32 32) u84 84) u96 96),Z657,Z657⟩,⟨Z1723,(R (R Z5647 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2668,Z7062,Z2668,Z2668⟩,⟨Z3823,Z7841,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4459 u32 32) u96 96),Z157,Z157⟩,⟨Z973,(R (R Z5326 u90 90) u127 127),Z973,Z973⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 Z2913 128),(R Z7356 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4839,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5412 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2252 44),(R Z6754 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3355,(R (R Z7558 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4988 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u30 Z1450 30),(R (R Z5599 u32 32) u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2541 121),(R (R Z6912 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R (R Z7745 u28 28) u98 98),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z719 7),(R Z5159 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1789,Z5677,Z1789,Z1789⟩,⟨Z2685,Z7139,Z2685,Z2685⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4108,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5201 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1827 44),(R Z5706 u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4623,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R Z5353 u90 90),Z1053,Z1053⟩,⟨(R u121 Z2121 121),Z5840,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3021 57),Z7438,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4874,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5472 u127 127),Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z6800,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,Z7603,Z3428,Z3428⟩⟩,⟨⟨Z584,(R Z5070 u84 84),Z584,Z584⟩,⟨Z1566,(R (R Z5619 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2613,Z6979,Z2613,Z2613⟩,⟨Z3710,(R (R Z7782 u40 40) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4311 u90 90) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,(R (R Z5240 u32 32) u96 96),Z877,Z877⟩,⟨Z1898,Z5753,Z1898,Z1898⟩,⟨Z2830,(R Z7251 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z289,Z4774,Z289,Z289⟩,⟨(R u30 Z1084 30),(R Z5380 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R Z5868 u127 127),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u44 Z3079 44),(R (R Z7474 u40 40) u104 104),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z462,(R (R (R Z4908 u32 32) u84 84) u96 96),Z462,Z462⟩,⟨(R Z1364 u28 28),(R (R Z5514 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2411,(R Z6839 u28 28),Z2411,Z2411⟩,⟨Z3500,(R (R Z7668 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z625,(R Z5096 u84 84),Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5635 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7035,Z2651,Z2651⟩,⟨Z3780,(R Z7817 u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4434 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,Z5278,Z938,Z938⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨(R Z2875 u127 127),Z7301,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4827 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5399 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2239 u108 108),Z6736,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z514,(R (R Z4966 u32 32) u96 96),Z514,Z514⟩,⟨Z1390,(R (R Z5587 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u44 Z2461 44),(R (R Z6875 u40 40) u104 104),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3548,Z7712,Z3548,Z3548⟩⟩,⟨⟨Z680,(R Z5139 u84 84),Z680,Z680⟩,⟨Z1734,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1734,Z1734⟩,⟨Z2672,(R (R Z7077 u40 40) u104 104),Z2672,Z2672⟩,⟨Z3828,Z7852,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z164,Z4474,Z164,Z164⟩,⟨Z980,(R Z5334 u90 90),Z980,Z980⟩,⟨(R u71 Z2016 71),(R Z5801 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z7372 u40 40) u98 98) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4845,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5417 u90 90) u127 127),Z1177,Z1177⟩,⟨(R u44 Z2256 44),Z6766,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3373,Z7566,Z3373,Z3373⟩⟩,⟨⟨Z548,Z5016,Z548,Z548⟩,⟨Z1464,(R (R Z5603 u32 32) u96 96),Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z6921,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7752 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R Z5172 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1793,Z5684,Z1793,Z1793⟩,⟨Z2695,(R (R (R Z7147 u40 40) u98 98) u104 104),Z2695,Z2695⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4203 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5207 u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u44 Z1838 44),Z5711,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2757,Z7202,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4647 u127 127),Z247,Z247⟩,⟨Z1064,(R Z5361 u90 90),Z1064,Z1064⟩,⟨(R u121 Z2128 121),(R Z5846 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4879,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5487 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,(R Z6808 u28 28),Z2339,Z2339⟩,⟨Z3445,(R (R Z7618 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5078 u84 84) u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1578 u32 32),(R (R Z5623 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2626,(R Z6995 u28 28),Z2626,Z2626⟩,⟨Z3732,(R (R Z7788 u40 40) u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4369 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z885,(R (R Z5244 u32 32) u96 96),Z885,Z885⟩,⟨Z1903,Z5759,Z1903,Z1903⟩,⟨Z2842,(R (R Z7260 u40 40) u104 104),Z2842,Z2842⟩⟩,⟨⟨Z293,Z4782,Z293,Z293⟩,⟨Z1105,(R Z5384 u90 90),Z1105,Z1105⟩,⟨(R u44 Z2196 44),Z6714,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3106,(R (R Z7481 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨Z470,(R (R Z4924 u32 32) u96 96),Z470,Z470⟩,⟨Z1372,(R (R Z5518 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2417,(R Z6847 u28 28),Z2417,Z2417⟩,⟨Z3509,Z7685,Z3509,Z3509⟩⟩,⟨⟨Z644,(R (R (R Z5115 u32 32) u84 84) u96 96),Z644,Z644⟩,⟨(R u65 Z1701 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,Z7041,Z2660,Z2660⟩,⟨Z3786,(R (R Z7825 u40 40) u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4440 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z5293,Z958,Z958⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5784,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2885,(R (R Z7327 u40 40) u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4831 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2244 44),Z6742,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩,⟨⟨Z519,(R (R Z4980 u32 32) u96 96),Z519,Z519⟩,⟨Z1430,(R (R Z5591 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,⟨Z3568,(R (R Z7724 u40 40) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5149 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1765,Z5665,Z1765,Z1765⟩,⟨Z2677,Z7101,Z2677,Z2677⟩,Z3833⟩⟩,⟨⟨⟨Z182,Z4523,Z182,Z182⟩,⟨Z989,(R (R (R Z5341 u32 32) u90 90) u96 96),Z989,Z989⟩,⟨(R u71 Z2022 71),Z5809,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z7386,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4853,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1195,(R (R Z5432 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u44 Z2260 44),Z6773,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3384,(R Z7580 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R u44 Z555 44),(R Z5020 u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1490,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1490,Z1490⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,⟨Z3635,(R Z7757 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z780,(R Z5180 u84 84),Z780,Z780⟩,⟨Z1799,Z5688,Z1799,Z1799⟩,⟨Z2703,(R (R Z7158 u40 40) u104 104),Z2703,Z2703⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5719,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R Z7222 u40 40) u104 104),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4738 u32 32) u96 96),Z269,Z269⟩,⟨Z1074,(R Z5366 u90 90),Z1074,Z1074⟩,⟨(R u44 Z2140 44),Z5855,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z3046 121),Z7459,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4887,Z440,Z440⟩,⟨(R Z1282 u90 90),(R Z5505 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6818,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,(R (R Z7625 u40 40) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5083 u84 84) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5627 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨Z2637,Z7016,Z2637,Z2637⟩,⟨Z3738,Z7796,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5249,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,Z5768,Z1911,Z1911⟩,⟨Z2854,(R Z7270 u98 98),Z2854,Z2854⟩⟩,⟨⟨Z298,(R Z4789 u90 90),Z298,Z298⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5389 u90 90) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2226,Z6725,Z2226,Z2226⟩,⟨(R (R Z3232 u61 61) u64 64),Z7495,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z481,Z4932,Z481,Z481⟩,⟨Z1376,(R Z5541 u127 127),Z1376,Z1376⟩,⟨Z2432,(R Z6857 u98 98),Z2432,Z2432⟩,⟨Z3519,(R Z7695 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z652,(R (R (R Z5119 u32 32) u84 84) u96 96),Z652,Z652⟩,⟨Z1713,(R (R Z5643 u32 32) u96 96),Z1713,Z1713⟩,⟨Z2664,Z7047,Z2664,Z2664⟩,⟨Z3803,(R (R Z7834 u40 40) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4451 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5314 u32 32) u90 90) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),(R Z5788 u127 127),(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2903 u40 40) u64 64),Z7347,(R (R Z2903 u40 40) u64 64),(R (R Z2903 u40 40) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4835 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5408 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2248 44),Z6749,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3339,(R Z7544 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z535,(R (R Z4984 u32 32) u96 96),Z535,Z535⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5595 u32 32) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u57 Z2518 57),Z6904,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R Z5153 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,Z5670,Z1777,Z1777⟩,⟨Z2681,(R (R Z7123 u40 40) u104 104),Z2681,Z2681⟩,Z3841⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4559,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1023,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R Z5816 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R (R Z7391 u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4862,Z387,Z387⟩,⟨(R Z1206 u32 32),(R (R Z5436 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u44 Z2266 44),Z6780,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3410,(R Z7588 u28 28),Z3410,Z3410⟩⟩,⟨⟨(R u44 Z564 44),(R Z5046 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5611 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6957,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,(R Z7767 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z799,(R (R Z5186 u84 84) u127 127),Z799,Z799⟩,⟨Z1814,(R Z5692 u127 127),Z1814,Z1814⟩,⟨(R Z2714 u84 84),(R (R Z7166 u40 40) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u44 Z1820 44),Z5702,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2719,Z7182,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4614,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1049,Z1049⟩,⟨(R u121 Z2115 121),(R Z5831 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R (R Z7418 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z410,Z4869,Z410,Z410⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5441 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6793,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R Z7596 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z578,(R Z5066 u84 84),Z578,Z578⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6972 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3675,Z7776,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4296 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R (R Z5237 u32 32) u96 96),Z864,Z864⟩,⟨Z1873,Z5741,Z1873,Z1873⟩,⟨Z2825,(R (R Z7243 u40 40) u104 104),Z2825,Z2825⟩⟩,⟨⟨Z286,(R Z4761 u84 84),Z286,Z286⟩,⟨Z1079,(R Z5376 u90 90),Z1079,Z1079⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5865 u127 127),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z7468,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z459,Z4895,Z459,Z459⟩,⟨Z1358,(R (R Z5511 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2404,(R (R Z6834 u40 40) u104 104),Z2404,Z2404⟩,⟨Z3489,(R Z7646 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z5092 u84 84),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7026,Z2645,Z2645⟩,⟨Z3775,(R (R (R Z7810 u40 40) u98 98) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4427 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5274,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1922,Z5775,Z1922,Z1922⟩,⟨Z2864,(R (R Z7286 u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4813 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5396 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2236 u108 108),Z6733,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7520,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4947 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1387,Z5578,Z1387,Z1387⟩,⟨(R (R Z2452 u79 79) u127 127),Z6871,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3545,Z7702,Z3545,Z3545⟩⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1724,(R (R Z5648 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2669,(R (R Z7063 u40 40) u104 104),Z2669,Z2669⟩,⟨Z3825,(R (R Z7846 u40 40) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4463 u32 32) u96 96),Z160,Z160⟩,⟨Z974,(R (R (R Z5327 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z2922 128),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4840,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5414 u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2253 44),(R Z6756 u98 98),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3357,(R (R Z7559 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4989 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u30 Z1455 30),(R (R Z5600 u32 32) u96 96),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u121 Z2542 121),Z6916,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R Z7747 u28 28) u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R Z5160 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1790,Z5678,Z1790,Z1790⟩,⟨Z2686,(R (R Z7140 u40 40) u104 104),Z2686,Z2686⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5202 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1832 44),(R Z5707 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7193,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4627,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,(R Z5354 u90 90),Z1054,Z1054⟩,⟨(R u121 Z2123 121),Z5841,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R (R Z7439 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4875 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5474,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,(R (R Z6801 u40 40) u104 104),Z2332,Z2332⟩,⟨Z3430,(R Z7606 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z586,(R (R Z5072 u84 84) u127 127),Z586,Z586⟩,⟨Z1572,(R (R Z5620 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2619,Z6981,Z2619,Z2619⟩,⟨Z3713,Z7784,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4319 u32 32) u96 96),Z35,Z35⟩,⟨Z879,(R (R Z5241 u32 32) u96 96),Z879,Z879⟩,⟨Z1899,Z5754,Z1899,Z1899⟩,⟨Z2831,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2831,Z2831⟩⟩,⟨⟨Z290,Z4775,Z290,Z290⟩,⟨(R u30 Z1087 30),(R (R Z5381 u90 90) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7477,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z463,(R Z4911 u84 84),Z463,Z463⟩,⟨(R Z1365 u28 28),(R (R Z5515 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2412,(R Z6842 u28 28),Z2412,Z2412⟩,⟨Z3501,(R (R Z7673 u40 40) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z631,(R Z5097 u84 84),Z631,Z631⟩,⟨(R u1 Z1677 1),(R (R Z5636 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2652,Z7037,Z2652,Z2652⟩,⟨Z3782,(R (R Z7818 u40 40) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4435 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z5282,Z940,Z940⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5780,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2876 u127 127),(R (R Z7302 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4828 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5400 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2240 u108 108),Z6737,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z515,Z4969,Z515,Z515⟩,⟨Z1391,(R (R Z5588 u32 32) u96 96),Z1391,Z1391⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z6876 u40 40) u104 104),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3563,Z7717,Z3563,Z3563⟩⟩,⟨⟨Z683,(R Z5140 u84 84),Z683,Z683⟩,⟨Z1735,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1735,Z1735⟩,⟨Z2673,Z7082,Z2673,Z2673⟩,Z3829⟩⟩,⟨⟨⟨Z165,Z4486,Z165,Z165⟩,⟨Z982,(R Z5335 u90 90),Z982,Z982⟩,⟨(R u71 Z2018 71),Z5802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z7377,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4847,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5418 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u44 Z2257 44),Z6767,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z550 44),Z5017,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1484,(R (R Z5604 u32 32) u96 96),Z1484,Z1484⟩,⟨(R u121 Z2550 121),Z6926,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7753 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z5173 u84 84),Z758,Z758⟩,⟨Z1794,Z5685,Z1794,Z1794⟩,⟨Z2697,Z7152,Z2697,Z2697⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4204 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z5209 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1854,Z5715,Z1854,Z1854⟩,⟨Z2758,Z7209,Z2758,Z2758⟩⟩,⟨⟨Z263,Z4659,Z263,Z263⟩,⟨Z1067,(R (R Z5362 u90 90) u127 127),Z1067,Z1067⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,⟨(R u57 Z3032 57),(R Z7450 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4882 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5489,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6812,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3446,Z7620,Z3446,Z3446⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5080 u84 84) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1579,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1579,Z1579⟩,⟨Z2632,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2632,Z2632⟩,⟨Z3733,(R (R Z7789 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4371 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,(R (R Z5245 u32 32) u96 96),Z887,Z887⟩,⟨Z1905,(R Z5760 u127 127),Z1905,Z1905⟩,⟨Z2843,Z7262,Z2843,Z2843⟩⟩,⟨⟨Z294,(R Z4783 u127 127),Z294,Z294⟩,⟨Z1108,(R Z5386 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2198 44),Z6715,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u128 Z3115 128),(R (R Z7482 u40 40) u104 104),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z473,Z4927,Z473,Z473⟩,⟨Z1373,(R (R Z5519 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2420,Z6850,Z2420,Z2420⟩,⟨Z3512,(R Z7688 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5116 u32 32) u84 84) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u65 Z1703 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z7042,Z2661,Z2661⟩,⟨Z3787,(R (R Z7826 u40 40) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4443 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z5296,Z961,Z961⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R Z5785 u127 127),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z7337,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4832 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5405 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2245 44),(R (R Z6743 u40 40) u104 104),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3327,(R (R Z7534 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z522,(R (R Z4981 u32 32) u96 96),Z522,Z522⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5592 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,(R (R Z7725 u40 40) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5150 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1768,Z5666,Z1768,Z1768⟩,⟨Z2678,(R (R Z7102 u40 40) u104 104),Z2678,Z2678⟩,Z3835⟩⟩,⟨⟨⟨Z185,Z4539,Z185,Z185⟩,⟨(R Z992 u28 28),(R (R (R Z5342 u32 32) u90 90) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2023 71),(R Z5810 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7387,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1201,(R (R Z5433 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u44 Z2261 44),(R (R Z6774 u40 40) u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨Z557,Z5022,Z557,Z557⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5608 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2570,(R (R Z6941 u40 40) u104 104),Z2570,Z2570⟩,⟨Z3642,(R (R (R Z7760 u28 28) u40 40) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z5182 u84 84) u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1805,Z5689,Z1805,Z1805⟩,⟨Z2704,Z7162,Z2704,Z2704⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4270 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),Z5230,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5723,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7232,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4742,Z270,Z270⟩,⟨Z1075,(R (R Z5372 u90 90) u127 127),Z1075,Z1075⟩,⟨Z2145,(R Z5856 u127 127),Z2145,Z2145⟩,⟨(R u121 Z3047 121),(R Z7462 u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z443,(R Z4888 u127 127),Z443,Z443⟩,⟨(R u30 Z1293 30),(R Z5507 u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2347 u125 125),Z6823,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7630,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R Z5085 u84 84) u90 90),Z599,Z599⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5628 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨Z2638,(R (R Z7017 u40 40) u104 104),Z2638,Z2638⟩,⟨Z3739,(R (R (R Z7798 u40 40) u98 98) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5253,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,Z5769,Z1914,Z1914⟩,⟨Z2855,(R Z7271 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z302 7),(R Z4790 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5390 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2230,(R (R Z6726 u40 40) u104 104),Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),Z7499,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R (R Z4939 u32 32) u90 90) u96 96),Z484,Z484⟩,⟨Z1378,Z5542,Z1378,Z1378⟩,⟨Z2438,(R (R (R Z6858 u40 40) u98 98) u104 104),Z2438,Z2438⟩,⟨Z3521,(R Z7696 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z653,(R (R (R Z5120 u32 32) u84 84) u96 96),Z653,Z653⟩,⟨Z1717,(R (R Z5644 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2665,(R (R Z7048 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3805,(R (R Z7835 u40 40) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4452 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R Z5317 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5790,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7348 u40 40) u104 104),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4836 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R Z5409 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2249 44),Z6750,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3351,Z7546,Z3351,Z3351⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4985 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5596 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2521 57),Z6905,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3575,(R Z7740 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R Z5155 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,(R Z5671 u127 127),Z1782,Z1782⟩,⟨Z2682,Z7127,Z2682,Z2682⟩,Z3854⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4579,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1032,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4863,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R (R Z5437 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2295,(R Z6783 u28 28),Z2295,Z2295⟩,⟨Z3412,(R Z7590 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z573,(R (R (R Z5060 u32 32) u84 84) u96 96),Z573,Z573⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5612 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6965,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3651,(R Z7768 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z802,(R Z5187 u84 84),Z802,Z802⟩,⟨Z1815,Z5696,Z1815,Z1815⟩,⟨(R Z2715 u84 84),Z7171,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3996⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34870 ok34870)
