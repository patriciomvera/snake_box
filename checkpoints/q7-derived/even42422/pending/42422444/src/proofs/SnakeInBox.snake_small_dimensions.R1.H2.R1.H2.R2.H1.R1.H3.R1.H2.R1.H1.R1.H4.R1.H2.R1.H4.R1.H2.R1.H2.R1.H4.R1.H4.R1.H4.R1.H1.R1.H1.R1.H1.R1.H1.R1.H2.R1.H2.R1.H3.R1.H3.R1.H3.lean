import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40612 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 7674512144379207122956) (lf 90117)) (node (lf 2885984291) (lf 8043645193033766928412) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 864791189650931766) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789603) (lf 1103496267310956556) (lf 15369789603) (lf 15369789603))) (node (node (lf 13490004101) (lf 3391851) (lf 8781650059574266019860) (lf 13490004101)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 102263037804602) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835915977) (lf 1130534358689366042) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14026940553) (lf 14630871130) (lf 828755801064947750) (lf 14026940553)) (node (lf 105015642841255) (lf 125359358771296) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223433) (lf 1035940071327039564) (lf 6510223433) (lf 6510223433)) (node (lf 2023603) (lf 134703329247300) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 1053962168901124186) (lf 7674728344649111994430) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 9150593961442522431532) (lf 105015911309471) (lf 105015911309471)) (node (lf 52232909840411) (lf 1035947769519194202) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1130534362850115672) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3244351) (lf 828755799320117260) (lf 1597573)) (node (lf 55528894275619) (lf 85767679016988) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 100061330178102) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474179749) (lf 1103489670777962516) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 7305766419586253045782) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 126456320278586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448843) (lf 8043699256020504772672) (lf 5436448843) (lf 5436448843)) (node (lf 129207851638955) (lf 1103503965503078436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14161240211) (lf 1026915282100977708) (lf 8560262118987189125158) (lf 14161240211)) (node (lf 136352328261814) (lf 94563637559340) (lf 136352328261814) (lf 136352328261814)) (node (lf 5839167571) (lf 119852807929940) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 1103490773108179006) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 112160655638556) (lf 7969885260326791331908) (lf 1286173)) (node (lf 1597507) (lf 1035930175722176564) (lf 1597507) (lf 1597507)) (node (lf 794653) (lf 1103458883646619656) (lf 794653) (lf 794653)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 11543150636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 8486511180285328752694) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 1130493676490096662) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 253963) (lf 100064618266635) (lf 828753601236353050) (lf 253963)) (node (lf 12819226791) (lf 13422461000) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 1130514568285077542) (lf 7449960527) (lf 7449960527))) (node (node (lf 10256777044238822162438) (lf 105562176651328) (lf 8781650071668893925418) (lf 10256777044238822162438)) (node (lf 9224227824150619963546) (lf 8412553061706957799468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232775720983) (lf 123153758814292) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303956185305) (lf 1103509465208782916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228112407) (lf 8633850931400998748188) (lf 8191327255104513048646) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 112158642372660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025195727) (lf 1103489669972656136) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195157) (lf 972878683709308936) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 7674701299961603538964) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 12482723892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 864793391492759610) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266394278) (lf 1103503964563554326) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 11543085063) (lf 7010528450110397169700) (lf 1695879)) (node (lf 12550824099) (lf 14630469716) (lf 12550824099) (lf 12550824099)) (node (lf 7449862223) (lf 981894675970048072) (lf 7449862223) (lf 7449862223)) (node (lf 909417) (lf 1130511270018580522) (lf 909417) (lf 909417))) (node (node (lf 1515669) (lf 125351037141003) (lf 999907981276201030) (lf 1515669)) (node (lf 69823350956087) (lf 8265060173910305767468) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865737) (lf 1026943867054456918) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105533) (lf 1103500669518282826) (lf 2105533) (lf 2105533))) (node (node (lf 1581215) (lf 7527091322972686172188) (lf 1581215) (lf 1581215)) (node (lf 125907840311429) (lf 1053965465221333044) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101272273) (lf 1103463281961631756) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 7969903241739952013320) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 8781316788803793485836) (lf 286727)) (node (lf 11208532131) (lf 864776898818342940) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 8633941017687197483062) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15772442819) (lf 1103512759985618956) (lf 15772442819) (lf 15772442819))) (node (node (lf 106507) (lf 3285391) (lf 7305649325995941199894) (lf 106507)) (node (lf 3020201997) (lf 125356540198966) (lf 3020201997) (lf 3020201997)) (node (lf 129206375243971) (lf 981886981804605498) (lf 129206375243971) (lf 129206375243971)) (node (lf 128108541542600) (lf 1130496975964553252) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 15435874315) (lf 909828290939273254) (lf 1812111379)) (node (lf 135802505322663) (lf 15033417824) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085573321) (lf 1117004865827684428) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1053965467167572064) (lf 8191246185913173721150) (lf 102815008792731)) (node (lf 864796144299262110) (lf 1116987274044571692) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 120410684874907) (lf 8634103170363527299168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260675) (lf 1130534363923857512) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3375425) (lf 8560054939110678544396) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1035913683047972892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1035927976699134006) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003056068993060733092) (lf 1130514567077117972) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112710479126669) (lf 3473785) (lf 7969876227838769135638) (lf 112710479126669)) (node (lf 385063) (lf 109964048269376) (lf 385063) (lf 385063)) (node (lf 5436448837) (lf 105558888316992) (lf 5436448837) (lf 5436448837)) (node (lf 9224435015574619766954) (lf 1130534359360454692) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801122323) (lf 1116987274916986924) (lf 1044936280029069354) (lf 46732801122323)) (node (lf 1414164371814629418) (lf 94566456131628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 102157552558725185994768402) (lf 128649974693972) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 1103500668712976446) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361557) (lf 123155772080156) (lf 7969930296323065118788) (lf 10537361557)) (node (lf 6644342851) (lf 981890277923356724) (lf 6644342851) (lf 6644342851)) (node (lf 1826911) (lf 1103464381204840456) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 828747002958528520) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 8560262104693537964044) (lf 2483200005)) (node (lf 127005875298467) (lf 109962706092076) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 1026920779055136822) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777063) (lf 134702523662358) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 10470121500) (lf 891813891624452122) (lf 647215)) (node (lf 532525) (lf 128656283091016) (lf 532525) (lf 532525)) (node (lf 1062962225558880396) (lf 1053947874377547840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 61030076833839) (lf 1130522264866586662) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12282159251) (lf 109960223178824) (lf 972881985465417790) (lf 12282159251)) (node (lf 12685107373) (lf 8043645201829859950636) (lf 12685107373) (lf 12685107373)) (node (lf 52232641470487) (lf 125352782102612) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360888) (lf 1130514570432561222) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302679) (lf 837755296490618908) (lf 8781650087062056714310) (lf 1302679)) (node (lf 55531042054213) (lf 125351037141044) (lf 55531042054213) (lf 55531042054213)) (node (lf 123160269373598) (lf 1103492968507588616) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162391) (lf 7305766411889671651336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3162463) (lf 7674737328758622568468) (lf 319495)) (node (lf 129204361732267) (lf 688180) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560226109437932765320) (lf 8265042167208377647162) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870067985174806694) (lf 1130534358420930582) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 12214255627) (lf 882806693040783396) (lf 7600842271574581133446)) (node (lf 1387137825643986964) (lf 15704342612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040730831) (lf 8265123239698251857992) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 1130514568553513002) (lf 974947) (lf 974947))) (node (node (lf 1515657) (lf 128651921014868) (lf 1044946176573243466) (lf 1515657)) (node (lf 69823216705567) (lf 1008900880974118956) (lf 69823216705567) (lf 69823216705567)) (node (lf 12691900407449987498056) (lf 123153758814294) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058959936815292) (lf 1103509465611436106) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1581213) (lf 8412535038512355262492) (lf 1581213) (lf 1581213)) (node (lf 1026930679425286276) (lf 7084387493895012302902) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 1130493675819008012) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 8560262102494514708488) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 6051225687487578062860) (lf 286739)) (node (lf 11476983971) (lf 9150485866255372320796) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 900819986804178998) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339076) (lf 1130488178797658132) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155211) (lf 3441009) (lf 8560054944608236683286) (lf 1155211)) (node (lf 103915460059277) (lf 12214845494) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314768067) (lf 8634112156672061128762) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 1130507971080994852) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 1138814) (lf 1044936279760633894) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 128658296356966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085524113) (lf 8412724216084984234060) (lf 123709085524113) (lf 123709085524113)) (node (lf 2040053) (lf 138003206307928) (lf 2040053) (lf 2040053))) (node (node (lf 120407194820755) (lf 126452293746699) (lf 7969930293024530235454) (lf 120407194820755)) (node (lf 21475369022) (lf 981884780365135924) (lf 21475369022) (lf 21475369022)) (node (lf 1126020317460381850) (lf 9150621011627589025888) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 7969624018563054534664) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3547567) (lf 909828289194442764) (lf 1335443)) (node (lf 125355869642914) (lf 8265123215508996046876) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 981884780365398070) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029942616135) (lf 1103503964429336596) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 3416479) (lf 8560199059796312801302) (lf 112711552966797)) (node (lf 4228243499) (lf 119859653066816) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 1053947873035190336) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 138001058676774) (lf 15906726061) (lf 15906726061))) (node (node (lf 10182981059645083369476) (lf 100064886947894) (lf 8781532978078582079530) (lf 10182981059645083369476)) (node (lf 105016045559963) (lf 8264961094718503436332) (lf 105016045559963) (lf 105016045559963)) (node (lf 5704933445) (lf 1026940568519524436) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 1130531062570352702) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 136349911810076) (lf 8560262135479863541828) (lf 103914386186381)) (node (lf 13624713411) (lf 918844280247222324) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 1130493675550572552) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 8559982885914686996500) (lf 10000343173)) (node (lf 1035927981061849222) (lf 119858310889516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 1116992771602710582) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407143526599) (lf 1103489670912180246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 837755301926486044) (lf 7305793443383040573466) (lf 1302673)) (node (lf 3691421747) (lf 119860458373196) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 8043699260418551283784) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994799) (lf 1130531060959739942) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659209) (lf 1008918476045942860) (lf 891820490707484740) (lf 10134659209)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 53332287348821) (lf 1117021358502264916) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 1103503967784779846) (lf 2056427) (lf 2056427))) (node (node (lf 12819095707) (lf 981870486713958428) (lf 8560262138778398425162) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 8456405044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1103500665089097736) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 7969876220142187741192) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3342687) (lf 8781541973183208931348) (lf 1368199)) (node (lf 102816082649251) (lf 15301640244) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 102260353433658) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 138001058578458) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957261) (lf 13422911560) (lf 972878685588357156) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 15301640278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966972615) (lf 1008916276150272072) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 1103503965905731626) (lf 2023669) (lf 2023669))) (node (node (lf 972878684649324680) (lf 136348770959444) (lf 1071971072872398928) (lf 972878684649324680)) (node (lf 96114251527134608856825886) (lf 94566456393772) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16711950553) (lf 128651317035094) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563509310) (lf 1103509466014089296) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15101075613) (lf 7527109337371195686940) (lf 15101075613) (lf 15101075613)) (node (lf 56630687899719) (lf 837769592020877366) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778806307) (lf 134702523580428) (lf 6778806307) (lf 6778806307)) (node (lf 3162411) (lf 6051198665889813790732) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 8560027917512914272268) (lf 1106053)) (node (lf 15235113123) (lf 8412634117704157593628) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 8043699250522946633782) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727093284) (lf 1103475377126588436) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 3391859) (lf 936849887629803542) (lf 1155085)) (node (lf 846771849111306380) (lf 12482953274) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634058123378647646346) (lf 7527172407557188288576) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630363545428901930) (lf 1130514568150859812) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 94567328809004) (lf 7969885243834116915238) (lf 10403111059)) (node (lf 12953526455) (lf 15704506474) (lf 12953526455) (lf 12953526455)) (node (lf 1008921229322190992) (lf 8634112166567665778764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 134706147819630) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 100066027552796) (lf 8781623061066245931070) (lf 8043492070650799079562)) (node (lf 17248559295) (lf 864793387331960884) (lf 17248559295) (lf 17248559295)) (node (lf 745549) (lf 1117015861346893920) (lf 745549) (lf 745549)) (node (lf 3547567) (lf 7674512142180183867400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1071957875780075532) (lf 1089541)) (node (lf 125355869642884) (lf 8634085118581622439964) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527523827993837576) (lf 100064014549046) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 65427854647335) (lf 1103512760522489876) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046286980976582794) (lf 3441023) (lf 8560289131788860375062) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 128655746220096) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 105561572687936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 1130511269750145062) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 981886982677020730) (lf 8560199070791429079082) (lf 1237015)) (node (lf 105015911211163) (lf 7084387488397454164012) (lf 105015911211163) (lf 105015911211163)) (node (lf 48933972254741) (lf 1026943867054456916) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 1130517868833275972) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302559) (lf 6862963500321660567580) (lf 8781560015069509140550) (lf 1302559)) (node (lf 14161600707) (lf 1008916274136809524) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664186958) (lf 134702523547656) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3260687) (lf 855785093397463048) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 882806691967041556) (lf 11074117765)) (node (lf 58827831877675) (lf 128654404042796) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 8265006138411358617658) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941351) (lf 1130514567211335702) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 1008892087766876188) (lf 6272640672762163413028) (lf 1433739)) (node (lf 3959873587) (lf 128656551526476) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 1008916274136907848) (lf 6375989323) (lf 6375989323)) (node (lf 131407344681134) (lf 138001058709546) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12416376969) (lf 119856096297044) (lf 1044942878038360132) (lf 12416376969)) (node (lf 35738356244511) (lf 8486403088396713525292) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769431) (lf 1026940568519524438) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056429) (lf 1103512763877933126) (lf 2056429) (lf 2056429))) (node (node (lf 14966841503) (lf 85770363109404) (lf 8781695128555888640080) (lf 14966841503)) (node (lf 125907840311491) (lf 1117012562409111604) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321433) (lf 1103509461182251016) (lf 15101321433) (lf 15101321433)) (node (lf 3244315) (lf 7969885227341442498568) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205138888510980100) (lf 3457381) (lf 8560226080294565445652) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 1032244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99739700883462732043010058) (lf 1053944574500307002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738633) (lf 1130514567479771162) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940489) (lf 688139) (lf 7969885242734605287460) (lf 9731940489)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (node (lf 1712209) (lf 1117002667207360584) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1103512761998884906) (lf 2007219) (lf 2007219))) (node (node (lf 50029859659795) (lf 136348502523990) (lf 1044957171689521246) (lf 50029859659795)) (node (lf 106115691405487) (lf 8265123224305089069100) (lf 106115691405487) (lf 106115691405487)) (node (lf 6376087579) (lf 9150593986731289870426) (lf 6376087579) (lf 6376087579)) (node (lf 17248821441) (lf 1103503968992739416) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075601) (lf 8633913981795782049820) (lf 15101075601) (lf 15101075601)) (node (lf 98531217821735768226848774) (lf 8633913996089433210934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181459491) (lf 1103490769752735756) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 7010429357724455305228) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 7969660049559096819724) (lf 155653)) (node (lf 2886000675) (lf 8412580074508629049372) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 8043645207327418089526) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15772475619) (lf 1130517865075179532) (lf 15772475619) (lf 15772475619))) (node (node (lf 13490069641) (lf 3441003) (lf 6272586621870053474326) (lf 13490069641)) (node (lf 3020251173) (lf 12214501430) (lf 3020251173) (lf 3020251173)) (node (lf 120410416455883) (lf 8265123232001670463546) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835899593) (lf 1103473179177041956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1712273) (lf 15033491552) (lf 855785095410728998) (lf 1712273)) (node (lf 105015642841239) (lf 126458870415456) (lf 105015642841239) (lf 105015642841239)) (node (lf 101553310987325458780586000) (lf 1053954470104957004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 134703463465030) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251082) (lf 119856096591962) (lf 8781532989073698357310) (lf 85232590957989897477251082)) (node (lf 7084410014100092207262) (lf 1008900882987483180) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245066955) (lf 1053962168028708954) (lf 122610245066955) (lf 122610245066955)) (node (lf 3219847) (lf 1103509466953613406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138823) (lf 3277119) (lf 7010528436916257636364) (lf 1138823)) (node (lf 29140078338053) (lf 981870486714220572) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852101) (lf 981884780365381686) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307497435301) (lf 1103490770289606676) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 7969849206241004863510) (lf 81000834017453136398098442)) (node (lf 1062952877763625100) (lf 128655343566906) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921869) (lf 8265060184905422045248) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498250) (lf 1130525563267301412) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 855785095679164458) (lf 7748434236364146507923)) (node (lf 1531963) (lf 981879282806980652) (lf 1531963) (lf 1531963)) (node (lf 6107619411) (lf 123151745466452) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 1130512370872401982) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944730714125) (lf 10469670940) (lf 8191246189211708604484) (lf 15944730714125)) (node (lf 4765294659) (lf 1116994970222805044) (lf 4765294659) (lf 4765294659)) (node (lf 696397) (lf 1130480481410842632) (lf 696397) (lf 696397)) (node (lf 3260681) (lf 7674521149379438624776) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 8191246158425383026700) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 100067101294636) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 8634085132875273601078) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608643239) (lf 1103473178237517846) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 253959) (lf 9060401163) (lf 7010528444612839030810) (lf 253959)) (node (lf 16040452263) (lf 13422477384) (lf 16040452263) (lf 16040452263)) (node (lf 1062963875027697860) (lf 1008911878103760960) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735143) (lf 1103496269055787046) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777044239291965446) (lf 105562176667712) (lf 882809992917844030) (lf 10256777044239291965446)) (node (lf 9224218816401005428890) (lf 9150422824656682041388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 65426915254343) (lf 1035953265466703956) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956185273) (lf 1103512763743715396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 8560262136579375169606) (lf 6375596055)) (node (lf 1613893) (lf 5772050484) (lf 1613893) (lf 1613893)) (node (lf 123710025195679) (lf 1130511267736879112) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227925) (lf 999900281473581064) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3178841) (lf 8560145015501272629268) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 12885426228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107668906121) (lf 7527172404258653405242) (lf 128107668906121) (lf 128107668906121)) (node (lf 8781695141208057757862) (lf 1130525562327777302) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 11543085067) (lf 7305676355290286866468) (lf 1433759)) (node (lf 12550824083) (lf 15033172052) (lf 12550824083) (lf 12550824083)) (node (lf 14027448523) (lf 1008916274136924232) (lf 14027448523) (lf 14027448523)) (node (lf 909393) (lf 1103490771766001706) (lf 909393) (lf 909393))) (node (node (lf 1777813) (lf 125353654517844) (lf 1044943977549987910) (lf 1777813)) (node (lf 69823350956063) (lf 8486421102795223040044) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769417) (lf 1035951066443415638) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007277) (lf 1130522267282505802) (lf 2007277) (lf 2007277))) (node (node (lf 1843359) (lf 819740899725983772) (lf 1843359) (lf 1843359)) (node (lf 1026932878649893058) (lf 1117015860944044084) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17248821465) (lf 1130484879725854732) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 7969930263337716285448) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3473717) (lf 6272568601973985820684) (lf 155659)) (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 9150449851752004452406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772442787) (lf 1130534357749841932) (lf 15772442787) (lf 15772442787))) (node (node (lf 221195) (lf 3309935) (lf 7969732112650693017622) (lf 221195)) (node (lf 1351104630041640972) (lf 126456051843126) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314784459) (lf 8412724206189379584058) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355080093896) (lf 134702523777060) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5570207763) (lf 15436177510) (lf 936849888703545382) (lf 5570207763)) (node (lf 135801968320663) (lf 126459138850916) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709085556937) (lf 8265123241897275113548) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 134704134553680) (lf 1859763) (lf 1859763))) (node (node (lf 102814874558611) (lf 1053965467436007520) (lf 8560181067388035842110) (lf 102814874558611)) (node (lf 864796144030826654) (lf 837769590141796404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1126021967331868874) (lf 9150612004428334268512) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3408193) (lf 855785093665898508) (lf 1204363)) (node (lf 125905692565667) (lf 1053928081825890332) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1053942375477051446) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074083391570215076) (lf 1103496267847827476) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552868493) (lf 3539321) (lf 7674737329858134196246) (lf 112711552868493)) (node (lf 516143) (lf 112163071557696) (lf 516143) (lf 516143)) (node (lf 44535388872717) (lf 981890277923520576) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444022773874507946) (lf 1103475378334548006) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 46732801187861) (lf 102263909990452) (lf 1071957877793341482) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 6863008545114027376684) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14698569923) (lf 136347495612500) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 1103503967247908926) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361549) (lf 125354795368476) (lf 8560226106682844512324) (lf 10537361549)) (node (lf 5033746499) (lf 1026926274868150324) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 7305604282303086018568) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 7305586274501646270484) (lf 4630683653)) (node (lf 127005875364007) (lf 112161729380396) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 1035927978309894198) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805324288199) (lf 138001058545686) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 936849887898239002) (lf 81605370723245044590002182)) (node (lf 532497) (lf 136352864600136) (lf 532497) (lf 532497)) (node (lf 1062963875027648652) (lf 1116998269160849472) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 69826438291535) (lf 1103503965637296166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 1008916276754251848) (lf 999903583229689918) (lf 12282224791)) (node (lf 12685107357) (lf 8486367059599694495788) (lf 12685107357) (lf 12685107357)) (node (lf 65427317907527) (lf 1053968763756265556) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 1103496271203270726) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1564831) (lf 864776894657495068) (lf 8781695123058330501190) (lf 1564831)) (node (lf 55531042086981) (lf 126450682986548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926708908190) (lf 1130514566271811592) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 7969849198544423469064) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3211615) (lf 7969885233938512265236) (lf 581639)) (node (lf 102815948431523) (lf 704564) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262138234951729288) (lf 9150485882748046737466) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 1130493676758532122) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 12214951990) (lf 891813892295540772) (lf 1187857)) (node (lf 169328347742228) (lf 16643981396) (lf 169328347742228) (lf 169328347742228)) (node (lf 13893198023) (lf 981894678385999944) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 1130517867088445482) (lf 974899) (lf 974899))) (node (node (lf 1777801) (lf 128649974677515) (lf 972891881070067792) (lf 1777801)) (node (lf 69823216672815) (lf 1026915279752036396) (lf 69823216672815) (lf 69823216672815)) (node (lf 12691900407449987481672) (lf 125352782102614) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826438225983) (lf 1103512764146368586) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1843357) (lf 8633895967397272535068) (lf 1843357) (lf 1843357)) (node (lf 1026932878448541828) (lf 7379535399074901999670) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 1130494775330652172) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 8781623031379431981064) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 8559982881516640485388) (lf 548883)) (node (lf 12013854883) (lf 918820091528314908) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339044) (lf 1103472078591655956) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1269899) (lf 3457393) (lf 855785094336987158) (lf 1269899)) (node (lf 130303739125901) (lf 105565599039546) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043708269824413548682) (lf 1035930177333149754) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 58830516477995) (lf 1103489671851704356) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 94567328546860) (lf 1071957877524906022) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 136354877866086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008921229322191048) (lf 8634085144969901506636) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007269) (lf 138003608961118) (lf 2007269) (lf 2007269))) (node (node (lf 120409073901723) (lf 1117021359777448042) (lf 8560226103384309628990) (lf 120409073901723)) (node (lf 106115691421881) (lf 1008906378532012084) (lf 106115691421881) (lf 106115691421881)) (node (lf 9224371956382669815962) (lf 1035951068054077536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3178821) (lf 936849886958714892) (lf 1597587)) (node (lf 1026915284114751620) (lf 981870489130188828) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1008906378532274230) (lf 57729796874249) (lf 57729796874249)) (node (lf 61029942616103) (lf 1130525562193559572) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 7969930271034297679894) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 1116998268757901376) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1103486373450989606) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312403) (lf 1008906381418037302) (lf 7969885246033140170794) (lf 10537312403)) (node (lf 103916399583387) (lf 8412535047308448284716) (lf 103916399583387) (lf 103916399583387)) (node (lf 5704933397) (lf 1053962166686400596) (lf 5704933397) (lf 5704933397)) (node (lf 66528440295513) (lf 1130534361105285182) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312397) (lf 10470015004) (lf 7674755370644922777670) (lf 10537312397)) (node (lf 14161584323) (lf 109956800512052) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 1103473177297993736) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 828753600833699860) (lf 11074084997)) (node (lf 1035927981531652230) (lf 123156845821996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035269) (lf 7527136375461634375738) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407143526567) (lf 1130511268676403222) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 918820095219302428) (lf 7969885237237047148570) (lf 1433745)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 8265060189303468556360) (lf 6376005711) (lf 6376005711)) (node (lf 131407344877774) (lf 1103512761730449446) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1237129) (lf 1053954472319729740) (lf 909834889216999492) (lf 1237129)) (node (lf 864795044787617948) (lf 900814489111822380) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 48934106603593) (lf 128651317035092) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 1130525565549002822) (lf 2056411) (lf 2056411))) (node (node (lf 14966579355) (lf 1008892084880834588) (lf 8191327260602071187536) (lf 14966579355)) (node (lf 97926681115943859833552900) (lf 123151745466420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510338137) (lf 1130522262853320712) (lf 6510338137) (lf 6510338137)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3375461) (lf 7674755343157132083220) (lf 1630343)) (node (lf 129205167055019) (lf 15435874356) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 981886979388637242) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274569) (lf 1130507970409906202) (lf 7047274569) (lf 7047274569))) (node (node (lf 139273) (lf 13691347020) (lf 1044936279626416164) (lf 139273)) (node (lf 11437512784544503578646) (lf 15435874390) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040714439) (lf 8634112164368642523208) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 1130525563669954602) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 9329164372) (lf 999917876880851032) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1008900880974135340) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16711885001) (lf 136347898544214) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884026638398) (lf 1130531063778312272) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1581201) (lf 837755298235498524) (lf 1581201) (lf 1581201)) (node (lf 98530627489893313900199942) (lf 8043618185729653817398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181492323) (lf 138001058463756) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 6124985642184786214924) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 6272640659568023879692) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8633995046589074866204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 8265060179407863906358) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909316706469) (lf 1130496974890811412) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 3424627) (lf 972878684648833046) (lf 42334217805837)) (node (lf 1062952877763674276) (lf 119859250413626) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8634058124478159274122) (lf 900825484228100160) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1630361895557480490) (lf 1103496268921569316) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 94567060389932) (lf 8560181054193896308774) (lf 12013723795)) (node (lf 136902151184567) (lf 16644030584) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008921229322158224) (lf 9150639015030982262860) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 138004682702958) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 8781650082664010203198) (lf 8043618172539944263818)) (node (lf 12953559225) (lf 102260219002932) (lf 12953559225) (lf 12953559225)) (node (lf 745501) (lf 9150639029324633423974) (lf 745501) (lf 745501)) (node (lf 3383707) (lf 7969660047360073564168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3293509) (lf 8560145011103226118156) (lf 872488965)) (node (lf 1368103) (lf 1026906485403975708) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 8265123229802647207990) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108203214782563847118798918) (lf 1130534358286712852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7527046286980775231620) (lf 3473791) (lf 6272631660065350516762) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 981890280339488832) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1103490771497566246) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 1008908580441292858) (lf 7969930282029413957674) (lf 47832447049751)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 5704818709) (lf 1035951066443415636) (lf 5704818709) (lf 5704818709)) (node (lf 206716307046488) (lf 1103500669115629636) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2080595991) (lf 7084324429206577840156) (lf 7969930297422576746566) (lf 2080595991)) (node (lf 15235342531) (lf 112155823800372) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 138001058430984) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293455) (lf 882806691161735176) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 891813891221798932) (lf 13221601413)) (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 128106595131529) (lf 8412580091001303466042) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143297191) (lf 1130517865746268182) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 1053928084040663068) (lf 828753601907441700) (lf 1695883)) (node (lf 12550856883) (lf 136353133035596) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 1053952271081701448) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 1103486373719425066) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14563860617) (lf 123151745449995) (lf 1071964475802632260) (lf 14563860617)) (node (lf 69823350956091) (lf 8633977040986658373676) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526426882121) (lf 1035947767908483158) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056381) (lf 1130534361642156102) (lf 2056381) (lf 2056381))) (node (node (lf 1302685) (lf 6863008536317934354460) (lf 8560289168072744091736) (lf 1302685)) (node (lf 125907840344261) (lf 119855223881780) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 1130531058946473992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 8191246156226359771144) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 8781587009179482718228) (lf 9740205138888510980100)) (node (lf 8633913991695816810634) (lf 102266795671606) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 102263037788218) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032777) (lf 1130517866014703642) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187981) (lf 1138772) (lf 7969930278730879074340) (lf 1187981)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436465225) (lf 981896874993287244) (lf 5436465225) (lf 5436465225)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 9060728918) (lf 1071978769453793374) (lf 50031738740763)) (node (lf 106115691405471) (lf 8412697176895033917484) (lf 106115691405471) (lf 106115691405471)) (node (lf 6107586635) (lf 1008926171754922074) (lf 6107586635) (lf 6107586635)) (node (lf 141303889002688) (lf 1103509466550960216) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1008911880251736208) (lf 837755301054070812) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98531217821735768159698950) (lf 9150422830154240180278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 7231790286609372577804) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3375413) (lf 8191020978444014092300) (lf 286725)) (node (lf 3422871587) (lf 8486367050803601473564) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 8265006136212335362102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 1130525561656688652) (lf 15504007363) (lf 15504007363))) (node (node (lf 900799099506311300) (lf 3457387) (lf 8559982887014198624278) (lf 900799099506311300)) (node (lf 3020251149) (lf 12214517814) (lf 3020251149) (lf 3020251149)) (node (lf 129206509478091) (lf 8486484160886587736122) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117020816129425608) (lf 1130494776941264932) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1204243) (lf 15033524320) (lf 882806693175001126) (lf 1204243)) (node (lf 100617327796375) (lf 128657893703776) (lf 100617327796375) (lf 100617327796375)) (node (lf 114912858317001) (lf 1117004865827668044) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 138001998348358) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957988797898440714) (lf 1026943869403299936) (lf 7674737351848366751806) (lf 85232590957988797898440714)) (node (lf 864796144299327662) (lf 8634112148975479734316) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610245066907) (lf 1117012562812010586) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227907) (lf 1130534363252768862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3309887) (lf 7453250294686092181516) (lf 1204359)) (node (lf 55528894341157) (lf 1008892084881096732) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 1008906378532257846) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041039229124) (lf 1130512368053829652) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000834017453136196747268) (lf 3424633) (lf 8191210135125922136086) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 136351925076026) (lf 1433647) (lf 1433647)) (node (lf 5167996997) (lf 8412634137495366893632) (lf 5167996997) (lf 5167996997)) (node (lf 9224444023324234498218) (lf 1103509463061299236) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1220629) (lf 1035922481624170540) (lf 936849888971980842) (lf 1220629)) (node (lf 34638576115755) (lf 1008900880973856812) (lf 34638576115755) (lf 34638576115755)) (node (lf 5839151171) (lf 125351037157460) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 1130514569895690302) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378261) (lf 10469687324) (lf 8560181070686570725444) (lf 1946378261)) (node (lf 5033730115) (lf 102263037575220) (lf 5033730115) (lf 5033730115)) (node (lf 696349) (lf 1103463281693196296) (lf 696349) (lf 696349)) (node (lf 3293449) (lf 7969669054559328321544) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 8560181039900245147660) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 102266124582956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 9150593966940080570422) (lf 119311039013063) (lf 119311039013063)) (node (lf 135805726957799) (lf 1130494776001740822) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 385055) (lf 10470088732) (lf 855785094605422618) (lf 385055)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (node (lf 936861435992506508) (lf 1026926276613275712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735087) (lf 1130517866820010022) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546408279781031942) (lf 1026926277485690944) (lf 891817192172601406) (lf 84023517546408279781031942)) (node (lf 9224227823600260169882) (lf 837764097147093036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106488855) (lf 1053967664244621396) (lf 48934106488855) (lf 48934106488855)) (node (lf 136904835801273) (lf 1130534361507938372) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375858207) (lf 774704906270769180) (lf 8781623065464292442182) (lf 6375858207)) (node (lf 46734412161093) (lf 119852807913524) (lf 46734412161093) (lf 46734412161093)) (node (lf 123160269373646) (lf 1103490769484300296) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277077) (lf 1044936277747367944) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73735) (lf 3277145) (lf 8781505944386189901844) (lf 73735)) (node (lf 90068884532267569981440010) (lf 13422362676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769540) (lf 900822185693216826) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076843046387410583718) (lf 1103509462121775126) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 11543863340) (lf 7969759141945038684196) (lf 1695903)) (node (lf 169328347856932) (lf 15301640276) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448519) (lf 1117002666804428872) (lf 14027448519) (lf 14027448519)) (node (lf 860241) (lf 1130512369530224682) (lf 860241) (lf 860241))) (node (node (lf 12416360585) (lf 126450682986503) (lf 1071965575314260038) (lf 12416360585)) (node (lf 34638576148527) (lf 94563772039212) (lf 34638576148527) (lf 34638576148527)) (node (lf 12691792317210438565960) (lf 1053965465221333078) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007229) (lf 1103503968053215306) (lf 2007229) (lf 2007229))) (node (node (lf 15101075615) (lf 8043600157037493141532) (lf 15101075615) (lf 15101075615)) (node (lf 918844288368394372) (lf 123153758814260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17248821457) (lf 1130485979237498892) (lf 17248821457) (lf 17248821457)) (node (lf 3162407) (lf 8560226073697495678984) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 7305586270103599759372) (lf 286731)) (node (lf 12013838499) (lf 900805693018800156) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 864791192469504054) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 1103464382010146836) (lf 1876069) (lf 1876069))) (node (node (lf 352267) (lf 3375473) (lf 828753600967917590) (lf 352267)) (node (lf 103915460059301) (lf 128655075131446) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416439491) (lf 1008908579568877626) (lf 120410416439491) (lf 120410416439491)) (node (lf 136355080077512) (lf 138001058660388) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1812127763) (lf 15704612970) (lf 972878685722574886) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 136354743648356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912724066449) (lf 9150566957436944203852) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 138002669437008) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 1117015862219309152) (lf 8781541996272953114686) (lf 120407060603027)) (node (lf 860289795624386718) (lf 864791188308672564) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1126021967331868826) (lf 1026943868799320160) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293443) (lf 828739306377019400) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3440961) (lf 882806691430170636) (lf 1335435)) (node (lf 125905692565637) (lf 85770363371548) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1116992771199762486) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1130517865612050452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093893) (lf 3187075) (lf 7969885235038023893014) (lf 112710479093893)) (node (lf 909359) (lf 12885590080) (lf 909359) (lf 909359)) (node (lf 5167947789) (lf 1008911876090396736) (lf 5167947789) (lf 5167947789)) (node (lf 15906726117) (lf 1130496976098770982) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182836931262867980292) (lf 9328820276) (lf 8781505956480817807402) (lf 10182836931262867980292)) (node (lf 1414162721943142426) (lf 7084369473998944649260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698569875) (lf 8456421460) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 1130525565012131902) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684861595) (lf 126454307012636) (lf 8781587035567761784900) (lf 12684861595)) (node (lf 6644359235) (lf 1116998268757737524) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7969687068957837836296) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 7969669061156398088212) (lf 4630814725)) (node (lf 819750800901554310) (lf 11543412780) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 9150639002936354357302) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805324288167) (lf 1103486372377247766) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187979) (lf 85771235524636) (lf 972878684917268506) (lf 1187979)) (node (lf 1369129474180087824) (lf 13690896460) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1695823) (lf 918844280784126024) (lf 1695823) (lf 1695823)) (node (lf 110621361574202983892762670) (lf 1130525563401519142) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 819742003734659206) (lf 112159514853452) (lf 1044939579503476798) (lf 819742003734659206)) (node (lf 12953559213) (lf 9150449846254446313516) (lf 12953559213) (lf 12953559213)) (node (lf 52232641372183) (lf 1117019159478976596) (lf 52232641372183) (lf 52232641372183)) (node (lf 9187586568371679461560) (lf 1130517868967493702) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1826975) (lf 900805692213329948) (lf 8560226109981379395658) (lf 1826975)) (node (lf 97926090784102505085681668) (lf 128649974677556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269275294) (lf 1103496267042521096) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227927) (lf 7305793433487435923464) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3277151) (lf 8191246162823429537812) (lf 1122439)) (node (lf 129204227498147) (lf 14630469684) (lf 129204227498147) (lf 129204227498147)) (node (lf 8560262142083443769480) (lf 8043699252721969889338) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274597) (lf 1130494776270176282) (lf 7047274597) (lf 7047274597))) (node (node (lf 1140957193) (lf 12483387450) (lf 909828290805055524) (lf 1140957193)) (node (lf 1499191) (lf 1032276) (lf 1499191) (lf 1499191)) (node (lf 14966972619) (lf 8634085142770878251080) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1103500667370799146) (lf 811059) (lf 811059))) (node (node (lf 1777849) (lf 128652189450324) (lf 999913478834339920) (lf 1777849)) (node (lf 69823216672799) (lf 1053936877918912556) (lf 69823216672799) (lf 69823216672799)) (node (lf 136904298930377) (lf 126452293746774) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563640414) (lf 1130534361910591562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12953297041) (lf 819740902544556060) (lf 12953297041) (lf 12953297041)) (node (lf 1026932878649892996) (lf 7527109351664846848054) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7181475939) (lf 1103475376589717516) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 5534689831825006821388) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 7010501415318493364236) (lf 548899)) (node (lf 15235080355) (lf 8043699236229295472668) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134550210374361710628) (lf 1103473178103300116) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1400971) (lf 3482023) (lf 882806692101259286) (lf 1400971)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 1053944575842664506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 1103490771363348516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 819749699509993516) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 15436071014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 9150593979034708475980) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 134705745166440) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 94568469331996) (lf 8191327250706466537534) (lf 120409073868947)) (node (lf 12953575613) (lf 1026920777309929524) (lf 12953575613) (lf 12953575613)) (node (lf 794715) (lf 9150639026026098540640) (lf 794715) (lf 794715)) (node (lf 3449251) (lf 828743704423596040) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3195205) (lf 972878683977744396) (lf 1597603)) (node (lf 125355399856260) (lf 8412724189696705167388) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 1026920777310191670) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273252903) (lf 1103509461987557396) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7526974222789667537028) (lf 3383707) (lf 8560226081394077073430) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871749) (lf 105561572671552) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 1130507971215212582) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 918836587893719098) (lf 8560181056392919564330) (lf 10537312389)) (node (lf 105015911276715) (lf 9150404810258172526636) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385285) (lf 1117012562409111636) (lf 5973385285) (lf 5973385285)) (node (lf 1693419988264484952) (lf 1103490773510832196) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12684861581) (lf 774704901304713244) (lf 7969903275824812474438) (lf 12684861581)) (node (lf 15235326147) (lf 109956934729780) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 1130494775062216712) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 8560054943508725055508) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 125355869110316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 864793388674187322) (lf 114912455598217) (lf 114912455598217)) (node (lf 127008828350631) (lf 1103490770423824406) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 85771235786780) (lf 8560181047596826542106) (lf 1695889)) (node (lf 3557187619) (lf 125358016593996) (lf 3557187619) (lf 3557187619)) (node (lf 7449747535) (lf 8633995070778330677320) (lf 7449747535) (lf 7449747535)) (node (lf 131407344877742) (lf 1130534359494672422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1515671) (lf 1117004867103031372) (lf 936856486981271620) (lf 1515671)) (node (lf 1564735) (lf 900814489246040108) (lf 1564735) (lf 1564735)) (node (lf 66526426882133) (lf 136347898544212) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056379) (lf 1103509465343000646) (lf 2056379) (lf 2056379))) (node (node (lf 12819095703) (lf 1035913683047710748) (lf 8560262142076933308496) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 8456421428) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 1103503963624030216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 7453376393276635529224) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3391845) (lf 7969930269934786052116) (lf 1122313)) (node (lf 129205167022243) (lf 15704342580) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979639883) (lf 1008908577555513402) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032805) (lf 1130511268944838682) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957257) (lf 688135) (lf 7305766427282834440228) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 16643981398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16040845519) (lf 1035937873914544200) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1103509463463952426) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 123154362794070) (lf 1044953873154637912) (lf 32437673631771)) (node (lf 96114251522628260181950494) (lf 1026915279752052780) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136354476007624) (lf 8412724223781565628506) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018081) (lf 1103512764549021776) (lf 17249018081) (lf 17249018081))) (node (node (lf 1843345) (lf 8043618171436002656284) (lf 1843345) (lf 1843345)) (node (lf 98531217785703672605851654) (lf 8264979114614571089974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913024035) (lf 1103486371706159116) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 6272559594774731063308) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 828753600296828940) (lf 1204357)) (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 8633995060882726027318) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132933) (lf 134702523645972) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 1044936278686892054) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 123157785346106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 900825484362317888) (lf 1679437) (lf 1679437)) (node (lf 131407546245323) (lf 1130517866685792292) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 94567328825388) (lf 7969930279830390702118) (lf 14161207443)) (node (lf 16711622839) (lf 819749693805723692) (lf 16711622839) (lf 16711622839)) (node (lf 1008921229187940496) (lf 1053954471447314508) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147447) (lf 1103489673596534846) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 8781695118660283990078) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 981886979388424244) (lf 17248559289) (lf 17248559289)) (node (lf 794709) (lf 1117019159881777254) (lf 794709) (lf 794709)) (node (lf 3178761) (lf 8191020976244990836744) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7453376395475658784780) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 8634112140179386712092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 981884782781349942) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798886) (lf 1130488178931875862) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3539327) (lf 7305649328194964455450) (lf 253969)) (node (lf 12819226795) (lf 12885934144) (lf 12819226795) (lf 12819226795)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 1130512369261789222) (lf 7449960551) (lf 7449960551))) (node (node (lf 10256632915856606773254) (lf 1026922978950807610) (lf 8560262121186212380714) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 837764094328520748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 48934106587207) (lf 1053965465221333076) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956299993) (lf 1103503967650562116) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4228112411) (lf 774704903452196892) (lf 8560226107782356140102) (lf 4228112411)) (node (lf 14161633475) (lf 1008918473160097844) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424664121374) (lf 1103486371437723656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326223) (lf 891813890416492552) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 936849887495585812) (lf 11074183301)) (node (lf 58827831861283) (lf 11543756844) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107668971721) (lf 8633941019886220738618) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805189808295) (lf 1103500666028621846) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 7305658340891777351716) (lf 1302663)) (node (lf 12282388643) (lf 13691240524) (lf 12282388643) (lf 12282388643)) (node (lf 6375989319) (lf 1117002666804412488) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 1130507971483648042) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14564139159) (lf 123154631229524) (lf 936857586492899398) (lf 14564139159)) (node (lf 35738356211759) (lf 900814491930394668) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287332425) (lf 1117012562409111638) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105589) (lf 1103496271471706186) (lf 2105589) (lf 2105589))) (node (node (lf 12953313437) (lf 7084369465202851627036) (lf 8781650096957661364312) (lf 12953313437)) (node (lf 112713432342661) (lf 1026943867054456884) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321425) (lf 1103512759717183496) (lf 15101321425) (lf 15101321425)) (node (lf 3178789) (lf 8560181037701221892104) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989884648439812) (lf 3359079) (lf 8191327227616722354196) (lf 1188989884648439812)) (node (lf 8633913990596238000266) (lf 105565330604086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385855918090) (lf 981886979388653626) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 1130525562596212762) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 1106006) (lf 8191327236412815376420) (lf 14026940557)) (node (lf 101717107859607) (lf 128657491050586) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436448841) (lf 1008918473160163404) (lf 5436448841) (lf 5436448841)) (node (lf 2023651) (lf 134702926594110) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707987) (lf 8456421387) (lf 1071984267011932264) (lf 50031738707987)) (node (lf 106115691372703) (lf 8486484153190006341676) (lf 106115691372703) (lf 106115691372703)) (node (lf 6107586587) (lf 1026940570264436826) (lf 6107586587) (lf 6107586587)) (node (lf 3162371) (lf 1130531064315183192) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 7527136358968959959068) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 837769594705231926) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772459235) (lf 1103492968776024076) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 8559955859918876213260) (lf 548869)) (node (lf 3422904355) (lf 8633941003393546321948) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 8412580088802280210486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007331) (lf 1103509461450686476) (lf 15504007331) (lf 15504007331))) (node (node (lf 1138699) (lf 3162479) (lf 6272631657866327261206) (lf 1138699)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 8634058113476532584506) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 1103475378200330276) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1543675923) (lf 15301959780) (lf 891813892429758502) (lf 1543675923)) (node (lf 105015642742935) (lf 136354475212896) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573325) (lf 112158642438220) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 134703731900490) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957989897410068490) (lf 1026943869671735392) (lf 7969885257028256448574) (lf 85232590957989897410068490)) (node (lf 864796144299327646) (lf 9150638997438796218412) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3252619) (lf 1103512766159634536) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3350935) (lf 7969759128750899150860) (lf 1335431)) (node (lf 55528894275589) (lf 1026906483659014172) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120437257) (lf 1026920777310175286) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229092) (lf 1103492969312894996) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 95118293082253) (lf 3449251) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 385067) (lf 12483280954) (lf 385067) (lf 385067)) (node (lf 42336231399437) (lf 918839885556187200) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1103512761596231716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465171) (lf 1053936880133685292) (lf 972878685991010346) (lf 29139004465171)) (node (lf 34638576050203) (lf 1116987273641361452) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839151123) (lf 126450683002964) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 1130517868430622782) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946329101) (lf 119857237147676) (lf 8781541999571487998020) (lf 1946329101)) (node (lf 5570601027) (lf 105558753935412) (lf 5570601027) (lf 5570601027)) (node (lf 630813) (lf 1130484879457419272) (lf 630813) (lf 630813)) (node (lf 3326217) (lf 8191029983444245594120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 8191327223218675843084) (lf 4630618117)) (node (lf 127005338427555) (lf 105564659515436) (lf 127005338427555) (lf 127005338427555)) (node (lf 128107132035271) (lf 1008906380545622070) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407277777095) (lf 1130496975025029142) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647199) (lf 10469212171) (lf 882806692369694746) (lf 647199)) (node (lf 1071961176664260774) (lf 126457259802696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062963875027697804) (lf 8634112159970596012096) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 69826438324327) (lf 1103500667102363686) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10671546515) (lf 109960491597896) (lf 936853188446388286) (lf 10671546515)) (node (lf 12953559227) (lf 864785692092792876) (lf 12953559227) (lf 12953559227)) (node (lf 52232641470535) (lf 1117018059967332436) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854497302812360920) (lf 1103492972668338246) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1302683) (lf 819740897712701468) (lf 8560289158177139441734) (lf 1302683)) (node (lf 55530505183301) (lf 123151745450036) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708908190) (lf 1130512367248523272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326229) (lf 1071957875511640072) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3342681) (lf 7305793440084505690132) (lf 188423)) (node (lf 102816082665643) (lf 13690830900) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 900822185827434554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 1130531059885998102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 1138740) (lf 8560054952304818077732) (lf 1695919)) (node (lf 169328347856916) (lf 15435874388) (lf 169328347856916) (lf 169328347856916)) (node (lf 14966989007) (lf 109959619199048) (lf 14966989007) (lf 14966989007)) (node (lf 202317522337872) (lf 1103492970789290026) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14563844233) (lf 128649974677511) (lf 936859785516154954) (lf 14563844233)) (node (lf 69823216705591) (lf 981879282807242796) (lf 69823216705591) (lf 69823216705591)) (node (lf 12691900403601495457864) (lf 1117015860944044118) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1941693) (lf 1130525565817438282) (lf 1941693) (lf 1941693))) (node (node (lf 1286289) (lf 8264961085922410414108) (lf 1286289) (lf 1286289)) (node (lf 8412634141899923931268) (lf 125352782102580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909264) (lf 1103472078054785036) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 8191327221019652587528) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3359031) (lf 8559964867118130970636) (lf 548875)) (node (lf 15235063971) (lf 900805693153017884) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 900819986669961270) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 614411) (lf 3408241) (lf 7969741119849947774998) (lf 614411)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 1026922978078392378) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 1103486373316771876) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 16644137080) (lf 999900283486847014) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 15301853284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556881) (lf 981896877409255500) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 134704671424600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073885339) (lf 125353654730852) (lf 8560199081786545356862) (lf 120409073885339)) (node (lf 1581121) (lf 100061195714612) (lf 1581121) (lf 1581121)) (node (lf 1126021967331803290) (lf 8634112177562782056544) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 7305541231908302716936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3522881) (lf 891813890684928012) (lf 1597579)) (node (lf 94569074278532) (lf 981870486714236956) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 100064014532662) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 1103500665894404116) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 3219847) (lf 8560181045397803286550) (lf 112711552835717)) (node (lf 3154468903) (lf 12885606464) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082885) (lf 1026926274868314176) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 134702523793446) (lf 15906726093) (lf 15906726093))) (node (node (lf 10182981046450943836164) (lf 128652189450292) (lf 7305793452179133595690) (lf 10182981046450943836164)) (node (lf 105016045559979) (lf 819749695819005996) (lf 105016045559979) (lf 105016045559979)) (node (lf 119860928987282) (lf 1008926169741606996) (lf 119860928987282) (lf 119860928987282)) (node (lf 16577781943) (lf 1103509464806129726) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 128653330300956) (lf 8191327254005001420868) (lf 86322065875085)) (node (lf 13356277955) (lf 105561572507700) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 1103472077786349576) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7305649318299359805448) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 8559964871516177481748) (lf 9463472261)) (node (lf 1035923583015338118) (lf 11543429164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 1053942376819408950) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608413863) (lf 1130507970141470742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 819740903416971292) (lf 1044936278955327514) (lf 1187975)) (node (lf 1466419) (lf 13690912844) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 918844280918343752) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 1103509463195516966) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237141) (lf 981896878281670732) (lf 1071961177267748926) (lf 1237141)) (node (lf 12953559197) (lf 864785694911365164) (lf 12953559197) (lf 12953559197)) (node (lf 1777753) (lf 126452293746772) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 1103500669249847366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10671579287) (lf 85767544537116) (lf 8191327257303536304202) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 136347495596084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 1130517864806744072) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277079) (lf 7674728314962298044424) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3318163) (lf 8560181044298291658772) (lf 1237127)) (node (lf 129205167038635) (lf 15033172020) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 918836587021303866) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500755045) (lf 1130496975293464602) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 139277) (lf 12886040640) (lf 936849888569327652) (lf 139277)) (node (lf 34638307581975) (lf 15033172054) (lf 34638307581975) (lf 34638307581975)) (node (lf 16040714443) (lf 9150593976835685220424) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 1130522265135022122) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139145) (lf 136348502523988) (lf 1044949475108126800) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1116987273641623596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101272265) (lf 1117021358502264918) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640382) (lf 1130525566220091472) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15100780689) (lf 7084387479601361141788) (lf 15100780689) (lf 15100780689)) (node (lf 1630279) (lf 837769591886659638) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 1130496974353940492) (lf 6778806339) (lf 6778806339)) (node (lf 3326247) (lf 5682263784414951669772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7969732107153134878732) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 918834385179476022) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 3359091) (lf 891813891356016662) (lf 1663115)) (node (lf 130303739076749) (lf 12482936890) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478226456714) (lf 1116994970625966138) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 1103492970386636836) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 94567060373548) (lf 7674737338654227218470) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 136355146301546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 941365585509941392) (lf 1008918475173527628) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523817079) (lf 138004280049768) (lf 8523817079) (lf 8523817079))) (node (node (lf 6862900449933387776138) (lf 10469408796) (lf 8560262132181328658494) (lf 6862900449933387776138)) (node (lf 12953575609) (lf 100064014286900) (lf 12953575609) (lf 12953575609)) (node (lf 745557) (lf 1053965466563592288) (lf 745557) (lf 745557)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1044936278015803404) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 1116992771199778870) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 61029808136231) (lf 1130531059751780372) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 8560262110191096102934) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1026926274868330560) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1103489671985922086) (lf 15906480301) (lf 15906480301))) (node (node (lf 85771907383428) (lf 102263910203450) (lf 8781541985277836836906) (lf 85771907383428)) (node (lf 105015911276699) (lf 819749698637578284) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385237) (lf 119855223881812) (lf 5973385237) (lf 5973385237)) (node (lf 206716307161192) (lf 1103496271069052996) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 846763051944411276) (lf 6715389547731715719196) (lf 8560199086184591867974) (lf 846763051944411276)) (node (lf 13624729795) (lf 981894675969933364) (lf 13624729795) (lf 13624729795)) (node (lf 69825364418591) (lf 1130496974085505032) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 7305676339897124077576) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 855785094202769428) (lf 10000375941)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 8043645209526441345082) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805726941383) (lf 1130512368188047382) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 85770967367708) (lf 8560262112390119358490) (lf 1302667)) (node (lf 3557187603) (lf 126457528238156) (lf 3557187603) (lf 3557187603)) (node (lf 5302214727) (lf 109956934828104) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 134702523826218) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1777815) (lf 9060401236) (lf 972885284000301124) (lf 1777815)) (node (lf 35738356244535) (lf 8265042159511796252716) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348809) (lf 1008926169741606998) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105595) (lf 1130531063107223622) (lf 2105595) (lf 2105595))) (node (node (lf 14966579351) (lf 1116978477548339228) (lf 8781623070961850581072) (lf 14966579351)) (node (lf 125907571876035) (lf 1008926169741606964) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179345) (lf 1130525561388253192) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 7674737322161552801800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 8191291198819703324692) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 16643981364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 1026922976333430842) (lf 58829979607107) (lf 58829979607107)) (node (lf 7047258185) (lf 1130512368456482842) (lf 7047258185) (lf 7047258185))) (node (node (lf 663569) (lf 1106004) (lf 7674737337554715590692) (lf 663569)) (node (lf 101717107957927) (lf 1032278) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125297862) (lf 1053952272424058952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007251) (lf 1130531061228175402) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 126450683002891) (lf 1071975470918910040) (lf 50031738724379)) (node (lf 106115691405495) (lf 1116987273641639980) (lf 106115691405495) (lf 106115691405495)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 1130534362313244752) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843393) (lf 8264979100320919928860) (lf 1843393) (lf 1843393)) (node (lf 98531217821732469624815622) (lf 8412553067204515938358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181459523) (lf 1130507969470382092) (lf 7181459523) (lf 7181459523)) (node (lf 3260715) (lf 828743704692031500) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3162431) (lf 7305658327697637818380) (lf 1335429)) (node (lf 29140078338083) (lf 918820094346887196) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 918834387998048310) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307766132901) (lf 1130507970007253012) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 1071957876451164182) (lf 81000833945388945089052676)) (node (lf 1062952877763674252) (lf 125356808634426) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 918839882737614912) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411765419) (lf 1103500666968145956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12013756563) (lf 1008900883859898412) (lf 8191327237512327004198) (lf 12013756563)) (node (lf 16711688377) (lf 837764092583641132) (lf 16711688377) (lf 16711688377)) (node (lf 1728595) (lf 1117004866230616140) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 1130511271360757822) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043618172539877081226) (lf 109961632350236) (lf 7674737355146901635140) (lf 8043618172539877081226)) (node (lf 1153027620231151800) (lf 1008908577555300404) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794701) (lf 1117021358905032810) (lf 794701) (lf 794701)) (node (lf 3211529) (lf 828744803935240200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7674737324360576057356) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 1053928083168247836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 8412724203990356328502) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777123) (lf 1103472078725873686) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 1105931) (lf 6272640667264605274138) (lf 647185)) (node (lf 16040452267) (lf 112163608428616) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 8634085138372831739968) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735147) (lf 1103492970520854566) (lf 8523735147) (lf 8523735147))) (node (node (lf 10256777031044682629126) (lf 1053944576715079738) (lf 8781623050071129653290) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 8043618180232095678508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232775721031) (lf 1117015860944044116) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 1130525565414785092) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6375596059) (lf 8043555121041219354652) (lf 8781587036667273412678) (lf 6375596059)) (node (lf 15235375299) (lf 1117004865827602484) (lf 15235375299) (lf 15235375299)) (node (lf 105785658223678075989245982) (lf 1130507969201946632) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178773) (lf 936849886690279432) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 1044936278552674324) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 12214255668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 9150449853951027707962) (lf 119311039013001) (lf 119311039013001)) (node (lf 9076870068535266394310) (lf 1130522263792844822) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 85771236130844) (lf 828755800930730020) (lf 1433735)) (node (lf 12282388627) (lf 704596) (lf 12282388627) (lf 12282388627)) (node (lf 7449731143) (lf 109959619182664) (lf 7449731143) (lf 7449731143)) (node (lf 7449944145) (lf 1103489672254357546) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220745) (lf 125351037140999) (lf 972886383511928902) (lf 1220745)) (node (lf 35738356211743) (lf 918828887621337132) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526963769429) (lf 119855223881814) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105581) (lf 1130517869235929162) (lf 2105581) (lf 2105581))) (node (node (lf 15100797085) (lf 7379517370382741323804) (lf 8781695132953935151192) (lf 15100797085)) (node (lf 125907571875973) (lf 1035951066443415604) (lf 125907571875973) (lf 125907571875973)) (node (lf 17248821471) (lf 1130534357481406472) (lf 17248821471) (lf 17248821471)) (node (lf 3195173) (lf 8781541966586139164680) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188989885118226438) (lf 3457383) (lf 8781623037976501747732) (lf 1188989885118226438)) (node (lf 8633913991695749628042) (lf 109963377180726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 1008908577555529786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 1103509462390210586) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187977) (lf 1138774) (lf 8781695104366632828964) (lf 1187977)) (node (lf 135802102669479) (lf 14630764634) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223437) (lf 1026932871938080844) (lf 6510223437) (lf 6510223437)) (node (lf 2023635) (lf 138001461477438) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 1035947767908483083) (lf 7305793463174249873470) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 8634085127377715462188) (lf 105015911309487) (lf 105015911309487)) (node (lf 6107521051) (lf 8634112174264247173210) (lf 6107521051) (lf 6107521051)) (node (lf 3187075) (lf 1103512765085892696) (lf 3187075) (lf 3187075))) (node (node (lf 2617548835) (lf 864776895999770652) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 7527136373262611120182) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789635) (lf 1130514566540247052) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p40612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b860659295a52a1e7296fc54d02894b66160807105f20932969c75b0eb20b0404892cf053608e496982f904924b6496f92db1db14b7e3a88b1125bb1b0c58c52db8eaa096455386c715414b663a88a5914ba1b1c52b52d385821d540e5838ca59f1d543a8821104fd4b2631783fa8f170bb41c79248870f1e2c3e7813c84730e1c11c875b0eb20a6c15e92b71e354aae15480690eaa032c94b87b7071e1e1c1c287e905da08f21c3c1cb070d49fe93f87e4a5271d4c94992971eee4a349514387a5924b5474092ab05da4b3c6ef806504720a3c77d82a725a61dfc3e487e5253e3b541838e69070e4b5e0dd813ca5a74aac9648239259e377c0798065051e3bec15382810eaa1c1c37d879d0ffa01dc96982cd007a0e3c71d838902c20b0418952d583564aea955c75525560e12969c065029e4b4603b803d1c754b3e0b48f1aa59b19fc11a5249859a492411e52cb915a1f92964d2c304714b1e45787d6a5871d6c3ac87550ea20a7c1518095057a4b0a962c2a32587082c13f52c189da173a95fc8ad107d4af6268806b037e032c3d987b70efe1e1c42c88430a0616ac1f9423984723c6a95dc7550ea64ae6049819a847308e495bc75503964ad61cb8388a563074494142398eaa4a6c4498efb04720a0c75482851c160b0476a8203054a038c17682fb1cd20164117803125063a040dd810d00d204f411e92a78f9e22243f552a5827a01dc942c7c924ff22b43ce5235915e1f02471c49d08f1224e3aa8751012a4a923c1c4b3092d0e1e082810d2509097604b923484b71e3c3f642398ea62974528823903b249fc7c2423984721d4452c8755148a23949538efb04b6097444983870bda2384471875314a229743c187070df60d54955838507120bb41608ed5062608f43f487870f6e4ac406580f3256705a46ef52b1a51a11d43b98695255f22dc956c8b111014aae1cb8f1aa5531fb4065878f0f754a663aa875325314a9e3aa8751254b0af413d52a3a41a3e123c1c7831d0206ec7348239a5423c6a118c231003e08e2950c75505f64a6e1cb83848f0706e406080bd0eaa1d4c049819b035206840d58e3b1c16010c04e87ab0f061ffc0dc80c5017a1d5494d8389071e0b32061c0c501864a7e101823ca53706e43a980d901ce4a6c94ec5cf1f094a6e3aa8753038606fc7348e81253304640cf5297859a032c3fe9295915a1eca949c7530ea203dc16687fd0efe1ecc06584cf09a22492948c05701654a363a9875109ba1364492cf5b249a3db2449c9250e061bec1aa88930582296c52e8b7b0cd619843388a569127224c3aa838d03b24a347c2528f96d63aa2946c75325172974528927f8b66293a92ac0d101a60e325bec07105822dae104824c924b224c3aa8385063e3c6a449c9250eae1bec3798893063a1d22449c92516d61d1478d47978f2e224a492c92516fa296a5c2c7590e061bcc02980550c552df63358b6b0a9e0d5452e8b638e2e1dbc5acd1ed0e6924965b58a5b25163e2437987590e06189437d8671124a197c21f9254924b1d4c3a88b59124a2e145be83db07ae49fc5b1528b8cf63e22944c073075e101a943c021006a08ba907c055241d4a169418e80a4ff12642398f6c96d72dac93f52838eaa1d4c940c093033d49fe7c08e690ea6293c2a085451f0a3d6c0ec91f189e2173a5bdc71723e12dae17d8f1a870f1d4c5bd859716d50e161c380e30709205607283888f331e6440a5269a4d2205a10ac213042a1c3a3cdc79b116549f638b8770a4c3498440b527b85ce49e645192779162201a3cdc79b11421ce293ac72d0e221ddc18d874aa4e748e401b527180b208ca937c7230ee149b63cd88290721203e4148809916a203a3cac80907221e54416526b916649a645a8804a4cf16745b552658aae0fc48e2489b91361bba931c05d0465498645a88a0a4bf1d5419f834105c209e292ec8a71011496e15e8276a4b30aec13c52578d5e122c261451d8eda1b9c45988b51119144e28980d50a39495633d8a48a4a708341059246a4a30cfc923809504160af413c524f89e248c290ac3b72429493604b84eb076e126a925d24b1fc610647ec474f8eea1d3a925d2431fca10747eb52498fca22b43fe43438eaa0d241a152478eaa0d0a40fc8ad103d49161a68768a48710bc20b8fdca48301cc201523f908a48f644487ce8c971014320c6410c961c3a91dc0db01c200da91cc20d041e1c3a91bc07309d6100a91ac4ed093548ce27a80e8a46307342e3522f8eee1d3a916c72b0e9948ae0198136a45315dc906921090d322b44345227819e03740fd522580da118404252238ada1d3a910c7110e9d487e2ee921d89ce146a90dc7510eaa325290cc06d08b6021290bc8ad10b1485604b84eb0925484e2f287688bb7176c3b452119b9616046eb5209812e0ec490445c989ca01cc21e83af080917162e480e50b89483e036810108aa0212906c1cd2417177427385caa41312bc2718492a40f13942248402a40b1adc38286f724070d443b4434f869e1da2900c2bf04f547fe1088276a3fb1cdc30991fb914621d64588874a3f31c1437b86b70ed147de32d91e0a3eb142428880e8a3e71c5c33286690cd61aec8f8c73723df1dbc8f6c8a123d722d445951e9824206628f3c71d0e71479639c86eb05c9478e16c83570651478610882bb04a9) (q (ReplayFast.packedGroup 6 0x4ede046825e900f22c440353a38ea21d549d153b5916e20664588818a76722243fb53b19cbe4ebe169927aa75b01cc27293ab875e100a9d4c44708114e9e0958cb0a74b229441646cb86b61b2a9d1c211057609fa9d0c4151ce94e7e2e885c4a73b398c3b58e68a627106c958c0cb252b4a5403c526d8db239a263cc7510eaa1d4c643859718f127e64fc812b18f1397e38b8736951b072c95892d500620074961822e902f49b440b419b8eaa1d44551819b15722c641ad8391262620aa0cdca8d033639cc1cb8e7083371d4c3a88afd121a1d540cd4a8d9cbe04e43a8875515462c6438386fb06aa0d9c54683190621066e0e3819b03e2165458248a5914e22929cdc7bb01954b7673992991c9d397e9cc81550ea21d549cc890d0ea638f40e3819b0ea21d545518b1902da07a40f58e5f15722c14574835b0abe393c96e8b16a733392c94c8e70a62722c440c9312a7070b4c17353138ea21d549c18aa2a43709fc76e4c09871e1d443aa8c092732486a664c0690ea21d5494f823d262639ba604c75118120d5c1b38cc898131d44627835b18114e661b08bf8a72f09943fa889f0fd24e5698893938c5e1b4a9c8c7210b5e1dc29c7c2d305c94e2e04987510eaa4e2a9c6c1d107194e2e13e827b0062038c94153898cde47f294cc1cf253106be04987530eaa06ba9c3c0930ea61d5401d803d1bee387c0d7c113035e06729c2c2d906ce0caa948c0fb25214e0e19582d314e94e063a882c526c313a436c48b3916a22cc93e47c18f8222bc3cf528b8ea24a2c9b08238a56b39bc3488e78a42348446d6528b858a4ad4945937f8ea213d436c528b8ea64a2c789537d89d203a29bdc2a705523ab2982c4f50b954b7e0338ef31dca4c140e192dea6f30eac00b53778fd60e329bac4dd09b24d5a17dc75503aa0bec1c6537381f2324a9afc2c526bb1d4436c534d841208ba96ec755063e0c741c252b5a5ba0b143aa92b5058a1d443f5c0e50db11b2e169934c870f0e1c03487b90fd6032c3658244a5bb297411c875126bd1fc645687f09bd34d746f48deea5571d4c3a88ee9249a3b923c3c069055a032c3db87870fd21d441019311255618bc96d92dca6e32c4435f8b14a6df025415e87550ea209ec13f828103fa4aaa9b6c069253e090c31b8ee4a6d7032c9b4d2cf253d4d9e44f87e8a6cb04f4723536381e603bc6d1536194ba4d7e35f8a58a6bb0a241428e888f43227c3d0535b8ea61d446e5924d1b8d4d060349340a6b31a4476053579d82493475e535583d6172a9a9c06701964b4c0a253518ea615342e78ecca69f03dc065534d85ca49a4195534b916a205a9a4c0f301de4b9c3c18da29bf71d4c3a88097249a125c6fd84b31e99331e3a88cc70d8633229a3c2e5268b49e439b534382d236da6f4c2831bd14d0601e8076900f201c172533f8eaa1c1c37d81cb256e0c4c1c6533d9d8218dc7a4533b915e1eaa99cc2ed253d4cde3a987511cda39e431b924d1ced4cd68f58872a6671b0c35e8d82a66303f4997c05901654cb6046806904064c44130932b8fce4ca645787f2a59f4b3c3f4532780d24c42992c4f126194b963d988ad0f51324e048804f016532463aa875119261afc648478389c61e0a3c9c4db09be3d223c7c84901961e4c3de477f8fca1fb43bf878f0f3a211c97253238f0e4c863db80caa63f1b8c775531d81961ecc3db877f0f0e1e7442192e5a5ca01ea98dc0cb07ea1edc98cc89f10854c5e147827aa62b01a40358ebca62707f413f52a1a5423c4a988c203047d1e0e04887530ea21e0a987c3ab0a9a0fea986c7530b9d4c2e018827ea6130af413f529981264a6297ac08d050a03bc0044927a49a3d4a1e0c3c12586224c97a89271db14c1e3a984d509c23bac9068ef2a60b041408692b11cdd4c0e73b924d1cf14c060869228924f08e41e092f525860b043aa81cb07120e341768307124e37ca97ec077000604f2912c0532449249e725807125fa06ec086806701de0a14159808d124e4c0407484cd01961edc3c387cd028a1b8c78684e709ca3c4c2a68f04a603040c97fc6e31e19249e3a88097124e1a4478452fd9ce24bee0f492ba8fff22bc3ff52f9812e4bde27180e8a5eb0b0495b43c183960f02914d22901954bce44f87cca5a71f34967c89f0f6d48a61c387b887830b0407d83c100b20244967807104721d541c4838d01d20e3c18392d525a60a0491452f18dc6373a401c78f100548a63a9922925da483497781bb0dc6396a977c6e31cf54bb69758e7d038638f2975c1bb037e398a972c00707e948a697484cd041201c438186fb001203dc07992291b6e3bac91284e50cbe093a914c0f70ea61d44914924d09ca13c47af8e7b25ca3dba914c0f3041201c43a987510e061bec127865f25d636b497384e32452372c3488afca5d74b340424009855a1d4c3a882cd252e1ff4004806700d61dfc7238e570fe2493413086911cb14ba6045808d1cdd4b9e07b80f31b9d4b4e1048e8d80b208ba1e0c2c101224b3c03882390eb61d643aa87070e0a0a6c96981cb07120e341c782f9060e03ec07492d52522048c7468ed91c9639c415981bb0116133404887050e06019c94b80f701e63c346dd804f09c6139405b923b097a0f02746d2e71d194a4604881b325214b9e1418ed88f9322b43e452e58d22160457e52e380ee) (ReplayFast.packedGroup 6 0xb32604cbf1278a0f0498181c725d206e407280d700ca1d4c3a892c918123a049e881c9039a39a47c2810d251a032c3da87b7115e227c3eb8843030e16047b6924d09363d6c1d083b10a9a0fcc20a8f44981301940e38bf107824f1498192c925d206e407280d70ea61d4460493070d224f8406587b7113e210c70b93e317fa39e40e4924d093638f473b83a1076215349d083f29c2f4f843b586c7039a039406b80650ea61d447b3924d09363d4c1d083b11c2d4f863a9875109c24f829f1c3270eaa1d4c64481c717e24f1497481b900ca032c3da87b70f7222bc44f88890fae210c411837505da07249f1810d0b3605fa9f1cbf127c63962983d2e903721d547379307039207340658e471de61ed43db87b9021a1dac457889f11121f5c3e6886d18f24aac2a6814506ae320263cc76b021a16040c085a10b79302697481b90ea61d440cd8c0905da31e498381c9039a391c779810d26a61dac2a68d830b024aaa63cc32718f14f8626f81cd124d4b269e292e90372393e0e68e731e663b7479681c924da393c065810d0f6a22bc3eb885125921a442c081810b4e11f2964c1b924da032c3db889f10861d4c3a88f25259249341768f2327b315349a947938f263d6c26b8f6ca7ab1ecc06553a98f063c92981c2a705563b7297ad2e91cde4aa61018cc6a5271d4c3a884d909ba4c0a936c7530ea2136426e8f25249a3c8a729ce53056e0ae475a4e539daa0ad47994bf183922fc2493c9271ecd385e9f08f3e99931d4c76e8ee90ed616046c04cbb8c6e4c4262bc691190d2fc60e68bf1038e06e407180d700ca1d443aa8e3d1c8a398c0458c5727aa32ec723827f006a4fe473482b7199203cc6634cc981ca037431786370816395a663d2a9047d32ee5f880e501c61d449368bf11c8a073473193d5038e38f407187530ea232ec72c85810d22360c3b5933f1c9d32ee62b81c71c7a022c07280d700ca1d4c3a8924d0936395c1d083b10c6e394c020841507ea21044578781002e042470781611c95315e07180d70ea21d540fe820304fe391a5f8cc571976331c17781390e0e1bec1aa83171992019407993f917e207347c2808b056a1d5470b8ef3064e29ea70bc1b901ca038c06b87530ea21d5413f827b006a0a0424d929709b63d9a5f8c065056a0bbc07993f91992022c0e381b901c6035c5f88e170ed613849ec4e178ea21d5494993d1050209ea664c2b5038e06e407280e301ae1d445fe8cc90fd2227c41083730ed61b647404bf18ea61d545f88bf2998f4ff462b813901c6073470b8cbb25ea331c9fc8f32a437038c36c4cc7838e39cc045921b03721384663532f8d223b72663c2b700ca03cc06587b7113e1fa411f86bd0c5e331a97ac1c71ce6022c0dc80d101c6035c03287510eaa077407982a927f23ccc2709297050209ec76e92f5050637dc9978e90997704e40e380e3197607349d4933f1ce54ea607181391976385c62b80e50ea24ff49f5921b021a022c0dc80e501c6037403287530ea24ea479380f509a6032c3d987b50f6e22b4457889f0f3a1e043eb88510fd208fc31786dd1e6618dc791924d1e4a16040c081a127fe0e840038405081a01ea9ffc0d101ae019400b8479007200ec24e80b51bed4ea690d8065275208fc3f6886f108e500479284d927fd500607280d70ea61d44926849b1e460e842a684dd07f54ea607280e301ba1d4431786dd1e6618cc31b8f3127523c8a9ffc08b037201943dd80f30195226645888990ddd4fae15b93eaa7fb04e4071933e9c2f4cfc7964cbb98ae04e438386fb06aa0bbc18b8755152231861ad8a7a97fb073473e4bf18eaa2ff42d98bf098af04e40e380e501c6035c3a987070df61d443aa8e6d267e073418b8eb51d9a315c61e85811d82493424d8ebd006a153413f8ead064e2fc41b08c80987b1d4c3aa8c3d06ae0d846444c5781c603943a88c611c2d300e3a98755180632ec1b38c5698c3073476680e302724cfc75a81c71cda1d543b593fd1d5a0c9c0f08c60a7fb073476680e302724cfc75a82b926ea071c736808b0372035c03287510eaa09ec14080f3252d4fee03293f0a7f30394071935c90031e8440053f785020b3203fd2e100fd486e07180d70ea21d540fe820324354fd6032807ea7e73a149f8c03f00ed4fbe31786dca7db019497153eb8db23cca9f4c65b0db9385e36c8ed4835f00ec01e8deb035e385a9f3c065008210b403c53758ea61d449ba53e585723bea744d3c516d63a22964c0e501c6037406b87530ea23c94926849b1e4600d41d0854d259209525b5c0e301ba2daa947c2ed01c6037494753e381ca038c06e80d700ca1d4c3a8924d0936395c01a83a107620954729862f27c310541fa53df8c5e093a952c06525fa21bc3f6823d0022001495252fd80ca1e943e892fca7bb138494652cfa59e090a61ec7530eaa30f41ad8bf2a7b71dac1b953d981960dcc3dc93d79112208a9eac7530ea2136426e8e59249a395a9e9d2f30fb131766048c5c8ff321bc3fc53d19d020c9c77d4837913e20da9e7c235279b082c14f4849904e212293cce5f24f24e3a972d2e501954f2e02c828f2793082c11753c78f6a032a90bc0cb0a06485c3d953c5812a4e8a96cc20925b14f0e02e934ca7830194076809d00f24efe3d087aca77b043409e53bb864e097a9dcc5ab1b19))) (q (ReplayFast.packedGroup 6 0x16d47b383ab099e01943a88f3905da3d9c26780f5011601944218845113e22243db87cf01960abc7668307277a4faa0bcc0090eaa0e341768f6f01ea022c0328751274609fc76681fd04163a8c01f807b0f3a22b43be801702f24daa5fec5b509e63d4c20d83ab01b6133c07a808b00ca1d440de8bfd1de60ac406587b7113e210c79cc3f51d7318bc36a4bfd80ca1d443aa93a304fe3b3410582b5252a3a8a2dac08b0ea61d440df858117fa036407382a505860b1415f8f390b6a3b749f48f25092e12bc24d80f307424e4c75c45b59e7213e45fe82bf05860a9407380d90b0206fc0be808b0ea61d4495b924d092e12bc24d83a1255203cc03287510da618bc75c85b51d793ae603284dd2646019442187e907ea10549888eb8a55316040df808b00ca4fc49558ee101da00ec26e92a8a56f0afc16182a501ce01947748ec101e616d2410c0f309ba18d441145b584061d44369862f047e331c3f485b5113e1fd4410825f05920dc279ccbfd058a0a9407380d90b021d4c3a88f3927d23c947938497093612741d094029e732ff416182a501ce03642c081bf01161d4c3a892b72752493424b849b093a0e841d893931e714aa620a92b09e7306fc04592a91e9a3ce407984dd082a0dca954c1bf0116019407a84d328064aa475e53a980ca1d447af8ec101ea134c1019379a726331a95bcbfd057e037c2c081bf256d2ff63a893610ea21b645fe93790b0206fc04580090eaa133427984ef1e923c94a078f5f071a4fac07a82ed021a15341539352a6f316040df87510db2022c06d84cd09de3c947af8ee901ea4e8c9b78ec097fb1d449b08bfc9bff1d443aa809504fe009ca064bfd8ea250745fe82b127ca16040df817d011601943a893eb1ebe043407a84d301961ecc3da87b7115a22bc44f88590fae1fcc421817f0db23d7c26980f501b6038406a84f31e92106c9d48dff04bd2ff62c081bf01161d4c3a88bfd26f2025c277802909354f963a8936127c950363ad87590ea21d5404a827b04fe03a41059416a7cb01bc0be875126f20ac4a0e87510db2022c2c08f5f01ea06fc03284d301961edc44f88430f6a22bc3f987d70f6622b442c879d00de036c06a84f31e92106c9d4825f1bfe05fc9efc00300f14ea603281fd002a080c1fa93df1d8137fe0d08759050237fc05980b900b6130a6ffcf5f09a61d643aa84c71bfe026c63785ad0a054de62c081bf01162ff4a0a92b7a81a4aaa5fec7510eaa3d7c77484d3012a4e8c13f8e9903fa504a0bec17b02fa2ff495b82c526f23cb295bd3791e5a4adc7894bfd82ee05ec045806517fa4f9427c941f054a0b1415f93a91dba49b4076803b050a4b9404e540189d24d729f2cbfd01161d4c3ac875127ca025c2778497093612741d083b109960264a0f82a5058a4ea4a0093e8a83f1d44a0e93e597fa160479282c5256e3c225fec5810ea61d443aa832727ca009c011802901be038413f8bfc85f70bec789536b9ede022c267941f1de60abc9b5541f9ede133c045936ea6f3022c3a88755064e3bcc04a93a3057e505413f8ecd1ece07f410582b51d4600fc9bc93611edd4de6032875101ea133c66380cb0c5e1ed436e88af09e61e049bc8f52a83b13bc36c540f9e4a0b14a07541b858a1b62a0cc0fb01d1503e17d8f08a7cb16040bd808b0ea21d54193940f27ca02549d182bf04fe07f4a0a8f492826139436c541781fa0a8aa0ac755012a1d4415f827f006a1d4c277849aa82701943a88f491ebe3b0427980f509a60ad436e94118c5e331aa07c3270b0205dc0bd808b001201943a9875109ba503427c810309d2502477493f1012e125c076803b01d2127404f82a525c9503626e8581011600243a987590ea23a6404b84ef092e126c24e83a10762132c15580fb280603a415f8eea9d3301943a887551dd23d7c04a93a3057e03d474c540b854a1b62a04c4e9280f1d44a02c2bf0db1500e045940181ea106c95e4e9984fe106c760820b056a3a6494ac0cb007e4a529ffc5e10a354ff67c2854d1cd1357e3a98edd1c8e3bcc77d854d0ed6357a9fcce050f063dba9d4cf2d1e4e37dc2c093a8a7e33bcc6f78eeb0b021e0c774400981e600223dec7bd01954fae73185811cb14f8e74493e2924b1d4c3a88924a7d31d4c3a88f231e5a49342c08f24a7cb4aac2c08ef2a7c73b741598f32a73b4ba43a9875527c632240c3810d27394f8e9e883271c8e3bcc3b5854d0b7d4f8624e8496a743106c03c531d893a140a983c01f049d4b262a68e58a56b066c95a8e80a51f37fc7058581251b1a4423f4e8985624f92727ce751c2f010420a807898130bb41264bfd89363ba25f8c7a110b92dae3a893e888ef0ac41938013002a061c23b82648013039407187510db20022411c42106e7019498e4009838e2fc49e292e9037201941e093031c9e30245f893c507824c0c946800909b64f82004c1cd17e20f049e2930318124a340e392e90372019406587b30f7222b444487fd104600243b58bfd1de60c9c1b782ed16d6385c7514009838e2fc49e292e907824c0c0dc806501961ee4444882318120dcc17683710f6622b43ce81c9251a00249f88e888013071c5f893c525d206e4193819b04b20022946c1c717e24f1497481b900ca3bec9e881cd1f0a4a3406587b30f7222b444487fd10460dbc9478e178506) (q (ReplayFast.packedGroup 6 0x1d5420d800907120e3ca1f827b0502019494b543f8ea23ab4154943ea52b0c9c54d4e9189de039c06d841b011601943a887552892511413f820b28963ad474882a92529512e04580650ea24cbe155932ea89313bc073808b00ca1d44a23c2a7265f4cbc065544581ce022c3a88edd1d5a0aaca1fceb9284950f69928ec8a60f4c1ca1d943d287e510ca208c56a8873c9c2728f22a8831d4c3aa83270ed63222a1fd43b1eee13947ad543d9dd61394772543b89d213cc7a65439819650a43da543789ea13a47b754358b9e50b262bc7530ea21d547a98ef31f0a49341938c571ecd50ce2e7939782f2022c7c28ef3272e50c47b34f0589e63c12a18c3ab2519320e1f980130756051472c4c7d8ea61d546448c830b5e31f2a17c54d027d3bbe3a8941e98f34f1404587530eaa1dac64485bd064e17549558c791dde055c723542d837a06fc796532f9d722ff63db889f10861ed445787d705f62ff4a0b8f24a59f4b3c0654ed1855e4a7a4c0c7530ea2025499789809d931d4c9068f4c8b7f1dac2df8d810a7e0fc43188ec919d61174768542b908250a64578850892f025c24b54278ea61d4426984cf124d509603280cb0f6622b43ce807b000a331a2dfc76b0b7d508e75a8f33284318dc6c086bf1afd507e75c82faa82f06f40bc808b00260eac0c383271d31504e9af8f328c73032c969813e82f305e43a980090c72173aa08c0cb0f661edc456889f0f3a210c03c800707e5503e3a9940ea8171d44a05540fa41a3c9aa06c30707194fce3a9875126e3025c24d4c958ea21d5464a46398c7205e427a8f3326e21b8c98353718c7205e427a8f3309e2139c38186fb0ea24fcc79383c11d8a19a431b9370992b32443618c94a7e705e427a8639273f1b8c79953178076128c04f87ab115e216c9cf530789ce13c47a6463981e61d4c0bc8009258218e27b1c4270a0518e60bc80090ea618e426685ce96d70b0c5b5463982f200243a98639281922c63a888b0927f0194a08463982f200243a986390b9d220620f841b1ec6175c7af46398c7215fc0bc84e70dc63d7a31cc1790ea218e44408f6d09ea22c616186d8910305e4004875327e624fa31cd3170562022c0de806501961edc44f87e90f6a22bc3f9832702f216a43aa94131d82080c13293110be61a5431c8881116222dc3b68aa6927f01c498b82b1011606f403280cb0f6e227c42187b5115e1fcc3d988ad10b20c9c0bc80090ea61d443aa940f05f64e7c317849d08e6128c983893f04c6173c14080d509ea02dc7055413a62e0ac404581bd00ca032c3da88af0fe61ecc4568859064e05e4a0780090ea64e7c23982650b9e080c27a8ed4a81f00243a985cf27d3139c27a8f76a73f1d4c20d939f0a054c5e0bc93e9262d4fe63a98471255613449068eeaa7d31d4c00492c0a62f05e400493a927d24c5c0bc93f9278a4c34273931ea61b002498653f9a62e05e4004875324164fe4a06c57f23e23d22a01c0090ea647c475e53f9857206f40458065019600243a993eb27e24fce07385cea7e302543d988ad0f3a01943a8875504fe082c9f953eb812a019400487530ea21d5431b85cf01ce09fc0fe8cc6a4170ae404581bd00ca032c3db889f108600243a98ee91d5a482c8f88ee4a41700243a9863705f6482c775531782f24ea4004931727d34c943c953179df602549d183551ca606f4045800900ca1d4c06587b3115a1e747c091f11eb53e060048753262e107c20d8f811eee139c2eb85caa62f025400480650ea61d443aa807b007600fc2e78e0b1d52039c98b53e585de4a929f0c4d709a23ba4a048f5ea77b01943a887551d7a3b9404a82bf04fe07f411f53a98ea6002479f4e999dd2502474c52a18ea63cfe27a85ce8af30bbc9a941798ea61d440bc8579277a49347a98f3f27c24e5c79693a925424baa9d4cf8527520acc26f808b00ca080c31b8cc6a72f4f8404581bd272d4f8607680f527f14e5e7c282b30ea21d4c9268f5309be025c03280cb0f6622b43d486e31ede1e0c27192a91c093cfe0bc85791f0a1d443a993bd249a3d4c26f809701163bcc9d18ecd056e18dc07993971e5a06f479f87510ea649341b98f529e7f1d443a9924d1ea6105420d8f3f24123dba9dec5790afe3d9a9d4c3c11d994e5e00480650ea21d5404a93a3057a224c766827f071a0e2414082b70f1707f43c552a9850a4aa2991c6bd263b106c04b80650ea61d445fe83f9074216ac98e8498a5534f842da4a3d8ea21afc3618c9102ee28f2799c2391e65385e0328f5b1c2e3d122dac03b014105f6032929e82f3022c03287530ea205f42da8179012e4934277941509363d4c77983b11e7e010420a92a91ede1e0c70280ed26460a941618ecd050a080c12f807b26d71e843fa532389de4d72954c08b00ca03d4268935d054a0b1479681bd256105e62da817d011601943a88f6702f213a495482a505860b1415f8ecd1e5a3bcc0798203037a4c8c23a9396a64713a495bc0650ea24de2954d40102f13a8e07984d7104505e62da8f67011601943a88f6f01ea133c0bc80e7054a0b0c16282bf1d9a3cb47798203037a4de20bcc75102f21b6217dc4cf00ca0eac17d4bfd80ca0bee20d83f482f316d47b38f6f01b613cc7a983ab08362ff479681791de63a8c17d92ea9e734a7c75c877e9d471d54004838d0836) (ReplayFast.packedGroup 6 0x1c0c334817901161d4c3a88755190e322449c818703063214008810903421b1c12f8e3b1c2e0a04142805f1c16208607e80b28b7f1bec641870307de19a40bc87530ea2508c0bc817d190637ac37d870307de19a474c808b00ca394c06587b9111221b43a988211daa3ab4664930d0b7e3b32664c0e727e120860bc817d190637ac37d870307de19a474c808b00ca394c06587b7113e1fa40048cc91d2237fc06986fb0e060fbc33481790ea61d44a10817902fa37ac1f7808b00ca032c3da88af10a21ecc456879d0ea64c3470b8f85241220847b68f890756114c7a24e9187de1d4c3aa8efb26da18dc64283671b0133260bc817d190637ac37d870307de19a474c808b00ca394c06587b5115e21443a8875501b6039c27384e319923a1613f8e9104f5332677d93970c6e33226f5c6fb0e060fbc33487530ea23b14a108f76990705f474c808b0ea23a14a1d8c83054e3b846f58f391d6937ae045806501961ed445787f30fae05f4a1d81790ea61d541938939030e060c00881a104be0a041428283256e37aa770c17d1d32022c64182a71d0a50ec3a88f391d89320e0be8e991d0a50ec64194071db9320e777817d1d323a14a1d82ab280e4aac7568c83081a022c03280cb0f6a22bc428817d287605e43a886d90da6034c49f88e38a2e00544714e99837a503ca164e859d323b841538179011601943a9875501961ed445787d70fe63d4c75a83271272061c0c180110342097c1408285050637ae6f593311d093d4e3db889f0fd213a4032875127293b860be81790ea61d5494a8f269d3305e404580650ea61d4477784e92812502c76e81bd0196320c3da840d082a22bc77087d710a24824a0b86d91d32034c7a2c4791e0b127428b4eef82fa1d443aa8ec51dd63c9c15a8095057e09fc13d81bd1d2307f414092c898f3174406987530ea2360c27287030df6146c35e84470cc236020bec17d09a2135426794272752249223bc32705de2fca0becf051d221b8c7828c79278a4f8c045806502f205f49cf81bd01961ed445788510fe61f5c3d988ad0f3a05cc23b4c7998f200243a994351e0a4e7c3718eef012a3c14729808b00ca032c3d988ad0f3a05f47a9807318f2249476a92df00f6103421393ab1e894b7e045806501961ed445788510fae05e401c80070006001401d847903024b24705849d03420a0405d4eef9e0a394c7774c799e0a4b7c9e293e3273e06f4045806501961ee4444886d0f6a22bc42887f30fae1ecc456879d278a3c140be817902e63d4c2788c5718f211da96fcf0502fa3d4c278942d1e0a394c9cf8f0501ce036c3a887551dde09fc13d81fd05024c7c964c08b00ca032c3db889f0fd205e494b823d05da30f2777c08b00ca032c3da88af10a21fcc3eb87b3115a1e74782817d02f205cc3718477924a3bec9e884771dde13f423c4f538dc63d6a782c17d00121d5496482c5071a3d4c45882f91e093d4e9af80090eaa0b141c682ed0116019427a84f31d7a3d4c15481bf26de032c9b48ee4a59305f40bc808b00ca4b249e288b1260613d427784f3285a3d247918ee501961ed445787d70fe6214423b84a108f14b260be80090ea64b24a1a817d2592022c3a892df1d6a501c1548f391db94b7e045806502fa0aac06587b5115e21443eb87b3115a1e7496481790ea61d4436992df064e3bbc0c38013002213f449f847926ad4b7e0be92c90ea21b4c31786d9057e022c03280cb0f6e227c3f493bd1906191c2198ef6a593022c032875101ce13d4279942d1d7a3c8c15a80cb0f6e227c3f48eb91d7a019498893bc9e73080c5fec93f0da505f65fe817d1d231b8c11c417d82fa00243a9943517fa3ce49e28e909e732ff404580651ca64b2479c80caa593106c3d988ad1f031e749fa4bfd82fa1d44a0d817d116200243a994350836022c0328bfd054e01fa5fecbfd05560aa475a4bfd82fa106c04580650ea2032c6419415057e4fbc5fe4c8381161d447569393284905f66418f3902fa4f1464183c11d234f8c20d808b00ca032c3d987b5115a22bc3ce87d71d223bbc193939e9ddf05e4045806527be061a748c6e31df5320e0be80e700121d5427a8c83285a50349754c8389de13d40be93c501ce106c00480650eaa3a441c682ed05f20c1c7c082a70836022c03280cb0f6e227c42187cd19063c4c77792c89f030fbc7798ee91c8e0eac96f854d0fa621241f94e9189de039c04580650ea2511c277817d278a039c04580650ea24cbc76e417d82fa3a4479cc1bd273d3a460be8f391d22095c20d8f81263f1b8c76a4f818116019406587b5115e1f5c3d988ad0f3a05e40b9942500f618dc0018f3327a2061a79cce53055a08e2748c7590eb61d4407380db0eaa13e40be8e9104f609fc10582a3006a0fbc045806501961ecc456879d1e7213dc3718f809e730fbc3a98751093212dc3718e169d234c7c77d417d81ce106c00480650ea21d5427a817d018a06fca168ecd07120e341c782ed107e3ce4779483f81ce036c3a8875504fe09ec0fe8281249105f641f825726f620fc00480e70eaa3a441c682ed09de022c03280cb0f6e227c3f48eef02fa3b02777c08b00ca032c3db889f10863bba41fc75501ce3a4427780db0836022c0328751287e09fc105944505523b04742803f00f61e74456883f283d51163a880e701b6)))) (q (q (ReplayFast.packedGroup 6 0x214473493fd1daa0bbc9a98cc981da322265dc1792569321e04693529907039c06d8179033600243a987510eaa139c9f484ed1cf63d7c0cf8691006209fc7754c578df61c0c1f786691de6320c62b44f7899a05e40cd80650f1e023406587b7113e1f3464286911d8213dc72c4c8580ca39a427b8ed48f1f133407380db00ca24e47568e47011e0bbc06592d326c90e1e20d80f5099a039c06d80650f1e24e4714808d007a4ac2051c75501ce1d4406d87530012067c018827f020a4a640bc819b0e0e1bec18b80a309da0e1c625c1c11cd23964601c6911c8d0e1e74480f5099a05e40cd8065070e320c04680cb0f6e227c3e68c8500ca18dc73484f785de04f21c3c3ef0df61c0c33480f5099a039c06d80650f1e3db476089391cb2080c046838681474a6438386fb062e0fbc38186690eaa039c3a880db0ea600240cf803104fe3a2408280332576068420d80f509f213340bc819b00ca214427b8499093a312c6018d5f011a032c3d988ad0f52216428185d118fa09640518c870d7a322696a8e0a990f1d4c6c085af1ab5312e0bc885107de1bec38186691d1201947c28ef31d9a398c046863704060e1e17783871895300e744841b01ea05e40cd80651806320c04680cb0f661edc456889f10b2210c28193230b5639a42bc8ed499073bec31b8eac98070fbc37d87030cd23a2407a806518ae02346014c579df63ab4723876b05de312a4c8c1791d0239b431b83ef0df61c0c33482b901ea13e4266806510a213dc73e876b1322300e06587b30f6e22b444f885910864c7257ec179001203b407a8e0325aa39ea4c0d2bf0f39249e0bc80090ea61d443aa8e731dba024c493493982f200243a987510eaa39e47748927a616067a428c1c1038a398c94c8e7c8f771d4475c878f80ca023c3c782fa82f303cc0bc418382aa0c5a0bed2c7108105e60bc817d0f7605f40c184cd26bd05f60c184cd00121d4c0be926d1047173c796417d82fa0c9c3aa81790ea62a6a410cc3d180505f60c1817d001220849ee8823107e137c26d943d0ea61d44493483f8ea64a8a411c18327ba05f43a987511eee3dbc26f84db1d9249347af4821830616f441092ab09b24ea4779482189ba4f849fc8ef28b7b1334a03418382f2060c2de87bb84721d4c3a88aff0d7e2bf22dfc065107d16f63a88183058a05f40048755071a16f415385bf26c20bb40458ec5060e22c472d943b286e04340dd93d88b7f16f4153800903061d54162838d05da05f404580650ea24a7c3f6886f0f76032c0df94370db116f60be8183058a4e040048755071a0bb41c4838f00ca1d4477580952746224c13f8ec5050207f41549248830705f40bc808b001201943a987511d3216f49e2930301961ed445787d70fe621442df88231912060c7938f331e46493479289810d224a3423e8013002a12740c0826103420a041428df701fa02e20c1d30726063a6404587530ea21d541938c871272061c0c18c83002204240d0825f05020a141418dfb104251043488c57264a3d22644c8230b7e05f474c808b00ca16f49e2930301961ed445788510f6622b43d481790ea61d446448f271e6650c479280970f06138c9548df69913208c2df817d1d32022c03285bd278a4c0c06587b5115e21443f987d702f200243a98755064e24e40c381830026004408481a104be0a0414282831906322441094412865208671d8e0b1d5201744104c898eaa1d4c0bc83271272322404580d509ce138c9cb928f0ed602cc71d805d1d51320e3aa875319121d4464386bf1eed208e2df817d0b7a4f140bc8efb1dd63b6441193071dca31e43708ef698f301c4223864f0811208e2de93c502fa3bac76e85bf1d32022c032930301961ee4444886d0f6a22bc3eb817902e61d4c9068155273916fe0be8e99011601942de93c52606032c3da88af0fe61f5c3a882c30b7e31e479384e90dba2dac31786491e46208c7984c79858605f40bc808b0ea61d541938939030e060c00881090342097c1408285050650047168e031d3a22c402e80d5016516fe16193c50ea23bac27486dd16d618bc3248ee510463bda2dec17d1d3205e404580650ea61d446418e5301961ecc3da87b7115a22bc44f879d0fae21443f485bf0b7a31e47938f231d6a3ccc9268f2526224a3431783a50b923c7a642d3591da931e60be8e99011605e419381871307000c471c06500ed16f62df817d1d32022c0328c831ca6032c3d988ad0f3a05e400487530ea216f47938f2328863ad476e8073249a37fc79280d311c6172478f80411991238e06587b5115e214438186fb0c5e1984663844711c516f62df817d1d32022c0328c831ca6032c3dc888910da05e400489831daa3af475694031d8a13947668dff0ed631e42de49838b7e05f474c808b00ca320c72981790ea632ec4c18095190a1ff406f80e70c5e37ac3618afe9bd7022c03280cb0f6622b43ce89251eb64b7c664c07b081a10224c1c5bf190605f40bc80090ea60b1c77d92ab1dca4c1c23880732416315c3b58983020603a265dc7530ea23bac7bb93330ffb025406587b3115a1ff43a88755259e331c17681fd187a4fdc13e4c85812a1d443aa8e848b7f05f474c808b00ca320c72980cb0f6e227c3f487b5115e1fcc3eb87b3115a1e740bc83ef1bd616fc64283271d6a32ec7994c858df6) (q (ReplayFast.packedGroup 6 0x3cc26f80cb0f6622b43ce840327e60ec4727440382f23a0427192ee870f13bc45840a38ea601dc0bc8009014606be960885081470aac3a8875300ee49340bc80a31cee3af407992991c2d028e03b82ab00f61d443a9809700121c1c37d8755035e4a640cf83170066126c05184e309da396c7628f771ede0bbc3b5854d187106be155807b08e205e40328e811cda4cdc26f80f325ea06bc9f983b11cea1054a12877f001a08fa0d7c1791d02137c23893371cda1d443a9924d0df61c0c33484e309da1e3c73d899112fd01ee3a88753249a05e4004806509de50549f9803307624a0c73a8e771cda39bc020841501e601ec3ce88ad0fca4e5203bc17903360e1c03b93c519764a64625838700ee4f1465d87530eaa024c004819f02260414019803101e64a64744879300ca06bc7a48e591c523ba401e808d0806032c26693dd0b9e3d9a201c07100ca1ecc3db88ad113e1e743e68079027a10341768402835f0e1c03b93c519761d4c3aa80930012067c0898105006600c407992991d121e4c032808f035e032c26684d909b64a720d7c17903364f1403880650f661edc456889f0f3a1f340d786911dca386c9b2803d05da01e42068403849a039c20141af8f6622b43ce806525a101de3c9838702f200243a98e530f764a6403b81c110a247c472b4077870e1e4c72987bb01e64a6470583871ca61e4c3dd8093253203cc3a987550012067c018810509ee1c1c37d8317110201dc26c84db099e20fc7bb4077a716023c3a98755012600240cf810501e64a6403280cb0f661edc456889f0f3a1f34642893f035e01da49fc08f00ca032c3db889f0fd21ecc45687a9050205e40cd92970d7a30f4663824308e600140ff82ef014239041478de4910336049868cc88f7705e40048e81197639e473b8e6d011e136c3dd932510a11eee07981790336019406587b3115a1e743dd8e3d05de1af496747bb81e605e43dd8111268238423ddc073012a05e403293fb00ee39ac01c8041041600dc1d78e748f270e1c0bc819b127e4f1465d929901e6312c65d87530eaa024c004819f02263a241f7879300ca25dc3dd8ee91c52023401e80cb0f6622b43ce80790836220464185ca8f771d4c00485cf1d12019404780cb0f6622b43ce817903361d4c3aa80930012067c08992bb0342139c64187bb262e1a44644497799761d4c3aa80930012067c082929907de1e4c0bc819b00ca25dc04780cb0f6e227c3e68bfd18061a449fe813e98070194a178ef297fb300c734497780ca3ba472c8f67011a153431c493f870e05e4729893f12ee21446ff80a3190525de1c38e53127e1d4c3aa80930012067c0828031253203cc27b85cf070e394c49f8093253203cc3a987550012067c018810509ee0fbc3c9806512ee032c3db889f0f9a37ec1c38e53127e4a644bb87070df60c5c07983ef0f262ff49c5828118ad25de37d83ef0e0619a40478f6d1cb23d9c99e854d12ed315e1f786fb0e0619a40328d5b252e18dc6488357259d2ff649f8093253203cc3a987550012067c018810509ee0fbc3c980651bd6315c664808d04064cf466344f78ea21d54073827f09ed24fe1f786fb0e0619a43c981790ea63a0465d8e791cda24fc428920d25dd24fe31b808f02f203cc9f58e7d0ed62c523c7c09502f201943a8875501ce09fc0fe8cc7047e21443bf841b19050e1e1c388b1070e37fc1c380090ea6173c1c38bfd01e64d7415f82ab00ca1e3c75681af1d9a02349ba92e28f1f0e1c3c78bfd01264a6400480f30ea61d540cf802526ba0afc01982ab1c1e385c205893f1c05385e9f28e56927f080c04680650c5e24fc98884d90fda398c43782ef25f9383e9f28e4697fb0aac0bc80090ea639e473685cf02f2501c7378203011e03cc3a888511cfa4a4c5fe478f870e22c41c3878f253237fc07982ab26ba0afc6f58e0b9d82380e9f28e589bff05e400487530b9e21426f5c3ab09ae023c15587530eaa024c004819f020a4a6403280cb0f661ed43db88ad115e227c3ce87810f9a1fa457e8deb1bf739149a8813e9bd71d4c3aa80930012067c0898105253201941018017007a383c177929e95fb1d4c3aa80930012067c0898e1b26823ab23c7c38702f239e445880090ea6173c0bc8e6d26ba0afc737820309ae023c15580f300ca1d444289378870f05e400480650ea61d443aa80db01c2039c26684e909ea13cc57e88511bd64a640cf8031020a044c13f9303070e3d2472b8e25011e032c3d987b7115a227c3ce87cd268204f46048ebc870f1d54073875101b61d4c0048deb033e00c413f9303022605e427a885109d203843c7824f0c5e19241c38f731dd63d7c0468ea28f772bf40328e1b1dd600f49d0478f8eaa039c3a880db0ea600246f5819f006209fc0898105253205e427a885109d22bf4266806505561e3c04680cb0f6622b43ce8dfb0f763b049a08e289bf72bf476293411c591eee26682ab02f213d442884e915fa039c3dd4deb82f213d442884e915fa13cc26680e71cf239ec73b82ab0f7536063a98755012600240cf8105253205e40cd8065011e136c3488ead1c8e0bbc09e87cf11121ee406580ed1abf4b546f74cc982f221443a98755012600240cf81052532019477d8f85190a02349ee87cf11121ee466480ca9ab71d4c3aa80930012067c082929902f2) (ReplayFast.packedGroup 6 0x1ee16187070df60c44410937f00f51ede3db84f78fda0c9c03b93c50ea61d543e28a9b001213dc90847c580121d4c6ef87cd0f89126e24d8f089047072407447fd806a0faa3f6c07700124f146db81691db11fae10482348fd3082411947e581a203542e7407780ee1f5e738800902d236b23ddc095240101de03b8eff0b7b00240b48dbe84bf01b4029808480ef01dc3a9825f241a16f497f80770ea6097c90687ba8f9b48343d9447788ee0d6c60f449b8ea21d54193849a8b7b16f478d47bb8b7a05a43d9c00925e11e4e278866884bf1e4c004825e8f271ecc00487930f76375a3c9c7070df616043c9818310411f160048db7242251046eb47b38eae1d6c1cf80770b7a05a400492111bae1dac3a98afe8b7b002495940a3812a1d6c3ac87510eaa4b1413d40778012028c03b825e81471d4405182bf0fd501de3ac875b0ea2028c04a82bf0eaa09ec13f820b054603ec01382ab037a022c2de80e909d213d427993150f6605a403b87928f670afc3a880091b6a48449738eb90ff9028e3a880a30f1f039490d40a38012028c12fcdcb02d23c22051c25f0f1e028c3d98753241a16043ddc1691e251ede3ad875702d20e7a051c753241a0024051921102aa1e4a3c7c753241a3bcc2c0879300124d0a3c5c7b9019516fe0ac831684bf16fc12f81691d61097e2df92a100d20aac0de878b0f1e0c9c10187b71ede133c07f808b01ee032c3da88af0fae1fcc12f828119264a440d08e33021205fa3c7c7b71de51e2e3ad87530eb21d5414f84c70f160c9c3dd878f1ede0a142c08b3e8f7738143dbc5810f6705a43c9c75b0e0e1bec3ab830f073e20823c7c75509460a1459d478b8ea61c1c37d87551bde3bcc7758581094631b4687836702d20c3c60c4787899e4d3a2dfc2ab037a022c0048db51b9e36dc03480f7099e0c9c10180cb0f6a22bc3eb87f304be0a0414282831b4636c40488059252203ec6d380b3021206840bf449b8d22317223bc7530ea21d545fc8bf308e62fb2201c4e701d105e697280a0818b276c1b089ee81471c1c37d831700121d4c3aa8db51b5636fc908847680f73c2403bc5811e25002600480a3080601da004c077014600249e2807b25aa4b0c9458a8d1bd101ee03b80a300121d54160838d060e4f1403d92ed09ee32ea051c07700121d4c3a887550146025c0629299033e00cc24d80e7267d0316051809700f602f4062807702f200243a987510eaa39b43c38e6f057a0e241c6827f071e0bb401a85bf09351e1e0bc8e6d0ea21d4c051924d1cee11c403d80c7017a031403b819b00ca1c0c37d8787047219a499b92db14ae4c44961877f0f06106c73d478780ee1d44162941c814701dc00487530ea21d540518093033e00c498487530eaa028c0498009033e0074018807725aa4b0c945822f1bd1030e44487c4814701ec05e80c500ee05e400480650ea21d5473680a3012a224c15e827f05020e243c5838c814705e473c807b00ee00243a88755197639bc162838d05da030c3f686d90daa21bc27484f30c5e211c73d82fb1ced01ee03b80a301e601ec201c387078101ee051809700121d4c3a8875500f6067c019849b01ce100a03dc0a30ea21d4c926807702f2019438186fb1cda39dc154807b047219a426f863725ea24249b740a381e601dc05180090eaa0b041c493c50f0e4bec0bc82a71cdd1e1e03b80a300121d54160838900e201943a9878701264aec0cf810503da03a4266878f0196023404789388f1f01dc004875505820e3417680650f6e227c3e6813d00ee00243aa82c1071a0be40bc93988f0f01dc05180090eaa0b041c682f902f239c2051c0f300121d4c3a8875501460a943c38093033e00c413f937a8f0f05e41548e6c8147028c03b817903361e1c36082388f0f028c266935f00ed028e051807708060af43c3808d011e3ba23c3c179033601dc0518403057a0b1411c806501961ecc456879d15fa1a443c38ec088074a6499f8076814701dc1aa81791cf239b405184cd09b6504a051c1791cf2023c03b800900ca1d54065936f0f6e32ec737889f058a1fa499c838c80ef05e400480650ea61d443aa80771ce64b740499299033e03cc0188033020a028c792924d09363c8c07384cd09de138c276892704fe4f8c7998f2d011a070c3c980ca814705e403b92dd1ce61d4c3aa80930012067c0828025006203cc0cd808f01463ad49e28edd26061a4479982c3080606bc0e18f2d09ef13d445841af80ca06bc0654403899a135c5b58f22835f01943db889f0f9a302409e40a3811e05e403b92dd1ce61d4c3aa80930012067c0898e1f25760684079938726821e7c45787ab0146070c796940f25aa37dc251809e814701dc0bc8e730ea61d540498009033e044c70f80f326821e7445687b30552023c03280cb099a1364411407782f200243a9807701464f149818387035e1d443a9924d012e11c40bc80090eaa100c4928e77033e00cc24d84e30dc63d32201c7510ea6025c00480650eaa13dc201819f01e600cc08281130936133427184ed0f1e1e4c065808d0112357a3c9c0650f6e227c3e686e31cb650bc7b7478f80ca3bec71d8f77011a00f4989440382f2002403287531c7a4ba474080f309be032c3db889f1086100c9f983a1076239d420a83f30a9a173c73e44f782f2019494c92e91d02))) (q (ReplayFast.packedGroup 6 0x127404f4e578bba07ea727c327056201ec3f88e4f00220992727c327037a05fa725c2db248d391e1bd80e89c53076471447e1840209843f082289c8b1b6c36c8e418c061aa271ec3a307e538ee088814c8fb7075403787da9c6713d46f24e2d89e2102a714c2c52465389627884089c3f17f43544e1b89e2490270bc07b0301384616983289c1f12ac04f4e0b85da0e0a702c03b11c5380e1f486b3098d37fe27292409b6f18846db4dfb827e4a9c1224df7827e48f43c4431581f60c5214bc5910b9d0a5614b82950ed137ce1d792409bdf15340a24deb8a7204ba65fc2c9197d37a6929822e9bcb0b1436d4ddf827e4f4c0c04ddb825e030e06187889baf0ebc2054c95a6ce32526e9c20325961fc411e826505da0c8c1c14dcf864605fa6e5d239046d371e3d080789b8713cc1d784049b7f1e444024dbb87460fd214ec4e508150a6614e8767053136de1d7844107d136d642c85029b63016407d82951b5b06d40594dab8d5e1da26d3c62107d1368e191838f0705360e04e8c8999121eb26c0c7a127e935fe07e84bd016d357e1d783e89ab71ac414f4cc9a6d601e2663c82f07210ed61da83b30e1d32ee02c8297098202da64ac1bf09a64c82649c74306413246162838a99131e8447147e18fc21fd23fbc44f04bd1f1608185148e8b1d1434543158a361f1428b430d861a1c0418a436f8fee4f5c1b741af80e206ba642c08b2579320e010922a82f302240bc4c7980d2331a62ec069259d192e039864a916b017c91548af811e3a8a3bfc06b0efd22b604693ba914f03d47b1489f811e50c244ec4d9261d226e04493c0912f19ac92548958eaa49422dac0890b69222e157932c911310c492148878e22488a03ec06500f901e6032807882ff022c0bf423d80d208f2050c0890141029604480a484c302341304181811606020c3c08b030d0fde03583f687eb01ac1fa409d8112027223dc08f08f50fce03583f287f701ac1fd43f980d60fe2120c069048109160348244847f01a411f424380d2090a0a2c067028904fe033813e8283019c0a0414380ce050a09ec067027911e6047847888fb023c23e409f8112027a132c08d04c911fe047847e84c70234131418581160612442c8a71135212e453884a9027229c4094877914e21da3c2c89f0f091f8644f87e08f87227c3e1487f915a4f523bec8ad0ef9213e4568886906322b4427482f906220ba40ec83110392036418880c8ff720c43fd487d912a221243cc89510fd213644a884c90e3225443c4791916a1e42437c8b510f9209e413887090cf209c433485f904e217a41ec827107921b6437888a8fc721bc3f14529911214a2432c88910d9218644488648f0322bc3c04835915e20d23efc8af0fbd1bbe44e86ee8f23225c377452990c214a200bc791002d1e363c680168f131e2400b47858f0a005a3c0c781002d1df63be801698af01a47684c4b821a30f603392d69813139463c4c03812a49625fec09524b51d3e388874e97f31c449164bf38e2248ba5b5c06124312cfe03992069677040c90f4493812e124a05dc091017502de04880b68c4f1c4c3134afd80e247da126c0710499125604b84948933025c24c46a58ea21a9212ac07104a909460388250849f01c4127425380e2094a13fc09504fd09de04a827684f3025413c427b812a09ea546c09523fd09f604a827c867f1d5419f47478e221d1a2c6c7530b191aa63a886a88b1f1d4c2c745918ea616422c5c7530b1510160398404829b01bc0a640b5812202d2059c091016502e604880b88c4b1c4c312462d8e2618b2314c7130c5118ae389862a8d4f1d4435346ab8ea21aaa351c7510d45021603680848e931c443a4474d8e221d323a5c7110e950d163aa834486831d541a0433d8eaa0cf251ec09323d106660498198832f024c0cb419d812606722c9c7530b25101e0398406881301cc204400980124d6a4c8c3b7246d25fe080922492ef01c48f0493f8012377a49cc0091bad249e0048dd2924b00246e748818012372a42bc0091b8d21460048dc2908700246db483f801236d2412c0091b5520860048da28fff00246d647f3801236fa3f6c0091bb51f6e162937c8faf1acc3b447d5897a145a3e7c77b0ed11f3607993408f8b12fc90947b9873a1da435982328f6f1adc14d47b58ffe1fca3c3c6b70985102e039840a89ef07342e7449b8bb211de0e685cc88eb4ecc3ed419f90de20920cdc19b0ea61d440cf8c950ea205dc51e8a3e833f360c3618d7e8197209c42b407b915a1f5203bc7871e1201dc3c38efe80ef01dc94c8787038e05cc38386fb0622066c03d93c50ea61d54049819f004a00c412682c309ed01ee03b81730e0e1bec94c87870622066c3ab875b073e208423a87530eaa024c0e3819f020a4b54047875900f6126c1558477098e48344288e4b027a1f3c44487b9019603bc6f947ab811203bc144804501391e1e03b800902d2372c6df808f038e4aec0d481a125aa4a6400487531b564d8c6d18da70556019c0e080430f6e02743d588af0f6a1e1c0658dcf09b248346eb47b780120a04142938b1b6d11de23b88208937126c72545bd801236ea27bced90d223c6a23bc47308ed126e1778eb088ef11dc5ff407b80ce01a472240778fae01dc77f85bd00ef1fb403b87070df613dc3db816902a60c4403d849b1e35) (q (ReplayFast.packedGroup 6 0x3a8e3dc866b1276243a4b9c72b12771ddc3a448cb919624664b989191275380e751807892e7167449b491fa2520a1481b491d81b6035c2d785cd22f524660f888d10b4a24da48ace030989244e06d80d9012e025437e872b1225237e33f862491ab0a2481048d3812e024c2c748cf8ae21d2a465c1e9119e232c48a81e911a6036406b88d50b4a0e344b9836712e61a3c06d80d9012a1b6489648d5919624540f488d311aa16944ae48d5919624540f488d311be25b446a85a71299237e465891503d2169446948d9a3d61dba46ac097012a387c048802f00362462469c097012200bc00d809511b223542d188d311be236c70f89198d5e247246fc0db01b2035c04a868f071a237c36c8367225924562d081e90b3a2352489c6db0d55237635d876e9197246446e85a5119523760f8859d123d1ee618f88dd0f7223b48418915217e244a48ec4c9098e142c1f4491385b21c7448c88cb1226155448e4913922604ac861c2e7101a22ac39c50bf83e2247c2ce8918a10f1c4c35a8768a1070d3480dc091012a0a7c14c86b526854046309880b90e2202a805c2d105cd254e0488093036d1ee63dc88ec92670d9c5bd49318cea241a3dcd34f03d20a048438097003602540168397126224cc12c8283202208cc77d87b892670364016824d012a024c84190bf21860bbc475493183d207dc49847b99c3e236c1cd80970036025401682330f72387c2d3895292630e6c1ce839701b200b41268281012e024400d8095045e23244998931064e4d7470f90d9202924ce2d0893292630a0400d802d045e024404a893121b21c4c3b486b311e6026c80d900b05de408a9aec25912194d6e72286a6a6b3036c06b8097012617342c75015850a405286cc8e7044a241a85dc5ed0c25421e06c80d7012e0e3403b4931a1c2421c17790d8919f233c2d2893091bb07a446e85a512e1404604880950126404414290baa6af024404a8298a6a3006c016822ea69f035c015814c8c7f18fc3874f0989ae3c229a1c01b005a08d23ccc71d05e61ce43cc88aaa683146c263533f807601e49df85b4925704ac495533d910a22e299cc2bb0422093a99bc05b016d0f1e5728acd078e2b02999c21704321c3a998c08d054e4e6a997c209049d4cb6917835101694c962e680d10a314c8e26b83ab07f650ac23f531f80d207fc3be4e75875e39d298ec4db075618dc1fd5317821a18e2989c08f09b221fa988c2b5038a4c82987c1d10672065a986c71f0edd4c2e0e580e8a61307340745307a2ae109c8b552ff89e610228f2c391105620b493b88a523c922ce45988a0a5fb47ec39b46178bda185a97dd2d501d2024c92352f58946127c7fd52f19e921a5a977c79711514bb635586af09254bae08180fb20014ba6268841b1dca0fe2972c03b25bf128c04f52dd8b0211e20bfc1bb021a05fa96dd3bf01393966076803b1cae177428a81a11cb14b5e07a93fa9bd7012c6f552d5812a0af407452d38d5e1a92968c2c104991f06215853900f21f04097463980ce18e2967c107034606ec0bf93d3027d4b2603092c58c4208d295ec061006d4aee1008287276d4ade397870ea56b035406986d8a5670d3435b80ab053d1ed615382cd0f6a4eda955c2a704020a0c13052a989be18c41fa52a381ce0354127801f01094a860e78119029948ce2759232a53f074419c82bd07054a7619c8bfca5330d5412b833ca52b0e2419b8e4aa25b096435f912ca5270ddc16d833ca52329dc33a8a70a51f1b0c946c5010a3949b62b8874ea4b717ac30952598c7a21bc43952518eee1da2925c6bf0edd492615e838aa48713d436d523781fa1462919c3b708090fb6308887711050f8e1f1802107d948be07e80b6a45b016c25b922b87620f92912c7470dfa189a911c0b1243f063c0db521b85a20d8417952198e12189c312806107660f92908c5a924f9482e1378342a40f17f435152018916162a8ffc18f0b1947de3008036a3e31c5c39c51e9857a0e228f0c8a30e713e2638987d69f0b18042ff80369eef1bf43154f6f86921da27b6d3a507213d9e0f781df01d13d8e13786a49ebf09bc19e4f5b85a60cb27a9c20b04f13d36047808d1e893d2645288829e8b17b434d4f39857a0ce49c64f3180d2211c98c825b2642003411f4f2d811e136c43f4f2781225062792c01d045d3c8e1d7843f24811bbe31e88790ddd3c7e02d80b49e37017411a4e578206395a789d33b10813c261d584211dd13b5627881c71daa16140f785c68807073408184029dff019c2a6889d247e051277dc71304693bde02080f3085a01e2779c6030d453bbe07784a7008e0282775c041082a3ba61fa8ee5930201e2770c04f01693b760e78119032d3b6635b84c89dab161451e4ed197e61d3c0fd4ecd80aa4862764c1c105de04f2762c113038e06a40cb4ec181e2011c25580a09c3f1ab470f4ebd832e4ae4090858a9d73014c23180848e8b11743a24eb5807e01e232bc4e70b9919460198115022e102c1ddc6510cae1c3a1dcc3bb07721c3a756c7e30f193aa6210863500fa3a8e93f823e9d3b17842894e91876a0f92744c4e508093a162a0813e9cfb07fc9fd8e7ba4fe08f273ac441080939ce03781d501d139c601d8427095639ae03c8e69a77e027a731c6af0d51396e2fe86249c970e241c5834b1c95208e03788229cb3) (ReplayFast.packedGroup 6 0x5206036807300de3e8408381a1036a04bc0218f8ea8ff0e6c036807301be03740d68fab07121d9c036807300de3e840838dc510ae033c00c832306924e4c7c78043034605fc09787c30fb106b606e802503590cc6036807300de3e8406e8025038206ec7e48fab035b06b41988196a8fb01cc0368dc510ae41b43b4547b80da01cc0b68fbca8f35004036807300de3e842ee85e11fb615047ec44bf81c2033c25f8516a5df1cec97786e6a8ef0a2405054758bf61892a39c8a90e7551c62dd88270fa5412e310823291fb412c0b688fca8df07fc11e546d8d8618eaa33c6c306c24c32899c0dd004a4a041a58198a097412c20688fd2137038406793fea09b3e5482d841b20b9412e47e904b02c64172825d04b00da23f420d81631f29412e47e807302c6416a4bac9751f7a10ac8a84975883e10447dd48fd80de519c84d88fd083e25d40b0904c92eb25d4a3188fda13601cc03788fd02c2412a835c285226523f64ba909b11fa41aaa35d27b0e6d41ae039816120d5260e07982a910fe18e43ce8982a137519c039897500de51ac8af9463213551ae039897500de107c47e9096a8cf25d4039806d28ce3f6403794631f49519ea338974a8d310742148fcca8cf01cc037806d28ca3e8447ec54111f9519629f88fca8c7153447e545f8ef20e6c3b450f980e643e4a2f841f28c3106c8b5545fa2be5176218915ca0ef01cc0368fdd112e41dc20b8fe4a8b351648d0843523495166215842d2385515e7a7842b1e69437620a8421083e46c27eec41f1fb941de039806d112e3fa27eec41b084247524bacfdd21ba107c20d897520ee515c4ba940120ee3f7486e841f28b1516e1018c78a8b317740b09172991303cc01d8c88a8af05848b550dd92ea41dc7ee807321ba515c218816122b9515e039816122bd4c9e1579326a1bb50044ba85dd28ad12ee07080cf097525061648940a03f03cc039807121ba407c01f8289191332242da545780e605848b04fdda0ee25d47ee816121f14ff64598e5ea1f301cc0368fbd1f82105c7df4fdd92ea50042ee90f892873f742088fd29237250c164891aa22f00a400c871307d143e603681611f8512ee25d8516a1ef011c1428178a0fb063c16d833ea0ef058c4ba506d805200641f486b307c9252e03980712232252c88b4f9ba1f210c487b4f979f2e10c421991c29f2f46ec21a91bc92eb4ff4481897500e601b47cb8f9b20d210c483585d920d93e76014801907c93e6e039897520da17747ccc40d27e125d69fe890312ea107c20d8f990bba176483a4f99a0fa178483b4f9381c2033c28b497580da3e740378f931f2a4ff40b68f9b082e15147cc85dd12e951564229319247a4c84005813ea8a717ec31354518d1a1a2c2fd862aa1670ad49f24667847e0bb485946638cce1bf4331544fa89e10d420f9162a89f457c2109174a89b5134216841522c551368a8842122b1512e20a91549b4f00a400c8da6a7ef18849fb5449917e21faa23c7170ed9511624586a2a8871adc05884caa8830d6c93e543f875611e2a1ec1bb262d50ee40388a2a75f4ebc39d5437844a1862a1ac8c30c7150cea138fbc9dd300540028ee8a863010403c942f879e50ae41a879ea84f106c2139150a8473c4c04f54218e5a0c6c49d4eeb87463baa4a5c07300e201b420b84311f6525264a4894b0aa625d24a4c5510aba2522a0fcdbf05c9506692d941790160b92859c0dd00e601bc85991bb05de18dc8c88c9123ad504e41a83cca81f151447e540d81c203742e64f6f8eaa3dbaa05c6c30ed9502641788bca80f0fc447e540380e601c49fc540192064ff62ce88f6a7f317ec33253f78032009c11a53f181c2033c28d53ef803e09329f5c69f0d42197a9f4c2a918f11dfe3bf823ea7c31c24386821aa7bf09fc13c93dd85b64f661a4833ea7af0e8c20883f2a7ab07fc9e9c2b7047d4f461fa80c9047d371e2818dc710b94f06267849f08f20f349dec83710a54eee91d8404a76713cc20253ab8c061aaa9d4c64f265d4e8e36786030cbd4e86160940ca73f035406986dca73b12dc9ccc3b109254e5e15680ef26414e5610a824ca72702cc9c6c34b0ed14e1e2c08186a6ff0efc387537b8b0e48529bcc2af04894dd607c8084a6df3db439d536d82e611c42c75293868e4a4a9b5c071049e00b407453698eaa0d1c3b452458ef2491214ec46b053a11ba9b2c3c926c717b4308535f83964b529aec75104720b1436a534f8e2e1cd28adc48b0991237e2fd88dea25b189c3128061245543662fe82690d4942fe3af8485098d0fb62f683ed0d29420e35e85f30d2940861a886b701620a7a751c3d707be00da720c361072123ce04b80951c81232e479877711960d343dc80d901ae0e341cf491da2b63f1c20a916492333ec48828415220d23ce465834d01220254479868712171ad414f4905a2024424348911291e723cc465834d0f72024404a8d5b1216036c06c890d0dae1af48be489190ee2242479c7b90cd623cc482893b1226243a482c8f3120a244e338890a920b23cc33580d90f72036c487890b0eee244c33988ff0dba244447886c3110e247448248f392321ee406c80d711e61cac1c6890f01b6036404b80950cea23ac48389111c3e0d9c48686d90d7e453a479c66b11963a8c33a867b120e23c435a85fb0c4a0f6c47d85a311e5))))) (q (q (q (ReplayFast.packedGroup 6 0x50042ee8019036a105420f9463235d018e47e94010bba10340da8019020e36c425d9463036a108447e803d083e01c48ed911f208e473c04483ab0f9a1e7498f93f721f900660da940f036a23f4206806d00323f8c20784d11fa212fc07080f700c607040d68fca80c7041c0368063245202240478f911fc212dc7ce41ad881a01b40da80191fc6103c7e8839b03763eb40d6839c81c301b40da80191fc60c5447e810709a203840388fb501ba0bb41778fcb192201b43718fea87370064036839b1fc512fe038806d05523ed2070c07100da3ed403183971f960aa407b82ef038248a418c88c0803306d447e840d01c2033c28d810701ba033c0368025003217442ee8fe7038613742a683310fa607ac41388d70b7615dc0cc8fad034616047c88fe1096602d21ced06d036a01b47f184d100e6225c83b8dd100e23ed449388fd020e0c543b487430bbe3f9c15480f703861534461897912f61b8c9a982ef16f50c560da88fd00de01b418a8f9f020e0e747df84d1097e070c2a6806d00de3e7c0388fb1055203dca1a44bf862a01b41ce90f91f861764a0044bb81c2033c3ea431581e623f401e831511c512d62578516862b06d4210841b11fa00f420680e101be033c039807100de018c013879d0f3e20c499d8315289a513c888909d22de17840838515093a12bc25e9169206e135c1d5847b01420ccc347828104f244a218ac79d0f921e7c0da841b11fa01c40378315073a43e484c910b020e3b248a384bf096a1764198916c896b23f40da841b081a445c99d803d005200641f280dd004a127425a84b72066027c0d081a3244e432c1cc84ba897f23f40da841b00de4264083807122161e7401e840d22ce023c1d5931f1b4e43ba1cec40d01c2033c9ff806d11fa049403781708663070c2a6813e862b06d420d8415083e455c8aa85e1036a105420d8f9922a906d620680e1019e01cc19881b5062a0e74a1384be873b0c541988073036a103407080cf073a458c21984bfa7fe457225dd369032d0e7618a8073036a0cc42068019004e426c8ae80f5073a1e749fd92c521d50e760da833100de01cc84b840d062a426c8ae80f5073a17648b081c309a601cc038910700c60aa4a24439d80e606d4206831521360e6c8ae431591fa01bc0da806d024a05c20dac16d081a12fc88b88fd066200f4039806d10ae033c014801901e616c425d831512960aa43e6879f0fbe4fdc7cd81ff1cfa0bb47ce84c107d218341148281016606d43b4839d192512ee039806d10ae103407080cf003225247cb84bb0a2a4cb490945b1922e041c079840d01c20374067807300e2018c2d88f97124236c47428435223646dc15487cd0f3a1e7c3e4933b1d92462c1cb8e591236471a742c0f301c20374067807300e2018c88c8e85236a0aa43e683970f3a1e7c99d8e59123647026d8c0290032250625783e49243411421a90408b63245c079803d081a01cc490894b0f9a1e743cf87c926761f7c9fb8f9b0b6240fc21890408b6307fc01480190b620a2424e82290c1a0f9a490c0e1019e145c257849d01e600f4471879d0f3e1f2499d93f7203e0aa42d88b3b124116c60398027013e02840d1947705020a142d890bd253a438a490c07300c6410c81e891b83864c4a48bc0f3007a01cc0368857081a01bc00c8027215a10c421a90ab11c642bc3cf933b062a40347c9849d01420a04144904b21110c5688b80e1019e006418a84bd265916c6039806f211243d40838ec8897f0cc403988fd097e05b46d844bf80e6103407080df019e009c84d8f990b6212fc28b86b30d6e1abc13c81f71236250449089170792154c8d0494180e625042a9906b208116c67cc807300da215c7c7945f0b613e3e0b694569d0b03cc039807100de42b488c8957230d16c6039806d10ae103406f80dd00e201bc031816d01e6515c74290ad2232041c3e682a90f3a1f2403d8ec9230e4fc490985dd035a470486981bf0116312c43f813f05da16c41c18323030d3a16039840d01c2033c038806f0856429c88a81070f9a1e743e4851b00e601bc8538071222a3b248bf806d10ae484c2ee81ad234643440df8e84897710340398f97097651626d8cdb1086210ac8cf4db1a342109c8dd4957838242ca4a4cf97097a5162481c1b50ed114062168f34873714044814375a6760272198c07300da23f47de8db106610cce04682030f010cc6039806d066205b47ec433180da01cc20689570a7215847e6894920da01b40398dc510ae0cc43b4839d244e1dd44bc433180da01cc0378fa1020e01c47d980e101be0374012839b066204fc3e587d12652067c12d8f8f1f56065c0d6832306663f247db82b505de0dd41018265048a1b1c347862f0dba3f7a7c7c06d00e601bc7d08107027e1f2c99d802900320f9424e80711f66022c7d78f8f245a12f47ea8fd7099e0aa407b93169f5f010c96781a3014a0c8c1408352929310344ab81eb129136c647e806d00e601bc7d0810700e23ecc7de8dc510ae103406e80cf0052009400c940128f23f5ca3d8fd90a82154c2118fdb1f9a177ca3e876728fe3f2476487cb246a52046d88fab2266065c2c383492726131c1f24db180da01cc0378fa1020e01c47d98ec90f9648d4a409329056a033c00c94831f1e36c405982911f5e0a047db81ff1159520e02181a3025d) (q (ReplayFast.packedGroup 6 0xb6c396870ea22b445413c4c2398461654612548396ce16545b45481844a2b92512d4810b2a166c51254819a5e1684511547f85b60d1297ed2fd26c551f67e192af28f1291e1128a4694631694518547b8e02093433451158c0244526bbc5970b3a35da518c5970b3a28c29c6c7552719343e2cb85a31a1d51e6363871f0ed94786168889923c151de2d98d609a17165c2d1859d1a1551d62cb859d1af551b62aa8d68a8cb03ec05954638de21bd432f431b85b64a4c1bb872d0636248418749e78b3a279a437c86f114118ee43c863aa71317ac38c93888e4f0b443938790a35f0cfc39c8355235e22828fbc62d0c4e0f848fb545fa5da34e2405c80b05d551662ac8bc2a8af0d2c241818f1f5e1634386833f057a09e40f3802726bd513e3858894a89b1cbc18954498aaa1584671543b8b121c3a9bcd37923cd50d6112941985a250ec39c54158e72228c43a92770c2e14ec175540f92423e7294cd2990edd4d961aa833c8cf319e49b253b58e324ed2a05c22526ff0b441724faf86963eba7e5c3bd26fd3f262aa855f1ac13f0e2f986c70d293e9e7e18fc91f4e248404b8fcb0696063c07380e5091a48ec2c681b724be085c37f814f02c207a4189838aa80f0d1c16d8377067d3f0e01880331f85285e50b93f71426167c51253f78b42169c67e4a178b4616742d28a16a7e3016405a53e9993e169c4ff53d385a24f4a6c8c6c71b214f4e10e82e4a78314b40ca858ca76b19bc39b53a1876e13ac24a5397a4fa4e4e66388bca70f0d0c19e81d103314de6168943aa6eb138c28d534d8e5619a2996d37109c6132a992c0e5071535662d78d58a2370d3488d531f86c2434a98bc031006609fc0739370a62707441c4531182e63d6a286c50d01d14c1e38887750ed14bb62ac8d24a5d31c8c1b0876ea59f076c07452c589f21b9a934d2691c2149ee1ad8e5f24c238421dfc3bf07621892841c2190416189a7a4c7191e92420a932c671236a42f685e88b899db157c2b08ceca4b749ac3b7525987b6237a928c311244f073c08c8198a447040c28d5207a8761cea8e7c67d28e94706956888f0dcd46d638f940a99af1b0c6a548978ab2158c66b4889912e22228d7d1eb2721468e2d9914aa2674c1c7e0511f804208d288ec67523f9446e3889250a2331af46a7511791661ce288ac20b0c5543f633486610d02490287dc50b0ada179a87cc3db0c5543d635f8b62a1c70184265479b8f364e4286ec55505a204ac93d91e6a1b321f445d876ea1a73db48f350d187c208b431550bd914a397a85bc6c3261942b60e380e8a1570f8426550a984220aec13f50a7888e19a4343508f822604da672c55d0abe1544672508b8d7a4992844c1c703f541de2708178a0db4ed43b7506b8d8624ca825c7170e3a2e5a823c66d2831371e07a8dc69f37012c7cd47cd8cda1f32821c71f28d941061d293c0a02b0a0c80a503f81124e5a81ec0692621407e2739324a01b03d49744eff83863bfa328c4f30ca13fae35888269fcf0114a3b433380d20cca7f0d0dd28b13f7e0df93869c1f03c47074fdd8696488a738c0f11ce122b615888ac913f135c44f489d80d6227244dc03b11353e5e1098f9692f3133c4bc491783a6245a1cdc1d307353e8e35890d89d0307549d04e798cda496a73bc36124dd39be0ec8c909caf073472b45b581da16d2443c775110d39b604587510ea6023c73c924d1cee023473793c51cda505474087030df63e8a0cec7530eaa06740198751257203949b881d100ed3f6e35692069fab013c9ba4a8d85762a327d3cfa71f9202da7e5c497092a00d41de91ff04f93f2600f80211f8709e47dbc0e709293ed631b877e9f67063c2c74faf831e3eb62c6870d248d3eae045808d1eb53e9e06980d504f200d424a4fa589ea0afc0744fa38c6e19a44844fa189e23c8a7cfc20904993e7616d830e9f3714e40984f998062007411a4dad81f636b27cbc2f704a13e4e10482509e933d2439c4f918bfa1ab43134f8fa5da1a92774c0f30efd3b8638683129d93014c9a64e8587460fda73ec0fd0171396627782bf0d3e1b5a3bfcee90efd36c610193789b4f017409b4a158b2e285267bd16922fa1a448944a158b4a168c50a4cf58e4a1c6c3908d9c980719dc6014cf399e633d435e8cf699e71b0c35f8cf29b071cbc2fd865e958f19c456348979b06225a444cd831fca22247f44d839fba3e5a649cac5180719ec5864abf87960f2455f491b8076246a5acc0f91dc108ce105823292f71c5c5ac876c92f30e9424f847892970e341c58347248d252632393b292430844601491b81da360a48bc4ed0b0e172a47ec6af0c12122435148d7932a26ac11289968dab00f407988e28da71b4c07386d4904f09bc14d47cd8bd6496c3619258836b016c05940e18c6e4f4a00cc0e1003206d447e806f00e2235c20f908f084242dc20a90a927ee422c0ff82a90f9a209c3ce48d780de01b47d284171f463e642ee94651f4d230e15492e291831e744714827a596501c11f47d5835602d2333c79b0ed916c60ff93e8897f1f9c11f44bb8d1e1b721cec25b047d0e6e2c38198862b4edc3fc9330835b0bb494f4019803203860b6831480c714bc387401991fa06d40388019083e105420d940100c641dc88e91a903ee03cc3e682a90f3a4b2c9fb90fb1cfa07fc333406380c6) (ReplayFast.packedGroup 6 0x22623b9cce5255e1dca145c28b1a1530d63908723186952a62ce8c22a86f16549a0c59d16cd49ae73b90fda4d64dfa86cc6bf1f4f4364672c5ed0d2d28e635f869685170a2c3fdc18f0696499c37f870d2922491c00f892129be3e9c9a08e25063a053c189428b8516063c0b1834b299e1bfc386852b2922491c00f892107d228e49a085cd1c4a339418e87fb1a4f055c1894a398696063ca67870d067e0d54923825702c6163c23890fd147250dc0c78d270b1d50de2ce8d491f86350a693c59d08e252a47a2887d11762bb49c88fc31a4d0a2e145818f02c60d2c93386ff0e1a14ac6779491248e0cfc00f802712420af42b994df07d63e9c9a084031c4a173418e84f1062605442334fa7831e3e9c2c75267831e0d2c8ff859126825332145c28b02c6499c14581630b3a0b2465747fb8e1a1bfc3af94d3063a1d2a145c34b031e533c386833f248e0af42b986ff03ce095ca48802719de52c40ed8e2525aa143418e84830e9a1d2c7d9866b0ebe339426383c3013253f4112943705161fec43d54fd8b3a2932a7ac59d179152c6a58859d249153c609a80ad036d534e0c7834b03b63892a67c18f069616448ff848326821732a61c59d0b2a34c2a58c59d164152ae1688225251f505c85d450d8a0a1432946c2d1208d494e1dc840aa3df47bc39c524985922ab2845d1eb11b934761648ab09a3311c42614cd588e20f0c2614c1da46a210249dc93b17e716742ca8bc492772f1c2cb8bd682c70d2ca678163183a1ddca588cd5031e0c7c5f9908a863f1c0418f893a99ab533ca78816297e715cc18f8bf2983b533c0b1877729620c6ca7a866b0d0619f4a7894ab0b52167c60e859d19b2341c9468c16983b347466a8d19183a1c8c947512d8592293288ad4df2157016c0db4163a99e0d2c0b19115031e52ac9a0940124a642ac712870d0e02164404b912ca157063c1a594cf2802494c16d872d2922530c00f875f29be05843a4508ba9a6524444a801f006a0f943144de99d461892658c6bf25d11d062ca859d1a6d058e1a587411962063ca558163268238943868cdda99a1642658ccfb0e8332c4a67868329ea0d2c3598897222a063c66e94d3268250348458de90c560f6499687411c49422e59d90aa9c4b491c924833e8e830d2c0c785a929621d0433e86d30d060b6c923833f04ae0d5471294fd0b3a34b46a7908b19bd53f62ce86bf0ee622dc95686970be62b9a88ad4f51a1716742ca9483059232aa0b1d4cf063a0d2c0c794cf0d060b6c39691150ebe1d2c0b18d0a996353d42ce8cb105922db2a7dc3df0c5153e62f9947d110a11c428f8590a9ef1bfc2c854f5a99e53cc3bb94b115a6168c5714d179a82168c68b54bf806a52fa896d12d0ebe1d24a73c16d0e8d44b6a6994e72259513e35e8d92a4a71acc1a5944f07b60f8444b9252a9e7294c1648ab2a9e31ddca588cfaa9df0c743a64bbb8b3a167c5dd4bbd978e168c5de54ed8d7e1c8c3b654cf83d2533a92fc38b24bd53ae2768494a22b491c19f82bd2229533ea678b6196c216742cf8b5f96be0b2464f4b61a9d6168c5b082c9194553ae5b482c9195952ae0c794ab0b1d44b689692190b2153a645488790c79539ea61944f05c20b8c75154e585860932a71c75f0c5953862fd86289a170d2ca704cfb9a1633eaa70d491003e537e0db80fb016d537635f86e6a22b445413c8cfd803e00d41f24cfb99fa167c2ca8cfaa987534c44a8626a56f1c4c2fd92b699b333342cf8cd8a4a70d2ca6986b30c4a189c1ec925329854bc69788736a1571acc05690aaa9b71c8c3b754d99a82158c66f54d7988a157460a54d585a21c7417854d38e161804a4854b38b3a534aa2bcc250ac2304a9a0c0d729653396273848309853376a2b8fb2912f024404b80cd01b64d02011c0930046531a2a9c55319ca225c66e54d38b2e35e2a5fc0310a5e52faa24d32d0679348e013821b04e203a22a9cd232892154aa68c5951a69348e6918d3f0ab63362677c093005a52422a9ccef0aa6359aa67d4b103d21dea66ecd2b0aae3372a66c4ed0b994a3635f87232519532e33d8a64977319ec5dc54c98d7e25eaa63c33f0682025499654c5812602541a054c386964cb401b818b29214cb617082e3006d32fe99684c896ff32fc5bf54c187621252a5fc7130eaa0b84300870ea603019c98054bd8d7e511aa5dc67d0e99513e312944f0c5952e636186710dcd52de3328661296b13cc92054b381c6076492f52598d664962a58c7130d664e3267ecd2f0b3233f2a57c6bf0d2a1ba43b754ad8ae62fe2a54d4a71f5e3e9c4b48b6d0696063c7d784830b1a1c3419f81e725aa0dec1648cb0a1fb1cac0c78faf090e120c2c68921280a1c2487e4a39a95228e42ce85a1145528e6a548d3d0b4a28e2a54d4a929573ebca2b8fa6a9535294a53c59d0b2a34caa52cd771a79503e9498377281d528e1128675293f1c5ca4f54a187621262627c7170e3a313aa4fce5f293b47f445186ed100d526e3759416a933015c0594d598b5a3562a4bc22514a552562d985ad1acd524e490833ca91b1c2437f948ca923491c19f82bd04f1430e16890c2a91f0894528548d849219a2a45c70b067952268fd87349017202c30b5011a0220baa986c361263e174c1c8940924dd3f0e3638fc3255e4c32a43cd370b32341aa42c7110eaa))) (q (ReplayFast.packedGroup 6 0xb6c2ca89711486293c3948a4c8b2b16544c6879b0ee52c165f98af991b20dea405d49b0c250dee1bd880b16092626571859715f1202e40582e906f62f8a405c98905d22f841bd8c210e2e2b8c2cb880a984326241bd925e93132624933851f05d20dec0c794070bda2f845bf8a8693130dec5f082e913122de6610925e901734bc5bc82251015308638b949710162b8a4c4c2e917c20dec1a5818f067e491c1aa825713122f8e571855515dd26265f1871713112f8e5c18cc3044a47925f0ca6f06f716541bd4bcf8cea42f4a5e4bcd8e2e445a442cbe10c251dce112941929510dee3b9837b11091ca62908b7e86f70ba41bd87170696063c9339407067e491c28f8bcd179e15642af8971184234a411285ed0e512f3e1aa92670a3e16745e78d290b5e19d49fe4bcf831e501c2f68b7f15052f360c7940704ae16745c78bc3179a16bc5e749898e72228c45092ad23d63d1493e84710f2716a42c7477385d20dec38b87730f264d041128be3294d1e6e2ac855f1a411e4e174834b031e0cfc1aa87930b3a25c438b879b16c925c62ac855f16c91e4e112859d0f2615642e9939719511e4e8f28aac8ee70dec4b88bf30696063c933833f0dfe1c241bf83810696063c923892104ae5244013833f06aa16745dd8bcd1786079c2d792fb0ee6120c35d86c70b1e1e4c5e5497186f60ba4a69859d12e215644c44c31839638925f1c5ed2239185ea0b8616979f17b46b0498d8e361c7461849718b2a52a498f8caa92df1ce424188a11f6647ac908437b8b3a2bb2174c28b02c6342c145837b12de36646ca8b8117c625c411282db05d125c64b8828b12de2f8c6cc837b29660a2c5c082251b2a063ca0382e9988a0b4439182e91acd25c6145837b296625bc1458cc11b2a17b45f18b81131a36641bd834b031e355c19f9247112a524462283550702095c49082190b4634540f38d23090616447d985a909e213d43b9948d1b2125be2ce837a91b31c34933437b851634fc6598bcf06f630b446c940686f735446aa94d10bda0d2c0c7837b067e0d04386825723fe16a46b0437b831e25bc4b8835506f60de42cf8d0503da03a424185911a56147ca8188b92721358635f94ed255e1a5a659c28b1a7e53441458d551a7e2f3c6598d510bda25bc5b789710696063c2cf8d051aae30b416d833f248e52441aa838104ae248410c81e725aa120c2c88fb30dfe16a471484f10ee619a43638d4c9aaf0894a0582d10e4649ac40287910b52147c8ff4d0b9b1616746a34c3b81ee1ed25f0c87128e5148e291873a862b0a9c18a4bd78b2e30ea5bfc71d23c1262e26d847893131654690480ba82a14d429b880a91b3063ca6846b98e6a148e8fd90ba863707b4074428b8a460a2c0b18d391b7e236418d86b891b3148c145816310c90c6e14581630a4636fc18d8c3f1b1236345ee8723111b1afc16881630696063c6c681ed1b1226146b094cf0a421bfc384870d067e491c1aa837b12424b543b78483116e3ecc44c84f109ea17cc3348d8690cb165c6ba477791b22232291c8650a461ae63bb871102c61ae49b445238516148ca52828b0a4634f4291828b10ca0c6c621834b031e365c39181ed17c20b444c4898b1aca533c29087090e1a0cfc923835506f6248496a84831f6616a471484f124de4d3445b8d0b1b1d2196145852316fd1fee3c588650b751db616d94931f391ca6168941e8a470a2c577828b0ff636fc18d85ed0e522f5c39085230b66355c35f876d1172540c5434d57851629ba5ebcbd716f2355c61d82250e420b4469782e98bda14843c88873100a185c29d82e88e5335ec3948b82a4bf51d46a04dbf851653ca394cc471ad22f9411282d10a461ca46df937e9b27165c5bc4c35831e0d2c24394f126591fee0c785ed05161c440b1834b0ff61ddc18d936924ce1ae428f87090e1a07b4677833f248e52441aa837b06f2095c490802701d2120c7d985a909ea13c49a690d90ee633946238d6917ca540c44147fb986a063c145834b24ce1fec384870d19de0cfc9239491112a0d5412b8921057a079c0ed925f1a46120c7d985a909ea13c4a4690d90ee633945c18d931106089443b8e78a1b31afca274c35831e0a2c1a592670e1a0cfc923835504ae2f945e9872121b11d061128a5c8517058c3a094c30e820a2c18d87770e22058c1a5818f24ce4da4384870d0d7233bc19f8895248e52440f6835506f6248469184831f6616a427a84f1269a533461a859d0ee22f246a28c271a8622e416894f8a99b16746a447418e82353e2ca88858b3a2b823a0c741299a0a2c18d87770e22058c1a5818f24ce4da428f87090e1a33bc19f8895248e52441aa837b1242167435c8d4f03da34a46158d230e424e441688483117222147d985eb09ea13c49a68d4a9a9f063c1a592471242095c19f837b06aa524444a8cef0e221ddc9b486b903da348c2418fb30b5253fa3a0cd4f0e81540e16887291109353ea66828b02c6499c384870d0696063ca488027248e248419f837b0e221ddc9b486b903da4b542418fb309ea13c49a68d4eaa0316746a94d4f863616745b88c2f1a9e089494654cd97e60a2ca6681630696063c933870d067e491ca48802704ae0dec1aa87110eee4da435c81ed25aa120c7d985a90b3a2f34a7fc6bf0ee553362ce8bd0a9634cd485d4d0b8bd6) (q (ReplayFast.packedGroup 6 0x3f427184b3016a008424953f78bfa1a929a6d34d10554f7e3018f62a72f453c31b9144a7230d2c19f537d8d3e12529a6c819263d4d06095900aa63f0b4c19552fb90320ca2976c2d30f214b3e16c835705e14abe672821d04ae0a6a7afc3491ebd4a2e7b1826f29153d8e3588f62a4fb0afc99993dea4d7196c6ab47cd8e3e1f32934c0b11db128c62d293f6944b28c451250d18d6e4342933c3491fd53f9e0778fe6a2b71abc8ad51178d6a445a92fc72d0eea0c74467522980ce48a26e9c2af1ba5496e0339454a437109c0208078a42304ac9c14f6d8d761b9a69ec05f07c933b6081937c99b73db439b49eb93d61694615456399da336c2b18d3c916722cc9a751ff8122025c26451ef8126025c2c84c139fc23f446098fe8a3cb0b4c1ad8f9ca3c31bfc380812280470d2c049809501ae03647258022a04703e405b4ca1a04632842d18caa929f165c2d1894ea39f1c2c37e8310a35f19643874cd983b20e22669ccd90b3a168c6694cf98e5e1992607cc0f19f1447624c8076a22f18041158626a1cb045c0db5083a10609fa870c18d026606da64bcc97199533d601b818b298d33be67a8cee993b0d6c92d938e97c72f8c2aa856119390a1e8799037050e44a2811c5970b32327a449c89310413c961698f24a02b024c04a924691ab235486f4d55a02a408c14490e09a2f355468b4d87812e361a813c1d9067d405e80b82830512409a80bd017050a439287ec36106b62caa792c35b06552a5654a85a3152d34160c68d049af717f43138d7b1c1f0184312489391264a2c14288429adf011c7074d5d80623c924b7cd5d12de35ba6c3c3b1006d31a66c38c690ac231d26c3c55f1b0d42f6083813ea0930af413f5011a7e601da7d6c3bd0925037e2fe80de9af352546ae85af1af1303ea2b8563181d3e763ca82e49c8f0c3c0ae83169c4b0b041274dbf858a1b726cac723243536462a6943c992f325c1ab8c509b170d6c1c84c15890e130a609c4131fb1303e6078c130abe3052605c72f1aca1c3a5fdcbfb1815362601e80789ac32a445538357157931866b08c6114f9361e2b18c649aff0c4c5abc11d0e1d2bfe576859715fd2d4e5ab855f16a535ee2fe86a92792189a6b2c2dd1ac935de02d8d7e81bf037c3524d6585be00da28ac4e70a2935861b083671525355e161824e98bf1c5c8f746678e2e199a4c1c0691305302e62f8367181535562ce859f1a0d35460db81db250134be2d48c4e8abb157469794d89a7f02c42634d358e1a0c3a67cd4d71859157667c8d550aba3662697c5610abe33c2633c56118cd34ae1ad83289a5329a42aa8a6a9a4b31541b38c0097f70d841ad8bfa9a47045408b870e8e531c5c3944d158bc61dea0f3c1e7259d33060e5838899533fa444d9048986f4e3c1ad92688f9f43f497440df8d6217f43e786270456189403086a9076207ac277809706a21c4c3a88c3719521da43bd80df0bfa1c4c3a8872b0da2500c3878037022a047c0db858d039a3c9a06fc1eb0d6217f435487cf0c4a189c030822b186e0ec465484ef012e1b6c06f80e3006e06346914c37876213bc61b47cf8d6233040f586b106a21c4c3a886211a2a473c3e74d158bfa1ac435484ef0db608b411581eb0bfa1ac435484ef012e037c0718d15092200dc0c6852d1a4717342c64d15a04233ea687c35b216d342638d8af69a0b14b42c64cef8e3235b2660c351053532a627780970dfe14b401b80df28061b6a622c5a3150100a61a885fd0d6209bc3528c450052063c7d68341058a076472540298052330467d4029998200a435883510ea24c1c1744c4fa17a511a014c26f0bfa1ac435286a909de124c1a88c4f0052025c14f8ca903560d02654c2c51ecd313e3988c450d621c4c3bd8f6e988b17f4358826f0d4a1aa404b8713188a32a46278cc184de4082659c3791c8d32a60538351031e3eb41a0940d1c51313e3898c4519f506260c48340988b1ac43a89244986f408424940a786a2029c14f4c359a1e521a5f0c225202107be16d834b031e491ca488be104e207ba5f9c67517e5308635f8bf386c22dea5aacbf30ac215545aa4bf396ca156c5a94be39936156c6544be183be058a57cc25715f12de60c78590960b0a2448d4af988e21a6a4c6c0d301a20e2a4c2c5ed0d2925be2398d0892d3165c5ed48d9844a527a446c72f0cc11e6e1128a4c8ee707ac0b147298e421c8c61b4595a852216a1bdc72b0eea15b4340874683df0d2c6778163031e52440f7802701d2120c2e08fb285d30ba42cb85991a090ba669a85a31a190a2e287850701d1058e2ca837b02c60ba44c289871a72168c2cb8d111aea063c145870d186a1642145c37b05d2058c69c85971aea063c2d18d111b1a0a2c6c5834b112a5244923892103ce1ca40c7834b248e086419f83550e2e261c1c0896f1a451ca61bd82e902c634e42cb8d7517ba168c688828b1b16363438b8d89187e2234a69459586f6058c174828b1b163f2469c42e986f6058c17488d929850ba6174859d06f6058c1a5859529863524692818f0e2e46ba2cacfc925d90dee2ca837b0e5234f446c8d768e531ca4174859515f22de2394ca6f0b2b16541bd870d05d21ca42af896d12d2529c2cf818f0b2230d4681472986f60b6c1748595189e2c142ce8c2b286a2db22cacb0506f61c3493382e90bda) (ReplayFast.packedGroup 6 0x3a249ac11f032d24c66178c7b06ae32d2491cc8118720d5c65c491394c6291c55a491180aa0212487c5a50b4e340218fc43d0c4908de18f8931121e08dc2bb895924b2248a487c90f11e1240649b85a3126908de4808911046e244c4ae859f1299244e2ce85a312a1244648881eb063e19ec4a38912922324c418f490f8cf60c7a11bc31f012e024448a8237098e47fc28583db12c6167433a8986846f024c04b85910e1a036406b801b012a00b43b386b30d6e491c4878237127a4d640fb894512220e241ad8d54922b024c04b858f012200bc00d8b3b1229251e46485a70b4a251c92c894c92c70c7c33a896292b3244c18f494fa3ce49848f14907921a0b5c4834945863e19d44a2493d863e19d449e4923929e25642cc894c92230c7c33a898e921f0c7c33a892291ff502473b48ed856248a2475c3472029239e35b920291cb025c04a93aa91971c04385865e863f0c7c48747b9855e317218fc31f11961cb4335831d0f721d22465c31f01b2035c33588cb11ca23b41c5809501260d141a087010ec2539a472c31f11d623bc16c835711ca08744778f9d11cd239606c831f01ae0c8c1c188ef11d60d5c6aa94549197035c06c831f012a024c335838b0f721d2438094f7068a035c06d85cf01b20e2c47788eb122223b448088ff06ae468a3dcc091012a1d7c3b0829f11de0b24472431f8cd6508418f87b912e6232a18fc0d701b219aca108095012647dc18f894aab03024400d8095005a0a64ac08234ab0b1acc44b83db23fd560e04a809305b60d0aac0c091012a1ad4ac04d55812202546aa558186920a7aabfcff10c1e3feaa7bc097012653da8fbc095012647daabec09501260d241a051f7868e0d020bec89d02fa3f7a63ac6b323ed27de359862493e731d44fb859d13e531d62d085a518e955ee019852b2a0b1644a82858a940b282485b8a04a91352249b155798b4216745134c7398e6166c2cb89f298e727d42d28c72a98f0d24a63826b2891531e01b8195298d170624185c10b150b8e2fe803304de0b8c7b18e1f068613bc0ca849285af025404b8e1e824f0b5c09382e6900f37644038f70aaef0b14352557589de3792ab1c41b084e558aab9c12b1331558eab18f54900f106c7aa461590ea201c3768614aae318bc343556f820e05029a2c71d268a4dfaab6c4b71e3d525ea4b8b00aad714dc56f55698dda0b92a40ca4d0e265202ab3c7130e221a32ab2c981282d543e25980fd2a1d558e7a080612a99211e42381ff05520e72ab0c1ff2abf0aa411f555d930201f2aadd2bf1065556625b83eaaa9311ac23695492aaf12f478f5555887a111c7a0542381e2505c2519422aaa7070485e555181ea486a66dc71d19b5553e02a8d5eaa9b1c4c6af4d4d8e261c446a3866d1a99552e09c81709a871c4c33886751a85552607e80f908d95036025940caa8f1bdc06d91ef0b8d55162a285411ea1550e3978316865b0b4c12c832ca96352c492555418c061a921dfc3bf09294bc62f986bd0ce24bc2a9fc225101554f61358342a3fb08748fe553b8d6a189aa9cc48b1f65409e0e99026a17306ec0df90b896972d3c85b8b4a804f00d40168027003e0d2ca244f1b84123c6a400c80127f54ef61d2847b277a0f3a811c04f204554de02c922eaa6b40441d88076aa670d9c16c8328a8771d54a1d9246aa6313d4a0d552f8b4e3f9aa96c6b30c5954ae33686c30e3e1472676c095057e33b269ac6ff1a6954a6104830725a13ed626f8fb4a85f01041d284a7285e549e0768078aa4b0afc13f552389ca1022a04d4091c81548608185e6925724ac49b41d783ae1254019814caa3b5474586866d1625547e5868a77044a296aa8ec6750ce22c2a04ec03b0139546e086813eaa3304340c05517a66609daa8ac1d106723af2a89c4ed273154462bb8198a93f1884a4f480190020b32a87c4e30a2d54360ce87feaa170ad443f5509887a4eb2a83c3ab09ae0fd2a60c4e329810cae16c832aaa0b074c0cb550384020a0c3da4333855e0cca94bc08d054e0a0c94b54ff907a1ec2a7cc053046a08bca79c6b50c4953c61a886b1260d53b608084610a363f5428984e3099153662fd867d0c4d535e10882bb0499534e27583b70815534679883f5299f003c00a8c78a99b0ec4a7553f78d5a4fdaa59c4e10d9912fe033806905e90cce19984bea9534bcc3c285252179529e2458590a94b0b0c129549d868e16342c884ed076232cca63480ba93a1ba4405549da93a1cdaa4fc061046d526e124822ea92b1d7c313533da67a1dc2a49c4ed092521ae2dd8181258e21aa99ac6c30ce224ca448c6e71122184245dc35504760c3a43ec87911750dae0e2836b10f94abe85b93351cf10dbe32d846a840f0c94103836f276d21f607b84d3252d21c62f6887110fa4abc30951c1a3821a52a43c0611b0d48de2599236a8eb1dd42b687469dd30aa4774547384e6099c0b152f7838e024c08192f6a8af071c0cb52b180ca4ac2a2ac09501220a64472544f8c9e39d2a23c1c30a8242f2a1ec4dd27ad50d6268854527ad507e3e592350261506604a82bb01d1505e26b83ab07e539ae21584a71cd5086613d827704321a8aa0ac119073539f627184b31cfa02d4010805924ce12523e0c03d0f810e561cc83950ed137be0e18deea81b0e8c20885390799500e34f9404a7fb)))) (q (q (ReplayFast.packedGroup 6 0x57f415280310616093236ecfdf1ffd0c2eafe830b20120ae410941459d020512185d5fd054a041401886dd09d213cc27a84ef20023ff48028fff0fbe0954176959b06163fb42a68def1d0348fca0b430b806257f415287df04aa378c6f08119023a0c2c1838ff924fa57e21a2c2df02320c1c1a247df8dba13cc7fe84ef1ffe0eac27a900509d24004afe80c9020a00cc00e80250056378c6f0862f0c92401c20c83f510824b1c3ef8323265a3f7c8d781211fdd1f7e36e862f09de3ffc27a900509e63ff4afe82a5020a00c4003827f1fea0ac47fc838d1d020bb477f8fec8dbb57f41528025005600c400380e90dba09fc7fa82b11ff2093c3ef95c28dbb00ac15280252bfa00cc00e80311bc6378499686dd049e46be32991ae8dbb00cc19195fd054a0414003811d0a5a04847f693711fde3ffc36e862f0cb63ff40be95ff8b9e40121a2d3d912420d1214bc2970a5a173aafec2a91fe557ee0e195c9a77a3fb297ac0350816534c52384071ffe40242789005099a5724206844b089e11048018f8b1ff64bd42ea80411b8d37fe2238dfeab5f019c03495af1fd9577e99795deabf30ac47fa55f78c5e18dc99c8ff2abeb217c28155f381ea576aaf7c40f1c79001eaed95ef000e07247f64007800e3fcc0dc80f3216557c6999827eabdf072c7fc55ed888a548aaf5c0f32bb557a607993faabb756747c54007839256740034213ab2e3fe206ec64f049d001e7f68f8b03963fe40e69005038e3fbc06e80072012138415c80f32bb503760e58ff9038e3fbc07280e301ba035c10982111fea0d1419381e303ce27caac5d58f201149ae3e9884907f1001e071824f0c9249ac7fe80072bd1052e91f8142800f038c126814b1fda001c2a681cd2009001e071824d02963fb480382ed049e18bc0dc81430fa648f442487a32b163e2c210807d000e0fdaaf4c0e3049e1924803926b1ffa0934176862f0372400c20e814b1fda15140a187d3247a21243d183f71d0a0fe40038ffb09a201f4800920f1f15579e7428ffaabcb11144c855e38a9a0fe2af0c45d27fd577e9fd8ff0abbb535c0468ff4abb7043404581b901c606baaecc2ed0499575e31884212aba0fe2aeac0f52561574e32d8a46aba307540a655cf8a8a05b480155cd838256f2ae5c3050e1e0ed408e852eab0f133c1d2847aa6630b0c27986d69bf70eac1fa486d8dc24022366c62f0022400415d8ff50586402403382a501ce034c99895bd10da4c646fd86cd0dc21a448038fff0c9e3ff41fc83fb081a0e8cac385169bf7039c071876b048b40142ee85cc80230b0cad1400d8382019c177800d26424d4c9b3801104890036005800d1bf555fe14c8283149153de1838ff88fbf192480387df1f160404a7b47df8402087432d8ffd0c92401c31780eb01aa00fc21080791e121e743cf8fff0fe21f7c14192ab04521a3cabf86e507624004257849496af0c1c0a6811b16ad572636f9006a4ff49fc03c4da39c664022400c2a7050620046d193b6ab4f1534ad355c783863fb40a995adab5a3e2aae2d2bf2b2e2bf44bb8ffd0c5e19241fc8421200d0a5e0ec869f052d570e7fb92d91fe157060809001089e56c2953c013002a04fc953823eab7f106c20f90010bae400aad5c53f2b5556f604682b1264156ee93f8242ab2713a4ac955b9a5d6551626884cf09a613547fe8fff200a4024aa294d2ab6f08f4adad27f27e94af61da92bcab67070417ecff705fa3fb2ad8c6e5200d56be1838ff2ab33034c06a86daab1b0aa407b84f509de40147ff808f09a201acacd958d26324c840e19598ab5b566c07b803f00f21e7495f86e3201213d427790051ffe505c2a6853f1fda56ae0ab9002ab5303fc9758f8b2b3600fcacf55a7829a3fb2ad2d24101aa0212ad1c6e3201156863719000ab1b505cacc85452b19567e07a8078ab3b05a47fb559b8836105cac68f8aab33054c7f6559785f23fdaacac4431221516e046945aab27175c2e648c1848631749658001118156464bf958f8dc2401aac6d0032b1705bc7fb558981ee0adc20d8fb4a98312bca605587895e3feaaacc587249955360e281bd200a161c7f74e038002003470155458c8e401c0e684f10b9a1774a7bc6e520014f969f28feca77b05547fb50fd8c6e0e8c26f83fa97fb0cbc1a88bfc8c7f191431f4c978882252262dcc5b1fa2106c8d44c5b881e10547f14c49989233141ab8c8e980f325c603836718b5325e1b0835b17ed2d165a28b2d16720d9c5a74b45a1fa2cdc1ab8b4497f72fec64b5073a3ce312262ccc0506ce31624a6c349129925b64b69073094e40024b6c4ab093e3ffa497c49f2779236e46d896d025624baa73c3a3255150866e08e611b91502638987ea91db023447653ab836647da99fcf871eaa18dc76752618a8a55aa92dc06107d5480e076933ea3ef015c09b4e6180b61c4c73051a380be04da730c3b12ab11ff6389801f0ff935563888d5515c615545834d558e2215442ac8aea9a032b94586855515e132e62a2853f1cc1320672a8f4f1c465514ab54a4789e6102a4c7c98f0c6618d47ac498f9da618c475d498789664e824b9c71106423c524b1c05b2a99257631c925b12b3004c1f949518ae21d1a4a6c34303a20cf24a3cb931662089461f4945843a499a49ec35b06c22fd249bc59d0b42268a2e5c5cb26b2) (q (ReplayFast.packedGroup 6 0x70415d8ff5011a084c08280312bf906beaed93bd1fda1a840079005071a084c082803110da06bc0e08ff90062173a24dc4f5093521b60088ffd0836003c80280bf1fde00cc003808f00023ffc03c84ed0b0e124c3d385c7093a217c2e885028d43003c8028025005619762019000871b0094015800701d657cc07484e72001003e018838d1fe6197416095d9071a3fcc32e82c1277a3fb40e180111ffa153405f8fef0242047c10981050062378c6f08def0fa621244369353011a023c0078ff51ffe0fec19c862f2152095435083090e1d21b6018886c8cbb57ac32e486d90da1b76317824e8cbb3fe40088ffd020a4ef47f6865d1bde4bcc1c68ff303861534033821326a656f47fa82bb072640243b5897c8cbb0e347f995eb05da4ef47f681c300223ff42a6803104a21b341264393817e3fbc0198031011a023c7fa83931ffd0a5e31b8296871b57ac9de8fed038600447fe854d017e3fbc109803300620a5c31b9009071a02340478ff51ffe0afc1c9c4ef0d3e09fc0ca9370871b4ef47f68213038600447fe854d020a18e214bcf31299e0fea05fc0111ffa4ef47f68213011657ac05f900501c313746c840bf80563bfc01280072bd6038407480111ffa02fc26892ea817f0e4c7fc802b1dfe009400395eb01c203a49de8fed0376022c0338213020a4f1c96380bf05da0e3419181870aee1f9205fc08b017e3fcc9de8fed037657ac14b862f042631721c9c0bf1fe64ef47f682ef0cb903860709009277a3fb40dd808b00223ff40338213099a13bc27a84e90f7a3ffc802900110920e4a14bc0e120124ef47f681bb011600447fe8067042657ac7c787bd10920a5c27784f509d23ffc802900107270eac2a6959b07e50a5e9de8fed017e3fcc32e82ef1ff20bb477f817300660074012802b000e252c9de8fed000e05cc07090091dfe197417680bf1fe60bbc7fc8ff7052e4014015802501d257ac0dd82130116019c7c793c7258e0414003939f071a1a7c19186dc852f00ac01280e9006600749cf8e6f071a0e4c9968297248d3e3e9de8fed017e3fcc32e82ef1ff20bb477f80e1201205cc0088ffd00660074012802b000e133426b80e91ffe4e7c34f894b871a4cb44a5478b9c66401232eceff2bd61e2c0088ffd004a00ac003865c9dff57ac0709009017e3fcc9de8fed037600447fe8213020a001c07382c5057e3fe47fa82ef064e574c3c5818709ba15dcaff40e1abd600447fe84df017e3fcc9de8fed0376022c03382132736096cac880e11f16232e00292e290db00447fe93bd1fda0414012802b000e03acaf980e92002139c27190051dfe3ffa05fd5eb02e602fc43680312bf21e2a436c0111ffa4ef4012802b0062001c26684df09ba402480282c304aa03a416f81230a5a1f9205fc031017e0b042e7d597049902feaf58ff9017e401c32186490b9e00447fe900909be1e2e9de8fed011606ec08282132451173e0088ffd2012137c9de8fed0376022c0338213020a00cc018800705da57ac12694d7278e039c7fa92c7064e061c2bb8f8f26e23ffc7ef95fe817f05cc0088ffd277a009401580070cd602fc16185cf0cbb133426892eb01d1173e9de801102e619ac05f82c30cba194c7f681bb01163ff40338213020a00cc00e8025005600c40038de31bc21e2c91e96011bde401427a85cf0a5a302c12640bfa3c2232c32f8709024500460088f8b2c1618bcb0182ed277a3fb4109803310da3fcc1778ff91fee02fc05e81c3037640147f784f1072e4a7c7fa8203047e4b2c3ce927c817f21b47f980111f1602fcb05862f042600ccaf5954509e649042068e032849551680486e1200e402401986e31bfe4002436d60b0cb6193cac54011ac060bb49de8fed006221b47fc82ef1fe65514126844900224002436d5452c16009401580070802113cae0900701d20b14436554580660074ad240bfabb6551405f84cd006649f2aa2d60f2a8a4002b07c033099a490422390072b721e7496584cd2c16583c7f9865b10d9583eb05862f2c064ef47f68025000e0bbc9938ff925aa3fd2b05c0332c16102a6d1c6e31b45583619c8ff4ac174ef47f68213020a133427884eb09ca40147ff90010386023caf9863909ca4004af993bd1fda019c26684f1200a070c10984eb1ffe023c43f879d006615042039003087e11347fd921b1f15580eb0184f1200a4ef47f684cd0386139480095f3020a084c2758fff011e48a2b01c03324821034b01923d0f4656747c595eb27e9513ea279006a7cf111c21e900727ce3feab02d60500f1582603e9605800a08f2b01d3bd1fda00cc6f18de12c0606ec7f7811f0242102cb0283bb20024024b03c4472b1d58160198de31bc2102c1dd95a2ac074ef47f681050279580601895d8abfb4d4cafcc2ed04a1574e3ec936704060bbc11e5591abd618dc2d88ff10dc65644800527da7ea10349204e819bfe563a3efcfff0c5e534a32ec0250056001c07595f301d213a4800465584fe4f6413c430b8caa19743874213854a00c4afe824d0fbe40241098ffd061657f408280071bc6378417682df1d0218bc36791af023a14b47f685cf200a3bfc7ff869f054e3fd2740d5fd054a00c412747dfabfa0a94018824d05723a047fc4213abfa1f7c10995fd00660ae4ae990089d03565cafe47dfabfa0a94018824c8617) (ReplayFast.packedGroup 6 0x234268959d1f16106c15495eb00ff019403f4247805a3fcc04684d12b3a3e2c20d82a92bd6019403f80bf83825722016c0bf05864024ad080bf048e103415d8ff5011a0b047fc82c320120a94af5959d1f161b84803844708a63ff47fd84df008201e4958879d038a06f401690051fde003c7ff42fd811a019401f8283040201e43ce87a50fe2200c95593b7059a0d64360887e848f02fc16190092b1e091c6048ffc848f02fc15d8ff5011a0b047fc82c320120a94af5959d1f16019426f824705fa3ffca6083b1095e482434793f707ce5534030939b1fe21fe495542fd817e0aec7fa82c320121a4412380e72b3a3e2c17e8ff112960e3217ec2092591091eace8f8b1ff6105412380bf05763fd417e8f932afe3fc217ed59d1f163fec20a8041017e0b0c80484df05763fd404682c11ff20a94af5959d1f1656cc9584247817e0b0c80484df0576039caf5959d1f1618bc321824705fa3ffc4b68eeb1ff50bf68048ff52b3a3e2c23886910d562b2420a8ffb25923fc414c828314b102fe0388007064a400497c8fff05fa02fc7fe42fd864a4004038800709ca03a40178237200e193c2238e88817f0c9480080712b3a3e2c00380bf200a139ca0c80e91fea08dc00c90090d220bf4206838d1fe24cbc472890c85fb139cace8f8b0a3656fc47840bf864a4004ace8f8b017e108420f80192006402417e81c302ae3fb217ec2ad0756135c04795eb2b3a3e2c032800d000e4c8498c8373113a0bf41fd4373855a57acace8f8b00ca3cb43ce862f2bbd02fe26b808f064a400403895eb2b3a3e2c4bb90070032402415680bf06e64ac4317803f265e3fc205fd59d1f1607147fc80bf1f0125deace8f8b000e08dc07484e9201218c415695fb115d0c96ad883250d9b1924ad143258d9a3ff400386e3049e0c949b546cd8c9e1b324b6c4530969252eace8f8b081a107c28d85e12005227e27c842712da0e94acf86bd0f3a20c423d47e383fe00fcacf82290fc61e92436c6bd1631208e01f927e842b085412742fd85fa569a377c4210efd1a4e227864f254610222a5c4d1081e36ea2a3cffd1fe6152c7f885472b45152e154806b2be6133406a800d000e1b8c80484ef09ea3ffc802808f0756566c2a594d1273621fc990863504b61e7498c900707e6569c29f82ed2006581475c8f8a8a97070c7f6959d2b563e2ca0b88490f4e4fd22a3d58d2b590c9680484ef1ffe13d4802959b0756023c0fe806b2be613340068007047608241088ff11fea0a9c14195c727364c8418a86e50ff24c6495583f307ea1a4cad3854b0a8e15343778fed064a53da366d2f501b91a86278840b006a355cad1465d801a001c2a28fed060e0532326d5eb1b01173e80386472011171e7f681c127c90e4e2fe862a871b00fc15695eb1f6a01e47f9879d00e21fc400382ad25563ed47fa94191fe5006680380191fed09fe2a28ac2803315e480181032bd613a400c83931fea1e743f8838d1fe60b0c13f4579820613a4af04393ab3a3e2c27493f50856107c7fd8ffd0c8e39d21c6c00725964c9c62b862f02aa3fb41778ff9058a0e5c36b868f1ba50066ace8f8b020613a40038095057e33b4411807300323fb47fe8393200615149fa898107190e4e22e909a871b505c7ff8e590d3e18bca6095e684ff001c038864928324cbc36b8ff51fe21a3c95541af875e325a05fc7f1058206bc7fa8691017e3ff49d492ab1fe106be26d8211012a0b04047800d2bd606bc9978977060e56bc7f6887f03763fbc9878339253a2ff413f82138d620a8a0d7c2c100e24afc0038de31bc218bc32786430c9a3ff41d583f516ae3fb444e90052b36197205fc3ab1062136c44f86910b3211ea016c3ab09b64afc1fa86371fe618bc0358831011e00b47fa889f0d2215dc05f40cba5023fba05fc7f1000e57ac955887f1fe207040e281bd265e3fb48028fef01ce4d54913402d8756136c95f95f707e9009621092a880230034016801b005e025c11b8fff200e135c7fe8647088e4eea006c0111ffa02fc7f7800d09ba135c26890051ffe4004007c58724190036012802b000e003c802800d0af2402427a80e925d600447fe80cb1fe6566c2bc9009001e4014ace8f8b1dd218bc9de8fed0426019c0d7800d071a0e4ca0881c11c663fe22bcc0111ffa032c7f9800f200a0034012802b2b3a100c7c59589200100360d780cb1fe600447fe93bd1fda084c2bc95eb0b8e402431b800d1ff20af47fa86e3264e40043f78849263a43f47ff92091ff5171e0d780cb1fe64ef47f68213020a0b1415f8ff91fea07041778c868af306bc0658ff3001e401405f8fef277a3fb410981050b0e3ffc04795eb0b8e40241628ff9038215e22e3d5eb017e3fbc00790050b0e3ffc2bb81af01963fcc0088ffd277a3fb41098637001a4c8c7fc8691057a3fd20d7c0111ffa4ef47f695cf1fed032e007900500223ff49de8fed00ce084c00381af01ce0aec16082c31fea3fe4804808d038257ac3de80cb0d42173c2a285c70bb2400a2e7c5cf277a3fb40d795eb05823fe40e086cc8d4302fc7f780111ffa15dc2c3889f1ffd173e0d782bb1fea023410995eb277a3fb403382c11ff207043de80cb05864024073800f200a02fc7f780111ffa173c2a290030bb2245c9188fff0aee227a2e7c1af2bd64ef47f682c11ff2))) (q (ReplayFast.packedGroup 6 0xaa47f9959715f9000600895b90002032c3ce92bf0fe24ef47f681bb1fde00640028ff300220034975800306020c240038ffd00163fc40378ff504220ce4987929d21522ff4109406f80224aac34786e3256a4022005c01125d6034c06780cd001a378c6f08209005a3fec36e854a800f004497593bd1fda070c80281bb1fde378c6f086a11daa0c2a001c0110002032c3ce87f1277a3fb40dd8fef003200147f980eb01a656747c5800d000e002c7fa80032b85002e98781ed253d000e1008800800300640028ff300024ef47f6801101d656747c5806525c6000c01f92291fe20bb403f4001a77a3fb400880eb01a656747c580071bc63784046808b018200040058ff51fde238c10883390f3a4a7485487c90d6204f41ca8e0a800b006400283971fed001600c93bd1fda0044069959d1f16001c03780050376070c7f7900525d6032c3ce92cb01ba3ff4ac490091cde0bb41c48c572c19037600893bd1fda4bac0e1900500321b9437185cf1b45032e00893bd1fda4bac0e1900501d656747c5921b27ea3fecacd84311ffa3e848014005a77a3fb400880eb01aa56747c5806510fe4c8497189830f3a4d9c00293f5047e10341f8862f08123ff2037d3bd1fda0044075959d1f16023404580c11fea3fbc0d692a480330044075959d1f164ef47f68ff9038200648598ff280330064ace8f8b00de00fc7f8807f84120044039c0d3049901be9de8fed1ff20704ace8f8b00ca004407592e300324ef47f68ff900de3fcc17788e880df577400cd3bd1fda3fe40e0801101d6033cace8f8b001a0bb400c8ff300de0234047800b1fea3ffc10880731ff6521c03f8ff0817f176448b407f827a4a149fd407380de02347fa801125d601cc95f95b104220044069933901ba01fa039d59d1f161e7477b90070d9a4ce2037d3bd1fda070400880eb2b3a3e2c032887f0f3a01cc03795511ff501fe7fe862f0a9501ce975801080df4ef47f681c12b3a3e2c032801101d621fc3ce80d5019e03340068de31bc23fdc17b82ff005a3fc401f95a925623ff4219944e805b082495e4019a77a3fb47fc81c1002203acace90b31f1500460378ffd00fe004427895fb2009004603f8019200201bc7fe807300223fb40e081bb03863fe47f79005012638a4ad1401180324004008806f1ffa01cc0168ff3055256747c5800d000e053417680bf0f3a4b2c62b823d04863fd4002862f012a534c6eb80e91ffe3fec15f889f201102fe00c900100de3ff4ace8f8b2bd655449fa8ffb081a37ca03fc019200200440378ffd005a3fcc154959d1f1657ac03f8ffb0082109c9588e03011e1f7a03fc0bf1fea0254008806f1ffa01cc0168ff3055256747c595eb00ca001c1d7807f2642023c7ff84eb01d20afc80480cb0c5e380c0bdc40d1321032e0378ffd011e3ffc275802d1fe639d44848633200d01fe0378ffd00fe490400c900100de3ff427995a2817f0064800801100de3ff40168ff3055256747c595eb00ca0234a2d93210c5e1e84aa88ffb075e01fc9d995a280ff56747c5840d0c990066008806f1ffa01cc0168ff3055256747c595eb00ca001c272807f003208dc07482bf1fea023405f932128b61e843178ef70b923fea05fc07f00de3ff403984e5000e006411b80e9058a02fc7fc407f852e01bc7fe837300fe3ffc804806f1ffa13940038073052e091c19292d51fea1a440168ff304060044154800d264e1f9c994942904ca0c8c28b849d08fa15dc0bd80ca848f01fc7ff808f048e01bc7fe829706e718bca914247802200b47f982a92b3a3e2caf58065048d0c967fc81c506490a5e804806f2c0e3ff203fd00900de3ff41db8e80802301bc7fe8073005a3fcc154959d1f1657ac00384cd277a171c7fc92d51fea01fc8008011052e40242e484db1ff63ffc020923311c6111c3ce9007259618cc993407f80fe40140168ff3055257acace8f8b277a171c7fc806f1ffa01cc26a84cf20123ffc04b8e28852f001c0378ffd00e6004480484db1ffe13340168ff3055257acace8f8b277a171c7fc92d51fea18bc993899125961e749f3401180fe40140168ff3055257acace8f8b277a171c7fc806f1ffa01cc0088e2880ff00b47f982a92bd656747c593bd0b8e3fe40378ffd00e6001c26984e109b240048048fff058a4be2037c06f018e4ef403f424589c625b2037c02d1fe601bc80082452b3a3e2c15482972bd61dfc20f9003081a055c7f681c3064b2cec8024297805a3fcc0379001048a0aa4ace8f8b2bd60034003807f029a0bb446042458c6e18d400c900880ff01bc800802d1fe60aa4ace8f8b2bd6001c03f862f052e402400c84e90dde13741224297ab3a3e2c0168ff31fda01bc80082a92bd63ed426f8297081a107c2a69003200a175c90e407f805a3fcc154959d1f1657ac032807f201218dc26f8909048f232c63c407f80de40040168ff3055256747c595eb003218d421088af1ffe39647fa95b5264d01be1f7802d1fe60aa4ace8f8b2bd6001cac4854708361344804877f0c5e091c7fa8095057e03a40378fed064a22fc03f432583820dcc7fc4247805a3fccace8f8b05521344af5841b0efe18bcac4900907de151c10182471ff20b1419283731fda39cc04980971fde3ffc1d58dbf0c9a1a3c3fa885304ca05ec23f437383861e2a192c02d1fe6) (q (ReplayFast.packedGroup 6 0x13449aa47e98e5e110c0298d832662197c3f486b70c0a0faa9aac3f91bf615148e853539d4608d2998d3310fd54d360298234a68f15140a247eb80a61faa998cd830886237a039c20900a601b4abe834928920cf411a80330bfe0b6c35a8de900e54876341921ca64707342f34da79b4e468c31546978e6e228c95682830d2d4bc638c92f0a63b033c2778f62a61f016411a530b84060abc13053098d62182c13686a4a5eb01e47c0803d000101c60388037049e093429692b6a5d713bc6ab93990a5a46ba1a2c4ef26f9065604b94d726721cbc6b293eb215212641a281950a5a048a789cfa11e263b027d2c0951f4924d62a08dee866f074419b8934a5c7106c77449ed81da3ed2062c0c513da27ea96ed4771b194b262d685ab19cd47b68f391ed25d101ce03980848e831d0453c52c58b4e168c5064bd597aa15545e852bd89be3baa952c08d054e4c82547ca87151e30262af8a8297fb30245fe52a384de4fda94fd393216d428629f854121414a7626381b5098532fe05886b7197d4a162779398a4ff0ee433450e782e6439a93ec26d0c16086a939cf9107b61a2a937c0ef0c71203e407839097532ea44e58177173148de0e992b8902f0d5c40b832aa4531c74a35521d87b6396a90dd20f29d9468607f825ea1fb19fca2950fb86b640a2873d34d072142ce1ed8392a14f179c2d488fea13713bc249502987224e9472f500586920d348025019843a514a6f4d1171bd10c7e223831e93b72e2c4ed812b17dd40265d289fb025631ea6dbc0611b6d031606289ed93da28241b389dc9c0b03b4702500797324e145c65005a3d20a62195c3570655400e33a880a93db0d6c1ab89ec93a716744e9497d8e1625f2800d1470dc6453a7ffc5a513593ff655b8abd28f22ae27fdc70b05be37a27fccd57062d3fde077817893f327e453a42b5856a0ac48804c498b4a28ea603cc0718913fd638086f90e0e1c34af84ff3823657427f8c70b0e021c1c3869333215254943304c398e3a1c5c61c4d859af2361263cc10318f137860e28de09b3f25ec6cf487d8cda21f27f7c1d92b253fb626e95e29fbf121cabd4fd981e64fd273ec0fd1cf93f5e26b943e9f9b127cac3464d863a19327d0c4d12bdd3e3e32d933091274b0c4494d4d8ea253c26a1cd431a993e2e06b95469f0300eca934f4989c648da798c4ef28053bfe29f943c804700bc0114ce98e6233a2772c77521f51bbe0d986ee8eff06a43bf4e5b8d5a396a770c7510df61c0c369866509e61d4c926941b00ed3b5607e95569aff429c3464cf5869633d2677c2df1afd33ae0798f088047006c0114ce98e2e33ba670cce119d616bc6744e81a8e242f273ac991275a131a705c0fb1e3d1f5607d87d49c0701749394def8376546a6f1c251049e0bb41529228813b0a1404e44b589c612d26f0c2b927b5377e0e892d484bb161c12e4dd7857e1a7c7a94dd38826539a62dc6ff1dc10e5e1cb8c5b083e105c2088fce872f0e5c6e9842b08463f5a6e9d19f08623f321cbc397234136fea19915c9b771acc28583db0985368e230845b2885094e16082529b3f367c0b142f190260bc26cfc6b72719367630686869b37082ca924d9188de375c2364d718492086a6b6d25f029934fe3618b7a992f1b0c3bb4c878d6e3dba63cc4e900310e5e1cb91ba98bb1a04a564c1baa42145c2f34c098d7e1b0c6cd4bfd9b3a1af46cf4b578d66121c1ec84c896330b6c08f945695fb1f9c99d952f0f5521f62f591b510fa410a564c6a90d462b1615f86da8eef1ddc373438d8d860e323e2c5e10f892afe36190b710fa18f24c1c275043525f6188831305820852199c2030665187630e8688901f203c178497b8d5e4e321c9c6ad072525de5268551149d25b602383cd129753fc04f48dd844a21d493b95690c251ba62f486e911ba1a92486c0cb11fb1c24a5348f18c925292474c3db2a5919be3378719268d235647483c515a90f1e04c828511a90ee61dc9240878b0f1c47483c5158923a655f83c691cb1de49b448cb8d7e3392461c60f00fa50ac1e848c189c6124a45fc1090f8122be26c92dc913f017402c81b6913b3b94a0b489180ca230a400c34904de0b8c01493868fbf189472d85ff197d1e2e08981988eff044c0e381988ddf03ec36ec05701691b3633486650d7619ac4bd46c19af23662355c6af28891a8601a827704fa0afc47e465d8c16032a326c5730e5a1d322e7c5fb0cfe53ea2e3c05d00a605c22a3c3490535136e49095428937138c259849688ff025c2769308801b003480c8283205111f63af8767073d11d628584ca87cf35c46b68f491ae50e5e62d84271fb10e3633685eb112100b6038802c86e71ea43ce85b509fa549a192c6b50c550c2e35f92c4852f1ab413a8ea31cb5091e179854124dd090e23a8180842704346ef421184b254ca0d6cc1b0b46309206ec1d90b99033e358826f0d51032e2458e62819303f405940c18d6e34fa03fc70b0dfa0c3a037c4d3038a21fa00cc2c52615004625b94a0801b0a2414290e68017016c6c340078da61b6c27786a8800b1214001c6af1de5000600082ab1ff20a9c7fa82ad20120aa47f980c9277a3fb4ace8f8b00063ff4002879d2b8a19742a6900309364012002c01100063ff400082ab1ff20aa47f995a92b85000e00082ab1ff20a9c7fa82ad2012) (ReplayFast.packedGroup 6 0x1c1c1884bd3841205f46ab93391f26014c127823527ee0a9407380e305da38940a08139005608741c7831903d24a4c1178c3508fa0d340b581f70cd611843498683053e2d642e6849d098611c41f38de122e22f4c8a090812336472404680f7020e07042a284d10c712f4e2a085d517a6359c63f92791ad13786371916d038615040a187cb0fa220d40cf8de120c24604a06918487cf3e7c37191bb2322474c3b5854d07cd3e7e8eb919920fe44fc8ee80f7020e134c4764c398e3630e27b9c2c913292b7656e85a315d9038604580e082fb082402992cd02f93c4e789854d0a82461a789d1890a8a46525bec1eb0ef6240a0b2c5451e250506015820902822df40b2820900a601b47c9824f029208d406c8f8529f12df60a08b7d1f2608247128f578056399e0b48c349c9730dc436c6c310d930de55b8aa114e61b2c58a4c35a39e53e25bec14102f922c603584df26351fae07380e30b9905060a981410412355c23081690cb3196484c43d18a72012c1e8414180a605023f4c7530e1e194e29686528cb31b8c84f46538a5600da0bec02b0412059602982350bf653e20a0c209259901c635b84748057116c015823700a60824036815300e23e4c712864d2a3a0f5c7518d6502d2057c18886e50fd101ce1048e252672014c039822e80e3116c01586e5041201b422d802b046e1fac75183db00e22d64099805302ca08bc147824b028205f40e581e91c9505f6036845b005608dc3f5816500a60f5c6b281530e5e05a418840719eae399c029820900da483c22d802b046e020c0b2844311621fac1eb8ea31aca08bc125862307b62df43299409053e4f149c380710cb2095c082824b0c5e08dc104821d186a1954a9292d91c520c8c8ae916722da05f48654c358e5e08dc9d1880101d207840ed8ca1152a285461a8c3714d13d5e22d86e50055284e50a8a129e7f4da409e4e6788b605943f5806d0412483c22c802b046e020c0a9872f00a6110c45883d71aca08bc3b08351069a05a47334ec98aaa157c5774e67862238a42f38dfb839607ea458c2091b0608d20b2c209269a110c104845b00da0934161802b046e186c751865f0dca05920cac4d109aa133c8dc416582a6116c3f4816503291fa622d814123c11966907815302d242621bac1bb268d0506907814102d241720a0c20900da00ac11b8053046a3a8c08f861b1d92050422c8443241e1034a048169032a0bb41ba9339049e355c0738f73213245ac8ae85452ade1f4c424941722cd0dd61ed87d50e5e4e1c9618310832b0824015920f049a0b0c370917082b3296c1648aba828300ac11b820900a601b40ca402ba41e050401581592169065608c935282b3483c0ac916e8057014c10482351eae0b0c7cf82091aae194c31786590fd21034221815f028206542688053281201b41eb862307b600ac04a93c51ff601c49c395cb209e42c48428dfb01ee210499d8087201e0a3c81140878086068c96f402b87ae08247ab8d570c5e1fa4206844302be05040ca84d11cce024c04880db116200ac82790b1212242148078dfb01ee010c14281a306ea2102015c05300560b0c7cf82091aae18bca04952902b20c148d7852f0aee44a407b82a722d20244043809309a201ac6fd8841263250a49908fd7094640ec0de90129ccf188c1eb8f5705863e7c1048d570ca61fa42218141032a014ca04806d1ff63a8c7339529023a01dc6054e6787ae355c329862f05861344035840d1cce42c48488071270e023c6fd80f7054e421498c932103723cfc85c4f5782d21b8c8be47e98412014c7ab87e929ae093407382351ee70ec47b947e98762082402987e92672093c07382351ee70f6c9fb84949eaf0ec4029806d0412361c04b9409058613bc7cf88b11aca4bac1ed87ea96fb4d5427793f2832b42bc0ac91628283057c22c8443241e1034104814129ae09345be8f93058606540b49162832b18bc033819509a23d5c7b9854507f24c647db9055208a418a7dbd55302d245327b9c16922e93d5e26887d325e62124828854507f1065683c91d5232647642a2955309be49aa0a0c15f08b2110c907840d00a65024104806d05da050483c91d5237a3dcc2a2956f046a1f4c1eb862307b62124a0b91cd012e361c7fd819525d6360c9fb8fb7049d0506176845908861034104805300da3d5c99c824f1c4a355c06c80e7046a0f5c1ed93f71d4612540828141239644d48c584d501ee23b60e088ec828341bc0a0813d0a8a07048cb506f89a2019c3e992f3109241442a29417227241148c7505180ce44f48cb904581ee57327abc459081a01b4317824b1eae134482287d310924cc47f683f90a8a476c07f847ea08b1fa432982ed02be11640299409041201b46258235208a55bc2a28f7d270e435a822ce37270e41427abc7e90ca6092c31782ed02be1164221840d00a65024104806d1eae470c83780ff02d208d41eb862307b64df49c390d526aa06ec62587d3109246dc26786a9020e470c03691c70a8241129aac09709de124c7fd8070a38f041c8e1806d0d5246dc9b59045a38e13d4a9881cd1e4e4d540789044a70f0f5c0498ea30242302a9bec3db07ae3d5c3978139012a0d147fd8ea3181646dc1888121099e38a486a90b9238e15049b5c5810baa3a029b4c54524d54d569989135231646dc26788eca663)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7a897cac30aaa2b02511c5991445446e27283b893a716944e950e583b203a2333c6750ccd435e16d837724a2501a578c1f50031199e8588b0f0cce07c4580466795e22ad4572855521ae199c54f83551cce165c57d50d786b6199a580d0b9160143561248cf8a173167457250b58b3e167467f46678dc2317a2d7c5af0ab2199a858d0b115c928d6abc85a5146942c62d289aaa15f0d2494550ad83e2334a505ca0b258a3332671c361205116b667085ad0b66338a855c2570dd14296095946a918b169446250a38b4a277a848c6bf10e123164628a0ca10b1b3c36880e8a1031b3c9d184eb1de5413e8278ef284fb4ccc13e507fa44e0c5a83ec1f501d140c60d1889a94cb299481884a3093e40b2818d153095640c2532d03322ce129c8aa4a4994922992801d05126fd29261128a488a47400c2918a7494230d440588d5085430d441504a0f8e121c3493f48c594221554507414b918a052a7d2c8c51f49187e462861e8fd323143f44653918a194a701c8c51c0537a64628de89ff723147fd4c79918a31e26efc8c51bbd0a5e462829688ff231423f507b918a4be2005c8c5001541e646294868033231400c431b918a0c6a83ac8c5298d302e4628c0a9f0b23147c245cb918a172a676c8c519d941c64629448a0df2314a4e5069918a4bda67ac8c519e9079e46281e69b0f23146c34cb3918a32ca145c8c5051535964628d648a1b23142865067918a4cb263ac8c518e93a8e4628ea2a0cb23149af5061918a4b52793c8c51e4d3d9e4628f66880723142014e29918a38a2074c8c501d1415646291f4806f231401b5051843a355a4bdcc8712f61dca668c5970b463342827c9910cd1282e2d28a0aa08b41043734ebd9d7a163a81dc8c50162510c93492f7036d404e12b9020a01f0d5c1c84c6b86ae336a634cc6918d53ff635b911a9b5b016c6d642a18d6e02c41504a0b8b46282a5e9c34917a53fd6137948b019d3fb67d68339294d3eb6357848b01961a9c3018e3299cf4804a9c87091f59337e673855519bd3ede27a85cc9f5b122c06595150b1d3e7e1a5921e97672ed42aa8bb29f2f1ac43b44f5784d602c47ab83b3077a3b627abc8c5069633d401b833921c93cfe35984ca911b092444649ed856e27b2789c6b10d49399e1a5907c9c974b2c6f1c79d00f9378626883f2894321d49b143ed89420fb26b4c28323c5359e78990a491ef0b4491448c5918a23da6abc3511aad231646281eb2801355e05886b7054533a61a886b5260d23162d288c4999f02f403c4c938bd653a2648c6ab0e12480263fcf13214530de2f5866d0c2130d602f90aa97a709bc90583410e160b6c0ec8c911ec52df6387833b2a2d0af615e8ff496e70484a6f47478d06538c34187470dfa18a258cc6010412189a4b8c97116e615545b44acb894616d2028c05101092576a4b8a6e91db1e1c9b9461f812642b21f3c2ff1e290c1607780f720650bfe17f867519250bfe6018aca849f0f0403b417d87d20f94359945282df168c667414b860a1fa4ae5402b805646820a2c1c30a9a052c7f6414181164c0209ec58309da3eb2015c15f005501ce4248efe80db137c1fc402b828204e4015820902fa3e4c1278e2501a601b475c816f186901b6104817d1f26014c11a860d05da38940a0840d028a04f417f854509be01b42308073074638f44208845106a48f41e8814303821b8c830407382fa014c104823500da118409e82ff028205145e98d5726724fdc015840d1f260bb41048e25043a08bc03986e322a901ce26f895d037604344368f3e80db04f40a08bd3041205f46ab93391f26014c127823527ee0364712813900560874036807285ff04f40be8f9304120bb47129339028200ac1f3861f05fe112437091a48c3f1184349919f22fe419c89784d501ee041c47643e7827a2f4c0be8f9300a6082411a82ed028204e41f38c4b05961a4c341861f0412355c99c8f93046a4fdc12780e301a63894a04821d045e25745be81eb2192392c58c873492bb4ce47cb886d186e1cd61a4833c87cf04f45e9820902fa355c99c8f9300a6093c11a93f701b238940a081390056087403683e712fe01ce0398c351f2e53e43848f85024605cc72543e7827a0514104817d1aae4ce4029824f046a4fdc07383e705ff05f47c980530412093c0738e25028204e40159409186a11947cb82ff24a61c0ca7c43e78f9620d4306840d0d261b8c834853900960f441ea83a1074a127424a91b2827b0514104817d1aae4ce47c98053049e08d49fb860d054a039c1768e25028200ac20682cb08c21a4c1f391bf20e2463489b91a701ee041c29c804b038223b409e81950f9620d41e883d50742127424a43e78a8a1cd41f39183226246b40e080f7011a13444ae4735aade050c0e0906487cf0e8c3e587d3106a21241e8943520f50b2e104817d1f2638940a081391ead0516104817d1f2638940a081390056399c5e9820902fa355c99c8f9300a608d49fb82ed1c4a0504206866b08c21a4c34181450b520b2c6ab8e252672475c8cc907f227e471426880f70382041c0468de28597389499c8bfd19d21cd445091eb07ce31fc26f81c10dc641d489d8107011a378c1658ffc98ff1b8c8c843e78dc646ea0a2cf9f07ce1b8c83a91bb2322474c08381c10a9a05125bec1fb045e0d4414f8b7d0df6) (q (ReplayFast.packedGroup 6 0x2b460b78ad124b22682568c675216129be6048b53184928de537855f28b1288e5c9855f171d286e50d859d0b4a28da50dcd3b0b4228a2509ca130b4e166c5684a15942a28ac2d18a1a942b16942d38d02942728545118a12976b2604a834bb19ab235d25d4c18b006d2d761b08a5e96b74e3c9bf8bf696a715546194b519a82157ca364ae388da11bc1ff83ea9553064c554858f0e1a409a554c1930b21248e49185551261286665e859d195d243e4878a1894ff3f24a2f4a35a16a45046884a1fa74253042354a1999fe289a505cba9200d27f6620855f1851279e5dd8bbc93bf329c1ab8c6e835b277c0d649e39886167461549df8b3e167460b49cd939a28b42d18a1e939b16942d38d0693534fa42d285a313f924de4f38c250b42278a487c5a50b462862462c8c5182e169c4f148c58b4a168c4f04739aaf228d469c4733935224dc57143bb921e26b20b7c16f077511ce2398259013640922b1c5a70b3630622aed2fb116d084638b876e82df46042fd816f0cd6532c33d953b043a052c53f912f26f105be0b7867b158105be33d82110aaa2ed410885550e6605bc33d814b0a6e304416882e7100a47ac55482c916b62d741b0924a8423532c8c0816f0cf6084433585a317721c749bc90c30e72087409288a329c2514c40c87670d6644546688b511932063c6b48c6284231cc40a5866b118a08442d289cc8423169450589df0d6640649bc416f976215848c0866b176e2ee410894cb27a605ba108c561100a4d2c0f887310ac615745a98163042231a25dcc14b14fd05be2aa856128a61acc0b74bb79762158439888c4976342b48c085fb0e2619ac33d90a3231a2ec43118597176e1d4c1a7859d17712ec64fb8bb0a31b08740a5937914fd428e0a5821d29964de48514bb18b462ec2856d1810cd6514c359867b215a282a4d4c5a50b3a26a28c4cc610edd460e2ad8ade93cf16944f351818e620bfa8b9c5a315a9253e12c894e8ba7174c47f516786a2421a6c9d4371b26520a89ec3d913ed44ee99c829a95a72b4c571859f15993b266ae9287045e14bc91c4bc7823a0c4250bc319061d274e2fd93f9075e52da34cc9d3139e16845e3466784b20cb49b68698869f1de41a746298ca6162a0a5c6291d920eec0a586670cd615bc8b3913d0dfa17fc2fe861b22760a740158a170b7d44f6764866722e61acc89e51739d920eec333866b0c4a0f6c89e51679d920eec333866b11d244f63388ae70b462b5a89dc67115ce155457946299d920eec0a58667046e19ac38582dd05be3fec75186b50c5253e4943856f05393b263338ec9029649647235127a4922932866c753210d3b260a581eb0cf622d2723c1eb1343268456685a7134526862d285a313412aa633d8aa88297052c5124ac7806a2b1a6f4c6b51bd1285e1aa8a1699a719c45734a17942e317c35f867116212b1e0198021250e1ad48c04a258ce22c0c2ce8ae6942f19c458a455381a6039c28c43bb8cf62b1a0a5c66702961ee411b855307be0f5c6b292590bf61cbc389866b0776110c50b93f88f733b2489d43bb8cce19ac1dd911714490eee33385fb0cd61cbc669866102961aec92c83bb06aa317c68b43bb8cce052c2a983df231208dc1eb8d6519a6391c9e4866b0e5e4fe420092590c46459c6bd84930e2617ec3308ee10776160c2c4913d0cce17ec335872f19a619848b386d10aa646240a583df046e0f5c6b2871327f23b841dd843f080218bc17683131a6a39cc075916b219a45cc8869127011606fc26987b8a2cf199c0a5855307be08dc1eb8d6519a619ac39793f90bf61984200941b061e44f60aa95429c8f1c4c335872f27f217ec3308ee10776100411b8f91280a506c9f087e92279334e11b86670296154c1ef83d71aca49642fd872f0e26285e1248a16944b1cbc33385fb0e26052c2a983df07ae08dc92c8d65142f1fa467d45538296199c2a9866b0bf618a472d872f046e020401593f90cc210041ff941b1aca16fa2a9c6670cd617ec72d918902964964397846f08d210049d085530cc21e3ca0d85cd1c8e1c342c58cfa8aa7052c8c4866b08d2199c11b824b080249640f38a1685970b2c314414b8e6215d42a98cd30cce19ac2fd953b0d6a18943978a2507b20ebc0a593f906a200ac49381e90ef6421a512c7310aea154c333866b0bf6334c35a86252a7608b488b872f0e2608dca5b803707ca359401587e922ce249c18c8c0b0ef648145124cd3a306199c359867b19a51b6612586d8a307199c33594530bf61894030872f045e4a1c8c151898cce19ac8c4918d0cd64624911518da4b2462e0818518a31313942748d82a30f2bb48c2c5a51365460e58c94b69127224c03b5181846e19ac7518f850c4945fe221802b27f135066a085591a59459e0a483130056249c4cfcd2302e122d64cf85a515810bde8d08170829701842fd872f0e2608dc3358cfd07ca48642ba8553075e4fe40158927256e22d40a582f702e1454e06a80e503f533fe2d38cfe9aeb4b746ba51418b4634e210cc2190d4d2b4e2ce85a315a544fea478a6c89b70b6c1bb8163280e4a4c91384da85970b2c23445bf8b7e0c3a89ec72f1c8e11b449383ff0e5e0c5c1dd81490a5d349e0b68d26a2772b7c2ac8ae2a2730dfc1c080e8a26f14ac296849528ae163a89ac5cd03a61642898c29b261e) (ReplayFast.packedGroup 6 0x303c2fb925913fa32641648b2f0b3a2cc2111c3a7035a030c0b7873b114649dc49b86b902c6088c12c859d0d3109665c7938f17dd088e06181ad074e24dc0b786b902c62eec2bb81a10e76228c40c9277044616745434223965e30045c78bef065a088c169938304b20ca408483588d732eec49b8351016256145ab86b9045a08ac87080368d73355c49b469997264e3c5fa43a7818605bc34c83a717ae288c613894710150e9e34c80c302de2f5c61385ed128e22121acc12f06b20e9a34cc1ad018605bc3988a8f0e76228c9568875126e2f5c2f68885194e4d8a2fbcc050abe30020d6c0c30359156e61c8736818717dc2ad80c30e3a05bc53a82d128d61a640f582c90bf11a660618ab88bf327040958b6c8bef17dc061855b14ea1c740b78737114649dc40c8d39157117de061855b14ea1c740b78737114649dc0b185f7018626ba2fbd34115d115ee04a8091053d156e2ad80c30e3a05bc53a82d10af651ac2fc812b0bed17e638e816f0e6e22ac4178e41147d17de38e816f0e6e22ac4178e411aa515ee2ad80c3140e1c7453a82d102de4e9ca35455b81861c740b78737114649dc2ad900314e9156e0f5855b018615ec2ce8d128af7168c2adc0c315d114ce10e93448a4b16945004475878601c221dc2d121490d7e1af8c9f0b3e32b21afc59d0b46328a1aec9e929862192094cbb30ac2156c5e140c3818604a469d871d02de0d7a061c12901861c7469d816f0e6e22848f59345043a0d7423a87b9087632c460844bf98ca156c638443b8d660f6c6dd843b0c5611c42f4870b0e3a1cdc45192ad0d2a1a6c35f825719b60d5439a892288eb23141aec12903d61ee2094cd3b0a4a0d7429280c31a7605bc094857b0b4a289416489c488771acc2b7925907b636ec285847529a64dcc23341298e3a1cdc451927720164d1402488a110120b4425f860d050215ec2d281290a662dfc2fb85f9118e10ea2bdca2515d9149e5e885a3178114960f587330a4e030c69d816f0af61a640b185248d3306843988281016232645db92590aea0c848ba90351aae1884a21897f12363f022bdc5270e3a34ec0b78737114649dc80182c90a6353f452945279a76289468b45258a4e253c590859d164910ee7568228824f3f5415140c39a7605bc09380c30e3a0d7e39b88a123d632c45ea40c3818629fc0f590b0824f34ec21d812706bb0d742d28c2086bb28945e8412782de049c5128c49144a3522093c71d0e6e228c93b900b268a0124450880905a212fc455882f255a20642f694891e9a0d7ca55822119a22dfc2d381270b3615ec292900f26de1e141ae87f510a64edc672898b1e8910ee0f585310d3214c469d816f0e724d1438e8737114649dc80580491142202416884bf115620bc454884d255a20642f694891e9a0d7ca55822119a22dfc2d38a310b42049c2cd857b0a4a2da4807936f0efa1e1435b89f306ba1e7441987f510a60d2443886d5079a4edc371843b1fae3d12298c5310d7253d45ee46b99a7614c438e816f0e6e228c93b8a352006058c6ac4531834234ec0b7835f0e3a05bc39b88a3255a22844f38caf0ee6149c16c894f0a622c82293cb9b0b3a2e7a1afc71d0d725224026873711464ab47a685ed1142202440c927705a2402c1108b7f19a212fc65e85250a4e376a09dc35f02760bca6acca9f129e2952500c597140134ee69d816f1ab135a64ce85a51559356638e8737114649dc4ce8a6326822ab26a0c58703a64b0269dc1eb1a051e2635994512a5914a61b390f4874f385c3df410b8b463292061c71d0e6e228c93b900b268a0124450880905a212fc95685ed1e9a4bf411080c30b4a226409385a70b360e9c3c480170a5220f42ad83cc8187012439b88a3255a17b47a692fd0442226408583a7018637aa69cd37f14b235a45514c158d660f6460a4d2d950634862d289989a232a1c2ce8a829a0f1884a214d03956616745564cff932e16945344cdf88ba1a32669c9cb0b4a2e9a4a3c59d128d33468f388a10e3a0b442984cbda81615ee0268f4d0bda1c74168900b04422dfc25f83a702161e343c487f90a5215ec2be89851e8a0cac15993b6984f2e3c613953f165d32be35c85ed2912329e10e83c315f1326680992f0986703b4619408781e2021a63ac6f91fe10276076809c856f103415b4c6f98c631d2446c607111931a61a48ff498c717fc89e42bd866a0af2621c3031fe5091e3908246821f043ca544c41a3de41ba461c03f11852246079889092a31dd44a84c3f89be575a17ec2a705f930ce0238e6a90d706fc43547df8d661f7a14bc095052d0f1624e83c498570aa4b0442b78866558a0ebc4ed03ad0ac615b8fb4840f0ac41034c298d5a35ea06fc6b101bd3096abe9074984753148384af985422be49344c21939628944ec4c198d66189a60bc6ff141d14c62f692fd0a621e42608ccdf0ab615846964c09aa02365a5efcd490b3a3632510ca210b3634825ebcc270b3a30fa5dec35b21e92eee611859d17ad27a6a618d38939b309c2d289e8918b05bc4628a15135230844e64b73965e16944db4ad18eb21c3c6918b72865b30ac5c78b2f065a2fba0b7c16f0cea2b445804bb986ce492a512c6bf23d905be0b78ad1144a49645694bb797be16745e54a25944a2b460f58ad096a71d7c3b0829a95a32b4466986711ffd))) (q (ReplayFast.packedGroup 6 0x2c72121c7f9261504ee4fa8a2f23c60cac967813b261604241214b6da5d228cc73b4a0b94162eba4e3c26f03a10d3638b871d069a412a4c1c9c70b362e42111c67504451a5e4e385a5171d088e111869691b32ba42d289ae8447088c653443b966e2dc421d89c48d2f088c34c434daa7e2cda111ce5f11b21a5c1a688a90446268246cc98311b2169457448d9930626ba34bcc691306397c454879711464ab443a838f11b20c8c34b85ed21761afc51c86e701ee540a34bc6971306296234bc9830d2d236672f88a123d61c5c2d2869716da23645dc8b7291b3397c4518875217617b44548797255a2c7c35f8a39044230ec37346979cbe228c43a88d914ea17b485d87170d7e1a5a634c9831cbe228c43a860d11ae42ec53a953f13812f2e07b921697371aec0014b3d8d764f7a4dcc48b019e31a43848cac936f09bc7af931d256632ca4c1c73313421d443578983248a1bd43bc834d23f233842fb498393422f2c3018983136e16946738933173654fc59e49b7934226dc49989b893071abc47286f71306338635592010d7634ba4dcc9b929462722499ce5f1146206449995330d76095c9694bcb9cbe228c4d0881924ee339467085a519ce2f2c805953f034a4e1459e4bcb97964cd45cd4ce7971e54fc5b94ce58d5e239437a8c091307260c35c4ce1936e1834672953f19c133964ea906b139126de4db94a3138d33864db89b511ae4d1266ec26f27be1b440e8460b81e64fd41548e7a85c30b843054247a3d620241234cdb9156335e4178d8a99ab180c6054cd1a4f60d6c85542f585a2402c17a81252a952e0ea9f8b82998715545764983aa7e26f2305c60b1305254e1a8903a84fb181c13e410f80ce043a0f3c95303cd2df69c58b7c86e700ec1b94cbd88b645fa657c0951ead32b67f68ce6828306ec0a048c389a24b8a16ec2dd1ff510b621688c285fb03cc17e4cab8b4a2bb2653ca91136610ec5764ca3a04e173264cd045130932363468f1498e319d45874c6d8cea2952525ca4b0b462932633d53f17a112fe25f855518cd283e06a92b5141d31264d081eb15a518a66c3862896c326846238b6106a21cc4723877b18912d866238e4716c12f8e1648be298cb1484976481581ce205262cc249062d31268668cfa988f07a44d0497d8e121c0c4be430da526501c99c830c8f77348c6d3430da44e0c3213ec2dd1ae109ee397892104f61eec13e80e7141d309e5318c2185922902194c1f106512e865d28ba128ce2e62560d183158110ee38e843a982719fca704c1189161aac0678ac909ea039475e4c0f9faa0a62602cc051379302624586ab15925664274929c980b0b242924bf5a0fe4f625f6ca4b05922aaa5edc66b1f2205ba5bac3cb16e92f560e18e80965f1acc5974bc59f0a1fa21b7c64906dd1436286846c9783315c5dbd32b26152ece301904e973f0f643c44a9b952e165c54d4b938b3634324c5c98b0d192dfe33f898a96d31c243514b67a4e60e4a2fbc5f70b3616945704af58f722c1c57a855115d52cc614584c6965f0ed43154a3f87c218aa45dc2c5117526fe35286a70c12124a1dac3b500c522ee9898cd90b191f3695788bb0f99213627a8ac8871721342d2838a86b31b9c27c8358937b26f42d2859b16cd2436195890d23c526f64de8597137d24f651f893d18b1243612b8173121928ce2d486bb19210e2e2cb8a3283a30cf41c5833d03a2491a12ac0e704a92c962cb85a5145d2c86590836706c2314a590cbed06b62ffa547d15324452a1e9ba84c894a7234c329858c946b039c99249ff93e2167486c89ff181127c651a86bf19ad1a8630486a113e128fe6468cc306ae311a178c7230ede0bc445c4a35a232354a2b1c3b707fa2b22292c5250ac524c64988a319a4a0d6c1b08bee929f1abc731894f0d4528b628586af099528963ba874a94471d446d544058c9e21c210cc405276648cc0738218940f19243524a0197fa45ea4ffc6c31b1d27f69dc8d7c93e71c7c64b49f18912398a4f5ccdd0b191b066bc86c11b0a16ac6b949438ea61d643a880772a6a250a4f3c4891c3d251e84c914705de442a217c9e7128e10d4214842f1f9d248e6098fe128d2248a4f4c107283e42f24f3c94713ce10ac2118fe493cf3f4c21891aa928f251c4f38425084e3fa24f3cfe3085a47524f0cc79073d221644289e093a327447d849758b5a24e2437c97510dd2796aea92b101da40ca4f1c9e30c6618d48b249e3a20e18c488949e1a2be51847e049d1a20e106c88549cf800e1a924c5c9910c8e3f6a4a7c2bf04ed251e8d891a908663f424a1c4cb092d24de16293768b5b16b467092c919e1248e7f08942918b2494428840f10ad1dde35f877690e336fc438944b1f7d22164428fbf082e3ef2442c41f28b921be437915690e3509c2078fba90df3f0420a915e90cb21bc39b484d945a166c69b47398e72169c2cc89f48e7331b42cd89f08dab27642cd8bda8d731ae44e88597139d1ae62d2859b17891a664ec85a517a117de4d385971345158e4ff859b19550e9e50485a519690d6643a92ad26c633544c2432d85b63f7c6b241ad9aae4084a2180c10416025403083b120f233d468293168187030c0d689eb065307ac0d680c313c506b60618d2d03d606b212cc56313c216644f242238d6e42420d6c3a7035a030c3988223126e) (q (ReplayFast.packedGroup 6 0x1fb43a28926849b093c01081010ea61d440198035278a4b44126884326061fcc03b80e301ce0b0c9a48471249a361c9418497127e002446288510ffe127403584df2a1e06f487b8820849f00840808753074200cc01a894305de4f1412888f125a20934327884327c618bc49f824f01c6215c04686e326924a0c49288b10ffe4834a1642ef8b7a1d443aa8033006a20fc5cb89372a4a1e3c3f9884325061ffc193815517d60bbc4124b978b7a1c0c37d87510eaa24fc6798669076e2e4694d807692871c0c37d87510fda250c770893f0cc233ca4a1c24d05861b8449f41018eaa3f5404280d5020249544a14b8f8e622e7c5b04a3d83b24182467c775119d279e39594ba936f1aec505494d8bfa43443898349137209bc7b180cf13ce308c8339575241626dc4a68cdd147a0fa23a4c72b0e91209e1a4882693ef1cbc2fd8c6313ee0f84a5b949b02f92e3660c8b609717106c97a4b83940e2ad25bcc70d0dfe31625b9c0ff1d992dc61168c2496df08b4115803696c701ac04784d726412d3e154946e95fb103c3d6883726320e8c2a583cf0c5e367211ec1ff15fa0aa411e4b4b83fe2bf4aaf4b47997a237a4fec091012e131a360c6c1087627f45d88d6a93db440c7dc9145205627b48a74923885e3a244914b3981520bca554c6af18223022195d20b0e16033a054c34b0ea61abc245832b2a722aa437b87090bb602a259bc6b321f11de63bc8f888b2b2ca42ca8978965b191c97f4b2b81de4a92594c4cf093e229a591c83112f125663e492bf0a9a13744ac833093fb2ec44fe4b1fa142359a58ecc611ac12c1e52782c9155d2b06a6b8298957f30c49ec4a879f96124a512c72d144929be8178f8d082a40b251dcfa92196106c8644a33a05e3e3420d9032945f416c7ca841520b11b6e27486da93771ab44dd4a018da617143608a009423441c26e910e9417052c5bd4993812a33dc4c94a09a3d20a7a3a4c67d0e91281e1648a54940b4d8416549fb84d609f24fac03301622d5c50849efa672389419e49dd82961b024ecd117006e08b463746018d6a1804115862a93ab3f5426249cf8e3e2afa4e5c4e9159127265e3870e8fcb122c61447b98fca1ee22aec55d0edd270e3a886ad069d26ee2fe89ce936b122ca824667a69e228c956881929921afc2d486669313180c5468a0692d328ec4b48be693070f641f08d6492d304ac6a4494f8786456a186c30d0e5e435a4a2cb070b3a2baa49ec12b15d524ce5b7812b138523f66a78988909b2a1c289450794ea089452c44999f961262242c6af01aa1214283929c905f12249344809932239d426447f99b32167c68f40c98916495c8ad894f003e03223dcd2c125391c9e56085550ac22b0a374d08525a50fa63a88cd487bb1d447cb4359815e0f74038402f8d7e0d6200dc01b005e0fa48ff46d5a3de170407440ad815a438a09dc13b0d2f07ac087457d84da0a82054c6af098e1a8c73180a91f490d3642686a2827719d409d4175a77e3e0209dc10f02760d3434b81750e6d0d36087813b01621cc421d8321018618341a691750afa122c8ad80c108a215d21a6c0b105021274346834d081a368c81a92031f8115f6087813b177624ec828937882771ee409d857c8d2f1c745374175914649dc51b900314dd04ee21d810f01860bcc0ba813b1462167449e42f386960cac38482f28afb364ca9f893a8ac719a422586608ab70ffc2b1443b83d2043a1a6c45708ba510a0bac1750b3a319c5b8432b89162de2179c48b0d5654e45548fb6844f25a45e84223806a447a053c0a7196505d65c18be482772d8c51988b2821f19d411180c31342043c09d81752a7e089c9a2821d24ce10ea113c9a10446030c087813b02ea1c7411187372a7e22ac41788a324ee030c9a2821d24ce089c9a08e41168d089ea9f8b1f137505d638e8737114247ac0ba8227175e0b2459489b90da9089e38e8737114247ac357822704de16945d383610dd247f493342278e3a1cdc45091eb0b4a166c5d38e7725d216a416486bb19222c8a0bac9cb13b24ba4a3382c90d7627549ef89b48277088c08786972a7e030c5b989451015043e11180c313420d3414087f90ab61c7447b8737115620bc09d810f18d63904804410f8e3a1cdc45192772682228440488f7268a08841138c55196a20647d582d10e3a1a3c1b389332a664e14a6a82f30bd24c2c0ba8899021e1fd209dc2230e3a1cdc45088091146206447b82d105022684061868f018a535447e8983121a478c195888b0bd61c9c2be813a9307338c4fd48fd8e3a1cdc45091eb141227bc5178a048ab71fe447e88a30ab523f62ad927711fa22ac41789831392336c9088c2e939316945f7498391fa088c062839091fb088c6068be913ba4ec40958c008ff3088c06189a120961cdc45188a1115620648f5882f0ff223f44c1900f173a166c4e44983891624345d28bf317362e8247ec0c3175e2e648038a0b126605cc47e47f98446412c39b88a123d6030c4d08b8d172e2e2c1ad944116f616a435d8c9113050d3611180c313420d3439b88a1115647ac41787f92a7e2d144fa839116392c7e67189c4963b2d3c59c8b4b145f180c49949f5966e2cb46c58b2a8ff3088c1a68737115620bc4518819018626843fc8a2f1416403c4fa4a2f9032334c48689f585922c7a3fccb8d0592) (ReplayFast.packedGroup 6 0x442a163c10301fe27420adc15b2119090e9018fe705020a1486d8dd72201079619c910083b72c64a72419d9c6e38d43b4407780ee06741648d02818311fc20180c080ef01dc0cec1e90e6501de03b8ad2831706dc12b93108247063c137893680ef01dc4a280770a62062c39980b10246076c0f2821d101628dc39d91fb033907966ab873283b71ccc49d90511015067630c894f0a45062e399802902462864685818b033a079464581db17b90796399802906ba399c5ef83552051076e399802914fe0b4c8289206833b062c39980291a1628641ae80c317ae0bcc645812717b9066e53f8d0a83171ccc01490b88247048c4a2412786ae249a091c73302460d7c01486751431048e0a58733024633ec014813b06b9048e569816f02961ccc014813b0e660bcc5eb8bdf261a2db464588b71032243203bc0770a6102b6179816280ef23f43a987110e660d44569802926b201dc0c78fdd024e1cb416d8d57248e088c7cc889f195e380a03bc8fd02461ccc569935901621adc01481a11aae088c7cc818b006e02b40308053020621348ad840d00ee06740cd8d10833b27fc62e831d1a21066e18e8b1e83171ccc569818b1aad048e3998ad31aae0bb43999359024e048c014835104463e6454e819b006e227c0b988171a05066e399818b84164082093c02906a2063c6ab8abf0446227c83341238b3a2a5c681859d05da24c4399892714d1037e30091170d0633f2051c6610cca13cca0240779aae366c8104011843a2f6a004c70321a21ad40088c630c4a0f6c00484bd1faa249437287ec80131d6c004808501a6028c14f40098ea61c0c37d87510fda224c238924d095e4dc4004892509de106432f8cf3127d00463a987510eaa00a424e86b50502037c85480110456188414790492a4a3b642658e5308e2493427c897f00124c54428950d104224fc26f80471d323fda008c0df00520674736875b0e0e1c0c37d87050d6a23ac1ed83d9024e543415187550ea242a441f8069012a1d4c24e8011015612f403b8881124a133c07b82a90dc624fc4a48e2910ae24e41d588af037e50e206fc75b0f6e1d6c35a829f0c421d4c014849d0502037c3c1897f241a01dc428950d1086220449c938107820e944578239107e2154348824281bf02ac01486b50c4247fc3ad82810986037c0ed81231faa05a492c935d073e0792091c7530ea2493498a84712a1a210c492800925ce20fc49f84d1040613bc00c87f3064e06f418a40df81be062c35d87530ea2188435a84c3249a02ac01487030e0e1bec3aa86690336048c3d981691faa054c75c83130d0627c41c28bfd03ee43642af8f1082471ad426186bb015600a48ff819d0e0e1c1416380e909022dbc3d9815302be048a0f2c7070df61d443aa8fd50b7e496434180c30da62fec79941db870e00ac49f418b80561eca06fc0e501be00cc0e5901081bf1ad431091ff00522dbc06f83a10ea61d4424e81cb039a072403b83b70936062c0f181da80df01bc6da41db8df601dc1db87530e0e1d440ed83110186040492c86831401076e3a9816d02d20e5c2338974831707340e5807708e24c0c3ad839f03ca05a4004950d10861fcc49c88c5124a4b9c1938c8518f9037e3ad890a8053062c014813301be17f486882d716de15f401b40df87b220ba014c18b005227d41a8818b01be1c4c51181e903b61dea06fc18b05ae1c4c1a88a230ea207a405886b52426037c85f82691ecd076e1a880b1036e062c16b87510e26288c2fe921d129a355c08c8121023e4684387873f0e7a05c20c5c0b106a21ad40ed9443098e27f41ec82f7036e355c5b7818b031a4c5c81042f78d6a076ca2183d913fa04cc4a641db83d6561419289c3064a07acac289d9064a15d40ed81e901620d4435a8713026606dc08c818b0242063408f82a3141232fc904807707b6186c3eb870f0bfe1cf417b4575864a07ac05883510bfe15d40af81b72b0a02c435a8d572436483c5b7818d0fbd17fe0f5958501620d4435a8161036e355c5b785ff031a062c65f83db2446039c84190208aeb0c944f781eb2b0a02c41a889d9026606dc0c68119197e05c41ed857493df07acac283251387355c2ffc0b106a218845b790e1197d0c960f581e901620d44389803318c60f642ff8b5724d20c94271897f13de1f5c4e1877a963f3f1c44d903893df1d546a881610b79270e34192231a0e355a4a6cb6f1aad250e014894c926f2f4c7d74927924e04949c188052696404c708492781620d4487381b691e71c4c4e148eb8e2618ac3ac870e877f49641df48b191e64212412c64905864cba3ffcb1f18fd0f9e34683e68e8b161ca49437789ce4392186c71919264ed2177c5770b89093e2519036849b1abc94e41f38462547c752407fa52609cc16d88eb06ee0c640f0824d00fe07a40f9830c849b0c641bb847c80ff0ddc1a3929304ea0b6c12689ef063201fc69a834d0b1607a4186424d8e5e093418c81e921ad0936949827305b623aca038193049a07ce24781f301d109361bb831908fa0b6c475940703263bcc0f990848203008408085bd049e008408087510eaa00cc01a824d05de1b4c77089370c8e01dc42b8d8710a223142088579124d0bbe0108101049a093c3aa8b91127e1d4c38186fb0ea20084019803508e249346c380090cd2231442886e10822)))) (q (q (ReplayFast.packedGroup 6 0x11ca4c8eaf1d62178c14a438380ee059c7d885d1220e0d941c1910b13a2134407a85ff093a140c260885c8bff0c9c88280f5008e01dc2e8808d1e3e34f480e83b11f0244243d384a32be90e0e2f0807686cb15bc03b4327808e01dc2e8839f2aa22fc44534047808e06cc80e41df893a12dc1938502813b0274880404782be011c88281a100ee06a40ef81f121820f040dd83650bba1784887910d126a1f2c96395190aee1604904910886cb3ec407680650112442c2ff911106ca05fc26884cf220e4424220899086cb442c7d880ed0f521e749728f81221210344c889d082ff06ec3e4807b10fe312c0bf82a506ca0bb41918383220517fe0dd803b086615f47c0849d09461e74884807b2a3215dc9428196808f011c07684f782be3ec2023c077008e44340b381a11f6239c4109c5e12215011e1e082130a8a1504883910f035213c402381a1218206ec08685ff093a027c3d4807b030215dc27b45ffa18204340dd8047034212b404f87a900f606042bb92150afe4422109c077008e068430088450f5e17fc04f9107093a129c88492150aee06a486081bb0425180691e8def035243022ffd4351dfe442c2dfc5dd221d15f67c080ed1cd115d608891f68abf01f47d8453189ea03a209fd2bf0f920fcc009813e898b360442e44c19b023ec21cfc08d093a12ac36e901c872f17142bb8fb12aa21e74418897922120e1e276847680a301447d8435789ce11da08cc117022a0ebc7578eb102310cee2a08e1b221d0cdeaa887a710be2ca417b4325811a108c21891051f62017c042431591da1312181c5d5249e443a17bc99122110b1eaa8849f074a504c3cf42bd89ce146215ac289191109de20f85452aca3e02119c2bf2201085e1c78fb101ea022c7578eb1042e0e5488182ab2ba9085e0468cbb0982436c99b8293252e44020cbc6df22250466320840681f7055c84640a1895625b2046c233221e0bdc06a80d101a63c9c80e80fb20a604643ec808d05020a142989101218206fc10b8277034604246e7408d82321eb406880d301aa3c9c80e80ff1f6200ec0468103221603ac7608acb01424414884849d2731046606880d301aa3c9c80e80ff072e3ec207dc08d0466443c3bf90c1037e0bdc07d820d01a2034c06a8f27203a022407f8fb10076040c8858233221e134c1638f8113ca1e7c15582ad054e4cec881911322020af419a82770d3e0a04565910881f7034406980d51e4e407404480ff1f6200ec081910b0466443c26982c701d6436c7c089e505121e7c15682a72676444c8808acb01420e7c884408d84660bdc38685770b1a0d5c17b80fb0342047c068819706764404046833722060ad4119910f038a046407f8fb08233040c8858233221e134c163803b2ba903ee081910b0466443c16380fb203a03fc7d881190baa44341818157211a0c94a8c831521810c961c387d8862b03fc7d882c70a62226a181c233221e0bdc0df81c3038a4304846910306064a8208cc0ff01f64074119910f064a0c548838119221108ce2af9105019a035406980d11e4e407407f8fb105ee1c0438682c70206442c7578eb11f021e743f88233093a128c88483b10e8a53ac860868f0aea226c0d19053022a017c01b8e03042e436c95591008aeb0bdc06980cd05020a2414290db22020834030906704ed157e06680d501a60344793901d01fe3ec417b87010e1a0b1c081910b01d63abc75884ab0abe4304738920303460a04144905321b6045402e8e031b960e8430694308abf034406980d51e4e4074081910b095603fc7d882c7240614c617b870b0e021c340698eaf05020a145be910085ef0bdc1ab43dba4820dce220848085ef0dcc88282f701a603fc7d882c70206442c7c092030f3a0a0414482851062436c88086e31ea6444c347869f1f9a44221b9c2f701fe3ec4119c2c724060a04144828521b6440403082330c4214c2193c4cf22110bde081910b06be127417b81032216128c88484ab220a0ec43a290c1299a1a3ca89813d01fe3ec41cf869d22020a9c142832704c61fc41b943279d5e3ac4191832722060e5445d42f78206442c06a8eaf1d62443c17b85d5221a0f6c883853108962cb42048c170c8114c60818523a2161206372911087b7040c885910f09fe0f6c88480d101a60354081910b1e4e4074240828105120a1486d91011bae0d7a240c0d101a60354793901d01fe3ec4163920287b7040c88580d101a60354793901d01fe3ec426982c70756128c1ed8acb0f5a1ea498c8831282e16ac23c43db8206442c25182c701a60a04144828521b644047a9868f08f60d761c3885285ef443c1ae910701f6407407f8119062a442208cc0ff1f6200ec17b81032216134c1638dc701fe3ec4081910b09a60b1c06a849d09560e7c8829101076212543478119070e1fd208cc285054e01ac13092ab03fa436c83c8387165606fc0e190c1023242321e0c14f21190e7e24e84ab068a0ec48824397858e0e1e3d08f8086bf1b8c889435d864a0d5e07d901c864b040c885910f09a60b1c07f8fb10076371c25591050dc61b9488981af22210c567d8803b0206442c26982c70946371a163c1032216035420682c7221a108c20b91051be6441a163c1032216035416383252222109418a4325858e103459682f785ee444a18acf2322090bde08182f38dc6) (q (ReplayFast.packedGroup 6 0x44348858431008e414c01e80790f3a21a495f85d509a60dcc883846d0a7e19ac6f083f90b7616e41d681c5139d02868868fb1011a138c050851909c6011c829803d011a3abc758849d096612bc258901d220a10ac03c857d0f3a1e7c0d081a3103e1f2499d90c1288e187c844908d054a0e3c1ca8edd22060c8c12181c506e21dac88940a1a21a011c8298fb10142127428584b3095e4074882842b0a72480c0fb82c9193502862e884e30b52443404b804720a63ec401e808d11c61e743d192bf0f9221a44309447211a0284882842b0a723bfc2b59107274248541db8dff29a64444301814b254204640f19084814317448868fb1241215dc2d48097008e414c01e808d048a12d4888843d220e284429f8c3f0b76444c0e287db22050156050805500c20bdc7d8891b05020f0217bc0a100aa442c0468b6b090101560239053064a0154083815b82a6423202ad10b0142056c88682f7067601547d8889b05020c9403083c1850a4f24880405581420234aca910b05ee02841d883db093a01541e083e487b7442c88384d10142056c88682f7067603c402390530086027c3d687b10f86217c09785030aa22b0c1e0c45b09010cee20b817b220d0bde0ad910d0142442c078804720a6010c04691090946027c3d687c3025e0bdc7d8833b081a244219dc0a1008e414c021910b221a442425182f71f6203c404f87b110be133c04685030aa2508caca910685ef10c42be415b8142442c0239053008605ac7d8815b2212128c2be89d1086644446db832482b705ac7d880a1221603c4023905300860264193910713a22e2c2be879d0f9213fc0ad910f066203ea0adc04701e20264193910717161e9c42f84d10762176417b891706750286885804720a6010c8828e711ade3ec43d687c30142108c886815b0a7604ba050d10b220a39c47d8804720a602841cfc16b2219056e0239053020e056a009c013025d02866b787ad0f8603c429c8deb002602821c1c04720a6010c7c0857d093a48543a2833b8aee02748604327887e2642192cfb1160a436a18ac4af0f8909fe044804720a6023408381c30c720a9430f409d808e414c0d181090f3a1e7c03d933b013a0602119c04720a643040d18fb101da02348828e71117e442c88684e30427178428c409d808e414c0d1808d037e06f4887910309da419404e41df8762015422a894082fb15dc90441679dfe30746f541198b1a102c6ff86ff0cc1015e02b910b075e045ca5a835e822f0dcc88540578ba2442c882805702d63ec402f9109022b2644089c44b0a4504460b58fb080bf55445f88b2880af078c023805702e207ac088844f0426017a088d10522164434211804720a614e44c89109093e0c54666405fa20a443402390530a72113c888874f00be05bc575405fa222442c72d808d2a3a1b7c842911280af054c028d105221617447d89551066e1e9c237885f16524424a69864706bd011e023805f220a0144846811100ae442c1cf81511f62077c119405782fa441c27280572482011c641405780ee142c192405180be441408c910d00ee014408990c100ae057c7d88041022a442c2af879d0f9224d42df411582be3ec4028817d220e017c8828eaf1d620c9c26a86512225015e08b8115006605f4883805f220a04648868eaf1d621034211842902cd014602f9105023244340468057081a10ac028405780be4414023807700ae443c2ee910b073e057c7d881df2756407202bc057218204648868935247a1e8c27b80471f0208ce8fb901c80af019c02f91050232443413f910f0a82070c0af8fb100ae442c269832680af011c762877f02be3ec4191857702fa441c04684e50c3e04dc15280770ba2015c02e901d21b602247c080ed0f3a1fec3f884e1257608cc889427f808e074c1cd878b221215dc02f910500ee17442ee815f221616547d8417d808e05f480e827f0aea423213fc32500ee0464886805f220a10441f785451586142c0af846682fb0c9408c910d00be4414208807704fe442c285814f02f90c9602389a084ff0464886805f220a104402380770ba213441cf80f1064e140c7d8885d02a24c64a1a908c82fb09fc846405f864a442c0be9107023244349078fb1083e0464192910b241e3ec40238ed5203a05f4883805f221a3e043ce87c9026e0444089908d218215146f7432582fa441c08c910d008e023420b833b10ba1e841929109070640747c084f6870712dc36e433b82fa441c08c910d082e134402380770ba2057c7d880f50a0612744d043258232443420b9319282e15141e042f789da524c9ce849d203a03c4281417d823244341d7817d1f62110c0a8908d06760bdc885832515850bde0be8fb1075e2cfa0bec17d2a12442a109c237222105f60be901d075e077c251910909d60f6a0efc119221a10c47c087a710be1e7c99d80ed00ee174428184d5099e444c121910882fb046488680471daa442c0ef8fb101ea10c4262817c83bf017c0468443010905f60238ed52216023436e8119221a01dc2e880f50862077a0b3d10b222213943254119870604641b28167220a017c1d78d5f1a7a1acc404416780ee084c1b2838302ce3ec419384cf05ed046603b821309f201dc04680470dba52641c181190f0e15bc4c841198982011c02b8383075e10fc8d19289023205f2260c077011a) (ReplayFast.packedGroup 6 0x407402b804f00f600c488284b7088648aa018c0b70342015c01890c100a2443c0239053021244346f580a10f7d02de007901d00ae013c028910f221a011c829808d016a12cc25b910b220a108c2ea8539016e15942a0815a816f011c829886301431f24a23815a80f7003c80e8057009e0144887910d008e414c04691070a7e01ec05a849d096612dc88591051f42556ca06407b80a2443c88691070a7e284402b804720a600c48608109001e40740d08167220a12dc0ef910b06761754561886b08b615dc888928513c6198c0f58d6280af01448878471023101460239053001e4074886807b093a12cc25b910b220a015c7d895510f3e20d4a06910700a20e5a02bc07b001e407425b91050966442c24e910d008e414c02b9107281a20cc95f943502b5015e03d800f203a0284058804720a6443425b91050a72012c259910b084612e424e80570062430408483b7016e436c05c8deb141a1f1c227883d2222183c1ea40b9a216073405c844f12920d7a05cc04720a6436c88691050a720234888862d1da2183c6a38c7702de05dc92b8d30816f01ec007901d0966442c04687f709010286023800f203a01ec25b9105011a414c01890c102121274259910b014202cc25c8eaf1d62240c2ef80768143011c829910d0a72012c211804f00b23ec486d95510f3e20d491a83d50f363e6a03dc4ed008e414c01890c10212003c80e910d011a04bc882807b017202dc81181a100423ec46f588bf09261efc05e85771c2d01ee0239053025e4414025803121820424045800f203a4434046828100f60084027805929d63ec486d868f00ca10ac23f82a504d2440410082610fea1e843c2955100f20e8c88580a1220d01ee097910509da011c829803121820424007901d221a023405a81a11bd61efc03d813d092e15dc0c080bd03761f04063413d8d621a3c1a881a1027a13b48608097011a3abc1ee847f039a177c13491011c9e440c71489eb137d04be276800f203a02347579337299a3c7c1a883dd039a177c2e640578062003c80e910d008e414c04680570b0605f40978539220a12dc99b805b02f505f602b85830062003c80e804720a6023401c804b220a12dc99b817ba99a31045e9412f808e414c01890c10212003c80e808d02f61f643d087c302fa04bc88281a12ad905f6046847f00ae13b4023905300624304084800f203a44346f581a102fa3ec4aa8910b096606162ee851882fb025c027937316b2099c2439067068505ee04680570aee0c8c023905300624304084800f203a025c0c38185037a06848818e29222639f4179405789da003c80e910d008e414c046939d220a11fc02b924d0936125c883910b093a5034419883d257e1e9ca1a9551018f423404cc1531f61015e347804720a64434007901d09da4e74882853900960c8c01890c10212025c04682a504e6440402b812f0f7e1fc4727817b04c6440c0fe8201050238a486d93f724e1015e007901d011a068402b80b50042524a02bc04720a600c4007901d03424ff41399101221a13b49ce91050a72025c25c848900ae419c057805921b60a0c526405781c6482c3dc4031801e407404b808d00ae443c276858703a603a404c81a107364ae4018801d0066047c05a80b304ba3d7c25c8267069238a47d1913081330264885910d001e407402b910f09da161c9ce91050846011c82985390096074c046809701d2031c84681071bd61efc3e387f1257e20f4a1a9107242a556424e83cd002a05ec0d5923682f71a3c152832304e6099488040c7801e407402b910f0356505202bc00f203a06ac063800f203a11c404c910b00ae4434023905316b212dc88285391345031e04c910b221a11c402b804720a617542698153211a15042cd8bd480af3ec407a805681333ac4757808d001e407404c910f096611c40638b5902333ec40798056818f003c04ec1ab20390266259858703a61d1424d93fd0066008430481b1250202dc3588f630bb64c12007d10d008e414c04c8fb101da003c883841f1f02031c86081a3117e027402a817d2209031e04c84710232443c2c3920d0485003e23880990232443c7d88047018e43040078055034250540b840c7876e011c82981a302f60e0a04cc0c7076e2cfc063832509d60264886804720a6442c02a81a32182054c846899104fe443c9bd95590b0e28b4918427f81e2134c2a0827e864b0234aca40c7818e44140ef8242818f441c88680c702a642340239053048a090c17bcb3b221d031e886840d0486077c23091052222056c88383a3008e414c29c806b0086022404681070a8a091488781cd05ee4f5c74280c713c642f44f48df71f4a1f2c3e982d5220220d4433820107a219bc2b342f78a72010c4208845106a21841e6859f0ac90916a23923f1dfd090e0239053034e015208ccfb101da015a050c991089203cc7d84057a21a442404b804720a63ec401e8065011a028488584310baa134c03c879d0f461e9c95f87c9109e218442f94470a06423424e82430232441429c8eff0aca441c9d0833729a61a3c237862f0c8e072488980e9054a52cc2db805712b621fa121c5d52212011c82984eb220e14fc29b856482334434050910b0baa3ec421884d3008e414c01e80790f4e217c281849d0f4621849cc857702320f8c4c8910716c214fc2b441199f62))) (q (ReplayFast.packedGroup 6 0x3ec420f804720a600f404681c903f614fc887853d0a86002c88483ab09ae01ac0478eb1018e03d4044910500f215642a8879d0f3e4afc99d92352a0e02640a692a1003a0414860877d0262021c2fa82d5203a1e4444c8e0b28ca20144088ffd05ea30b204cd10700aa443401880430116054c7d8841f001644240239053007a03d403c879d257e541c317879f267620c426b80890ab214fc88780c7220a02340e481fb0756052493a8099203a382c24e8fd708f615dc3478a00813300c40e49107001644240239053010e128c86095111fad022e8838055221a14fc88780430062002c88484d70ba217748858417013202260059109008e414c01e80f500be01e488287a710be140c24e84a31c16407202ac1570061010e018815700863ec40d09107221a14fc887805503d600c40e491070112195c80e910b00b6031c8824055a20e443429f910f00863ec40f59107221a107c01881c900aa00c408e804720a600f40d081c90016442488383ab00d6023c044901d012206ac32b90c12216042407a80c700f244143ce83b30efa07f401b405583420d5c2e28055013a27aa044c0310392195c02a404382a600c6883908d0062010c2a2839e808700c4044804720a642340059109220e02e4a0b80b70f9650a499d8fd70aee029488785812182022c0d081ab203a010c077809e8117071c0e1804720a6041c005910909ae023c95c816b221a091420b910522163b54045926f20390296883800b22120eac26b908d011202e41fd80b70f9650a423d868f014a18bc36940a5a20e002c88483ab09ae423404480b907f602dc3e5942908f63f5c3e8819f282e1034018808d2226241436486c704be436c052857f21810296035800b2212023c0239053020e0eac024878103fa073426b942908f61a3c7eb8577011a02f488181c1017e02940fd8e570bb2442c20b910c814b011c8298049246a4cec0d081ab025a407410f80a4817f0e3c1b8832303d24ae205ec339209102de0059109220e423404480b9282e10341d584d70062011c829810700d6023c046956f066237bcaa982ed221e4304881825f21b6012405b847b10a61e141008f39220102de04680931c52002c05b40b9808e414c083800b22120eac26b808d10822114a14923d08f655bc1988def2aa60bb488790c12206024c71480b79e722412018d08d220e002c884804720a63ec401e8031016e02f4a0b40b78062011c8298fb101124234083800b2212441c1d584d7011e10344e8841f08424434888857922262cec88781c306621f2c3e99429109211ec1fd86c901e618e2018c0311f62022484691070a9a1514887910d016e103459d89d0816f17640e6804720a600f40059109220e0eac26b80b7221603d403c879d257e20c4a838fd7017211ea05bd1070016442490680b70aee12f47eb835d203900c602390531f624234083800b2212441c26b9105123200c405f910f0a8a073488685d9018e03ee32b910a818f0734005910909ae554407a879d1dd620c47e6897901731af42bb9305222502de2ec808d057902260239053211a041c0059109220e135c046849d0112442c05b9105094e407405c89190062443c2738184817f012c71e80bd908a212491e87a7199e42f205cc04720a6041c005910909ae013c5ac87d502d60684860910d037610442a28deb027e1efa05bd08d0112442c24e9107011a02dc80e80b91f62115405f910f038602f205fc5dd0a2902f605c8fb102d644342a28455008e414c005910909ae01ac04690bd25e6145c81f84e9222502e60059109017209dc88640b7a11a0224885849d0016442488384d7008e414c76a81ab218206ec9078fb1007a03cc05b910d0173114474e40b7883e151403c813f0f39022624e800b2212128c24f901d220a016c70587d50342430407b81bb008e414c08391070016442405b87cb25e64b1c5b18181054a160488781cd1e4e13d404440b7837613e40239053020e002c884910709ae01ac04790bd06621514887910d039a05ac7d889d1007a01e410b817f0f3902862728f048117024c04682a501d213a488982b9056607948814089855a444a03dc1092181015e7ea901c80a350a41778978801f44d42e2400b801e0234028901d0016138c25982128017003c885800b022a441a005c00f01f61344007807b0016441402b8fb12aa21e743e487a101ea01940468331221e176448b847f21820a9404581bb264101ee0239053020e03ea02bc16b001d0146005800f02d60144206899112310146023800f0016414c02890c1034605ac7d89105009615f424e823280a30224007804720a6055c8468107017e443c0e1805120d20a9402b91071422153431c80ed0221015eaf2800e80a3003c0ab908d017e443c0e1804720a6041c033808900164414025808d221603c402884d3220e13ac4c8861f081a113415292e10abd014620784d100630cc42a687d3109238f2005c00f008e414c005901d064e441c018910b00aa03c40d190c102d63ec44e892f50f3a055c8468959017e443a018c00f09c6114418a400b876212dc02d83eb0016003c916845708a2442c88884ef032d002e007922d08ae023425b9337222e002c023905300623ec401e840d08a2442c07a80790f3a016c05a83b1273a1254682818d027900c602d808d001e1164042400f801e) (q (ReplayFast.packedGroup 6 0x17840b1816a802703bc0098fbb1f7a0e8c29d84ad034e252c1e9401381de05048a8853b095a069c04f87ad0f8620dc00983d282830ab416d82ed09be10541888307067242540a083d4862321bc0ab831087cb1cbc10f815887b71cbc67c86d90cbd0f5686490c7082a3ea21e8c7490ebe53621e0d25905d10ede68e8a50876751d403b43af8ae201da1d6d56b1c450a1614482851d0d0e7eab58e1c8737105c0d84397882206c21cac31526990e0e3438b370d150de649e8a76867b2cdc5b041898e5a53ba052c26f0c06029419e81888113049404443738c06032a1b8ca75177e275c5ec8ba308e62c9a1b5c6e11cbd0d7e3bc807686bb0d742d288f886bb065c46343578eaa1c3c19f8fcb024214ba19ed31d014f1ac413780a68677183419bc73100a90cc631b8b4a864f025404b80d901b64d6a192c7230eed0c569e682a2861300dc833953c860716f407f808485ef1a9484d86a885eb2e4c50e42f380c2014c23341cd839a14c2177c209261d0b8e2208e1a858f01a4a8542bd91124a24217404380862b1212ac407081200d412a42b983ee01da159c5a5132d044608889ec80df01bc0cbc1eb00ed022e5928a2080df17dc39382b30aaa2bb4159808b1342155415c840d032e0af44b08a2712be01ba15ec40d24b22594514890900dd065e03b816f0d8e17cc0cb81f70185065e38d8197189e22a429f863a857310340b78d45142a259c4b58a2b093a49640c58d4a81170acc2aa810f15d2065c454879711464ab443a871b0aaa10342bb816f011642ec02686bf19310ace4d285a515bd05ae0b58d27151e1012150cb3308762cd213fca7502de42ea13bcc63044509ce1a883dc84cb1bac131c14b0e6d097638e8245a4ba22949bf80110e6d01be347816f1cbe1afc45485a116f6313c15585a70f2e01bc373400f8916003c900424386ce536a0bec2d702f9023659c808c83b723c40ed4233968e43f2078c0f125c908b67c98ac0844b19d437341df8dfa077a110cac70445087e03f940e842f181c86a40058d9e001210ac713165d084e3b38ad083df1c4c5e241e593161a2a0efc6f512f9074e46986288383116c60741bd8c12156a0ddc07f09b506c603b81eb116904063a887530202447204cc2db01322002004c7570011067e1a59015175252420ccc03f1c962d3a0c5ce5f11521e5c3618b7b24ca52e42d0818a80df03dc269806e832f052c72f418da4be01da0c5c1c509a60aac5e5418799624ba459e8a74830b095c05f4181870a0d244e3417f87ae237a0bec09924cd05ee2fe80cb04161f94a4f93cb22b505de1648abc82cf30dc43991eb216e0e348da946706d5056e6ec81499eaa10547a0413f81da4b6c97a413da50e52d2098c37b00ed04be2fd9453022a3b22096ccb32272030a08cc9db05d5045e49588d0822b383c313411385b62fd2088d149228a107c7dc40fb946628ec0d1904c818f2d0c5c4835b169902fe89c947e817b297c5218225151102e63a08b0e816f1da437c833c815b0c2410a40a986920a8c5a980af04d600da052d08527bd02863988b6716c102768598b60813317f4067822b045a0b8c2488036811f0d1c13383790681023635987530e2600a4056834f03de030a045c16f25f902261a880b103160a82043c71910ca18f203dc0f3255600fc664405f88824a2202ac05f02b201545c1953f00cf0b24531405f80ae2e0c02a81591016290202bc15900ae257448982c91706015402f88a310ea292c52680670792292428583c31482165c2d2853b0a6a44fc46b93af24ae1dcc522406794824d8c30885070b2e16942f4913f11ae032c05482570e8249ec522405f8e6e1c6c52740578ba201da02ac1590cea2e0a028c1bd2b79011e6059394801b08dc0488095001a24a2021c4f309d21192018c6c30d7e2c42005c0510062002c882843d022d002e028840d008e414c0218fb1007a002c3cf855e8017011c8298055221a14e40218fb1001644241d2803100a200f420682c72216111c888842d21b6023441a9235079a1274253901d27e206840d5807b1bd501560288031088a044a028c0512216015c02a82f680af0144885806700ae44140218fb1011a10ac9ff910c80ab011c82980431f620154005910909b2017c0188067248200cc02b9105074a1e744188479115e15dc86081c7033207ac2d6405f80a2442c018808d01410146005910900ae44140218fb1084e554402f879d0f3e1744418805112f24b24887406780ae44140218fb10062002c88484e509e2442c88784272aa2017c561879d0b562c8a02bc031075e52d4018950906be442a021c031064a05ac8868043221600c40059109008e414c882804b074a108c24f8539079a410441988390aee20c44308fcd0d1e015c227911102de15ac2e8830280af011c829910500164424021910b093e05ac886853908462754666404382d6483c0ad910d220a00c4224808d04be436c02b804720a6041c033800b22120e94025808f010e1e043e58042810f002c88483a5094e011c8298539009602241e98107044204c404387be8113011c8298833010f1f24021d44705ed00c601881530062441c7d88043083e055c8864043808e414c021800b2212441ca0b88490f4e01560798d88808700c40e4910700aa443429f910f011603ec8838055221a00c4021808b02a6) (ReplayFast.packedGroup 6 0x1d4c95b872f04922de40aa830e80cf290453485a500ce07c44cb4213a4b204a435985fb0e261cbc0fc88a123d6052c35c802913ee089c1098a7516fe085c62786cd0d7626247ed82db06960d5a10bca6d0b66165c5e14213a97a07c41db85b3160d07e60a58e5f1a12098a0f2d0d116c107562cb924881970b2410e86ad0ea21c4c0ea88b900ee07e49fb86bb01960d3c55e81e504220b6c1a59364819717dc2fe80cb134107e6140821d00ee1ab43a8871327924f2c02e806103f217dc8ad89a083f30d3c0f2834b1f3e1da41db85e50b2e16642658c9e83cb052c55e92791525075692e88a504ca0b920cfc7130f75062e1ae82c682cf0d740b3417786ba062a0b5c35d1121055e1ae93ec82830d74aea413d86ba4ac2082c35d0b6103d61ae903c802f0d7400b40f186ba1e0206ec35d0f7902ee1ae878c81470d743c2409b873e3c3a049c4f501b901468aa862121dd011e9d08d8309de4a1c24a400d808e17ec33f805129e6396c04986250ebe1d243ac800d029608dc92c809b0492092c051840127423a340ac847d06020df495b80e903da07e423b918b226e299417a40a3849619fc72d85fb140a360a04dc67f0bf601440068e5b0c4a1d7c3a494f302961cbc9fc86610802506c23e8158812717ec33f80510c4a1d9c72d94f30e5e1db4049830727f21984200941a812717ec33f8051008e1cbca7982db0626092411783650b8d014633f872f07660f5c006823707be359439787130bf619fc02882170fd2052c1e040518802003411b867f0e5e1c4c2fd843f008e32f42de83d707be359495b809b1d462234016830f058a51340ea80e903ea01da023c00d046e19fc2fd87130e5e304c87e85cf1f220f5c3ac8c0b008e10fc221809b1d460924051827c808f003411b8c1307ae1c4c2fd85cf1aca19fc1e8814b24b21cbc10b87e905d1003633f92590bf61c4c3978f17012603c410b8cf901ea011c1e88c1321fa173ca9d83d70ece24840068ea31aca302c0908d23042614b4a48905f017612641b882871265011e33f80f1008e014427480f50bf60f6a028c5fb0cfe03c467c802b01ea458c10b804708da014423440f581e219fc0b58f9081e30d74023867f1e2e17ec389872f0c5e0bb41ff865b001633bc03480f10d5a0b5c7c8831f022a08cc5b78c0b279245bc7e2812f185244a407a85830b120abc6d89179192a433a078c67f24b24e848b480f122de10343068105087e11348ac8fc5074a127c07a9430820b19fc049804724b24e848b480f122de3c5c39785fb0e26196c6778bf9020a37a4048824f12a9041633f809322ea2fe40ac81f715e903c633f9259081a17ec3068449087a3f14a7094f322b254dca179036808f024c33f8f1724b217ec39786611b0622341258047274203c4222843d17f25384a7995371242247c67b8b86808f0ffc2fd867f0cc2496438986ad05ae3f6c08a80470ca64852078c67f22de0ffc2fd866124b24e84082843f088603c2082c67f22d249642fd94f30c4a4564490875f093e33dc3a48d1a81e317ec33f86611e2e1c4c5fc846f07be264c0238ea3013704744cf4093828204f435d85fb067a19fc10b8cf922c6055c8ba816b00a20b2c27c92ee80a319fc0158fc508a2188c8b7805122d213bc1df405181ea134433f806b081a18bca8383ab1082211498c9429267648f404d82db05ba31d418080932252453402890ce813719fc78b85fb0e261cbc95b81051d460ed40488577206e11e4565809b01e104161768105023a048484e8c3d219d05ae33f85fb19f200ac7e2824b042e3c5c92c840d0e261cbc35682d71cb6420408a817f05ba011c75187e90242348c24982f7219e417c61493cb050240c481b41578cfe17ec67c833d0056092c8b182171e2e496420687130e5e0bb42a7806f08d611b435682d707ae0f7c16e80471d461fa4082811d0242230484e90cf06ea45a209ec67f02821aec92c872f08020ffc32d813d001645bc0ab806f0d5a0b5c36882dd289a0c3c739835503ea282c5a84157881a18341769175087e113472d91591f8a12540209169074a127c1e7883b107a096c3d38c2a828317ec19e867f24b21034306872f22fa19846c1888d005610041ff813d1f8a45bc26a814122ea10fca798e5b22b2248424a804119ee24bc8b441418e26153c037846f0d5a0b5c7ed83df05ba1fa490a413d888a10f48ba8e5b00dd027e39782db061e0d542fd821f013e19fc33089b701f5027e2fd872f013e2e349fc813d0cc1027e397821f05b60c3c1aa87550bf61c4c677809f16c22e3c3598789028237cc17195091322085406a8fb3036a131a04fc1b10e5e087c16d830f06aa51342fd809f028347cc07dc17714b9027e31082db0eaa1c4c1dc81e5223601bc06a825f02ae44ca009c68d0362004c346872f043e0f945b0809f00462454602409f8d1a0f945b0878907c2190c5c7875505b61cbcab3870f0c9206c432782490cd600dc09089c91a462dcc1c0835516c20f84359872f043e092c12482db013e2484037819f29221cec45188a1255a47ac03b8dad05162cc451980fb08e20f1c4e094af1389027e359875527ee3f6c19784af0ed2345444240138c1a192432782492ace1cbc16d87551aba4d449e1802b005a08bc517891d00720164537809f00264fda04fc64f10e221bc397821f05b6))))) (q (q (q (ReplayFast.packedGroup 6 0x225c4fe81d30122175c80b406385020b6c2978121248e0d2c60240138bf600b4006800905022e3c02389f700261cbc3aa871305b61c3c031852f0242022c17c93910bed022e023800905021cbc03194bf0eaa1c4c2fd82db0e1e00340168b8f0a5e047404586b30296550c5d983550d762dec57f408b85b6248413c837f2a85018e04a802d008e0024140800d011a022c03b402d801a011c004828113ee004c35987550e2617ec39782db0e1e4a1c6ae93510c4214bc031808d01321fa402c88090992120c2c4802d1242375c334402d8eaa1cbc05f947f05f2283a004c02d00124d44a2a4009805a00340048b6113ee1acc397804700ce1d5438985fb05b61c3c0fc88a3255a49dc0a5807703d626f4045821d0c4205ec90382eb0dda17e404c87e900b2132c264850f09c611c42c481850d3502663aa872f003e09241058a0f0166132c26484e30b1202fa045c7550e2617ec39782db0e1e14b4359862b07c207bc124827d04e20b8450781b5101252343c7941d1661004e3988013013d021618c821e805b1cbc2fd81e5008e560c38982db01321fa435a8067029602145b08029019e0e2c01683550192022a016d58306921d5416d870f06ae4f6439a811302424f2c01684c8819f00a416d9583010a1d54389870f0296085409093dd06aa022c1c580c991662dec2d980c90b4a269a064c6bf1a65026611589fa810b0d243aa87130109019e02382db0eaa00342fd87130e5e01bc16b806716aa0d24042c26f263a033c4a1943b150d019e006804700de01fc5f14047801a1c9c023800d001217ec389872f03f2228c40c927702962d84359802913ee019c9c7821d0c560f8403b81f1010a07541648ab111de260c55e87e90cce092413e8ab904ae0322042c04716c200a40428597149902160238b61005200240fc88a300ce49dc9c7821d00ee07c416988a128aa021404c87170f222c1c2908a4c8133011c03b81f101310216023807703e2011c5b08029010a1d4c528408596c21acc2fd800903f2228c93b8067271e087431589831032011c006802907c227dc389872f114247ac0a58099010a2d243f4824904fa095c13d80c99eb62dfc24581730f261b3204ccb61008e00a407d4085977a334452c406796c2011c0148077148a2d8435980470e262a6c3a9834f05922a4a031c5fb0e261d440bd8062808f2d84004804700ce23ec35985fb043a18ac4c183e10e262a5c4d1859b0e5e07e4451881924ee4e0c0d28f5b04ae09f43f48ae080cf461400481f9114649dc033938302961acc4548797010a0b5c46d830b13f90216023821d0b4a165c0338099010a269a04cc6b30bf6011c10e862b130600241f0871303f2228c40c89a70e5e1fa4124827d04ae38441aa8a16810b1acc2fd862b07c21c4c4c180090e5e052c3f4827d04ae49ec4ce40678b4a266a023c00903f2228c93b938f0e5e17ec02381e505ca0b3c389806704560bac08b87e918e5019e02385fb03ca00240fc88a324ee4e3c3898c7303f2228c93b938f0e5e4ab417282eb0dda0b3c08b87e9049249f413e89f904ae28e48044047801207e44519277271e0b9417582cf008e31cc08b86b30bf618ac1f0800d13ee12fc389872f0ea61fa4387824904fa09ec5bf848b20121b348f985a906aa163c76e8b78808f00240fc88a324ee4e3c00682eb05ca1bb44fb86b30bf622a43cb92ad0296188402380c913f24024a6e86bf09f2346434a4047801207e44519277271e31ca006c067008e17ec19e800d0cfe4964004872f010a1d5416d92b706324a1c6ae852f0132045444a818f135104563898c29052e50ea04cc0090bf60cf40069259008e021418c834b135102160fc88a324ee087418c938f18aa168c6294067801207e445192770bf60cf410e938f24b2019cac1890080cf19fc0a5872f0d6a08cc3f685fb02fe0cf411581e5008e003492c87131816194c18c8ca0808f00240fc88a324ee17ec19e821d271e4964389872f05ca0b3c02381e5045601dc03382d701321fa40f5873880cf002402380770ade1cbc35a8233050207e445192770bf60cf410e82eb05ca0b3c9c7867f081a052c03780670122560c4958ca880cf1cbc2fd833d0456079492c87130fd207ac5094047808e496433f80770bf61ab408a81f9114649dc19e821d00120b941678751256e1cbc84082d7271e1c4c614812f279216240fa80bf1529011e004806f071e17ec19e8d5d26a219fc92c804703f2228c93b821d05ca0b5416782eb081a1c4c397814b05da01dc2b791d11efa019c8d88cbd005a3fa4305912080cf14ec2528b5e801301dc5b0806706aa002433f8129010a17ec397814b033e2dfc8f98a78810b002433f806705f202142de8b850605021603382f904961acc004867f02521cc41aa85fb0e5e052c04280131312067e53a90f514f1021617c83070d661c4c0f28029248a067c0f1802b1faa021415180d12009078e0f1822702e1002603385fb0e261cbc0a58b8d042604a410b86b313ee09dc0049245296e092c17c917503c6089e1c485e31edd085e033821302520d540a5821714ea43d429342178bf61c4c39787510d5a396c08a89d306023a42109c06706aa17ec397814b24b2003417c86610d762dec293406796c2084c03380290bf60794389872f044e0cb410b87e8844f24b42d288cc842f) (q (ReplayFast.packedGroup 6 0x4f42022c11700021c4c38881b1029e01143468f7a808b06c4389815b1b7a3714155806b082237041f184af097a12746e48da109ae0114077828902f2071459d8dd482b706c4389842b083e3cd41f184bd093a0ad46fc414f9b5e3a5420f8e9e822f000408b87130e22111c34641179bb23dec021955502423a9401f80f3081a01e43cf933b0eca1d743b1850b022e053c0ce89a103421eac45f8e07035639fa0a7c5dd029e3e0c2a08e64822f1d943ae87632ad606743778ea50e261d943b182a31c0e0a247f38b7516c9010e27281b11be6067a00ac00103aa005408a8dd91d4a3cbc7c180f3055600fc0e280430a1606c42f08f7b01d6067c2e48f54808700542f081d500021d7400a81151f063cbc0e28dd91d4a00fc15580f31ef603ac7aa84e50b92306c0cf816f00861b4c05fc0bf1de903ae20f84dd027902fe347807a802b075400080150a26154c20686db022a05ba00ac0010e261d943888763017e0a8c07e84bd1e92005407581b10a361a14272815a81d7075436980010e261c440ba40bf893a1d740ea80010e261d9437987110ec6045c05f80b7158a03ac0bac40d0d0e05be6ec8ea51e5e3e0c7c380f3007e0aac097c1c509c204f2075c1d500021c4c388851b0d0a03ac07e8dd91d4a3cbc7c18e071f0e019401f82ab038a0a2483b40bf822e1c4c37a87110ec602fc56486a1095e04bc0d886850432056a097c6f5022e1d8c05f8ac91e921274000840d022a37647528e07024b05d47f340bf83aa000438987110da61a1c3898ea51e5e3e1c05f8f82822f12740ea80010e261c4426684e50a0a06c4342812f1bb23a947978f83007603bc1448065055607140bc41158e261c443434087830a37040268dae800306d40004019931e4cfa00ac6f50ec6272c3514001800200541aa81150cd605ec38986f50de21c443b1951d0cc2006419081e902060784458816f15d6169408b40198de21be40c140018002049408a866b02fe05ec38987650e221d8c1048231252244c4a6b82bb02962bac095811703ce05b4272846a802b0004092811502fe10340bd87130eca1c443b1801504124b64a04823105de36f401c8281226237d4a6b813f02960de200ac17b02aa000408a817f002a08dc335840d1d6e36cc7218eb31fb21e7495f80191a8614e476384451d7625646e98ecb1c663b4a00cc6f50de2006200ac001022a08dc335817f0dea1bc40438e4d00320aa46d4803d1ca2393420687111a86005429c84451caa18d47548b13030208143cc40878002045411b866b02fe10340438dbd1e3a3f643ce87c92596073429d8d42839b1bd4378862f0cca198499384451db63ca415f9447020607347954087822a08dc33586f50de2078c00ccc790cc1005611b866b0dea1c443b1846b09ca040c00c90650d4a05bc58986331efe14e47a14001822a1c4c388951d02f605fc206811503ca11141ff81ef02c21bd4378866b0cc218bc3898da51c5e388470a8ef700820aa43ce879f25964cec41a9327047e38640fe80150002021c6eb8e27094e30cc2d283cc80030a04147800119123bbc24e83451c4d07be389865b1e361b8471c41e58cd60d9423541e3822a03d638980f4828b18bca8e411582fe05ec3b2875d0ec60454223814502c206720a2c17f022a05ec22384451ef655ac27281551cca15047c185dd08ed04560bf817b022a05b42354139a26208c208ac17f081a1c4c388845d0d0e078c09c862f0e2608c49a1817b0eca1d8c0b08115041244c4a6b82bb05da100c640814503c9045609c81030dea1bc437c87650e221d8c37b866909d2006418b832103ee078467685cd053e32047a4858b022a07967bc92611c61078e0bd816102f6078c0aa8e0c83c705ec0bf845d02aa397472a956b197207562ee807682ff06c4ab3817f0e261394111924083a71c4c1d884af07d505ee0bd8f01036b018438987650ec608c41118efb07d612f418a417b8e261bd43788711268608c41118db9008205ec78a868d0d0e111c22e840d0c5e3c0c78781b5001619a403e8ee90f3a135c9658f07264e3b5c57a850b068906d60798825257a3c620c0c2a92b7601f20bdc2810e261c4477b879f0dc24cec78c817b0302052c5868aeb0796169456d85b5136202c46f841818e221c4c17f80770a1606045868aeb07962b6a0c0c6e11e321c44389951d0df21d940b78c710da2337463081811df905ee3b2875d13c105263468f7080eb01d40bd8148833f10d42158f40830b010401f8e92825f04bc6bb817f82b605ee0bd85011b8905ee20984211b8104be7038df908423682094c7130e220bfa04dc153089e118c0af8e491e063c3c2a2809a82431c4457a411d8cca547208bc7111361045638987110d81037642480dc82271c4c38881f281eb1c44a8e40c99ee2376406481b0819f1c4c53840c9900e370c2138f40817f1dac05c40b384d2356a050cd0f19ae22f204fc0090141026644188b92532232a046c0ef05120b32045c095012e398a043d27124c60002042c72518c9019e5db8db080c7069440b404786c2331a016c6c30cda17ac17681f9010e49949c48a0b11522d3c43c879726ce410ca5c84d101ee03d2009c67d0e562542006ca3f16c100265b0872f008e00241408085001a1acc03387550e2617ec16d870f005a18ac5c783e1002609f4031852d0fd2) (ReplayFast.packedGroup 6 0x141425e850d037203cc0368e951bce135c01d813d19d6227415682ab0c5e14fc7538e8f1c663a82036c03f00fa1e743cf883126763f9c6fc8ceb09ae0eac317863108f612ec7044025808a010c2068001004a127425784bd1d2e04946fe4025808a000400a8043087a006402b840d001e08dc335871300ea03f4aa48e6100b63d1c74b83eb007e01f41d0879d257e00947b584e900d901d60228001002a010c21e801900ae10344d080f3034201ac74b8dfd1d6a4efc3d5406b8eca01ac0e94045802a010c21e801900ae1d940228dc9095e074c4d0806ba0d230d202bc66b0dea1bc4161865f01e9011602b80150086003c21e8045046e19ac03580fd2a9201b67b3851880d7015c021843d1b8a00046d7840d002a1c4c3888da1134206843d587ad26320514a834057808610f46e283ab09ae003c02280011b5e00642068015093a12f46d08fe70f5a1ea498c88312552541c23d8ddd0c5e1a3c16186d6808704a400a400f802a1c4c38882ff002a00043b287630dee111422880870032003c021801b0c5e015c14d8f310b1601ac2b7806c80df36bc3078dc080af111400c800f0036005433586f10dee015c4908a8d27d6162c2f094d70e261c440dd805480db1c444ee94d680d737547a88ceb1ec9015e222801900860b0c27486bb0a9e00043b18e4500d6015c2f08f4880d700543b286f30eba1d8c035814b14ba317c0368355016d01b6389871118be2d1421d82a106ce2d02035c71114b5015e1428de7050637b2021c445002a19ac38986f50de21c44021400f888a005433587130dea1bc4388800f0087197ca8e400f8bae111400c82c309ce1bdc9b0901f001e171200dc0f50029006600a866b0e261bd437887110239005600d840d003211746ec800108a2021c03e879d257e03cc2228f55002a010c2eb8fef1f163e1c1588ecf0582100a021c44508ba3d542288f41074610347c184dd07e61534732815d1e29006600c801b0a1201da00cc01b00021c4c38880191ef63a7c223806b0d0d0066021801b081a0054000801900da01d4229808700ae024c6f187650ec60a6c95f92cb017e1c44ab080dd1d6e3aac77f807b05063b2c34789770bba01bc5c040bf9d064c9c74340958016558474540578002006c00a8043003201b403a8453010e015c049c10320c9015e2068de30eca1d8c14d82c108a6103495f809500ae3b7c7718eff0746541c77883f51dce076426f809720aa024c77c4095881a3a5474995071dfe3a5c0778ea080af1034389871101e60a9c14180790f4a200c166838f00ad01d62068ea508d63d54079803f00f21e7495f87c92596541cab08f691d9e530403a80be80db0064021801b081a00540008447087a3a9404380f300f21e743cf87c925964cecab08ecf00ea3bd403d868f1f1e01b47c386911ed101d61608103012a0ddc7398ddf1f06399449a8e7e80db111c50f8987093a3f9c70340198086006c206801500021d943ae87630c5e0064223843d2aaa021c07980790f3e20d4a69840b1ed200841d0806d033a14e41e6849d094e381c07e922f0396418414d406d80663da464181a118664eac70340659d4a1c4c3b287110ec60a8c7038055188e12747f3401980360194235862f002a048428587fd1c4a379400c40658c5e0452021c7110e263764ab88042808b37146e886f50e221d8c37b84e309d2139c2828dc90d4637542c5806f0a7e25ba021c01b1bb2111c6e284531b8200046d78dd1002a1c4c37a86f10e22010c6d98d7f058a211c2068e852a0e3bfc6aa8dc91baa14440ec907a8087006c00a87110086142c6dc82f9188e0c82021c1211ba1006e00087130e22006c3468dd91d4a3dec021815a803706c400a80010e261c443b1804500ca1a3475280f300da01d47a088d5078a57b400d95e90c5e13943ce879f25964cecab08fe71d9e381c160865b01fa543c7c380e91ed20ab40dc8f2c80db1c4c1f184bd093a0ad470340458e261c443468dd8802b011400a8dd908ba559a00ac045002a18bc37a86f100da03ac206844508a211743328f5528c63d0416183a301e63ad43ce92bf07ea541c26e8f691f0603be04b840281d70114ab3816d1e290376ab08eba80db011400087130e22337c7524045802a18bc0008711022e0114206806d1b5e3a9474a8e8f1d3e03cc03284530556021c74983a301ba3a8403e879d257e4b2ca838e8507ea3a5c2a284df1c7e3a9c3248e8303024c9c57a82ed1d0e142c34f81d681bb071426e80dd1dfd01b603680451bb2114c6e08015022e3714035840d0c5e03ac6d995610fde212477f8e8502de3752075cdc51b7a19246ee80eb1baa1dac29f8af681d71774090406d808a103408b80150c5e00fc0368f551e4203cc15580790f3a4b2cab08ebb0c923d6417e812f1dc63d4404a82bb080501b601f8015022e0114035840d0c5e1bd4378806d08a63cbc332946301e60aac161807901d6040c3ce8f83257e11fca838f6880db00fc00a8117008a01ac206862f08d603bc78e82ab01e601e43ce92bf259603ac79e95611d6e19247a1806d02df17746aa40eb838a03aa0a7c40d00f903be1d1803f081a18bc27c871101e601e43ce92bf1dfe0fd41fb84df0a8614746618b1a80d710343178f7b1ba23d3c229803f01e63cec03c83a30f3a4afc96583f509be3dfc3248ec703fe))) (q (ReplayFast.packedGroup 6 0x43c022896880af0bb40878be7008b23fc17680c31c820d8438e882921160bb402b810f0b52011202bc10f135501162d3859b15aa324457d404385ce00e640291eb0dc21dba015c6e1193900965bd93b124f21b1402482830fc1006e3388d3e803319c400c888b0dc20bc200cce11103a1b8445e8210802b535caa04001800205a40008713002a3c2c00c81b10036109420c8f012a9e3c0a00dc0190e261c4464640198002006404d8f14803300543728f0a802b000438986f50de21c4400a846108923c5408e8001002a118478a84551e02117c787802b00863a2a00ac7130e220f9a007c42303610006388801b002a18bc00780010e261d943b18019046244c40fe803901e60094761955f25961e749fa840d18060522012c0f3008a06c437287630eca1c4c118913103fa007c14f82231f3218bc9fa879d2596557c01240458e261c44206868d056d00e600d87630eca1c4c00c8231226207f414f8711002a18bc00780011b9a36cc37286e32abe37646ee87ef0d1a191c424840d008900962068ecf0c5e009475b95510f3a4afc2a58ebb0c8e1b8c76940258e2636dc730925b1d763afc05882fb026e212470a87a71b11006e00c93cb0002082c77d806100ba00e43898231050200540078711003637346d08dc10dca1b8c76084ab1bb2377457e86471b89006e3b184cb0e26006c7008f371c56235420681a7027d006e31786e50dc6006c7a08eb71e86230c3238f34803718bcaa8879d0f3e4afc99d854b1d82381c70486471bf10066388800f002a18bc00087130eca1d8c00d80251b9a36cc37286e32ac237646ee87ef0d1a00643238849081a0a8c022cdc52a0e152ca104025802a1c44007801b0c5e000438987650ec603cc0128ec30dca1b8c7678ed30d1a0064323840d05463aec75a879d257e0bec2a58ebf1cc23ada012c0150e22006c01f862f00021c4cab087e725964cec3ce807d081a300c02b868d1ee20194aa889631e81006e317800f000236bc7418e9b11861b943718e951d4a191c7534019802a18bc38987110d1a103400c800f0cd618bc371801b1b5e3a0c75388c30c8e3a5200dc0f70e261c44a8f80b916f6313c15584d3038a04146d9803f0281006600780011b9a3b0c74d80f31046558200ac00f00021c4c38886872a3a37647b88ecf0dc63e1c064840d002a39647b480191d4a066417682b912e50066389823127960a047038f81277e2b2a00ac7110e2654743438f710dc63e1c15480f31dea00541018019043a006c5898b0d1cf221ec406802505da56da012c71114ee25cc1c7938f0f69006e38887130d0e547477a80150da61a3c4458bc127124d140674019802a1c4c3b287110ec63a9414d87e32a3e066402a82ed0875003e00087130eca1c443b1823b001e1a1ca8e93391ee2005400c8ea50536547c52b8a550dc60c3200cc7130eca1d8c1048138802b1c4c14082311d4a0a0c77a400f801e000400c800f0036015c00a8001008a009202bc0010e261c44206868d100d0116388871300aa08c431780450d7619247b88f5502263a942688c47007e02e424e900d0b5e371a022c1b10e221c4c02a838f046218bc37a86f10cbe115c02286e31d4e3dfc01f951f00ae3d642aa900c80af520453440459eea3d2c74d82ad007e01f43ce87a5257e200ca83808d1eba398470040258e26006c00a8231001e18bc00080570c9201140128f4a80af201c23481b0808b021c31787130dea1bc4388865f0d1a10343718f59008a3d0a00dc00f0002193c32d8f710dc63e1a00ac00f0002005400ccdd91b9a19243718ddc802b003c00080151e963d5432486e31eb10056007862f00021d943b1801b0c923dc440381b108d200641518ea51cc200fc03e80151ed1006e31780010e261bd437887110cbe1a34206801b004a1b8c7a18041008b55742a5402581e63dd495e8f3680371d943b180190546398400d8e9b1eba00fc5da807c80371b8c7538f6b007e01f400ac98105f5003e335862f0002003c37086e51eea196c7a58421036211a400a801980c2502200ac0f30e261d9438887631d3600fc7848f5d1cc23804151828918da547a007c0010dca3732000c001002a003c00c801b1ba201bc01240438c1e009638987111a01006e00a804300320004043840d0e261c4407980790f3a4b2c012801b2a3a18bc57a850b008a2c345758adb07963a4cab08eb6808b1c440a58c470642025200dc0250086000400c8015001e1c4c388801b06de1b847538f430c1e066c01dc50b1c8d0096021840d0002006404380f3002a01e43ce92cb001e19ac2358e9f004a3d8401d80450dc23dfc7c78e590d1e01ec776404586de1b847bf403b8002003c74f80150e261c44763951d0c5e5582012c001001e3a7c00a80191e76183c021840d010e03cc03c879f106a0e9425283ce8033010c0078015087a006402b8025008a00ec7b04045895e01ac4d0403b8086003c0128dd100023a7c01f843d1e9e0054675862f00350096000803b002a19ac021843d001e5524012804500da00fc03a81b3075a07ac6aa406d887a3a5403a803d0366384a01dc06d004a01140008015008610f40498e951bce00ec03a4093881a00fc03e879f267601d46fc87ab0342268203ac7130e220514675406d804a01140008015008610f400c8057081a003c11b866b093a) (q (ReplayFast.packedGroup 6 0x6400889971332097445c89b3008e4ba4455836a802300bc00c80c30e620c84655868f003a1c5c00a8a5f003629ec01280110055006e00e868f120e250c04c8258802b0a043478361003600b453980150016222c0218d2923d9010e35d811700ad00be01781971a5a33fc89382d1059229744ca83610256010a017c1971ad100365318a7d155a00bc0d8800d0cf614ca017c0c3013a08749bc8555155d00b612e882d1c810066061801d0e6229c4544805505a2007455a80450e3a1a3c1408351161e338c1b0803900320b9454f821d1fd50076624802d005e01dc00e813b0296202c10e82db0692560c03f86b700e209ac13382a3015e02ac04986530b821b5409680ba80e31adc2a3402f8136022409d81f9114600b40a5887500e206c433c88a90f2e1adc0178c7a8137022409d81f9114600b443a8071036219e4049875300ee03445568cdb15d9022600e813b03f2228c03f881924ee00b446c8089154501fe306802d003a01fc09d814b03f2228c10e86150786024c094915b015e08d203fc02d1aae00b493381130276052c03f85a51366267487d899a80ff2ab454b813b029643ec5764071832e007409d81f9114649dc43a814b005a1adc0388091015e026c34780b3043a047c049848b0252194c7ef85912402042c76e834d0bd2048c03f86110b4a14ec092d3831335048e18c81de823f00b435b8826816704ec0a5880b0039026e0cb813b03f222a43cb88a3029600b435b88d9005e461a038c09b032e04ec0fc88a310ea052c016807700e20f0c9b188d8813700b40cb80770d6e142c263848b0bed01fe5568aed19b62a5c9338ae8803b007403b4067a6864d5a00ec0b3024a04ec016860d00ce0d2403f9343051a007432e809280ff00b403383490166049409d9357003a04a4049401d813600b435b811f003a0b7c35c852d00fe122ca539201021609a476e8fad02463fe435340678166049409d802d0126019c094c26d0cb9019e016860d2036019c35b811f00fe09a489840b3824a04ec0fc88a310ea052c01686b70c1a0d440588d57043a18641e180b312a601749e741138ea2044c01641258276052c0fc88a310ea29d49b183c304fe0874956802d0bda2be445487970d6e00bc34c41238dfa2aa208fc1f9013622a43cb814b0d6e00dc05786b9091626d4263870909f23db4355409b9fbe1ae203fc01d0d6e122c329809b166202ac36a4067805a26e435c402d867610ec0fc88a123d6228c956887502960bb41c7811f005a17b485d87410e2e1afc5e788cb249626142d481c5040e11c43c8851f024100b619d843b06320cec21d8c47023e07e4451881900ce1d04283802d00fe291452b812502462902092c33b0876019c283807f151a311c1b9809280cf183419d843b188e08c408f81f9114621d40a587310c2643cc2f486870e5e087c033800b151a19249698a5880cf0cec21d860d0e62052c11890f30d0e1cbc34681f9114621d430985f10bd2186473c811f11521e5c176823b00ce049486f87e7285204a435d8f31044a3f3487641298462158c87881f712e104960fc88a310ea39e4176824082470bb40058bc11eb638440b983551a6a529c04941218b16024a08fc33b00ee07c421d814b03f2228c46e8cfe823b0bb459089de822f1c748f1881b114a1b8439b40438e2e010ca3540c9819208d208ac755022701dc068c6b701a1043e4898a7d156a298c9468ab681134e3c9c1821d011100060008272815b0004056410b80020fa2082c00107b9040e0008fca81fb00041a740f5800225ea077c0011b3d03ae00088e681bb00047b740d180024912067c001052903260009238817f00043b440bb8326195202bd2a314c1003602b800d065201da02bc09300ae30e45ed873700ae17f45b0800d00522ce461c86ab0d7601dc47988a123d6462407d400d80ae02ec05f8b6105ae17f47c886b3001a0e4c1ec9067019e250c06489bc819f00043a88aa906e61aac13a86530c7d032600085fd16c21acc00682d717b601dc47282c90a4a0e9c554837319c209d432940bf80ae02ec05f87270bee2f6c2fe83931f222d8455486ab002a06bc32286ab0d76122c39d88a90f2e1b9c27c824d01a23af42d486cd230d02fe02b80bb0bfa0e4c5b082d71f221acc00683d90126000455483730d5609b432280370ca61fa408f94a6817702ec6908057036202ec46c807700022d845ed856101861acc47285a5136614a44cd40bb8002015c5b086b311b2030c5418a6915da1c7412286bf00ee22e412188e5152d02de1ce80ba80af015c34b807680af0ae40d880b700ae273205bc0c3016e2ab466285610192301c5e68c5f0b5202fa064c0c30b46329459c8092817f1aec0498c91021502de05b8b9517ce2f241b0856121a502de19b80c30d1e1ac41a880bf180e032405b88a3115649dc40c8b5b043a0a6c12b8e1117ee011c64740c98ac2352463b867b004902fe0618123012502de8f890728137170c0c88a52813326e40be40158d5a076c00a40958ada2892049c07703d617da046c6730361021e03a940a80fb0b441b08f9c804b0d6c012927a80f700a45b0407989fa06c203ac3610f2901be1e481b080db0004643406b88da11bc6c883fd07d5019635f90bb10ee026202bc2ed021e011465b8a03175643745564045808a31c402b82ed11ee) (ReplayFast.packedGroup 6 0x1d7c3b0801921de233c8b5801112b9006600c823080b700140288bf922d63efc09c915d0c9e002c0979155035e45c44f3862f1b6e357c877805b27aa40cc965879d1c0901468b58051011202147df408985720144045800b013243bc04482ed0812101c0728a35006605344a3409980a2102406a825e81170014349818904a902267ea823d206501468b5915d02723efc7ea916b025a04e47df839722aa40cc48882b922de455406995990d1245c402886210662002c99c81c1137600c407d4085825e4a248aa4035806a419c135873480f7001415c834920ce52140e8407595da018c2ce8b0880c72b745769185000a0ae453c925f15221dd455e80f5154e049c07d401380ee2bb45348063000a0ae4556877515ca004c57380a1224e2a5c2d3806d1599018e15c8aad00f6018c0438a4c80c70ae40028aad00f61dd44d0807500da402c0318a9680f72a0c038c18d0009015e38f872115e50156386811e808f032c9c84045955a2abc2a88ab28087427c8bd854122ed00bea698120805b1514579402b806221b458a40239f72452409c812f228a4a248a1401b8da606f4523401182462c1a004cfc122ae04f48af40058572022c0168057000a0024022808880130014015802300360b4c0048011005e021404f81131c3e3f6c02382570d761c848368d2a805f0b240174011800a01ea004c055000b00ac35783270046010c014800105a600243bd8d57043a411c04e800500223d9a015c0230056026402183510d6e00a405882d3001201dc038821d054501c6947861708ea02ba011c0710037006c01140038d5e044c30180030d521aec12b855c808b0b24022409782262b22049c5ed01261b9c8e0888f094a1282049c4a907d9023e898820916a501fe81990cb03464172012c1291f79006e00d86af0ee5008e0658755004a025c06680d701b2036c011809301fa172a012c0250eaa03f400d809880f701fc164807a804b1d541a580bf0036058c04780250216024c08f84f516d1023e1a59473248e0d043859576804b1dec0ee831a803707ac1a5801b0d6e03bc3bd857b0181006e0b48009014e00ac2f680cb013602cca03872901860d5400d8093023e16a428f870d267a0d0c12b8fa700860b44012401b81860d5406580b3011e07b4a0380a70056026c2388097274250747e18cb3013a03dc27680a500361bfc384830927de19a2061c0b3014e00ac065809b069655f419f870d023e007405284710b5251f404e40b381960d2c3bd80dd01660cfc386811f070e0072059c0a70196026c1a5875506aa04541358293066a06dc05981cb0206024c08f85cd018e030c08b4103805611c47e1809d0e5e040ca7584950036045e09a923a822b0d5401580cb0696491c38687010e160b6c08f801d08e24e840b68e6f1f860b04334809c814f032c1a5826f065600041a080970216029c3bd40a5811e07b41a580a5280e047c00e93a1283a53ac27680350c0a51ec651409b822a026a060c1dd0196023c0f680c101d2045c049411581de04543bd416d8696491c1a081d9252905a60b6834b0eaa05a484385df0ef505b61a58755019605a4843816d09da047c3868399067d05b60b481f108ed05a6065834b0126006c00e80970e120ef435a830916de30d431540938196024a0aec5eb17c1056e335951d28ea1cb40acca8b0cda2a220a5c08d151500e68058361007105262068502828b10349fa4141887206c209fc437036104f620a81b08277106c0d84139883e06c209bc427036104be21581b0825b10740d84129886206c2092c3f10361048e2ab81b08127163c049411f8b22024a08cc5930125045e24180928227122c049410b891e024a07bc48d0125038e243809281a3161404940cb831e024a063c52b0125030e296809281771d4c04940ad815a094a059c349157d02b616080ac805b168c016408b8116169401640af8cee06c2055caaf15ee0d8454240a9857a06c2006c29d001901ae571806a80130024586409f8012031a04ec0091625026e00487f8813300240ac408b801226c2044c009175902160048b4c80ff00245c4407b8012332a038c0091549015e0048ada808f00245bb404580122c9a021c00914ed00be0048aba805b0024575402b80122c5a012c009189a1afc628401d8b1a024a00dcd05012500667ea8394802b4dfc9c781188023180c04580d301c609a4374400d924606c2004c19719fe004400681f9114649dc0cb80150012228439880191336268c62489a5135a4e3c042821d0bd20e0c5c6401980320054008800d03f2228c93b800911521e5c40c814b0b4e04ac0d28a9715da23d457394b902ee3c9498f8f5b271e03dc27d8369252d006600681f9114649dc0cb801500324e0c2d28a96803304944cb4015802a00440cb800d03f222848f588a90f2e052c00c899d1366232438b8c490d6617dc00e89af24965374a5e835509f23dcc2d4801a803b004400c8197132e3124464800d1286027c06589948033065c4d080190b4a00443598015032e00340fc88a123d622a43cb814b11f62bb4574871724965374a5e835509f2449c2d485f70037305403693c116e202a200cc011002a003416b8943013e309c008800d03f2228c93b821d01960bac0958a4c802b1d54008834706be3122008c01d032e42c2006c2b900320034017801900f6)))) (q (q (ReplayFast.packedGroup 6 0x1bec38086fd006a02b435b80b106b2132c0a9815f09860a446a0821b23c2038c01b403580ee026c2e8800900be1184003845b089e008c1408035060a0a6499185e701fe3e94033804f02a6023a027c067000e002400f800b00ea01ec23f819514ca0524027885880f702a413482670229019e06b8a3c809f062c1b1836d012900d607c804f03d602d2011c05f0216002423080530046113c22d80770ba2012c37d804d046a082c107820d03fa001c11180670502033c99185e7060a00d40a9807b01d20a94048832306920d0c6118d4115e229940ca814910b64ca49db86e322550246140807f01de023e8a4808f228901ee37f806701ce13b427a807b01072994041408fa056450c0b29092810701fc0699000806b1adc265402381060026054800900ee029434486b5021d00260548025000e548c00480770b7a026c02f868922ce3b54310861d05460d2403f8022804b13e4012401f811e0364a6b801f013203b402582ef16a5007e04780d90122094412994a5003e4c2401a811580ea00c408a408f81b2535c116809901da012c3af8761011d0456077914e8013045400440a98132042c025405f814a01da012c0250151006e00d92fe803b4a8400e40258232045c02f802522bd046608c800f02523eea08cd157026e3f0208bc39b02763f0208ac1151f7a04bc8a84115872e04e47dd41138136179a087c0ff013602940258b7304be3dda086c5a50189036606c80768217026c03b40fd81de4002069c0fd01a6307a011c0ef0045042615c8dfa81570ae405541038572043a07ec2b9023903ee15c8b0681ef0ae45f6400592a2001206fc0df000903d6467800481e30ae45c140ef85722c72076c9e700090366512800481af0ae451a40d385722c82068cce9000903363a3800481930ae463040c585720312063c2b91225030e15c89308183353400240bf8572263205cc2b9146102ce1bd800481634c1c00240ad9dca0012053d225000902963a7800481470c7400240a185720d4a04fc571000902763a1800481371dd400240998e56001204bc2b914f9025615c8bfe81170ae455a408985722ab2042c2b91555020615c899c80ff0ae41c24073857207ea02ec2b914c5016e33e800480b31a04002405185722ada026c6830009012e3a58004808b04c4002404195ae355c7ff40398e4600e2009c0131345008615c8aae80330ae45ae8a62802f00143ba90a680231abc04b40078022006400280110ae601d48b580070d061a0433580172542426401f804103d601142a0854522da4574716844f0042423c0b840458572015c5578af306c2325a020c0050572004400386810d0615cc8b58075002e4a8484c803f008245742a28aaf0ba62bba020c005057200442b980172542001c340868322d601d484c803f0cd6113c0b8804503520d844f98a1a807f2a245428a8b0a82151443e4007800a001c008916f110e15cc62e864d22d61d34910803f0dfa5252003c005002231740028011009645bc3418223002e3c3400392a10e5a15cc020916d1c5a0bcc06880c880830014008857322d6012c8b786830446013429f915d0882113c20591551f7e039c2668041265e002c0b585b700e901360028011002e001c95081cf009645bc3418f991ada08740b98af3000a0ae4557872d00ea2c0453586cb0f9a0b6c54c4007800a0044025916f0d0601347c99099044608c400b857322d6171c11a820b041e001c8b68e2d1a8245742a280510da61ac41a64007a24a002c84c82810386150402886d30d1e1ac498580070fea0b1497989470285014657991711e2621b2026c00500223c3439685730b8e032411a820918b5012e00280110cd619340088221002e4a847c990990016001400886e122e215cc523916b22ba18d40164017800a0ae4008857318ba005c8b78189009608741108f9300161b8403a9171148e457431a8a73156e1f3c545404b800a00442b9801724421d7c3a686fd031249b48b7916b18ba189c01fc159057201d4580866d156e174c5814017800a0ae4008857322d63174341804b21de005c05c8913140e0b2452b838d0a6a449a00bc0050572004462e8017224a4ce401f804d22e21b4c5628f31248609bc40a9147023234d458e404d800a0ae4892803f002201d462e80310d8609bc55b8aa106b633048a3403f800a004403a8c5d04d20afc0189170802f001412b82810096004462e8573002e002c01f874b0ebe1d8489d403f800a0ae40088c5d1e1a1bfc380872d015a0d0c58e9146802f0014008857300ea012c87782010cd645ac865806900b61e743ee803f1f7e116c227805922aa457402683a304520ccc00b80732a5500fe01f814e8097001400886830cd6432c9a182231f3208c41408051006e07f41058209224a002c0258fbf00ea016c3ce80f30289016e3f892cb115a4c2c1928c5680970ae400280110d064d0c7cc822300a200dc104800b00d2082c89281fd04620c24140857322d6432c22d844f22aa45741d180590096028c07887f5108222b477f914722da0e1466c925f0fd5012e025815f20b9016608681092132054482e4051800a00442b9916b21960204030805900ba3efc8aa903300fe417407688be803301dc04a8004802300141d7800500a21cac4f3874b0ebe1d8402d8fd500320a8c00282b900a2279c02d872b0e96) (q (ReplayFast.packedGroup 5 0x7604583611511005e545836100a100466248077000a026404f809b00e20044036807f006e465c29b801d20c5004603b8c49007e001404c809f00ea01c408180110da600ac87f91df0592006c0788017017a14d447081668023001437e809903d61214008403f80ee027c04d80a70d66391a01ec099000a01da01dc72100c900de03f80c30026030436989f1233900d60758a6680671afc049403183fe02da016ca7300a2021c52b402581d6266a011c071012d008609f92d70281001e0aa8006803f0274003401d82c2001a00dd12d0111003604f800c801f001c051866b02960264002400b93320d840404007800e027c03b4009aae6297a003c009000e00ec03b400980ee002c00480a9001e006c092801794ae0b24028400f801203ec00380a92a4645848af809b00961bfc06c8541003a425a005c5dd000f02a4003800b001e01e40128077014a3f545b980091e7e03da007c0070016009403b80092342003c06c8075017a005c063400fa1e20e6c00790eb251243a200dc00901f5002e03a800901b201dc052866b009a08c40818017017a2a0c52f8a4315162a24878853702b9002606c801f0016008c00d92a10042002407284cd1c76053408d93d901de3ee48629057055203cc01e8157037e452c27384f501f90026018802d0042008c004801f001602a414080ef1f72448c15480f3040605143ce87f104c21a3c3698114806300b4010801b004602a400f8ac5006200cc0a3840b022a03bc1348f27022100c60e4814c805b008400d92a106920cfc38080f500ed008600d92a101ae02fc621807f20ca0d0a00dc023001202a400d835501ae02fc03f83492b02072c8308171004204240d481b3026604d414f829906121ad4111402180ea026c052806d03d601343778299043a243c95783ba803701dc016800901521b4c358801b0046007c005807501360294025804d0e023d7c0b88ec501de3ee484990c5228a452401f82a901e603842a288ff004100b601180a9005a00c4205807702e207ac6414031805a008c00480db01aa039427284f107fa00c40398171035204cc09a803706124c240d680df026a008c004806b001202a4a69844128861bbc041403189e21394089402d803e002c054802d006a42bc021804f01ca035400f80a9006a002c016802309ce13b40188073008e032c02a4031a15e0d242de809b00961c0439a80b1003e002c03a8293060a00c432c89571f8d013e00f80a9006a0d24a6280770136012c3808735067e099c0e3907c808701d40188043015500d600580ef005b424c9cb9145005a4522011c009003e008c9ab805f08c2116c03b809b0096) (ReplayFast.packedGroup 4 0x2c10e81eb000a01b44d04005800a1c5404c86ff013e01c403f800d002a20148f58771216e16a45798007005e1ffa006c071017207ac0864009800a1bec007800b043a01c4118800903d6004c050801501621ab42d280c5002d002600881eb001608c40028099250e00349e4807101ae37949fb8355001e087400d801726fe002417540178e2a026403a880523d600ac3b740118016001404c9287001a4f241178027003616947b98080801f01d40388019001d003602980610019003e03b80050132002c10e8075001e29c49578a72801f017403b800514d21bec61080d10565002e03a800f001602bc336860d00ee02cc0ad802d15ce168c020400f802200f400b8f9100ea003c015801d001601c40a58a8311d2311200ed39325d1005e01e801100ea002c0388a7102b200e4572812b1356281c6ab9172802300f404580890016014404688e90b460212007c00b046e01d40388355001e0224008803d003a032400b808d0b4a0d9406683df07ae020483380468023003c00580af0cda0114028400f801601d40388361001e183401e8158801f01d41b0800b046e01c400e8011001e01da008c071006e03241b0835506ca03341ef83d720ce16940238998801701dc002870100ea01c40088355019200dc02385a5001500de04483611505))) (q (q (ReplayFast.packedGroup 3 0x1c03a800d06c21c8c002866b14d2298416c800f14e252c49578a7514e6168c0018a66801f0034000c2c900022902006c0890b4a065c040400b85920172003c023000e0b240388a42800f01dc0318005003e19ac0008009000e002c1a4806d020a003403b80630b462b940198ae8801b2a0456a8ad9159e0b6c01d400b952a2a5c2d280bb0049002653485a50b4602ec01a8996800f01dc031801f0176479404485a50b4602040758084800301dc0318005003e016c35a800101ba004c2d289970102266c4d680570d863272000c00500b6013400f802900020344369802b047201c4080400580ee002404d800f00ea) (ReplayFast.packedGroup 2 0x1c8c1b0839111fe4a7c407882b105a20a403492771026212c8f5900b1b2a4ba402481c3020e1b149ea803125964a9c3ce82470a9215343c885ef0752008402c804d161500060038075001a01f40068003000229c2001ca690006001c03a800d06c2001433592af14e60164037861910e647ac0c38c208007)) (q (ReplayFast.packedGroup 1 0x40018075000e2a2c94f82c90192290c541801f0b4601b45404007800a00040018a83043a016c05e85a513322a0c2d18d571501000e03a866b05a2) (ReplayFast.packedGroup 0 0x1400f800100060024520400380160006038800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40612 : (runProg 6 (evenMask 217) (s40612,get4 s40612 0) p40612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h56 h64 h76 h80 h84 h90 h106 h107 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40612 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z6896,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4983,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5433 u106 106),Z1797,Z1797⟩,⟨(R u121 Z2542 121),Z6082,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u76 Z182 76),Z3803,Z7171,(R u76 Z182 76)⟩,⟨Z1076,(R (R Z5091 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1898,(R (R Z5558 u107 107) u127 127),Z1898,Z1898⟩,⟨Z2700,Z6292,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4160 u20 20) u84 84),(R Z7568 u28 28),(R u71 Z367 71)⟩,⟨Z1378,(R (R Z5172 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u56 Z2047 56),(R Z5712 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2957 121),(R Z6538 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,Z4636,Z7771,Z621⟩,⟨Z1591,Z5296,Z1591,Z1591⟩,⟨Z2310,(R Z5831 u127 127),Z2310,Z2310⟩,⟨Z3319,Z6700,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3609,(R Z6972 u28 28),(R u65 Z23 65)⟩,⟨Z873,(R (R Z5012 u106 106) u107 107),Z873,Z873⟩,⟨Z1828,(R (R Z5464 u106 106) u107 107),Z1828,Z1828⟩,⟨Z2602,Z6138,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3858,Z7258,Z270⟩,⟨Z1127,(R (R Z5110 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u46 Z1926 46),Z5600,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2764,Z6390,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z431 65),Z4230,Z7628,(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5198 u90 90) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z6574,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,(R (R Z4910 u20 20) u84 84),Z7799,Z652⟩,⟨Z1659,(R Z5335 u90 90),Z1659,Z1659⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5954,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z7018,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5057 u20 20) u84 84) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1847,Z5489,Z1847,Z1847⟩,⟨Z2642,Z6180,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z308 7),Z3915,(R Z7322 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨(R u56 Z2828 56),Z6428,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4430 u106 106),Z7686,(R Z517 u12 12)⟩,⟨Z1497,Z5229,Z1497,Z1497⟩,⟨Z2196,(R (R Z5773 u106 106) u127 127),Z2196,Z2196⟩,⟨Z3114,Z6622,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z722 7),Z4933,Z7827,(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5372 u90 90) u127 127),Z1706,Z1706⟩,⟨Z2429,Z5998,Z2429,Z2429⟩,⟨Z3413,(R Z6844 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,Z7140,(R u65 Z71 65)⟩,⟨Z1046,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨Z1863,(R Z5520 u127 127),Z1863,Z1863⟩,⟨Z2661,Z6222,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4121 u20 20) u84 84),Z7503,(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1997 7),(R Z5672 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u56 (R u24 Z2885 24) 56),Z6464,(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4567 u106 106),(R Z7751 u28 28),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1560,Z5261,Z1560,Z1560⟩,⟨Z2256,(R Z5796 u107 107),Z2256,Z2256⟩,⟨(R u126 Z3203 126),Z6658,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4955,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1757,(R Z5399 u90 90),Z1757,Z1757⟩,⟨(R u80 Z2498 80),Z6030,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3491,Z6870,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,Z6900,(R u1 Z10 1)⟩,⟨(R u65 Z840 65),(R Z4990 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z5439,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2550 121),Z6098,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3823,Z7208,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1088 24),(R (R Z5096 u20 20) u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1903,(R Z5565 u127 127),Z1903,Z1903⟩,⟨(R (R Z2715 u84 84) u120 120),Z6356,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4171 u20 20) u84 84),(R Z7591 u28 28),(R u1 Z392 1)⟩,⟨Z1385,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1385,Z1385⟩,⟨Z2061,(R Z5723 u107 107),Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4658,Z7779,Z628⟩,⟨(R Z1603 u127 127),(R Z5312 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2339,Z5839,Z2339,Z2339⟩,⟨Z3323,Z6712,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z6980,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z5016 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z5468 u106 106),Z1832,Z1832⟩,⟨Z2610,Z6148,Z2610,Z2610⟩⟩,⟨⟨Z288,Z3862,Z7268,Z288⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5115 u20 20) u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u46 Z1935 46),(R (R Z5608 u106 106) u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2770,Z6400,Z2770,Z2770⟩⟩,⟨⟨Z450,Z4248,(R Z7650 u28 28),Z450⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5207 u90 90) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2105,(R (R Z5757 u106 106) u107 107),Z2105,Z2105⟩,⟨(R u57 Z3034 57),Z6586,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4914 u20 20) u84 84),Z7808,(R u80 Z679 80)⟩,⟨(R u1 Z1669 1),(R Z5344 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2401,Z5962,Z2401,Z2401⟩,⟨Z3372,(R Z6769 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,Z7032,(R u1 Z43 1)⟩,⟨Z958,(R (R Z5061 u20 20) u84 84),Z958,Z958⟩,⟨Z1851,(R Z5498 u127 127),Z1851,Z1851⟩,⟨Z2646,(R Z6194 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4052 u20 20) u84 84),(R Z7355 u28 28),(R u7 Z316 7)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R (R Z5134 u20 20) u84 84),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R Z1975 u110 110),(R Z5649 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2838,Z6436,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z522 76),(R Z4478 u107 107),(R Z7737 u28 28),(R u76 Z522 76)⟩,⟨(R u126 Z1535 126),Z5239,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2202,(R (R Z5778 u106 106) u127 127),Z2202,Z2202⟩,⟨Z3119,Z6632,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4938 u90 90),Z7831,(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,(R (R Z5376 u90 90) u106 106),Z1726,Z1726⟩,⟨(R (R Z2450 u107 107) u127 127),Z6006,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3422,Z6849,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,Z7153,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1053,Z1053⟩,⟨Z1867,Z5525,Z1867,Z1867⟩,⟨Z2665,Z6232,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4131 u20 20) u84 84),(R Z7523 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5153 u20 20) u84 84) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2013 71),Z5680,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6472,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4574 u106 106),(R Z7757 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1569,(R Z5270 u106 106),Z1569,Z1569⟩,⟨(R Z2267 u12 12),(R (R Z5801 u107 107) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6666,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4960,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1762 u106 106),Z5418,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,Z6048,Z2507,Z2507⟩,⟨Z3501,Z6879,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,Z6918,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z5000,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5445 u107 107),Z1820,Z1820⟩,⟨(R (R Z2581 u54 54) u58 58),Z6108,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3828,Z7236,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R (R (R Z5101 u20 20) u84 84) u127 127),Z1110,Z1110⟩,⟨Z1914,Z5577,Z1914,Z1914⟩,⟨Z2735,Z6368,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7595 u28 28),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5183 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2074,Z5732,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6556 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z638,(R Z4707 u127 127),Z7787,Z638⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5319 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u110 110),Z5845,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3327,Z6727,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z6995 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5029,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R Z5473 u107 107),Z1836,Z1836⟩,⟨Z2619,Z6158,Z2619,Z2619⟩⟩,⟨⟨Z293,Z3875,Z7281,Z293⟩,⟨(R u7 Z1143 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,(R Z5613 u106 106),Z1953,Z1953⟩,⟨(R u126 Z2807 126),(R Z6412 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4332 u106 106),Z7666,(R Z464 u12 12)⟩,⟨Z1476,Z5215,Z1476,Z1476⟩,⟨(R u46 Z2141 46),(R Z5762 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3071,Z6596,Z3071,Z3071⟩⟩,⟨⟨Z686,(R (R Z4919 u20 20) u84 84),Z7813,Z686⟩,⟨(R u65 Z1692 65),(R Z5352 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z5976,Z2412,Z2412⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7066,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z5065 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1855,(R Z5508 u127 127),Z1855,Z1855⟩,⟨Z2651,Z6202,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z4068,Z7370,(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5140 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),Z5655,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2864,Z6444,Z2864,Z2864⟩⟩,⟨⟨(R u76 Z574 76),Z4528,(R Z7741 u28 28),(R u76 Z574 76)⟩,⟨(R u126 Z1546 126),Z5247,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2243,(R Z5784 u106 106),Z2243,Z2243⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6642,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4944 u90 90),Z7838,(R u71 Z745 71)⟩,⟨Z1736,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1736,Z1736⟩,⟨Z2454,Z6014,Z2454,Z2454⟩,⟨Z3428,Z6859,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,Z7157,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1060,Z1060⟩,⟨Z1871,(R (R Z5542 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u56 Z2671 56),(R Z6256 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4144 u20 20) u84 84),(R Z7527 u28 28),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2021 71),(R Z5692 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6482,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4584 u106 106),(R Z7762 u28 28),(R u76 Z596 76)⟩,⟨Z1577,(R (R Z5276 u106 106) u127 127),Z1577,Z1577⟩,⟨(R u76 Z2287 76),(R (R Z5813 u107 107) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6682,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z800 80),Z4968,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1773,(R Z5422 u107 107),Z1773,Z1773⟩,⟨(R u57 Z2516 57),(R Z6062 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3517,Z6887,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,Z6957,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5006,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5456,Z1824,Z1824⟩,⟨(R (R Z2586 u54 54) u58 58),Z6122,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3835,(R Z7252 u28 28),Z247⟩,⟨(R Z1123 u88 88),(R (R (R Z5106 u20 20) u84 84) u107 107),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z1922,Z5587,Z1922,Z1922⟩,⟨(R (R Z2743 u54 54) u61 61),Z6380,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4216 u106 106),Z7614,(R u65 Z424 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2080 u120 120),Z5743,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6566 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,(R (R Z4906 u20 20) u84 84),Z7793,Z647⟩,⟨(R u80 Z1642 80),(R Z5327 u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5852 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3339,Z6743,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7000 u28 28),Z35⟩,⟨(R (R Z916 u84 84) u90 90),Z5038,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1842,(R (R Z5480 u107 107) u127 127),Z1842,Z1842⟩,⟨Z2633,Z6166,Z2633,Z2633⟩⟩,⟨⟨Z297,Z3883,Z7290,Z297⟩,⟨(R u7 Z1149 7),(R (R Z5123 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,(R (R Z5624 u107 107) u127 127),Z1960,Z1960⟩,⟨(R Z2821 u120 120),Z6420,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z493,Z4392,Z7676,Z493⟩,⟨Z1487,Z5222,Z1487,Z1487⟩,⟨Z2151,(R Z5768 u106 106),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6612,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4923,Z7822,Z705⟩,⟨(R u65 Z1700 65),(R Z5356 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2422,(R Z5990 u28 28),Z2422,Z2422⟩,⟨Z3386,(R Z6839 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z7129 u28 28),(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5069 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1859,Z5514,Z1859,Z1859⟩,⟨Z2657,Z6212,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z4096,Z7489,(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R Z5144 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R Z5665 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6456 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4560 u106 106),(R Z7746 u28 28),(R u76 Z580 76)⟩,⟨Z1556,Z5253,Z1556,Z1556⟩,⟨Z2248,(R Z5790 u107 107),Z2248,Z2248⟩,⟨(R u126 Z3197 126),Z6650,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4951 u90 90) u127 127),Z7848,(R u71 Z751 71)⟩,⟨Z1744,(R Z5395 u90 90),Z1744,Z1744⟩,⟨(R u80 Z2487 80),Z6022,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3445,Z6865,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3780,Z7165,(R Z163 u12 12)⟩,⟨Z1072,(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),Z1072,Z1072⟩,⟨Z1893,(R Z5547 u106 106),Z1893,Z1893⟩,⟨Z2680,Z6272,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4151 u20 20) u84 84) u106 106),Z7548,(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5165 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2030,(R Z5707 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6490,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z612,(R Z4614 u107 107),(R Z7766 u28 28),Z612⟩,⟨Z1581,Z5285,Z1581,Z1581⟩,⟨(R u46 Z2299 46),Z5821,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u126 Z3306 126),Z6690,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4975,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1790,Z5427,Z1790,Z1790⟩,⟨(R u57 Z2525 57),Z6074,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,Z6897,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4985,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5435,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2544 121),Z6084,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3805,Z7176,(R u76 Z185 76)⟩,⟨(R u24 Z1077 24),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z1899,Z5559,Z1899,Z1899⟩,⟨Z2706,Z6350,Z2706,Z2706⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4162 u20 20) u84 84),(R Z7588 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,(R (R Z5173 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2052,(R Z5713 u106 106),Z2052,Z2052⟩,⟨(R u121 Z2958 121),(R Z6542 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z623,(R Z4648 u127 127),Z7775,Z623⟩,⟨Z1600,(R Z5297 u127 127),Z1600,Z1600⟩,⟨Z2332,(R Z5834 u127 127),Z2332,Z2332⟩,⟨Z3320,Z6702,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3610,Z6973,(R u65 Z24 65)⟩,⟨Z881,(R Z5013 u106 106),Z881,Z881⟩,⟨Z1829,(R Z5465 u106 106),Z1829,Z1829⟩,⟨Z2605,Z6142,Z2605,Z2605⟩⟩,⟨⟨Z271,Z3859,Z7261,Z271⟩,⟨(R Z1128 u88 88),(R (R Z5111 u20 20) u84 84),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z1928,Z5601,Z1928,Z1928⟩,⟨Z2766,Z6392,Z2766,Z2766⟩⟩,⟨⟨Z436,Z4232,(R Z7643 u28 28),Z436⟩,⟨Z1447,(R Z5200 u90 90),Z1447,Z1447⟩,⟨(R u57 Z2095 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z6576,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z657,(R (R (R Z4911 u20 20) u84 84) u106 106),Z7800,Z657⟩,⟨(R u1 Z1663 1),(R Z5338 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5956,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3355,Z6759,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z7019,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),(R (R Z5058 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,Z5490,Z1848,Z1848⟩,⟨Z2643,Z6182,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z311 7),(R Z3939 u107 107),Z7334,(R u7 Z311 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1971 u110 110),(R Z5637 u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2830 56),Z6430,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4434 u107 107),(R Z7733 u28 28),(R Z518 u12 12)⟩,⟨Z1498,Z5233,Z1498,Z1498⟩,⟨Z2197,(R Z5774 u106 106),Z2197,Z2197⟩,⟨Z3115,Z6626,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z723 7),Z4935,Z7828,(R u7 Z723 7)⟩,⟨Z1712,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1712,Z1712⟩,⟨Z2431,Z6000,Z2431,Z2431⟩,⟨Z3415,(R Z6845 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z7143,Z88⟩,⟨Z1047,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1047,Z1047⟩,⟨Z1864,Z5521,Z1864,Z1864⟩,⟨Z2662,Z6224,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4123 u20 20) u84 84),Z7505,(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2007 71),(R Z5673 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 (R u24 Z2888 24) 56),Z6466,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4568 u106 106),(R Z7752 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1563,Z5263,Z1563,Z1563⟩,⟨Z2259,(R Z5797 u107 107),Z2259,Z2259⟩,⟨(R u126 Z3204 126),Z6660,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4956 u106 106),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1759 u106 106),(R Z5401 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2499 80),Z6032,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3495,Z6874,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3568,Z6905,(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z5441,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2551 121),Z6100,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3824,Z7211,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5097 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1905,Z5566,Z1905,Z1905⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6362 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4172 u20 20) u84 84),(R Z7592 u28 28),(R u1 Z396 1)⟩,⟨Z1387,(R (R Z5178 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2067,Z5725,Z2067,Z2067⟩,⟨(R u121 Z2962 121),(R Z6550 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z631,Z4660,Z7780,Z631⟩,⟨(R Z1604 u127 127),(R Z5313 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u110 110),Z5841,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z6992 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R Z5017 u106 106),Z897,Z897⟩,⟨Z1833,(R Z5469 u106 106),Z1833,Z1833⟩,⟨Z2611,Z6150,Z2611,Z2611⟩⟩,⟨⟨Z289,Z3864,Z7273,Z289⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5116 u20 20) u84 84),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z1937,(R Z5609 u106 106),Z1937,Z1937⟩,⟨Z2771,Z6402,Z2771,Z2771⟩⟩,⟨⟨Z459,(R Z4260 u90 90),(R Z7651 u28 28),Z459⟩,⟨(R (R Z1470 u30 30) u61 61),Z5208,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2126 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z6590,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4915 u20 20) u84 84),Z7810,(R u80 Z680 80)⟩,⟨(R u1 Z1672 1),(R Z5346 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3373,Z6772,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z7046,(R u1 Z44 1)⟩,⟨Z961,(R (R Z5062 u20 20) u84 84),Z961,Z961⟩,⟨Z1852,(R Z5502 u127 127),Z1852,Z1852⟩,⟨Z2647,(R Z6196 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z4056,(R Z7357 u28 28),(R u7 Z317 7)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z5136 u20 20) u84 84),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R Z1976 u110 110),(R Z5652 u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2842,Z6438,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z525 76),Z4486,(R Z7738 u28 28),(R u76 Z525 76)⟩,⟨(R u126 Z1536 126),Z5242,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2206,(R Z5779 u106 106),Z2206,Z2206⟩,⟨Z3120,Z6634,Z3120,Z3120⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4939 u90 90),Z7832,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1729,(R (R Z5377 u90 90) u106 106),Z1729,Z1729⟩,⟨(R Z2451 u127 127),Z6008,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,Z6852,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,Z7154,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1054,Z1054⟩,⟨Z1868,Z5530,Z1868,Z1868⟩,⟨Z2666,Z6240,Z2666,Z2666⟩⟩,⟨⟨Z334,(R (R Z4132 u20 20) u84 84),(R Z7524 u28 28),Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5155 u20 20) u84 84) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2016 71),(R Z5686 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z6476,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4575 u106 106),(R Z7759 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1571,(R Z5271 u106 106),Z1571,Z1571⟩,⟨(R Z2268 u12 12),(R (R Z5806 u107 107) u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3231,Z6670,Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4962,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1763 u106 106),Z5419,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2509 57),Z6052,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,Z6880,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z6930,(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5002 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5447,Z1821,Z1821⟩,⟨(R (R Z2582 u54 54) u58 58),Z6114,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3829,(R Z7248 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1112,(R (R Z5102 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1919,(R Z5580 u127 127),Z1919,Z1919⟩,⟨Z2738,Z6370,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R Z4192 u90 90),(R Z7596 u28 28),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5185 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2077 u120 120),Z5734,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z641,Z4716,Z7789,Z641⟩,⟨Z1633,(R Z5320 u90 90),Z1633,Z1633⟩,⟨Z2347,(R Z5846 u127 127),Z2347,Z2347⟩,⟨Z3328,Z6731,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z6996 u28 28),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R Z5035 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R Z5474 u107 107),Z1837,Z1837⟩,⟨Z2620,Z6160,Z2620,Z2620⟩⟩,⟨⟨Z294,Z3880,Z7283,Z294⟩,⟨(R u7 Z1145 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,(R Z5615 u106 106),Z1954,Z1954⟩,⟨(R u126 Z2815 126),Z6414,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4344,Z7669,(R u76 Z467 76)⟩,⟨Z1481,Z5216,Z1481,Z1481⟩,⟨(R u46 Z2143 46),(R Z5764 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3079,Z6600,Z3079,Z3079⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z4920 u20 20) u84 84) u127 127),Z7818,(R u80 Z689 80)⟩,⟨(R u65 Z1694 65),(R (R Z5353 u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z5978,Z2413,Z2413⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7097 u28 28),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R (R Z5066 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1856,Z5510,Z1856,Z1856⟩,⟨Z2652,Z6204,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z4080,Z7379,(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5141 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z5656,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6446,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4540,(R Z7742 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1547 u90 90),(R Z5248 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2244,(R (R Z5785 u106 106) u127 127),Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6644,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4945 u90 90),Z7843,(R u71 Z746 71)⟩,⟨Z1737,(R (R Z5383 u90 90) u107 107),Z1737,Z1737⟩,⟨(R u46 Z2455 46),Z6016,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3430,Z6861,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,Z7158,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1064,Z1064⟩,⟨Z1879,(R Z5543 u106 106),Z1879,Z1879⟩,⟨(R u56 Z2672 56),Z6260,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4148 u20 20) u84 84),(R Z7529 u28 28),(R u24 (R u7 Z340 7) 24)⟩,⟨(R Z1364 u28 28),(R (R (R Z5160 u20 20) u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2022 71),Z5698,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2950 121),Z6484,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z599,(R (R Z4588 u106 106) u127 127),(R Z7763 u28 28),Z599⟩,⟨Z1578,(R Z5278 u107 107),Z1578,Z1578⟩,⟨(R u76 Z2288 76),(R (R Z5816 u107 107) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6684,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z4969 u106 106),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1787,Z5423,Z1787,Z1787⟩,⟨(R u57 Z2518 57),(R Z6064 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,Z6888,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z6959,(R u65 Z20 65)⟩,⟨Z859,Z5008,Z859,Z859⟩,⟨Z1825,Z5457,Z1825,Z1825⟩,⟨Z2596,Z6124,Z2596,Z2596⟩⟩,⟨⟨Z267,Z3837,(R Z7253 u28 28),Z267⟩,⟨(R Z1124 u88 88),(R (R Z5107 u20 20) u84 84),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z1923,(R Z5588 u106 106),Z1923,Z1923⟩,⟨(R (R Z2744 u54 54) u61 61),Z6382,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4218 u107 107),Z7616,(R u65 Z427 65)⟩,⟨Z1427,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1427,Z1427⟩,⟨(R Z2081 u120 120),Z5748,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3021 57),(R Z6568 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z649,(R (R Z4907 u20 20) u84 84),Z7795,Z649⟩,⟨(R u80 Z1644 80),(R (R Z5330 u90 90) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5864,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3341,Z6744,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7007,(R u1 Z36 1)⟩,⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨Z1843,Z5481,Z1843,Z1843⟩,⟨Z2634,Z6168,Z2634,Z2634⟩⟩,⟨⟨Z298,Z3884,Z7308,Z298⟩,⟨(R u71 Z1167 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1962,(R Z5631 u127 127),Z1962,Z1962⟩,⟨Z2825,Z6422,Z2825,Z2825⟩⟩,⟨⟨Z512,Z4396,Z7678,Z512⟩,⟨Z1490,Z5224,Z1490,Z1490⟩,⟨(R u46 Z2154 46),(R Z5769 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6614,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4924,Z7823,(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R Z5363 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z5992 u28 28),Z2423,Z2423⟩,⟨Z3388,(R Z6840 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R Z7130 u28 28),(R u65 Z68 65)⟩,⟨Z1038,(R (R Z5071 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨Z2658,Z6216,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z4108,(R Z7491 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),(R Z5668 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6458,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4563 u106 106),(R Z7747 u28 28),(R u76 Z581 76)⟩,⟨Z1557,Z5254,Z1557,Z1557⟩,⟨Z2250,(R Z5791 u107 107),Z2250,Z2250⟩,⟨(R u126 Z3199 126),Z6652,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4952,Z7849,(R u80 (R u76 Z785 76) 80)⟩,⟨Z1750,(R (R Z5396 u90 90) u127 127),Z1750,Z1750⟩,⟨Z2488,Z6024,Z2488,Z2488⟩,⟨Z3446,Z6866,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3783,Z7166,(R Z164 u20 20)⟩,⟨Z1073,(R (R Z5088 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1894,(R (R Z5550 u106 106) u127 127),Z1894,Z1894⟩,⟨(R u56 Z2683 56),Z6276,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4152 u20 20) u84 84) u106 106),Z7557,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1373,(R (R Z5166 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u56 Z2036 56),(R Z5709 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z615,(R (R Z4618 u107 107) u127 127),(R Z7767 u28 28),Z615⟩,⟨Z1582,Z5286,Z1582,Z1582⟩,⟨(R u46 Z2300 46),(R Z5822 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6694,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 Z808 80),(R Z4978 u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1791,Z5429,Z1791,Z1791⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,Z6893,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3563,Z6898,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z4986,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,Z5436,Z1814,Z1814⟩,⟨(R u121 Z2547 121),Z6092,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3806,Z7186,(R Z190 u84 84)⟩,⟨(R u24 Z1079 24),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z1900,Z5561,Z1900,Z1900⟩,⟨(R Z2713 u120 120),Z6352,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z387,(R (R Z4164 u20 20) u84 84),(R Z7589 u28 28),Z387⟩,⟨Z1381,(R (R Z5174 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2057,(R Z5715 u106 106),Z2057,Z2057⟩,⟨(R u121 Z2959 121),(R Z6544 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z624,Z4650,Z7777,Z624⟩,⟨(R Z1601 u127 127),Z5303,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2334,(R Z5837 u127 127),Z2334,Z2334⟩,⟨Z3321,Z6708,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,Z6976,(R u65 Z25 65)⟩,⟨Z882,(R Z5014 u106 106),Z882,Z882⟩,⟨Z1830,(R Z5466 u106 106),Z1830,Z1830⟩,⟨Z2607,Z6144,Z2607,Z2607⟩⟩,⟨⟨Z272,Z3860,Z7262,Z272⟩,⟨Z1129,(R (R Z5113 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u46 Z1929 46),Z5602,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2767,Z6394,Z2767,Z2767⟩⟩,⟨⟨Z440,Z4236,(R Z7647 u28 28),Z440⟩,⟨Z1458,(R Z5201 u90 90),Z1458,Z1458⟩,⟨(R u57 Z2097 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z6580,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u46 Z659 46),(R (R (R Z4912 u20 20) u84 84) u107 107),Z7801,(R u46 Z659 46)⟩,⟨(R u1 Z1666 1),(R (R Z5339 u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5958,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3357,Z6760,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,Z7020,(R u1 Z41 1)⟩,⟨Z943,(R (R Z5059 u20 20) u84 84),Z943,Z943⟩,⟨Z1849,Z5492,Z1849,Z1849⟩,⟨Z2644,Z6184,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4050 u20 20) u84 84),(R Z7353 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5132 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1972 u110 110),(R Z5642 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2834 56),Z6432,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z519,Z4448,(R Z7734 u28 28),Z519⟩,⟨Z1499,(R Z5234 u127 127),Z1499,Z1499⟩,⟨Z2198,(R Z5775 u106 106),Z2198,Z2198⟩,⟨Z3117,Z6628,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z725 7),(R Z4936 u127 127),Z7829,(R u7 Z725 7)⟩,⟨Z1723,(R (R Z5374 u90 90) u106 106),Z1723,Z1723⟩,⟨(R (R Z2448 u107 107) u127 127),Z6002,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3417,(R Z6846 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,Z7144,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1049,Z1049⟩,⟨Z1865,(R Z5522 u106 106),Z1865,Z1865⟩,⟨Z2663,Z6226,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4124 u20 20) u84 84),Z7508,(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2010 71),(R Z5678 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 (R u24 Z2897 24) 56),Z6468,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4569 u106 106),(R Z7753 u28 28),(R u76 Z586 76)⟩,⟨Z1564,(R (R Z5268 u106 106) u107 107),Z1564,Z1564⟩,⟨(R Z2264 u12 12),(R Z5798 u107 107),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3206 126),Z6662,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z794 80),Z4958,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1760 u106 106),(R (R Z5402 u90 90) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u80 Z2500 80),Z6036,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3498,Z6876,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z6910,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4992 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5442 u127 127),Z1818,Z1818⟩,⟨Z2560,Z6102,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3826,(R Z7217 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R (R Z5098 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1908,(R Z5571 u127 127),Z1908,Z1908⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6364 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4176 u20 20) u84 84),(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5181 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2069,Z5730,Z2069,Z2069⟩,⟨(R u121 Z2963 121),(R Z6552 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z632,Z4668,Z7781,Z632⟩,⟨(R Z1605 u127 127),(R Z5314 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2344 u110 110),(R Z5842 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3325,(R Z6721 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R Z6993 u28 28),(R u65 Z29 65)⟩,⟨Z909,(R (R Z5020 u106 106) u127 127),Z909,Z909⟩,⟨Z1834,(R Z5471 u106 106),Z1834,Z1834⟩,⟨Z2612,Z6152,Z2612,Z2612⟩⟩,⟨⟨Z291,Z3866,Z7274,Z291⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u46 Z1942 46),(R Z5610 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u126 Z2803 126),Z6404,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4276 u90 90) u106 106),Z7659,(R Z461 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5209,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2128 121),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),Z6592,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4916 u20 20) u84 84),Z7811,(R u80 Z681 80)⟩,⟨(R u1 Z1675 1),(R Z5350 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3375,Z6775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7049,(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,Z5504,Z1853,Z1853⟩,⟨Z2648,Z6198,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z318 71),(R Z4060 u90 90),(R Z7358 u28 28),(R u71 Z318 71)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z1977,(R Z5653 u106 106),Z1977,Z1977⟩,⟨Z2851,Z6440,Z2851,Z2851⟩⟩,⟨⟨(R Z545 u107 107),(R Z4516 u106 106),(R Z7739 u28 28),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),Z5245,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2207,(R Z5781 u106 106),Z2207,Z2207⟩,⟨Z3121,Z6636,Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4940 u90 90),Z7835,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1734,(R (R Z5378 u90 90) u106 106),Z1734,Z1734⟩,⟨(R (R Z2452 u107 107) u127 127),Z6010,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3425,Z6856,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,Z7155,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1056,Z1056⟩,⟨Z1869,Z5534,Z1869,Z1869⟩,⟨(R u56 Z2667 56),Z6244,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4136 u20 20) u84 84),(R Z7525 u28 28),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R (R Z5156 u20 20) u84 84) u106 106) u127 127),Z1341,Z1341⟩,⟨(R u71 Z2018 71),Z5689,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6478,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4576 u106 106),(R Z7760 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1572,(R Z5273 u106 106),Z1572,Z1572⟩,⟨Z2285,(R (R Z5810 u107 107) u127 127),Z2285,Z2285⟩,⟨(R (R Z3232 u61 61) u64 64),Z6672,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4965 u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1764 u106 106),Z5420,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2512 57),Z6054,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z6884,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,Z6950,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5004,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R Z2584 u58 58),Z6118,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3830,(R Z7249 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5104 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1920,(R Z5583 u127 127),Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z6374,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4196,Z7605,(R u65 Z421 65)⟩,⟨Z1392,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1392,Z1392⟩,⟨Z2078,Z5736,Z2078,Z2078⟩,⟨Z3018,(R Z6562 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z644,(R (R Z4904 u20 20) u84 84),Z7791,Z644⟩,⟨(R u80 Z1635 80),(R Z5321 u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5848,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3333,(R Z6738 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z6997 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5036,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,(R Z5475 u107 107),Z1838,Z1838⟩,⟨Z2623,Z6162,Z2623,Z2623⟩⟩,⟨⟨Z295,Z3881,Z7285,Z295⟩,⟨(R u7 Z1146 7),(R (R Z5121 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1956,(R (R Z5616 u106 106) u127 127),Z1956,Z1956⟩,⟨(R u126 Z2816 126),Z6416,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4380,Z7671,(R u76 Z477 76)⟩,⟨Z1484,Z5220,Z1484,Z1484⟩,⟨(R u46 Z2147 46),(R Z5766 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6602,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4921 u90 90),Z7819,(R u80 Z692 80)⟩,⟨(R u65 Z1695 65),(R (R Z5354 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z5980,Z2415,Z2415⟩,⟨Z3384,Z6814,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,Z7116,(R u65 Z65 65)⟩,⟨Z969,(R (R Z5067 u20 20) u84 84),Z969,Z969⟩,⟨Z1857,(R Z5511 u106 106),Z1857,Z1857⟩,⟨Z2655,Z6206,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),(R Z4084 u106 106),Z7381,(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R (R Z5142 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1987 7),Z5659,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6448,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4548,(R Z7743 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1553,(R Z5249 u107 107),Z1553,Z1553⟩,⟨Z2245,(R (R Z5788 u106 106) u127 127),Z2245,Z2245⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6646,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4947 u90 90),Z7844,(R u71 Z748 71)⟩,⟨Z1738,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1738,Z1738⟩,⟨Z2459,Z6018,Z2459,Z2459⟩,⟨Z3441,Z6863,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3776,Z7163,Z141⟩,⟨Z1067,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1067,Z1067⟩,⟨Z1885,(R Z5544 u106 106),Z1885,Z1885⟩,⟨(R u56 Z2677 56),Z6264,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4149 u20 20) u84 84) u106 106),Z7532,(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u71 Z2023 71),(R Z5701 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6486,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z602,(R Z4594 u107 107),(R Z7764 u28 28),Z602⟩,⟨Z1579,(R Z5279 u107 107),Z1579,Z1579⟩,⟨(R (R Z2289 u106 106) u107 107),Z5817,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3302 126),Z6686,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4971,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1788,Z5424,Z1788,Z1788⟩,⟨(R u57 Z2522 57),Z6066,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,Z6889,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z6961 u28 28),(R u65 Z21 65)⟩,⟨Z864,Z5010,Z864,Z864⟩,⟨Z1826,Z5460,Z1826,Z1826⟩,⟨Z2598,(R Z6130 u28 28),Z2598,Z2598⟩⟩,⟨⟨Z268,Z3839,(R Z7255 u28 28),Z268⟩,⟨(R Z1125 u88 88),(R (R Z5108 u20 20) u84 84),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z1924,(R Z5589 u107 107),Z1924,Z1924⟩,⟨Z2748,Z6384,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),(R Z4220 u107 107),Z7623,(R u65 Z428 65)⟩,⟨(R u76 Z1430 76),(R Z5193 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2082 u120 120),(R Z5749 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3022 57),Z6570,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z650,(R (R Z4908 u20 20) u84 84),Z7796,Z650⟩,⟨(R u80 Z1651 80),(R Z5332 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3351,Z6745,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z7016,(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z5047,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,(R Z5487 u127 127),Z1845,Z1845⟩,⟨Z2635,Z6172,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3886,Z7313,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨(R u56 Z2826 56),Z6424,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z514 u12 12),Z4400,Z7683,(R Z514 u12 12)⟩,⟨Z1495,(R Z5225 u106 106),Z1495,Z1495⟩,⟨Z2191,(R Z5770 u106 106),Z2191,Z2191⟩,⟨Z3103,Z6618,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z719 7),(R Z4927 u106 106),Z7825,(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),(R Z5366 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2425,Z5994,Z2425,Z2425⟩,⟨Z3390,(R Z6841 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R Z7132 u28 28),(R u65 Z69 65)⟩,⟨Z1041,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1041,Z1041⟩,⟨Z1861,Z5517,Z1861,Z1861⟩,⟨Z2659,Z6218,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z4116,Z7494,(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1995 7),(R Z5670 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),Z6460,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4564 u106 106),(R Z7749 u28 28),(R u76 Z582 76)⟩,⟨Z1558,(R Z5257 u127 127),Z1558,Z1558⟩,⟨Z2253,(R Z5794 u107 107),Z2253,Z2253⟩,⟨(R u126 Z3200 126),Z6654,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 Z787 80),Z4953,Z7850,(R u80 Z787 80)⟩,⟨Z1751,(R Z5397 u90 90),Z1751,Z1751⟩,⟨(R u80 Z2489 80),Z6026,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3488,Z6867,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3784,Z7167,(R (R Z165 u12 12) u20 20)⟩,⟨Z1074,(R (R Z5089 u20 20) u84 84),Z1074,Z1074⟩,⟨Z1895,(R Z5551 u107 107),Z1895,Z1895⟩,⟨Z2694,Z6284,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7561,(R u71 Z364 71)⟩,⟨Z1375,(R (R Z5168 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u56 Z2042 56),(R Z5710 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2955 121),(R Z6534 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z618,(R (R Z4619 u107 107) u127 127),(R Z7768 u28 28),Z618⟩,⟨Z1585,Z5287,Z1585,Z1585⟩,⟨(R u46 Z2302 46),(R Z5827 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩,⟨⟨Z811,Z4980,Z811,Z811⟩,⟨Z1792,(R Z5430 u127 127),Z1792,Z1792⟩,⟨(R u121 Z2538 121),Z6078,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,Z6899,(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z4987,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5437,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2548 121),Z6094,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z194,Z3818,Z7203,Z194⟩,⟨Z1082,(R (R Z5095 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1902,Z5562,Z1902,Z1902⟩,⟨(R (R Z2714 u84 84) u120 120),Z6354,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4168 u20 20) u84 84),(R Z7590 u28 28),(R u1 Z389 1)⟩,⟨Z1384,(R (R Z5176 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2058,(R (R Z5716 u106 106) u127 127),Z2058,Z2058⟩,⟨(R u121 Z2960 121),(R Z6546 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z625,Z4652,Z7778,Z625⟩,⟨(R Z1602 u127 127),Z5308,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,Z6978,(R u65 Z26 65)⟩,⟨Z884,(R Z5015 u106 106),Z884,Z884⟩,⟨Z1831,(R Z5467 u106 106),Z1831,Z1831⟩,⟨Z2608,Z6146,Z2608,Z2608⟩⟩,⟨⟨Z287,Z3861,Z7265,Z287⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z1931,(R Z5607 u127 127),Z1931,Z1931⟩,⟨Z2769,Z6398,Z2769,Z2769⟩⟩,⟨⟨Z446,Z4240,(R Z7648 u28 28),Z446⟩,⟨Z1461,(R Z5206 u90 90),Z1461,Z1461⟩,⟨(R u57 Z2099 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z6584,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4913 u20 20) u84 84),Z7802,(R u46 Z670 46)⟩,⟨(R u1 Z1668 1),(R (R Z5342 u90 90) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5960,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3359,Z6761,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,Z7031,(R u1 Z42 1)⟩,⟨Z956,(R (R Z5060 u20 20) u84 84),Z956,Z956⟩,⟨Z1850,(R Z5493 u127 127),Z1850,Z1850⟩,⟨Z2645,Z6188,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4051 u20 20) u84 84),(R Z7354 u28 28),(R u7 Z315 7)⟩,⟨(R Z1177 u88 88),(R (R Z5133 u20 20) u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z1974 u110 110),Z5643,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2836,Z6434,Z2836,Z2836⟩⟩,⟨⟨(R u76 Z520 76),(R Z4476 u106 106),(R Z7736 u28 28),(R u76 Z520 76)⟩,⟨(R u126 Z1530 126),(R Z5237 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2200,(R Z5777 u106 106),Z2200,Z2200⟩,⟨Z3118,Z6630,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4937 u90 90),Z7830,(R u80 (R u71 Z733 71) 80)⟩,⟨Z1724,(R (R Z5375 u90 90) u106 106),Z1724,Z1724⟩,⟨(R Z2449 u107 107),Z6004,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3420,(R Z6847 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,Z7145,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1051,Z1051⟩,⟨Z1866,(R Z5523 u107 107),Z1866,Z1866⟩,⟨Z2664,Z6228,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7510,(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5152 u20 20) u84 84) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2012 71),(R (R Z5679 u107 107) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),Z6470,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4573 u106 106),(R Z7754 u28 28),(R u76 Z587 76)⟩,⟨Z1566,(R Z5269 u106 106),Z1566,Z1566⟩,⟨(R Z2266 u12 12),(R Z5800 u107 107),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3208 126),Z6664,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4959,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1761,(R (R Z5407 u90 90) u127 127),Z1761,Z1761⟩,⟨(R Z2501 u110 110),Z6046,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3500,Z6878,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3572,Z6915,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4993 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R Z5444 u106 106),Z1819,Z1819⟩,⟨Z2576,Z6104,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3827,Z7223,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5100 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1911,(R Z5576 u127 127),Z1911,Z1911⟩,⟨Z2719,Z6366,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4184 u20 20) u84 84),(R Z7594 u28 28),(R u1 Z402 1)⟩,⟨Z1389,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1389,Z1389⟩,⟨Z2071,(R Z5731 u127 127),Z2071,Z2071⟩,⟨(R u121 Z2964 121),(R Z6554 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z635,(R Z4692 u127 127),Z7785,Z635⟩,⟨Z1606,(R (R Z5317 u90 90) u106 106),Z1606,Z1606⟩,⟨(R Z2345 u110 110),Z5843,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3326,Z6724,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,(R Z6994 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5021 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5472 u106 106) u127 127),Z1835,Z1835⟩,⟨Z2613,Z6154,Z2613,Z2613⟩⟩,⟨⟨Z292,Z3868,Z7276,Z292⟩,⟨(R u7 Z1141 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1951,(R Z5611 u106 106),Z1951,Z1951⟩,⟨(R u126 Z2806 126),(R Z6410 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4300 u90 90),Z7660,(R Z462 u12 12)⟩,⟨Z1475,(R Z5212 u106 106),Z1475,Z1475⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5761 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z3059 121),Z6594,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z683,(R (R Z4917 u20 20) u84 84),Z7812,Z683⟩,⟨(R u65 Z1689 65),(R (R Z5351 u90 90) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z5974,Z2407,Z2407⟩,⟨Z3376,Z6799,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7051,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,(R Z5505 u127 127),Z1854,Z1854⟩,⟨Z2649,Z6200,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z4064,(R Z7360 u28 28),(R u71 Z319 71)⟩,⟨Z1235,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨(R u7 Z1981 7),(R Z5654 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,Z6442,Z2863,Z2863⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4524,(R Z7740 u28 28),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1542 126),(R Z5246 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2242,(R (R Z5782 u106 106) u127 127),Z2242,Z2242⟩,⟨Z3123,Z6638,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4942 u90 90) u106 106),Z7837,(R u71 Z742 71)⟩,⟨Z1735,(R (R Z5380 u90 90) u106 106),Z1735,Z1735⟩,⟨(R (R Z2453 u107 107) u127 127),Z6012,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3427,Z6858,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,Z7156,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1058,Z1058⟩,⟨Z1870,(R Z5541 u127 127),Z1870,Z1870⟩,⟨Z2668,Z6248,Z2668,Z2668⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4140 u20 20) u84 84),(R Z7526 u28 28),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1358,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1358,Z1358⟩,⟨(R u71 Z2019 71),Z5691,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6480,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4582 u106 106),(R Z7761 u28 28),(R u76 Z592 76)⟩,⟨Z1574,(R Z5275 u106 106),Z1574,Z1574⟩,⟨(R u76 Z2286 76),(R Z5812 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6680,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z799 80),Z4966,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1765,(R Z5421 u106 106),Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z6056,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3506,Z6885,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z6955,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R Z5454 u106 106),Z1823,Z1823⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3833,(R Z7250 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1121,Z1121⟩,⟨Z1921,(R Z5586 u127 127),Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z6378,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4214 u106 106),Z7613,(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5188 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2079 u120 120),(R Z5737 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3019 57),(R Z6564 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z646,(R (R (R Z4905 u20 20) u84 84) u90 90),Z7792,Z646⟩,⟨(R u80 Z1638 80),(R (R Z5326 u90 90) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5849 u127 127),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3335,Z6741,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z6999 u28 28),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),Z5037,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1839,(R Z5479 u107 107),Z1839,Z1839⟩,⟨Z2632,Z6164,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3882,Z7288,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,(R Z5619 u107 107),Z1957,Z1957⟩,⟨(R u126 Z2818 126),Z6418,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4384 u106 106),Z7672,(R (R Z491 u90 90) u106 106)⟩,⟨Z1485,(R Z5221 u127 127),Z1485,Z1485⟩,⟨(R u46 Z2149 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6610,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),Z4922,Z7821,(R Z703 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5355 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2420,Z5984,Z2420,Z2420⟩,⟨Z3385,Z6822,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7128 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5068 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1858,Z5513,Z1858,Z1858⟩,⟨Z2656,Z6208,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),Z7393,(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R (R Z5143 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1990 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),(R Z6454 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4554 u106 106) u107 107),(R Z7744 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1554,Z5251,Z1554,Z1554⟩,⟨Z2247,(R Z5789 u107 107),Z2247,Z2247⟩,⟨(R u126 Z3195 126),Z6648,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4950 u90 90),Z7845,(R u71 Z749 71)⟩,⟨Z1741,(R Z5390 u90 90),Z1741,Z1741⟩,⟨Z2485,Z6020,Z2485,Z2485⟩,⟨Z3443,Z6864,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3778,Z7164,(R (R Z162 u12 12) u20 20)⟩,⟨Z1070,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1070,Z1070⟩,⟨Z1888,(R Z5545 u106 106),Z1888,Z1888⟩,⟨(R u56 Z2678 56),Z6268,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R (R (R Z4150 u20 20) u84 84) u106 106),Z7547,(R u24 (R u7 Z344 7) 24)⟩,⟨Z1369,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1369,Z1369⟩,⟨Z2024,(R Z5704 u127 127),Z2024,Z2024⟩,⟨(R u121 Z2952 121),Z6488,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,(R Z4603 u107 107),(R Z7765 u28 28),Z609⟩,⟨Z1580,(R Z5283 u107 107),Z1580,Z1580⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6688,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4972,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨(R u57 Z2524 57),Z6068,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3522,(R Z6891 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3606,Z6964,(R u65 Z22 65)⟩,⟨Z869,(R Z5011 u127 127),Z869,Z869⟩,⟨Z1827,(R Z5463 u127 127),Z1827,Z1827⟩,⟨Z2599,Z6136,Z2599,Z2599⟩⟩,⟨⟨Z269,Z3854,(R Z7256 u28 28),Z269⟩,⟨(R Z1126 u88 88),(R (R Z5109 u20 20) u84 84),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z1925,(R Z5598 u106 106),Z1925,Z1925⟩,⟨Z2761,Z6386,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z430 65),Z4228,Z7627,(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),(R Z5194 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2083,(R Z5752 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6572,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z651,(R (R Z4909 u20 20) u84 84),Z7798,Z651⟩,⟨(R Z1654 u88 88),(R Z5333 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5871 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3352,(R Z6754 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z7017,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z5053 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1846,Z5488,Z1846,Z1846⟩,⟨Z2640,Z6178,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3903 u20 20) u84 84),Z7320,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5127 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1966,Z5634,Z1966,Z1966⟩,⟨(R u56 Z2827 56),Z6426,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R Z515 u12 12),Z4408,Z7684,(R Z515 u12 12)⟩,⟨Z1496,Z5227,Z1496,Z1496⟩,⟨Z2194,(R Z5772 u106 106),Z2194,Z2194⟩,⟨Z3104,Z6620,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z720 7),Z4929,Z7826,(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R Z5371 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2427,Z5996,Z2427,Z2427⟩,⟨Z3412,(R Z6843 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R Z7135 u28 28),(R u65 Z70 65)⟩,⟨Z1044,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1044,Z1044⟩,⟨Z1862,Z5519,Z1862,Z1862⟩,⟨Z2660,Z6220,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),(R Z4120 u127 127),(R Z7502 u28 28),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1996 7),(R (R Z5671 u106 106) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u56 Z2884 56),Z6462,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4565 u106 106),(R Z7750 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1559,(R Z5258 u106 106),Z1559,Z1559⟩,⟨Z2254,(R (R Z5795 u107 107) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3201 126),Z6656,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z788 80),Z4954,Z7851,(R u80 Z788 80)⟩,⟨Z1754,(R Z5398 u90 90),Z1754,Z1754⟩,⟨(R u80 Z2490 80),Z6028,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3489,Z6868,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3789,Z7169,(R (R Z166 u12 12) u20 20)⟩,⟨Z1075,(R (R Z5090 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1897,(R Z5552 u107 107),Z1897,Z1897⟩,⟨Z2695,Z6286,Z2695,Z2695⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7566,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1376,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1376,Z1376⟩,⟨(R u56 Z2044 56),(R Z5711 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2956 121),(R Z6536 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,Z4631,Z7769,Z620⟩,⟨Z1590,Z5294,Z1590,Z1590⟩,⟨(R u46 Z2304 46),Z5828,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3318,Z6698,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z814 1),(R Z4981 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z5432,Z1794,Z1794⟩,⟨(R u121 Z2541 121),Z6080,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40612 ok40612)
