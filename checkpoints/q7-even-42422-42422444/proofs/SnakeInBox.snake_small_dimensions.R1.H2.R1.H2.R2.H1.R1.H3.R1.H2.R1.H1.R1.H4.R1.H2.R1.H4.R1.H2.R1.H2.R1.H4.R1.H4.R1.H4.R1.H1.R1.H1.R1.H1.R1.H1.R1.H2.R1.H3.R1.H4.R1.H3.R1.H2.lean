import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s37693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342687) (lf 8191291214212866113584) (lf 90117)) (node (lf 123705863938193) (lf 15705341963) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1116992771199778870) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 8560081965106489327636) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 8781695132953935151192) (lf 95118293082253)) (node (lf 1400875) (lf 119858310889512) (lf 1400875) (lf 1400875)) (node (lf 127557845983428) (lf 981896882375311432) (lf 127557845983428) (lf 127557845983428)) (node (lf 2023651) (lf 7674728322658879438870) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 9060401204) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 15704883252) (lf 105564995961004) (lf 105564995961004)) (node (lf 1794259) (lf 1117018066946818144) (lf 1794259) (lf 1794259)) (node (lf 3449251) (lf 8560036935707285307424) (lf 3449251) (lf 3449251))) (node (node (lf 8043618172539877081226) (lf 125357211574336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221098) (lf 1116994970222805044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913153249393488019486) (lf 101164465569804) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309873) (lf 8560081975002093977638) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3441009) (lf 114361557975110) (lf 1204359)) (node (lf 11476983971) (lf 125354794876956) (lf 11476983971) (lf 11476983971)) (node (lf 13758931139) (lf 918844287629197370) (lf 13758931139) (lf 13758931139)) (node (lf 7047274537) (lf 7969930269934786052116) (lf 7047274537) (lf 7047274537))) (node (node (lf 385055) (lf 13691346984) (lf 385055) (lf 385055)) (node (lf 8633913990596238000266) (lf 1008906378532012072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 1053965471529566280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 6125039693076896153626) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 837769595309211702) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 981890283426496576) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 7453151215494289850380) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 936836688792567840) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 125357748445256) (lf 88521223348365) (lf 88521223348365)) (node (lf 96111964126363120197550110) (lf 13690912820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738332016672) (lf 8191291194421656813580) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162431) (lf 8191237165519779430438) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 936853181466984510) (lf 2483134469)) (node (lf 125355399856260) (lf 1026922980091314204) (lf 125355399856260) (lf 125355399856260)) (node (lf 47834058006599) (lf 1053962172055109690) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080077512) (lf 7674566193072293806102) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695903) (lf 100067101294603) (lf 1695903) (lf 1695903)) (node (lf 846773498580074636) (lf 109956934729768) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731147) (lf 125359359623264) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315055288) (lf 828755800259641370) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12416458903) (lf 128655075369014) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 126457528811622) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 6272586616372495335436) (lf 15101272265) (lf 15101272265)) (node (lf 3195163) (lf 7453250307880231714852) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 136353133158520) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 1117012562409111604) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214162190496) (lf 7010456383720266088468) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162439) (lf 936849888971980842) (lf 3162439) (lf 3162439)))) (node (node (node (lf 145140367032324) (lf 837755296490422283) (lf 972888576092618822) (lf 145140367032324)) (node (lf 127005338427555) (lf 8486484144393913319452) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416071) (lf 125358017347648) (lf 5436416071) (lf 5436416071)) (node (lf 16040943823) (lf 7453277321781414592534) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940557) (lf 123156846174304) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 125358956036136) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 126459138850902) (lf 114912858317001) (lf 114912858317001)) (node (lf 140753462083774) (lf 909811792090808346) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 85231410240267290920763402) (lf 1035930175722176523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 136354744074360) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 7969732107153134878732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 972867685371658276) (lf 3309861) (lf 3309861))) (node (node (lf 35736342749213) (lf 125358956437594) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 8043645207327418089526) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108474179749) (lf 738671707447132180) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260753) (lf 855780690921766960) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 8560262124484747264048) (lf 155659)) (node (lf 15101075617) (lf 136354743804024) (lf 15101075617) (lf 15101075617)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 8560145015501272629268) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479093893) (lf 11543863336) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218878664867) (lf 136350985551912) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175256455500754599946) (lf 128656552296520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 936831191234428950) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 119856096297012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 100067101556790) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569875) (lf 1117021365884354662) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 1008911876090232884) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321375) (lf 1044936278015803404) (lf 15101321375) (lf 15101321375)) (node (lf 3473717) (lf 909828290939273254) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335435) (lf 3391859) (lf 130854232637510) (lf 1335435)) (node (lf 15235113123) (lf 1116987276057837596) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 1026930678686089274) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032745) (lf 8560262109091584475156) (lf 8121032745) (lf 8121032745))) (node (node (lf 1187979) (lf 123154362794024) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 112162668757032) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1117018065336205384) (lf 114912724033677) (lf 114912724033677)) (node (lf 2039929) (lf 7453205266386399789082) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 864791188308672523) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 1116998272247857216) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151174) (lf 8559955859918876213260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 7969930276531855818784) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 128656283328584) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691405495) (lf 126457528238132) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025179297) (lf 5682272796012252938260) (lf 123710025179297) (lf 123710025179297)) (node (lf 3350935) (lf 999890383050162214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 9060122635) (lf 7969930293024530235454) (lf 10000375941)) (node (lf 25841275035683) (lf 8265042150715703230492) (lf 25841275035683) (lf 25841275035683)) (node (lf 56630687948871) (lf 1053965470590042170) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207851638955) (lf 738672806958759958) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139277) (lf 105564660097088) (lf 139277) (lf 139277)) (node (lf 4228259887) (lf 128656282812456) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 15705342156) (lf 14027448523) (lf 14027448523)) (node (lf 17249001695) (lf 7674611231267590848538) (lf 17249001695) (lf 17249001695))) (node (node (lf 14563942549) (lf 864793387331960843) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 15302230102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777865) (lf 7969687071156861091852) (lf 1777865) (lf 1777865)) (node (lf 3326235) (lf 792723699068698660) (lf 3326235) (lf 3326235))) (node (node (lf 10805829787) (lf 15301926998) (lf 10805829787) (lf 10805829787)) (node (lf 35738356162593) (lf 1117015860944044084) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 6051252713483388846100) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 909820588183830570) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 112160656121884) (lf 1044949469739221062) (lf 221195)) (node (lf 1035923583015338118) (lf 9150593952646429409308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 125357211172928) (lf 5973286981) (lf 5973286981)) (node (lf 1076488969238724782) (lf 8560081966206000955414) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 936845490254913676) (lf 15704883211) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040452263) (lf 126459138850856) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 136355146301526) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105537) (lf 8191264180520473935898) (lf 2105537) (lf 2105537))) (node (node (lf 102815008792731) (lf 1116994970222805003) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 112162400288820) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 7674593209172499939340) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260711) (lf 8560262117887677497380) (lf 3260711) (lf 3260711))) (node (node (lf 10625612834976808796176) (lf 1117012562409111563) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 900819986804178998) (lf 106115557105825) (lf 106115557105825)) (node (lf 127558718357668) (lf 7231871355800711905300) (lf 127558718357668) (lf 127558718357668)) (node (lf 3178841) (lf 7674728336952530599984) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3424615) (lf 936853188446388286) (lf 548883)) (node (lf 2885984291) (lf 1117019160754192486) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064244931) (lf 128658162761782) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 9076870068535266394278) (lf 909808493555925012) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7526974222789667537028) (lf 102263641554984) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204227498147) (lf 5771788328) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 128656282927176) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147495) (lf 7674755344256643710998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 15301959732) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3557187603) (lf 1116992774689718326) (lf 3557187603) (lf 3557187603)) (node (lf 14564237461) (lf 6051198665889813790732) (lf 14564237461) (lf 14564237461)) (node (lf 3293449) (lf 101165807747104) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 7674728317161321299980) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 1044936279760633894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597603) (lf 3375481) (lf 999913478834339920) (lf 1597603)) (node (lf 29139809902597) (lf 125354794975260) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907571875973) (lf 125358017298490) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 6272586621870053474326) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 15301148683) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 125356808290344) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362968211596) (lf 126457528238166) (lf 114362968211596) (lf 114362968211596)) (node (lf 206716307046488) (lf 6272640667264605274138) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10256777044239291965458) (lf 100061329932299) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 65424633159703) (lf 1008916279237279816) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 6124994649384040972300) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293461) (lf 6494001601647080685604) (lf 3293461) (lf 3293461))) (node (node (lf 846764701413179532) (lf 119860458774618) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575607) (lf 123151745466420) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 7231799298206673846292) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473729) (lf 8191291208715307974694) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 126452897726475) (lf 999906875724578884) (lf 13221666949)) (node (lf 56628540153895) (lf 125358017052700) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504854519879) (lf 1117018064396681274) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 129207784521898) (lf 6494001593950499291158) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 270353) (lf 13691617291) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 123158993305640) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 136355146989688) (lf 16040714443) (lf 16040714443)) (node (lf 17248805055) (lf 7453277323980437848090) (lf 17248805055) (lf 17248805055))) (node (node (lf 118757994446996) (lf 102260353220619) (lf 118757994446996) (lf 118757994446996)) (node (lf 135801968320663) (lf 1008926174841929818) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 828750301761896460) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 8191147092427720228900) (lf 3490077) (lf 3490077))) (node (node (lf 10671579287) (lf 126453166162006) (lf 10671579287) (lf 10671579287)) (node (lf 1441187619047604256) (lf 128658296324148) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 7010483405318030360596) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 882806693846089776) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1269899) (lf 981870486713761803) (lf 1044957166320730182) (lf 1269899)) (node (lf 26940786663461) (lf 9150620974244193681436) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047159881) (lf 1053962172457762880) (lf 7047159881) (lf 7047159881)) (node (lf 860209) (lf 101165136658454) (lf 860209) (lf 860209))) (node (node (lf 3422724115) (lf 100059182432267) (lf 3422724115) (lf 3422724115)) (node (lf 3288719401) (lf 100067101294644) (lf 3288719401) (lf 3288719401)) (node (lf 8265082710607389065360) (lf 9150593986731289870426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162371) (lf 828752502127362080) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 112163071459339) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559987) (lf 125356539822132) (lf 105016045559987) (lf 105016045559987)) (node (lf 999919527894007962) (lf 765688907164893196) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411))) (node (node (lf 10805829789) (lf 1035951066443415563) (lf 10805829789) (lf 10805829789)) (node (lf 7121298999747529801888) (lf 125358017265718) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 57731273252903) (lf 8191102047635353419796) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 909823886718713904) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3260783) (lf 936856486981271620) (lf 1138821)) (node (lf 11208532131) (lf 837755296490520604) (lf 11208532131) (lf 11208532131)) (node (lf 1459205866317692932) (lf 918839889582620730) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365720846502) (lf 1044916484390305812) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 105557411561483) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 126450682724392) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 1053962172994633800) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986798647) (lf 8191327228716233981974) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 15704612916) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 125356809224250) (lf 12282388627) (lf 12282388627)) (node (lf 14094467220) (lf 828743704692031500) (lf 14094467220) (lf 14094467220)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 981894678989979720) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 1008916274136809524) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 999876089399001100) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7969849215037097885734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3473785) (lf 1044957171689521246) (lf 172037)) (node (lf 125905692565637) (lf 1026920781068025884) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 1008908577555529786) (lf 15369543813) (lf 15369543813)) (node (lf 136355080093924) (lf 7969687076654419230742) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302663) (lf 15704612904) (lf 1302663) (lf 1302663)) (node (lf 846773498580123812) (lf 1008911876090232872) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6376005711) (lf 125358956970074) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 7453232287984164061210) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 819742003734659206) (lf 125356540485686) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091763) (lf 1117002670294368328) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987498056) (lf 7674521151578461880332) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3277079) (lf 7674593222366639472676) (lf 3277079) (lf 3277079))) (node (node (lf 4228128799) (lf 15302492299) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 136347495612468) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 8191029990041315360788) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178821) (lf 8560262118987189125158) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899282961) (lf 94568470110236) (lf 8560226106682844512324) (lf 4899282961)) (node (lf 10847144912192706764834) (lf 125354795253788) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 48933166964805) (lf 1026930679088742464) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927727) (lf 7969741119849947774998) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 119858310889483) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 119852807929896) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 128657490919510) (lf 5436465225) (lf 5436465225)) (node (lf 16040845503) (lf 936849887898239002) (lf 16040845503) (lf 16040845503))) (node (node (lf 118759605141652) (lf 1008908577555300363) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076626847213796245654) (lf 1117012565899018330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 7969714092754625363980) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 999900283352629284) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 1008926169741606923) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421857) (lf 8264979114614571089974) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 8191075026037589147668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342667) (lf 972878686393663536) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9887580933094851559428) (lf 1035913683047514123) (lf 8560262142076933308496) (lf 9887580933094851559428)) (node (lf 3288670245) (lf 102266124582952) (lf 3288670245) (lf 3288670245)) (node (lf 128107668906181) (lf 128658162843712) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 1044936278686892054) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 105562176487476) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 119858310889524) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229187940496) (lf 1053968771272458330) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 981890280943468608) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276715) (lf 112162668757044) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001951) (lf 7453277316283856453644) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 7453277330577507614758) (lf 3309867) (lf 3309867))) (node (node (lf 10805813393) (lf 1117015860944044043) (lf 10805813393) (lf 10805813393)) (node (lf 9445602264933327044768) (lf 1008906378532274230) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 108203214782563847118798918) (lf 792714902975676436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162463) (lf 1044931877553094704) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 8560226095687728234544) (lf 155653)) (node (lf 123708011454621) (lf 15705342091) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570617411) (lf 8265123229802647207990) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 101165002440724) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112710479126669) (lf 1116978478823964700) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994520702000933650442) (lf 123156845821992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127557846040777) (lf 1008918480139583560) (lf 127557846040777) (lf 127557846040777)) (node (lf 2023635) (lf 7969876227838769135638) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 5771788299) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 136350985551924) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 1117021365481701472) (lf 1728707) (lf 1728707)) (node (lf 3482023) (lf 765699902281170976) (lf 3482023) (lf 3482023))) (node (node (lf 1286173) (lf 125357210992651) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 900825483422728244) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913148743045081579550) (lf 909828289194442764) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 855785095410728998) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3457393) (lf 118759604551750) (lf 1335431)) (node (lf 12013854883) (lf 112161730035740) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 900822185827434554) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755017) (lf 8191291198819703324692) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647199) (lf 9060401192) (lf 647199) (lf 647199)) (node (lf 8633913991695749628042) (lf 125356539822120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 9150593976835685220424) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 6272613645666841002010) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 837769590141796363) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 1008911881190768704) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 7674512144379207122956) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 972865486348402720) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638229) (lf 125357748478024) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732417495893935505438) (lf 119860458373172) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401054597152) (lf 8560226075896518934540) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244351) (lf 909818389160575014) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 972881979022819390) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9150422815860589019164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 9150566947541339553850) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 7969714098252183502870) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695919) (lf 100067101990966) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 1008916274136809512) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 128657894506592) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 7010528444612839030810) (lf 2105533) (lf 2105533))) (node (node (lf 14563942551) (lf 128655075401782) (lf 14563942551) (lf 14563942551)) (node (lf 135802102669479) (lf 15705145516) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 7010456379322219577356) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 828759099465662500) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 136353133035531) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 125359358738484) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 7969687075554907602964) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 1044936280029069354) (lf 3211591) (lf 3211591)))) (node (node (node (lf 145140367032336) (lf 837755301926486044) (lf 1044946171204288582) (lf 145140367032336)) (node (lf 127005875298467) (lf 1053962170041843740) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 128656552230976) (lf 5973286983) (lf 5973286983)) (node (lf 16040943791) (lf 7674638250666331865110) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879587985) (lf 15302230027) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1035947767908483112) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 15705342038) (lf 123709085573325) (lf 123709085573325)) (node (lf 135255903944894) (lf 936833390257684506) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 85232590831888008332066826) (lf 128655343173643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1117019162968784998) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 6494001588452941152268) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 1044925280483328036) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 1035947770123173978) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744801) (lf 1026926280371077174) (lf 141300197744801) (lf 141300197744801)) (node (lf 127558718603460) (lf 7674584206371291693076) (lf 127558718603460) (lf 127558718603460)) (node (lf 3342673) (lf 7969849220534656024624) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 8781623053369664536624) (lf 286731)) (node (lf 8265006124671624773776) (lf 128658296324107) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 1026943872557383734) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 882786895523250196) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 9060122664) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 105557411659816) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1117004871196672072) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 972859988790263830) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 123154631229492) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 981884785868357686) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 5534689831825006821388) (lf 14564352197) (lf 14564352197)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 128655745875979) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 125357210992692) (lf 12953559227) (lf 12953559227)) (node (lf 14967070927) (lf 1071957875780075532) (lf 14967070927) (lf 14967070927)) (node (lf 3506485) (lf 936849888703545382) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597579) (lf 3424627) (lf 936859785516154954) (lf 1597579)) (node (lf 8338730055520019054755) (lf 864776894657495068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 9150485882748046737466) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 8560289130689348747284) (lf 7047028777) (lf 7047028777))) (node (node (lf 1187975) (lf 123151745089547) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 102260353220648) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362968260804) (lf 1117021363871088712) (lf 114362968260804) (lf 114362968260804)) (node (lf 1693419988264484952) (lf 7969714100451206758426) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1252030385236402194) (lf 900819990092513334) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1499191) (lf 112163609215048) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8781316788803793485836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 8560226086891635212320) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413228692) (lf 1117002667811340360) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691405471) (lf 15705145396) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490641) (lf 5903633724897170210836) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375425) (lf 1044926379994955814) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 8560262132181328658494) (lf 11074117765)) (node (lf 30239321546787) (lf 1026930676672823324) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027664488512367419458) (lf 9150593969139103825978) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 130857656139978) (lf 7674584207470803320854) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214731789) (lf 105564659515403) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 1117002666804314152) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 136354744336504) (lf 14966989007) (lf 14966989007)) (node (lf 17249001663) (lf 8191120065332397817882) (lf 17249001663) (lf 17249001663))) (node (node (lf 14564139157) (lf 900822189115768890) (lf 14564139157) (lf 14564139157)) (node (lf 105015642742935) (lf 126455380754518) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 6051252709085342334988) (lf 2040025) (lf 2040025)) (node (lf 3375389) (lf 7453277329477995986980) (lf 3375389) (lf 3375389))) (node (node (lf 10805829783) (lf 15301525515) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028272) (lf 126459138850868) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 6125039689778361270292) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 936842186350706730) (lf 3342663) (lf 3342663)))) (node (node (node (lf 352267) (lf 85770967367708) (lf 999917870841004102) (lf 352267)) (node (lf 1035927981061849222) (lf 1035953269090598940) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 128655746056256) (lf 7047028805) (lf 7047028805)) (node (lf 7449944113) (lf 8781442895090918227990) (lf 7449944113) (lf 7449944113))) (node (node (lf 1204243) (lf 136350985551883) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 15705341992) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1026943874973302874) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 8560199061995336056858) (lf 17249018081) (lf 17249018081))) (node (node (lf 120407194837147) (lf 900825487650652224) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 100061329932340) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 7969741114352389636108) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309863) (lf 8781695104366632828964) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884652048) (lf 1117012563684425818) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115288670369) (lf 1026930678417653814) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 747678906701889556) (lf 1892455) (lf 1892455)) (node (lf 3277145) (lf 7969876242132420296752) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548899) (lf 3457383) (lf 972881985465417790) (lf 548899)) (node (lf 2886000675) (lf 136355146301451) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1117018064128245814) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 936830091722801172) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7527046280383705464964) (lf 102258474024971) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167038635) (lf 119852807651368) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 1117002666804428872) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147479) (lf 7969930271034297679894) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022085866012676) (lf 126452897726516) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3959873587) (lf 112162669690938) (lf 3959873587) (lf 3959873587)) (node (lf 14497235140) (lf 6124985642184786214924) (lf 14497235140) (lf 14497235140)) (node (lf 3326217) (lf 936849888300892192) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 112163608911944) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559197) (lf 112163608395828) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 909804095509413900) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 1044949475108126800) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 128653329858588) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15369609413) (lf 128656552181818) (lf 15369609413) (lf 15369609413)) (node (lf 136904835915977) (lf 828747003898052630) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 15301959720) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 15705145430) (lf 1695823) (lf 1695823)) (node (lf 141303956300009) (lf 6494001596149522546714) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12282159251) (lf 981884783385329718) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 125357748748360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 6272568601973985820684) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 828753601907441700) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 123158993625184) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 15301525556) (lf 12953575599) (lf 12953575599)) (node (lf 123709622460577) (lf 675621312663830548) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506497) (lf 8560226090190170095654) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 85770966990876) (lf 1044942872669372484) (lf 13221798021)) (node (lf 56628540137507) (lf 128656551936028) (lf 56628540137507) (lf 56628540137507)) (node (lf 12027736550504854511682) (lf 1117021362931564602) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071985919098699946) (lf 828753600967917590) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 401425) (lf 13691617419) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 15302492200) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1008926169741606998) (lf 16040845519) (lf 16040845519)) (node (lf 16577847519) (lf 8560081968405024210970) (lf 16577847519) (lf 16577847519))) (node (node (lf 972878685320429716) (lf 102263910219834) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 7010591510958326464662) (lf 125358956707930) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 7010483400919983849484) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 8560081973902582349860) (lf 3522845) (lf 3522845))) (node (node (lf 12819095707) (lf 15704612950) (lf 12819095707) (lf 12819095707)) (node (lf 175926222913568) (lf 136355146301492) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 720657308937617428) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 101166881488944) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1400971) (lf 981870490002604060) (lf 8191327257303536304202) (lf 1400971)) (node (lf 2751782949) (lf 1117021360918298652) (lf 2751782949) (lf 2751782949)) (node (lf 99135754527527676485877828) (lf 9150566950839874437184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 663601) (lf 936849887629803542) (lf 663601) (lf 663601))) (node (node (lf 5570207763) (lf 102263641554996) (lf 5570207763) (lf 5570207763)) (node (lf 4362477615) (lf 109962706092084) (lf 4362477615) (lf 4362477615)) (node (lf 941365585509941392) (lf 1035953273251348570) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3187075) (lf 738678304516898848) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 105562176667712) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 128655074705460) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7010555472807673069606) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 128657893941344) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545776) (lf 128656552149046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029808365639) (lf 8560036929110215540756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 936845484885590064) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 972885284000301124) (lf 1204357)) (node (lf 11476967587) (lf 900805692213231644) (lf 11476967587) (lf 11476967587)) (node (lf 178125716103172) (lf 8043645209526441345082) (lf 178125716103172) (lf 178125716103172)) (node (lf 1908841) (lf 7674755343157132083220) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 109960223064104) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 15703900200) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 9150566955237920948296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986667575) (lf 8560262110191096102934) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 136348502523956) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 900825490133680192) (lf 12550824099) (lf 12550824099)) (node (lf 14497120404) (lf 7010429357724455305228) (lf 14497120404) (lf 14497120404)) (node (lf 3293453) (lf 882793492593016864) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 981894679258415176) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 125357747929140) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 1044912086343794700) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 882796791127900198) (lf 3440955) (lf 3440955)))) (node (node (node (lf 303109) (lf 3506553) (lf 882809985267433534) (lf 303109)) (node (lf 94569074278532) (lf 1053942378832248860) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412634141899923931268) (lf 125356808519738) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 6125039690877872898070) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 136348502523944) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 125357210992680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 1035947774753685594) (lf 7449747535) (lf 7449747535)) (node (lf 136904835801273) (lf 7969741122048971030554) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805764245) (lf 125356539822091) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 119860459044954) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977352) (lf 7969669056758351577100) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293463) (lf 7969741127546529169444) (lf 3293463) (lf 3293463))) (node (node (lf 6375612447) (lf 126457528238091) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 125358956036148) (lf 12819325111) (lf 12819325111)) (node (lf 1013431976446263456) (lf 6051225691885624573972) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195205) (lf 8781695105466144456742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 145138219352068) (lf 85770967089180) (lf 8191327254005001420868) (lf 145138219352068)) (node (lf 10847144912193109426215) (lf 128653330137116) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4899528773) (lf 9150485886046581620800) (lf 4899528773) (lf 4899528773)) (node (lf 1648378493358686254) (lf 8191102048734865047574) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5436219409) (lf 119858311290970) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 15301525544) (lf 11879702695) (lf 11879702695)) (node (lf 6510223433) (lf 125359358738518) (lf 6510223433) (lf 6510223433)) (node (lf 140753999085790) (lf 7453340374375221149722) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 125359359361120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 6272631652368769122316) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 1044936279626416164) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 1008926172627337306) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 1026922981836144694) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474425541) (lf 8560009907512451268628) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 999900284157935664) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9887580933094851559428) (lf 128653330538524) (lf 8781623070961850581072) (lf 9887580933094851559428)) (node (lf 7046766629) (lf 109962706092072) (lf 7046766629) (lf 7046766629)) (node (lf 128107668971721) (lf 1117018064799334464) (lf 128107668971721) (lf 128107668971721)) (node (lf 811059) (lf 855766397270605846) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 105557411659787) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 123156845822004) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1117021365079048282) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 747685503771656224) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 981890277923356683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 1008908577555300404) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 7674638245168773726220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 7674638259462424887334) (lf 3178801) (lf 3178801))) (node (node (lf 12953329821) (lf 126459139121254) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 125356540084278) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7453277320681902964756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 1071953475719970864) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 8781587024572645507120) (lf 286725)) (node (lf 12953329809) (lf 136354743771256) (lf 12953329809) (lf 12953329809)) (node (lf 6644359235) (lf 1026940574022451254) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 936849887495585812) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112711552868493) (lf 11543830568) (lf 112711552868493) (lf 112711552868493)) (node (lf 1342097980609806346) (lf 15302230056) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1663051) (lf 125358017413192) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 119855827861556) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 900819992575541302) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728659) (lf 1117019166726881382) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 828759099197227040) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 125357211607104) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 112163071459380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321435) (lf 936849886958714892) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 882806693175001126) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597575) (lf 3482023) (lf 122058139484230) (lf 1597575)) (node (lf 15235080355) (lf 981879287236476956) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 8043681238323460374586) (lf 15369543875) (lf 15369543875)) (node (lf 66527500754985) (lf 8560226080294565445652) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 5771689995) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 128655074705448) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082829) (lf 1035953272043389000) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023607) (lf 7010483408616565243930) (lf 2023607) (lf 2023607))) (node (node (lf 47830836371475) (lf 837769595577647158) (lf 47830836371475) (lf 47830836371475)) (node (lf 169328347856916) (lf 125357211877440) (lf 169328347856916) (lf 169328347856916)) (node (lf 47834326425623) (lf 7969660049559096819724) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 1044923081460072480) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 123158993305652) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179345) (lf 8781587004781436207116) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277119) (lf 936839987327451174) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 999903577189695550) (lf 2483200005)) (node (lf 125355869642884) (lf 8043645193033766928412) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630687899719) (lf 1026943872825819194) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 6125057705276382412822) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7600842271574581133446) (lf 102266124582923) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 125357747929128) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1117015866581385312) (lf 7449731143) (lf 7449731143)) (node (lf 2097340) (lf 765696603746287642) (lf 2097340) (lf 2097340))) (node (node (lf 14564139159) (lf 1116992772206690358) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841255) (lf 136353133461624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843417) (lf 693631313126834188) (lf 1843417) (lf 1843417)) (node (lf 3277083) (lf 7010555471708161441828) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 123154362794070) (lf 6375596055) (lf 6375596055)) (node (lf 7084410014100092207262) (lf 1035951066443415604) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913024035) (lf 8191048004439824875540) (lf 6913024035) (lf 6913024035)) (node (lf 3227975) (lf 882798990151155754) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 864776894657298443) (lf 972891874627551302) (lf 1138699)) (node (lf 127005875364007) (lf 9150566931048665137180) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 1117004870659801152) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 7969786155846221561878) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 15302230155) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1117012562409111592) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 136354743648342) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105593) (lf 972862187813519386) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897410068490) (lf 128655343837242) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 136355146727544) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 7969930278730879074340) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 1035947767908483083) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 1053947878135300150) (lf 106115557171377) (lf 106115557171377)) (node (lf 127558718603428) (lf 6494001592850987663380) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359063) (lf 8560145030894435418160) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 8781695110963702595632) (lf 548875)) (node (lf 1335331) (lf 1117019160485757030) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1053965470321606710) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 7674728321559367811092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552966797) (lf 100064618266664) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204361732267) (lf 109955995041832) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 125357748043848) (lf 129206509478091) (lf 129206509478091)) (node (lf 135255098540210) (lf 999881586957139990) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 29139004465171) (lf 15301926964) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 125356540788790) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 5682263784414951669772) (lf 14564352149) (lf 14564352149)) (node (lf 3227913) (lf 8560081971703559094304) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635348) (lf 128655746490432) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 1035933474257109044) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 855760899712466956) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3506547) (lf 1044946176573243466) (lf 1335443)) (node (lf 1351717) (lf 112160655441948) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 981896881435787322) (lf 15369576645) (lf 15369576645)) (node (lf 66527500509225) (lf 5903651740395191353366) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302673) (lf 123154631229480) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 981886979388424232) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968260748) (lf 123158993305686) (lf 114362968260748) (lf 114362968260748)) (node (lf 206716307161192) (lf 6125057707475405668378) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1252047977422446610) (lf 112162400952374) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 30239992635415) (lf 109962706206792) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 5682272791614206427148) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227925) (lf 8560262115688654241824) (lf 3227925) (lf 3227925))) (node (node (lf 846764701413228684) (lf 1117002668079775816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953575611) (lf 136353133035572) (lf 12953575611) (lf 12953575611)) (node (lf 123710025113761) (lf 6124994653782087483412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 7674755353052736733222) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 9060401163) (lf 936856480001867844) (lf 13221601413)) (node (lf 30239724216359) (lf 9150485866255372320796) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106405347394) (lf 1035953271103864890) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130857656139946) (lf 7969732112650693017622) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 3288473613) (lf 109962706608200) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 13690912808) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 128658297159782) (lf 16040730831) (lf 16040730831)) (node (lf 17248936159) (lf 8781415875692177211418) (lf 17248936159) (lf 17248936159))) (node (node (lf 14564139169) (lf 112162668757003) (lf 14564139169) (lf 14564139169)) (node (lf 135802505322663) (lf 15704883286) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930377) (lf 6125039685380314759180) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391773) (lf 7674638258362913259556) (lf 3391773) (lf 3391773))) (node (node (lf 12819112095) (lf 126452897726550) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028256) (lf 15705342004) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 6272613642368306118676) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 972870983906541610) (lf 3408201) (lf 3408201)))) (node (node (node (lf 614411) (lf 85767678558219) (lf 1044953867785797702) (lf 614411)) (node (lf 1035927981531652230) (lf 128658162548764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5973352521) (lf 8265123235300205346880) (lf 5973352521) (lf 5973352521)) (node (lf 7449747505) (lf 855785094336987158) (lf 7449747505) (lf 7449747505))) (node (node (lf 1543675923) (lf 136350985707640) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 136354743648296) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 8486511200076538052698) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 6125057710773940551712) (lf 17249018049) (lf 17249018049))) (node (node (lf 102814874558611) (lf 900825483422728203) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629402) (lf 981884780365135924) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 8560036924712169029644) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 125359359058016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695665) (lf 1053952276181876790) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616135) (lf 7674593213570546450452) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342681) (lf 8191237171017337569328) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506535) (lf 1044939579503476798) (lf 9518817198302440800260)) (node (lf 3422871587) (lf 136355146457208) (lf 3422871587) (lf 3422871587)) (node (lf 1459205866317692932) (lf 1053968768856539190) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108013067185963174) (lf 972858889278636052) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 7527046286980976582794) (lf 102263909990440) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361715875) (lf 123151745187880) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314800843) (lf 8265123239698251857992) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 8191291199919214952470) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 126450682724363) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 981886984891613242) (lf 12550856883) (lf 12550856883)) (node (lf 14497235092) (lf 6272559594774731063308) (lf 14497235092) (lf 14497235092)) (node (lf 3178765) (lf 1044936279357980704) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 109960223178824) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 109956934729780) (lf 12684992669) (lf 12684992669)) (node (lf 53332690018337) (lf 936825693676290060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 855775193363628070) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3424633) (lf 999917876880851032) (lf 1089541)) (node (lf 1315073083908046852) (lf 1116978477548339228) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13758931077) (lf 1117004870257147962) (lf 13758931077) (lf 13758931077)) (node (lf 136904835899593) (lf 693636810684973078) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 126452897726504) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 112163071459368) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 136353133035606) (lf 5436465227) (lf 5436465227)) (node (lf 136905775456441) (lf 828753601236353050) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282224791) (lf 981884780365135883) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 1035937877001551944) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 675616914617319436) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 747687702794911780) (lf 3211543) (lf 3211543))) (node (node (lf 2214846491) (lf 15302492295) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 126450683002932) (lf 12953575583) (lf 12953575583)) (node (lf 141302345441441) (lf 7674521155976508391444) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 8781587019075087368230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 94568470077468) (lf 1071964470836248644) (lf 1237127)) (node (lf 10846928735012546469922) (lf 1117004868243882012) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1646665) (lf 918844288031850560) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 747680006213517334) (lf 1957999) (lf 1957999))) (node (node (lf 663569) (lf 11543429131) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 15705145384) (lf 7449468967) (lf 7449468967)) (node (lf 1071978771065200842) (lf 125358956036182) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577847487) (lf 101165405093914) (lf 16577847487) (lf 16577847487))) (node (node (lf 118759605059732) (lf 981886982408585274) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076653869361651925158) (lf 1035947772606201946) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 720652910891106316) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 101166076182564) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 136348502523990) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 918836590779252790) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 7674566191972782178324) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 909828291610361904) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1663115) (lf 1008892087498440732) (lf 8560262138778398425162) (lf 1663115)) (node (lf 3288670247) (lf 11543150632) (lf 3288670247) (lf 3288670247)) (node (lf 119311039013061) (lf 1026943873228472384) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047094321) (lf 972878684648833046) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812127763) (lf 102258474123275) (lf 1812127763) (lf 1812127763)) (node (lf 4362477609) (lf 13691617332) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322190992) (lf 128658163056730) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195139) (lf 7674584212968361459744) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 105558888153099) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 1116992771199516724) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034775) (lf 828759097855049740) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7231916401692590342182) (lf 3244331) (lf 3244331))) (node (node (lf 12953329823) (lf 128657893621771) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933595545760) (lf 1117004869988712502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 56631493189671) (lf 7453250299084138692628) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 972874282441424944) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 999906881764573252) (lf 1335429)) (node (lf 12013838499) (lf 112160655343644) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 8265006138411358617658) (lf 13490495683) (lf 13490495683)) (node (lf 8121032807) (lf 8191264177221939052564) (lf 8121032807) (lf 8121032807))) (node (node (lf 253963) (lf 109960491499560) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 900819985864507432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 1026943873765343304) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2040055) (lf 8560289131788860375062) (lf 2040055) (lf 2040055))) (node (node (lf 1286293) (lf 136347495333899) (lf 1286293) (lf 1286293)) (node (lf 12550824083) (lf 112163072344128) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587207) (lf 7231790286609372577804) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 7674728328156437577760) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186389) (lf 1008916276754251848) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211759) (lf 128656282812468) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 7969903243938975268876) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506491) (lf 7674728331454972461094) (lf 3506491) (lf 3506491)))) (node (node (node (lf 565253) (lf 3539321) (lf 7969876249829001691198) (lf 565253)) (node (lf 125355869642914) (lf 918836589034422300) (lf 125355869642914) (lf 125355869642914)) (node (lf 47833655337027) (lf 128655343403066) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117020816129425608) (lf 828750302432985110) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695879) (lf 11543150603) (lf 1695879) (lf 1695879)) (node (lf 846773498580123788) (lf 1116998268757737512) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5302214727) (lf 128657491853402) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315186392) (lf 8191102050933888303130) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12416376981) (lf 125356540518454) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 123158993928288) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248486510664) (lf 6051225687487578062860) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326231) (lf 8560036937906308562980) (lf 3326231) (lf 3326231))) (node (node (lf 2080595991) (lf 15705145355) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 1035947767908483124) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564909216) (lf 6125012668180596998164) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227973) (lf 792726997603581994) (lf 3227973) (lf 3227973)))) (node (node (node (lf 145140366835716) (lf 85765396856843) (lf 8560262135479863541828) (lf 145140366835716)) (node (lf 10847144912193109418018) (lf 1116978477548617756) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852103) (lf 112163071639616) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943847) (lf 7231916392896497319958) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805715085) (lf 123156846141536) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 136347495612456) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 1035951066443415638) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753999085758) (lf 882790194058133530) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 50031738724379) (lf 125356808290315) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 126459139424358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 738667309400621068) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 882795691616272420) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140627843104918) (lf 125358956404826) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 1053944579600367670) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425509) (lf 6125057704176870785044) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211601) (lf 1044936280431722544) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1206973497100812292) (lf 128653329661963) (lf 8560289163674697580624) (lf 1206973497100812292)) (node (lf 7046832169) (lf 13691617320) (lf 7046832169) (lf 7046832169)) (node (lf 1044953874766045380) (lf 1117021363334217792) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 679987) (lf 7674701301061115166742) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 109960223064116) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 15302230068) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1035953273654001760) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 7674593220167616217120) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1008911878707740736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 125356808290356) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 8560081960708442816524) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 7969786164642314584102) (lf 3244337) (lf 3244337))) (node (node (lf 15100813469) (lf 126459138850827) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 1035927976699150390) (lf 4765294659) (lf 4765294659)) (node (lf 108203214755541699262988326) (lf 7674638249566820237332) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277151) (lf 7674755358550294872112) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 8191327243009885143088) (lf 548869)) (node (lf 15100813457) (lf 136354743648267) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 1053962171786674230) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 855765297758978068) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 11543052299) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 15704883240) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 1035940077903855688) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 909809593067552790) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 119852807651339) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 112162401255478) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698569923) (lf 136355147186296) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 792721500045443104) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 1035933476472012864) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 981890277923356724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321423) (lf 972878683977744396) (lf 15101321423) (lf 15101321423)) (node (lf 3424565) (lf 101166210400294) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3359091) (lf 127555697705030) (lf 1204363)) (node (lf 12013887651) (lf 125355869569052) (lf 12013887651) (lf 12013887651)) (node (lf 13758963909) (lf 8265042167208377647162) (lf 13758963909) (lf 13758963909)) (node (lf 8121032777) (lf 8191327227616722354196) (lf 8121032777) (lf 8121032777))) (node (node (lf 9961593105864873607178) (lf 119855827861544) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 103915728511147) (lf 864793387331960872) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 128658162909256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 720660607472500762) (lf 16577781943) (lf 16577781943))) (node (node (lf 47832446984211) (lf 864791193073483830) (lf 47832446984211) (lf 47832446984211)) (node (lf 1387137825643986964) (lf 1035933478955040832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8191020978444014092300) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 7674755349754201849888) (lf 3326223) (lf 3326223))) (node (node (lf 103914386137229) (lf 1035937872303685643) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732412989545260630046) (lf 15302492212) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 141302345490649) (lf 8191327223218675843084) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309887) (lf 972868784883286054) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 1044939574134489150) (lf 4630683653)) (node (lf 1368103) (lf 1026926278626246684) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 8486511182484352008250) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 6493992586751244533782) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 102266125246522) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 1035937872303685672) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 126459139686502) (lf 7449862223) (lf 7449862223)) (node (lf 17249001711) (lf 7453250302382673575962) (lf 17249001711) (lf 17249001711))) (node (node (lf 12416458901) (lf 864793392096739386) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841239) (lf 119858310889558) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 7453178237092054122508) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 7231916400593078714404) (lf 3293467) (lf 3293467))) (node (node (lf 6375858207) (lf 123151745466379) (lf 6375858207) (lf 6375858207)) (node (lf 1581121) (lf 128657893621812) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 8559982885914686996500) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 7969876238833885413418) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 900805696441352220) (lf 999913472794427462) (lf 106507)) (node (lf 819750800901554310) (lf 1026943870812553244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416069) (lf 981890277923536960) (lf 5436416069) (lf 5436416069)) (node (lf 16040911023) (lf 8191147084731138834454) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 126455380754443) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 125359358738472) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 1117019159478976598) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105569) (lf 7969903251635556663322) (lf 2105569) (lf 2105569))) (node (node (lf 87421711769747) (lf 1116994971229945914) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 864791188308672564) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 747674508655378444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 8191327236412815376420) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293649) (lf 1117012563415990362) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 918844287360761910) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909249589412) (lf 828753600833699860) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490135) (lf 882802288686039088) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 104465953243198) (lf 286739)) (node (lf 2617548835) (lf 1117019159478976523) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1035953270835429430) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365787996386) (lf 8191237155624174780436) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 6346382602072256233604) (lf 100059182333963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 13690634280) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1035937872303800392) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 1044917583901933590) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 15301246987) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 128655075672118) (lf 3959857203) (lf 3959857203)) (node (lf 14161584277) (lf 5903624713299868942348) (lf 14161584277) (lf 14161584277)) (node (lf 3260681) (lf 882806692772347936) (lf 3260681) (lf 3260681))) (node (node (lf 1279039888305635340) (lf 1116998269764829248) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107357) (lf 128655745876020) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 7674701295563557027852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3252619) (lf 972891881070067792) (lf 1597587)) (node (lf 29139809902627) (lf 981870486713958428) (lf 29139809902627) (lf 29139809902627)) (node (lf 13490495621) (lf 1008918479200059450) (lf 13490495621) (lf 13490495621)) (node (lf 136904835916005) (lf 6051225692985136201750) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 15301926952) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 1008908577555300392) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713499443340) (lf 15302492246) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161176) (lf 7453223280784909303834) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1252047979033116695) (lf 100064618528822) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638307581975) (lf 981894681473007688) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 5903633720499123699724) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 8560289137286418513952) (lf 3277077) (lf 3277077))) (node (node (lf 846763051944411276) (lf 13691314262) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372703) (lf 119852807929908) (lf 106115691372703) (lf 106115691372703)) (node (lf 141302345490593) (lf 6493929535256949604372) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 7969930279830390702118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 972885277557702724) (lf 11074183301)) (node (lf 56628003282983) (lf 1008918477186793500) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504451858498) (lf 128658162794554) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130857655943338) (lf 8191093041535610290198) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5435957261) (lf 109962706092043) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 119860458373160) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1117019165116268646) (lf 14966972619) (lf 14966972619)) (node (lf 17248936127) (lf 792718201510559770) (lf 17248936127) (lf 17248936127))) (node (node (lf 101165808402580) (lf 102263641784378) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505322647) (lf 136350985551958) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 6272613637970259607564) (lf 15101272265) (lf 15101272265)) (node (lf 3440925) (lf 7969786163542802956324) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 126450683002891) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 136354743648308) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 828750302298767380) (lf 15772475619) (lf 15772475619)) (node (lf 3424585) (lf 8560262121186212380714) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155211) (lf 981870489734168604) (lf 1071975465952673862) (lf 1155211)) (node (lf 8486322024707295297670) (lf 1117018062383415324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047094345) (lf 1026940574693539904) (lf 7047094345) (lf 7047094345)) (node (lf 860241) (lf 882806692101259286) (lf 860241) (lf 860241))) (node (node (lf 1812111379) (lf 100064618266676) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 136355146301480) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229322191048) (lf 1053965472737525850) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17248821441) (lf 6493992592248802672672) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407060603027) (lf 112163072041024) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 1008906378532012084) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410617757850) (lf 828755799320117260) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457321) (lf 7674611237864660615206) (lf 3457321) (lf 3457321))) (node (node (lf 10625756967207516225552) (lf 1035951068658057312) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197630113) (lf 981896881167351862) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 7969741118750436147220) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 8781532981377116962864) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 107764488126532) (lf 1106053)) (node (lf 6644097059) (lf 85765396955164) (lf 6644097059) (lf 6644097059)) (node (lf 1459205866317692932) (lf 1117021362663129142) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365787996326) (lf 999880487445512212) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 253969) (lf 105562176487464) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 15301247016) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 1026940575230410824) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 8560226081394077073430) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220755) (lf 15704580148) (lf 1220755) (lf 1220755)) (node (lf 12282388643) (lf 1008908582655885370) (lf 12282388643) (lf 12282388643)) (node (lf 118761350267028) (lf 6493920523659648335884) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195149) (lf 855771894828744736) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 109960491614280) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044787617948) (lf 981894675969933364) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332689952801) (lf 972854491232124940) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 7674701309857208188966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106501) (lf 3449251) (lf 1044953873154637912) (lf 106501)) (node (lf 125905692565667) (lf 8043600157037493141532) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 981886979388653626) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 7674539171474529533974) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 15704580136) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 105558888153128) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1008926176989413466) (lf 5436465223) (lf 5436465223)) (node (lf 141303956185305) (lf 747682205236772890) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 100615985488019) (lf 1008906381149601846) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512780695877238806) (lf 128656283631688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 7453160222693544607756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 7453232293481722200100) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 15302492171) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 15704178740) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345375905) (lf 7969669061156398088212) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 8191327237512327004198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 94568469200907) (lf 7969930296323065118788) (lf 1368199)) (node (lf 10847144907794660253730) (lf 981870486714236956) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 44535120453701) (lf 900825484362317888) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 7674593214670058078230) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 11543863382) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 136353133035560) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1035947767908483158) (lf 1712209) (lf 1712209)) (node (lf 16577716415) (lf 909828290133966874) (lf 16577716415) (lf 16577716415))) (node (node (lf 118759605141654) (lf 981886979388424203) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076653869361651925142) (lf 128657491591258) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 936849888569327652) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 136347495612427) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421873) (lf 8043618185729653817398) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 7969714097152671875092) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 936849889374634032) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155085) (lf 1008892084880637963) (lf 8191327260602071187536) (lf 1155085)) (node (lf 7046766631) (lf 100067101294632) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035269) (lf 1035953271506518080) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385142991847472) (lf 999900282413105174) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10134659219) (lf 102263909990452) (lf 10134659219) (lf 10134659219)) (node (lf 3288670225) (lf 11543429172) (lf 3288670225) (lf 3288670225)) (node (lf 1008921229322158224) (lf 1117018066544164954) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 6494001599448057430048) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 105562445103168) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 900822184887795764) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 792710504929165324) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 792724798580326438) (lf 3260715) (lf 3260715))) (node (node (lf 15100813471) (lf 1117015861950873696) (lf 15100813471) (lf 15100813471)) (node (lf 9445602264933595480224) (lf 981884780365398070) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 7231916391796985692180) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 999895880608301104) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1044942878038360132) (lf 1597573)) (node (lf 15235063971) (lf 981870486713860124) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 1026926280639512634) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274569) (lf 8560199058696801173524) (lf 7047274569) (lf 7047274569))) (node (node (lf 385035) (lf 13691314216) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 981884780365135912) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 8486511190180933402696) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130791) (lf 6051252716781923729434) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220741) (lf 136348770959412) (lf 1220741) (lf 1220741)) (node (lf 837769598262853778) (lf 105564659695680) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775721031) (lf 666609715362562060) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7969876233336327274528) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 1008916277022687304) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 1117002666804314164) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457250336) (lf 8191264172823892541452) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 7969876236634862157862) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 909831583300108350) (lf 1409392645)) (node (lf 1026915284114751620) (lf 8043618171436002656284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 1026940574290886714) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093896) (lf 720658408449245206) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 11543863348) (lf 1433759) (lf 1433759)) (node (lf 846771849111306380) (lf 112163608395816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6375989323) (lf 1117012568046501978) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315186360) (lf 6494019610548032061466) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14563860629) (lf 1035927976698888203) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091735) (lf 15302492332) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248956297288) (lf 6125012663782550487052) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 8781397866791225835556) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 15705145483) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 128657490919476) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564843680) (lf 6272586620770541846548) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3342661) (lf 8560081977201117233194) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989886728896516) (lf 819740903148535836) (lf 8781623064364780814404) (lf 1188989886728896516)) (node (lf 100617059360931) (lf 1026940572277620764) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874311) (lf 981896881838440512) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407411994831) (lf 792716002487304214) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 123156845821963) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1008926169741606952) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 128657893621846) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753998954686) (lf 7969876230037792391194) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 50031738740763) (lf 1035930177937129530) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 15705342124) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 7674584201973245181964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 936838887815823396) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 125358956036107) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 7379562420672666271798) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909316706469) (lf 6493992585651732906004) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 1071957878195994672) (lf 3244369) (lf 3244369)))) (node (node (node (lf 86321394720901) (lf 1116978478555529244) (lf 8560289168072744091736) (lf 86321394720901)) (node (lf 10920940892388331929636) (lf 11543429160) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 118761216090308) (lf 112163608510536) (lf 118761216090308) (lf 118761216090308)) (node (lf 1666396739890462770) (lf 882787995034877974) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 13691314228) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 126455380754484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 128658163105888) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 7969741125347505913888) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1008911876090232843) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 128655343173684) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 855785093665898508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260721) (lf 8191147093527231856678) (lf 3260721) (lf 3260721))) (node (node (lf 106113677893777) (lf 15705342087) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033730115) (lf 128655074967606) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118569510) (lf 7969786154746709934100) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10403c520781da04aa902c2bf2407037c183520186be0c1a8ffc07103aa47ea8b9c1cb01890a1e8b98286a13701cc84d47238e46029a8fec54f0b8147ee07391f98996031237fc6ff00f9471616f83068e5f206c3974721814e1c844178737238a04aa8fbc3c903d147d6035916aa3e71f0438446fd80da1bf48e851f18e821f0a8f7c40109111d8e3b180a6a2470b3489151ed81ce452a8f5c7c30fab21043ea514b80e60b64062449d80ea12723e2c0a7229604b238ec0a70e3a1c8441f882f0e121f148f4c05d23cf001c22551e581be478a250c0750941478e02b82db0189478623384dea3b706fc03491daa3bf02c40618302a3bb0cbc3b551db81ea4766197916aa3af00dc03e51d581620c1a8e9c70d0ee9470606984bd2381474625a8401239f118422651cd814e1c848e5c70d00bd47262d984f68e4f1c9c05351c7815a02fc18151c58656099a8e1c70d0fbd470613e84650df146fe21185e6a37b1c740535125a24a095a414c843105219fa8ddc2730076016a3bec70d0ef946e60688275058e1daa8dbc03d08d601728dac1b3015a02fc1d2912f878e0c1a3b5d1550ffe1dac12a800f000a44ba8aac7110e7645523b1c76304b51e9640d87a4a263029c89881eea26b005405391350de91de63ff87788f7b20bc3de51b384360af23e5c7a90f9546c61ed83068dff1bfc05351af80960ab48d6c21b047545e638f80a6821f00e4068818500ba45e408751aba3120f4a8d4c0df05fd469e8b681e8a34b086489d51a3819201e402e91a18e1a1c628cfc0f502550a0e1b48282a33b13f42ba855a9047015c411519b817e46428ccc06b0505465e13f876f1071465607183eb23191e664218798a32703440db81e9025645343ac5191815a0c1a8c3c0df230d463e07183068e371de43ff871aa31b0b6c183516380de037c1599162a31708242e05189906a1eba8c3c2b30605461616d8266a30710cc2f3476f904a1dba890c0a722420172411c2db1045460627c859c8fe3210c3f8517f8c5e179287fc2f507951e5e87f8796906b20dc41a47258e4a029a864c30f06491dc63b890c905f145f61e587078e0e1e5a8bdc30f0645450e06e9142a2f31cac420870aa2ef1334062511f815a02cc88f5169861e45a28bac28522e7029c89a8772a2e320fc3b8516f842617dc12e4767905e1d9a8b6c7590e1b20bc386516584ea45928b5c0a7229604c28b4c32321ee0db28b3c8450f2d459601c805a8e2f210438b51638096023a8afc06b042645641428765229321043b94763a2921d9a37fc71d107e1c5237ec7cb014e1bfc39346f38ec61dac37986fd0e121f248af51618e42029a37cc0a70e3a1c8437986f90e121f148afd14500bd457641787c4a2b71dac3ff87c8a2b3084c12b51578802149c229515580b6000c095515380ea454626480c4a29f452c0535147a28e029a8a6c82f0e6d452e39b9149905e1c828a3c723217a04aa3c0c6fd0f014516003844ca28701bc0d0911e8e6720fc399423184622bf28a0c03b01a244fe02d913d814e44868908708a2770b9c02b833d04cd1d1640d8744a25744ac3b15139837a04aa89bc83f0ec51d0642087408f8320fc3e0513590821c7a899c75503d544c6890875482fb01c40be47398e72206c3b4512f8256016c896c733225720fc384512990821caa122c073048942de03a90b6a24f1bf43b551258ed6029c37e8724848b0b8c14f423d847a0074122418180e20602891c21304a9060607f81808ef70be4053877b224320fc38e511f8092023a88ec05705ce208e10c82668e071c0c411511b803e00c411d5119885a144a88bc07103011e5629b84db0c4e435a382c7050f2943de87b8796a22b088c112868ca227151c31986bca22305740c6510f82160542875d0eb0f2d4436419878590861e12885c5012213109c2894701906a1c043d783caa20f0bb41e551058d2e111429451038a021452880c7b307991eae85c80328e0f1c1c3d550ff8e0e1eac1e650fd8f561e3e422878ea1f707941e650f983f204740d547878f0e0f3438087aea1ef21143c150f5861a094419945fd84a21114199867b0bf91fbe3f788450e9543ce34e86dca1e31fd4405879ca1df21143f750ed8fde43ae4228830905719fc3f9883710551f9642287e4a1d30e0c1c2831b053917662ec868ca1cf1d3c872c8370f0d1766016802f0bb1438e11482e505394386171829aa1bf0b8414e50dd886612aa86dc5430dd61af286cc4930955435e35590d58b3613e641a8837100d13be27780b109f1434e37286bea1a3087410d8386a19f0e0c1c3807304360b8c14e50cd84360aac14d50cb875a0e0a663cccb0c3a331a864c83f0ef5431e1c68386a18b02b4058858e8f4320fc3d050c38dd243061c886c4a17f1f1c85ec81b0e7142ee05b80bd006542e610e821f0d1942de26784a0a16b134c06250b3899642c60e7858e8ff320fc3fc50af815602e410550ad8d3a1b02855c5ad2153132c27b50a781c642961f58306a14716dc36245ab8b561b12850c075080e128c2648498a13f0e54362509d87261b1284dc2e5053d4266110829a89cb139427680c4a12f1bac1b085510d814256083817aa1271a5435750918a061414019508f86260e6c1b5508d84420b84137508b8aea422627e8558a10f094413f508589b63312841c44508e5) (ReplayFast.packedGroup 6 0x166a979c5010ad14bc6280856aa5bf1a0c2b452d7a5be1fdc3cf88e70d8a01a4035838d25ad4bbe34992ed8d5e4bae8c483cc83e708040f980c4a5d3047428a52e5871a1b1296fd2e513ca4b7c4f8858525cf14042b489bb0926282a972c06900da157c27e89cea5c70e641e652dfa5c6258496f887900d201ac47390c3122a262418792d106de459c3a552e38d8a0e3447352e18526193296fc6c5072a239a96ec36f12c14b6e1c586c4a5b30a4c1c052d792c2245496ac30f06dd4b4e10d829ca5a301a403392cf83ca063a966d19d0fe620d435752cb8f92457489392c9a2c2002c12b52c780da130440552c580de037406252c3803608ea960c04d01214afe1b483a6a57b1274250840709614aee0278240a4d703949354d7b81aa03240698d7aa573100423292b7889a4ad68f9805ea3f3073c07291f8a567149c41b90bf02614ac60c5807a87430b241e483a0a55f00f4069827d08d6017a956c5cf0c954aae16483c90e4a0fe41d052a9807a116c22692a7a3e60172952d2a31fea11a47f352a388b6118c7f552a180e2161c2c280c5004205ea94fc1d101fe05e294ec56321294a6e2a785baa39f070c197812a822709d48e782cd042600e485980ed0e121c2c89b91712252448c8cc832f22d2044a94cc0f9039206540bc529782f205f40838568a37311ec8dc529581ce0c0a8cfc5d7233d4a4e2aa858e905317d441452918a0215ba947c6a50db50a1e03582cf06d20a1a946d12b04ad4a2e197871f0e7209521f7c2dd07b64a121f0c3e107d30fbc1f486c487c3069485183070612030c04684f487af0f5c1f086c4a5130e5415f5287841e46ec8958254a50b039c18352838972202a940c05503ae031293fc5e10c8149f61f286c4a4f700dc233805d24f3468403d5277a1fa0f2a93ac6610db549ce2e485e2a4e30b7c17f526f85be0c0a8b9c05522e549b616e918ea4d716b4105526987be0c1a933c1db0789499616e81db23f542d60ed90b48ebf0844142875f0469498e2e78650a4c3166426f525f87fa112a92ec0f70271484e0eb80552425496e0f5807b0e2e1d5a92cc0130895495e1a783470d1942d617590b4a4ab17243285253a386137a38dc03701921c6a928c30f06d5493e19583c4a49b00dc02d524b83120442924c3230f0a1eb41e552478b3207aa922d0b90481490e096873904b9005685e801486b703741ad5241856e1b1291fc6bb0bd618fa91ec0310875479e40587270e121f2c8f3805ea4771eec20b52398a4e04c2899c80b226548de2d284f6a3df47bc0f5523583b6163a913d227078948ce011823aa463084c89b917104aa4664195922f86ce0f12916d0b9048548ae0c18110a45342cc395c0390e55489e17586daa44b0ff4226522381860f12910c7db09bd47be8f787588cff1f9c33f51c1a3821c6290fc70d00c548762f0823ca43703842548092a4331de414252078e56016a38dc07b0e360a123b8c06b04221dc28f7c72d0221102e20584090d1947860e0880aa3b7016c8969138a15b1b9485651d78f1e1e0a8e7c0d3058a00ec10882850eea4706386805a8ebf1d7c3ba51bd81ca13c28dcc6bb0c7d0d6e85184f686a70d4c342835aa347456c226515f8e1a1e8a390c0570e41029e0e280a68ee30b143b846ff80ce1bfa8abc06d23811bf625e86fca28306dc8a0428380d60a0a422c0d523c1210e03691ee9083131c2c1483f85a6476a41bc4bf22ad043e077810e905f019c8d1482d836e481a413c1b7025920960db91b8903b12dc8e7481b80ce475a40bc2cd22bd204e027823a82c301a40b0407d80ce01f2142c06b0509058e034816282cb01a40b2448780da121a03dc06700f512260368488902320dc40847cf906e1f3a3c9c8370f251d36421874c8def20bc37b475f905e1d7a396c82f0e59202e41f91bc8de320fc37847d3907e205a3dbc83f0fa51ed63db87b48f3f1edc3cf478d8f6e1e323a9c7b70ea5202640588088feb202c3fa47e790161f9a3a8c80b0ea1203e41288128fa320943e846fb908a1bea400c845101d1ea63d488008fdb1ea43f647e38f521f8a3dfc7a90f7d1ffe3ff881c8ec31ffc3b047fd90361ff23f5c81b0fd51d6e40d875a8deb210437a47bb90821eea3aec8410eb919fe416867e8df7209c33f40158df6005237bc6f700291bd637a80148de31bc400a520f81a2483a90bc369037e0b3c1d0513981ea44e2906c1b52419461602b9184a2271a7c88950e380e6438a86fc07321bd438603990e0a19b01cc86650ab81ca42aa24cc0750931024e037809284cf015c133449b80ea126a24fc075093d09be02b826e84d7015c135426980ae09a2136c05704d90a8e03982a2853701cc14d429d80e60a7214fc073053d42660399098854301cc150413980aa04e2048c06f0121023e037808e812b01bc04a509580e242520bdc07102f505e6038817882ff01c40bf508d80ae423290ac6e70d89484e17591768ee31dc4142472b8e1621043958110a423172c208520fa34e016a906c06901de06140b0519f8baa00ca8b2c4a909e542ce06991648ee70b2406b83c905f11cde37790c08e3f06fc197919e8af716b485940a78eea1dcc41788410e6e1c7c096857b014d482e1c68384a413039427947a7a2aa0fe63ff87a687e30fe436183f08fb31ea43ec473f907e1cfa03cc067019a)) (q (ReplayFast.packedGroup 6 0x452417b9178a72b10e402785e6a713067497b538589a2190c207849aa6ff056c1b652fb87164bea9bec055041205429bdc05704d200a406247ef8fde063a9bbc6a30db54b5e28d850308754a362a39108a4c71a941d8937a9d67172492a92d70c953ab624984ae91ef171c47b4e338b920a343264431872a023415e441f883e10c40194e2f8a8a440a716c07500e6498a6e6cf8508b63e1a35fc6ed0d7d254e0858326924b10b424048eda51a017a463c5730b3d080e10188c687cf1f94295420387ce080c47648f78c62178a470c6690db5236e03a80710ad9080e34e86ed0406152c36048d38052099a461c4e70b8122fe2c786e087cf080c05a806f005201c49c388db04ce22241f388c306261a549be807102ba38cc75a832f1b992166419878521910f9e9c4885884074df410188f711860c4c05a8019005201c413388891a9e4e1442c88d307aa0f9c11d88bf124a042c19293870f06236c8b3815d06da38bc9bb82791d65234e469895311c1234e05b80a900ea01bc2c888d3095e12b421384f69b830c946d4c78d107a1aba6a7c3ed24f934be037801900e600a412082be91ef23dc1f690c0924b353c6e083691c5923de1c8806f00e60af2431c5410a25080e46388f726fa0d8c9bf89250406218c1c88695016a01bc039802900e2099c44a8629271620e43b78ead045a0af417683db07d609fc6e08e2d065e36a40c281891a5d3ab61c88eac91ef0d8c9bf8925118e0e4447b895b12a71bbc36248f78216254c419878511ee4e0e18683248407080c9c1895b045a4e5408588f7061a0c9c3c6883d12a54e561c8939380de01c40d7539180de01c408e81ae84070e4c03780710405254e849853312a54e3e6e481871a21350e31488b29a5b34b469f832f1a8538b603780711c5a37026e6cdcd06d94e3637486c49b9b1e6c41a938a9b7f01d403885850ad9353e0398dbf1a9e061c0c48dcc9a9f36fc03780731a2a06146a7538b8c521ab2101c20303594e260fd811d035136a66d48d0b030e36aa9c3c07500e24a429c2c39300de01c40fd81aca7070e4c037807300e20aec1f581aca7030064014823aa6ff430c4764ead80de01cc15f4e2f9d5a0cbc7175377865e09cc7174e2da6ee0cbc6d48e2d031634b29bec0b3004e04e29bdc6e90dbd4de62b9855a8c031804346537780de01c47508dbd031634fa6dfc06f00e601c46a08ea3031636fa9bac2bd26cf02d40548306a57312f495c4ea5803200a412049bf80ea01cc4df92551371370603780711aa7354c6e04dd18d2a4dd26a9d3671ba206246a94dc19b823a929b4c78d26d14dd619a86af0e0b1c1441e537389ee12b29b8c03726df01749b6d1a11035475e8eb8334a6d702d40548302a6d320f43564dc19b82062c6a15367830a061c68d5365831235629b1c2e1044209a28dbd1b726c344b4095535f85b64d5a9aec04d01254d6e11382290d194d6603582c50e494d5e10c8268a6ab27f41ca8090a6a702b427a51eb897a100422991eb09114d4607384f4a69f083c378534d898210042fb8452a69703d43e2534980da12fc405534784fa3e429a2c2d3038e45829a1c0df0552024a9a0c1d306fa05e299fc0e3267b0734062533b87d60c0299cc0e3266f073c062533585b20c0a999c2d9054a4cc610d829aa65f3c447e9900f039a0b741ef83c4a65b4c7c0628071070d4cae3818838a54f4a9c22547ed8fda1c4a994c0e501ba348a95ac4b708c24ad42285327806e01ea0b0c1bd01ea0582992c2dd078949e693c90b2a647032401b926b030601ea990c04702214c7e03982e301894c768508d20a63703b407a8d0ca633041488b53178dea1c2a8e9d1d323314c561099198a627014c988c5e104814c3e0298032a61b1b9c36d530b8d4e1a32984c2c504220a12983c4c50bda1132982c1d1260703fc09c514f836e453c097530183a60df417183c4a5ff0df4870430981be024a180c309015e0c0297ed0e50f5d4bee1d4831507014be604681b0a5ef03e40bc52f5884e146a973c6870bc54b762808512a5af0b9486650d98a86440a507c0e109e9282e1b186c093fb038404949f18a0214624f2c08d02e206ba4e7c501137710cc28c49a7885a146a4c4c79b21ca43224b0c293218d24fe2e4864a922b124c2b448e7900a166a43cc1710ad521462e680328feb20ec35746c9937627f496b86e913121b9c4f886c90f3a1d44968887910a20194034806d00ce239c505808d0fea27942499255095e351c1488423086e05bc01947f593fa1b243ce87f50f364394034806d25ea157c33e89148d931b244fe491588661464085832512291b362e685cb00651b2696b86e713e21b3441d88090dca283c49f86c913ca273c34985330ae61e542cd89a709ae26ec21490d914151b3696b86e5141e273c34986e713e214cc35746c9a5ae24fc36486cd00d201ac97a88e713fa282c2e4868d0c9a0c2c14992dc927f4b9c4f292d70dca283c37389f112c220cc49f8533139d258696b86e713e201a43f8919d139d24fe97389e525ea4b5c3728a0f0d86424c49f86a525ee1a3497c896107761b8c1c0864514154be6034806b06de19e435752f780d201ac185831525b94bd696b86e713e21b9450786e9131201a403684fb0abe1fdc3f88753100a4b4443c89bb11ce27f40468433139e12c42ba853309ae) (q (ReplayFast.packedGroup 6 0x178495d53fb824e4fec26d84552829227e22a80bd0156118c44f5415817a02aca0c54138c2e502c26d8455017a02aca09941508e211aca0b941989ee4192a0bc0bd0156144427b904ca82b049c9fd814b20d9504e30b940b08b61194231941302964172a09c46308ca185c26d8455017a02ac288889f89ee41e230bc4db08aa02f4055889f0c2e119427b8e24a81b1e14194461789b6115405e80ab2819184e30b86810c25227e26d8455017a02ac44f940d89ee384a44fc4db08aa116c9e48e0d113e049c320489f80ae37b421985e11bc609cc44f540b89b6115405e80ab281613dc702540b89b6503426d8455017a02aca05812727f5503ea07941188e2118c813540fa046119481b540d88aa14449e49406a81713dc817501fa03e11ac22d9026a03f405c232901ea81313dca03d021280b116c80c53d9a7ae4f62753c1a7011d35562f093cc8e2b019c01b807b0e321c54386914d1016016c126812a9a8b351475381891aa935160c581851a89500e399812aa803211c40553ff8926192a15ac2b505fd4ff619782d3229d4fee29b853113a94fe604684b0a69706f49a553f7817200840bd93a5222d4f5641987850645216642c86b0a553004c00292b6a1a71a7486941278a96049a91dc03d24760172742c46108ce382a224c46108ce405a129c69d0d79049e1298127215a1a741b183610dca1af422488a9115e18d426d889a8893015c00b80231d0a11847d3844904e609047b04e859d0a02ec0558057089218d44b5830705ea3df2742c0bb0156015c00b802304824aa479d82791d094aa605d80ab04e609d41838f4e84a7049c26b82531152228c298889b249311fc213889e84a7094c74cc3632159094e12989fb8d420d8437286c084a7049c26b82531d32120c31a863313f5412618692489d33094c093846d1d3226827d4c2f507a53a66224846d125609444d2869f27a511263178e9909b61122722c5231c893a361fe92a884a7049c26b86a9017602ac00b802304a6120c31a8241060e396c25b846d00ae015406a8e8d1c8a148c29e87eb23d13a3602b805504f200ec728805d0a461c3c3f5853c9cb7015c71dcf3504f23dda129c12708da02f405c8057133a166471d8f871f52094c77d4e3b817a02e402b8055132a148c7298e5b1c76094e2c781472205049e2a593f3024e1a7482286e50d7a0d84746904904a64f5405e80b927e314042c753d5802e008c34e86e50d7a4f5412093f1017a02ec055830709ee4fba9f8c0170046090405e80bb01560c1c9f7928d09e94fbe02b8f3904f23dea9eac0bb0156015c22386351f4a0c1c2318f7b05ea25aa824c69d0dca1af44549049113618d445750498a62228a129d04927aa18bc12953d5889214c49f750499d32094e00b8023048202ec0558055060e09cc13a8f491c8e3d34291825327dd3a66317863527a927ee49c825113f53a369f983610d3a152c37286bd208a005c0118e990c6a090482488af04e63a3283dc3fd0829412600b8023048202ac05d830708aa015c7d78fa71e763df423b803b01a63e7c7bfc05d1ea30ff491d4e8d9eca09d47464e9d80aa3a4c832832f0bee412436c907a9d331b9405e80bb017202ac02b8055060e13dc7498faf1ffe09d4446832f2092221497283c49d1b02ec00b8023250a111c1208f4e9d0b0c1c7be4e4f87320d72223c0bd0156111a224c93704a227ba223c63509ed094e05e80ab0c6613da093d3f306c6152c727906b00ae3edc02a8e9920ee3d449f980bb06c23a14423888d0252049c746869d0dca1af49f3863308ee401c45a905b058e034c1298449088e00f489a4e8d8a964fc2742c2751ccf4a148034e4f8a9601547bf8e95208a4fc402a8e8d00ae396c05e80ab1c9e3a742f88277116a1a7c30a84f50d0e4422727c0551d1a118c02b8e5b0176005c011863508ee4a141208e851cce393c01e83fd01a646ec91dd23b0e1541161b193f29fef24dc4f7825111513dfe9f9836300ae3d442918fa920ce4fcc05d80b906c23dfc446832f208a0f1437292e511093dfe02b8fa9017609d49428ff69ea34fcc02b869d0dca1b7c7a88fb107de3dfc451836305ea25ca7a8c8a327e60d8c05d80ab04ea09cc183869d0a961b9435e8017004640047a893c927eb18d412053f38a9642b29f8c055017a02ac27b90771d2a419c231852313294fbe4e6892f04a2228a97cc39525f14fb619293eba1ca201a9f4c44511454f9e05d80ab060d4f9613b827d1ded4f8e1d693e187160fda9efc58f0dbd4f7670082771bc94f6e02b805507760c541ae53d980ae3dc413c8f32a7af09d41398f42a7ab24ac12889a4a7a7015c9e8c5c70c294f3e13a8fd2a79b005c0118240a79744142cd87e510054f2605e80ab09ed4f1e02b805507620d4a8f4c70f0f8e11848f453c5800e01729e1c6470c92183a1d0c1b907414f0616391248de71bcc12b53bf8d0e1a2c11553bd85460a7418a93bb871a0e0a9dcc3fd08b2112a9dbc20f276b0b5412b51cb89be472c3ef53b38f7a1f5a786c5cf0ca53c0678682751e014ec632f85cf0c1d4ebe25393ad880e12629d5c6a50db94ea62b19116a74f445413353a5871e1b129d1c55702c94e860de80f502614e7e207868ca73b02ac054840700a200ca9cdc2cd04b94e660818138a72f070c09842f78bee01b41098817050a) (ReplayFast.packedGroup 6 0x35ac2318461205d35ae811846d20410fb636283ed27cd2326464904f08e2414a464c46908d641b244fc45b08ca118c82e42f788c60bda198c52713890bde230846520f108ce05d8331113e3a14373823308c2118c17b88c9205e429c2e048c988c61b9c02a86c51192055c05d93da8f9b02eca14901a85ef08cc23184610662227c74286e70f9a0cc444f8e8504664854231845b0dce02ec05c805700aa23242de82f71e3e406c7418f9f254603440db882504ea0b1c8ee832b207a0f541e286d906ea0dcc82f8edf1f8e13142fb80690807084c89242f78662227c74286e70466118c90a88c90b7a119405d80b900ae0154201940f1e5a3ee474d900901a206dc4128275058e4774195904b07aa0f142c286d906e642848408fcf20ea131417b44038662227c742823308c64854464805700aa008c2018e431cca3964a0a8275058e3934442805508c6015c72c820f01a202e41c693891c7201a40da91bb0e1244dc86a880a88070cc444f8e850466118c46480570046100c7be8f0b282a03447a7803b1ac309cc9504d59a376185e385875d0469100e198889f1d0a08cc23188c90c2e015c01180d308063bfca0a81b71e7600ec13c805b0e1e1d6c0f581ef078e0f247cc8d59071a0dd47538ebb030e35aa6acc0bb0172015c9c483c51d760cac8ed48c98b5a051c81a44038466118c74283310806128c2548d59119201b46ce440388aa100a6acc2c704ea118c01184a3119235646ce9415097a45046b048c984ea034c01b91c08f9b502481742338662227c74286e704661f34236940920411f36a04902284670cc444f8e8528421b9c02b80550b5a23247458fa71e4603440db823320da09dc36287cd1fea0b1c8ee90430db219ac83747cd80461f347b0803b00ae3e9c13b92a180b61c2c3ae9237841e08d2900c2cd22b11f36158881284673a14464889f066250842d68f2301a2015c7d390230dce185c05d8233209e00f43e6805b04ea50aa3e6c0551d1616b479181b701a2015c7d380bd017602e405580250e121c3c3ad81eb03de060c1e392851fea0b1c1e490430db21614950906f1dca4b1c0c390611b2e129424c42338c363a1402a88c91d16227c19894210b5a3c8c0db80d100ae3e9c26b86170176008c209941508e63d843e6803b04e6083c8dd87850e161c3c3ae875b03de0f1c9428ff5104a4e0c11948c9913e0cc474294210b5a01540ab847108d2227c1988e85284216b4373805511923c94747905301a206dc90086c5246e50bca169046a85f015474780571f560cbc496523780aa3a3c02b8fab285a411c16991dd04e648dc7b1542d87aa094c1b2520180aa3a3c02b8fab065620947fc80bb015648029b6c273250d2326234889f06623a14a1085ad0dce02ec9b68f1b119250ae9529429a4fa4a12464c0551cfe015c7cd882506560cbc81d88c9284f0f5436248c9817602e41e286c5071a23229b6c0ab08aa02f4279889f06623a14a1085ad0dce008ca0a84a926da508c21988aea84b508c06980571e6a359c01d91c1a382206aa11c2ed04ea396a9b6c6c50172015c02a936d25b60f541f293891fc23ddc72f8f071aee3d24767832f01a200dc13991daa6db015c9f38f771e0e35dc7a480d126da46eaa10c6e7203a4092733ce6720ed507e0e191dca813051c2e053f7871a05e2221c2c7041e110a753c0ab002e3a9a221c6ff00fa110c38c876704ad4f6e1f29284a46f008c21992ba9193232417a8884a03b051c2de4f1d817602ac1814f138d4a4f6a742c545113d36a66d490c89c573c4c2308f109c2f3c6c2308f1c9b7340642d2901c913f0cc46dc889f0a22118422a80bd015613dc0a59406913f36e430b805708c211942318e171c5627bc44f941f0d46186432e89f29c5711144e24e1788b6118422a80bd015613dc82b4db98662385c6dc8455017a02ac0a584492811389e1ca88dc9c2f36e405e80b91c4e41ac9f885129b73185c1988e171b71389e30b81271c4e27da714c8330f0a4e0a713c535138936e622a80bd015613c42888e1d00461c54a0a8db91c19387602b8fa71c1f11b47d24e0d9ec211b47af47158e2a11b4237906c8e2b419423890688663185c22a8057004a005c1988deb0e2a384c742846f1c32383470e843b0bc2383a70ec61706621c547098e0d1d0a385e21989ec9c1f36e46f04e0d86621c547098df188da151470a47158662385c02a87151b8b11549e4433188aa02f4055846108ca118c1988e291c4a48dc71543318c2e115419893c91b89376613a88a89b8b116c2308e0d1b8a35546f14dc580ae37b46dcc27311510cc622a845b08c611841988db90a8a38826dcc0550e2b16942d681508663015c02a8e271c4637c46dc8e0f0b6616c46ec840309460cc46e293f70a1615a2201c0bd015613ca198c0f5036e034425184a91c3a349c25e8217830e1c5210ac217042a1bea196c5f705aa45848ae845300221014201916b06620cb435586fb1061507e2ed89ec8c2f164430b541d8f8e457485e9161001204b2a0bc2511175504e2e385e4a81721fc0f2898ea7f7190431f85c70bcd435622182568c2f185c86a814b28154356a09861b09b64fec231941721aa1ac2a0dc7d50ec9506616991dca82f4fec231845b2826185c26d8455024e02f40558057004613dc7d79057282a3d9413988baa82b)))) (q (q (ReplayFast.packedGroup 6 0x35766f88e1889b313646d680ab002e024405c802102f605e41b38467094e159482886c50b2e12e46ae86e7109d13666d680b9004206dc0bc836701a237e426c8d5c9bf301ac0368fc91fe20df413a91dd207d36b601082c705a60b347f093411f7935760db80ed01a200e44059179228e1c248a4805b216637ac1258dd323323ef243ac18503060344055805700aa005c6a28eb71daa38d476e8091036e129c7708df100da12d476790b3058e44f215acde10d860ad442ac5450b811fd634985290fce1fd215acde1042e00e40858e1910aa0ad403b818b1bf206a470584db00ae3e944298d5d04ea37741588ff2856b378470c8855042e042c15a81a91a8a365426d8874856b215436182171b5a357426d88a91bd6353c15a4d5d81a200e405d80b900ae01547d28e891dc63d7c0db818504e6483c42991db078e0e3c195832f078a410242ac0571bf621546ca8d6709b635746ec8d769abb015c6b380bb0156353c45482ff04e60ac46ae4e19842e042c708c055029d215610b818b1bf637e401c80b90042382c26d8e1102f20e3442a4e1180ae3e9405d80ab072a0e4c70882ff1fe538460c580d1007249e2705c1b71c13034492d4df9842e01547448d3509b637e26fdc0b90156008400b819f27ee023a6fcc18b1c4e21d26f0c455017a02ac6f084f69bef4534076882d04961bda6f6d1a121650ad605d80ab056937aea118e5b1bd309cc7a44de1842e042c02a854502a1377600b92329bb702ec0558d4f05fd371e0c58dc69ba702ac00b82ad011d373e03582130de9371e065807a9b6700fc9254db1817200840cc837502f136be0c5925a9b5b005c0119241047536ae02a8150909b1a0c28a43ed8bc608ce3438518842f0fb42a28dc5042e119c11983ed2042052c7094443865e2092196c5b32791085e10b8233202e0fb40a58e0a84671194230845b0466085c1f68455017a02ac2218dab280e13dc02b8f850a4e0714261852f0b663c3c2a880d1109a40d44ea832d0d624cac33b4dab84660fb410b845b0886015c0a58de91be240d46fb444380aa39bc0a58db0860b16cc787421787da115405e80ab1b66085c288830508c21194712854509e10c161f68455004a005c10b8511087636cc11980bd015617842a284f100ae01542308db51bda378c2938442842f0fb428882331b66130c6e783ed0ae602ec05c80ab00ae374c6fc8dab038a149c6d684651c4a37cc25184a90b6616c470f8d291bb61b1403680c9042e41749fe8dc71c0238241ba8d4f060a4be494b45818f8e1ff42c04dad87da373c1198db31ba637e46d58527038a130c02b8df11b5a36bc25484a71bda37f47088e1a9b5f015c6918d131a2e128c7088d209b5b130c6d581c50d7637c46d684a30192019c29381c509861154320863f0bc217ac6d7805720ba377413c88a29b5f015c6f28dfb1bbe20dc8f991ba9b5b37ac6fe4dab898602ec02a8db5095216cc2d88d0b1b561b140dd8dad27b636ba6d6c055019200dc02b8de11b5937e66e98db308aa08cc02a8df90a4e4f246da4df99ba608cc6d984c31b9e115402b8055279236d46f681c51bf2348c2538e1b1be237f4708c06d20b937e622a93c91bd637f46f8cd4f27cd37ae064803700ae37b46f0c2c70dfd374e2308db39b9e0fb41198e391c92384c26d846f1c3237e435d80551b66071425c80d500ae37ac22a8dd31c22458438686410bc246ec6f04dd388de38646fc84b900aa36cc02b8deb08aa009400b814d1ba63aec21d8df10bc2213c6f0827322813aee2b98ebb1a3e129c9794ebb80aa36cc6fc81c509720354703c0370dfd37e602b8deb058e0b4c6fc8e0707b64f9a708c0bd00ce01b468f93af1c21392628883ec9c730fb4701c5451b8937fe1c7817a842f034410b4dcf9bfe11541f680bd0156144470191c91b9d380e02a81df029d37fe1f685111c0611847024def8e7a1ea42c04db788c611a480b4d3b8d261aba10bc0f5042d110e13988a287db08cc1f684431c7235ac02a8d3b1c3a36dc2368e891fe614848174db78e2a38742b98055004641947fa8e8b08ce12e413a82c7209e50547068db7028e3c8c2cb884f228136de0a385ba9a77015c02a846308c23ebc74990351ffd110e1f682330ae6115405e80ab00aa008c80e8dc51c92116c23284631bde37fc6db8e651d063a6c75d80d304ea50548518e4d09e6390c01d84a90376110c69d4dff8466392429383ed203a37142318def1f3240bc6ff4def8ae6015c7858dee9c9308cc80e8dc50ae6015c7248f0b1bd5392611983ed203a37142b98455017a02ac02a80231f9e3a2c6d98e5f08d211c475d80d304ea0b1c73f8e8f282a428c2798e491c7e128c01d81bb1d0e016c9a487089f9f08cc1f6901d1b8a15cc7e78f0b1bf13f3e13a8233203a37142b98fcf20e94206356910d064941d67858e14a0bb034c13a82c710161f14384800300b540761f6823300ae015480e90231cea3e347ec90358a4e40be13a88a2a03b08cc02b805508c639c47c393cf1f9f14844514f998ae63c2e90a8ebb8d864072742d2851d0a13da753c0bb01564f249428e858e6e0c0a71cce391c2a11b47094e3988c636762308e2087db08cc1f68d9d1ad60f949f34d9d8d8615cc22a80bd017602ac27b85bd07d24a121f6c455017a02ac02a83ed1ad613dc85181569ad7) (q (ReplayFast.packedGroup 6 0x11541248fd71fa235d41ad8f048493058406880c90226116c2318455017a02ac12484f309ee1cc4254830520351cc66a885b31b0d09260b080d1049238aa1f4cd990e621d8411a4249817602ac1f4830682c3044c232846100ae058412494071f1640cc8dd8d551ead092610b81610226116c22a80bd017602ac02b82491f0a42cc7428fd08493085c01c816100b611541248ea71aaa4f62124c4550226119405e80ab049240b417fc4a309e50926089846502c2085c02b8f9121663f748dd8f5b00aa39e4076940f0072016c22a806d097a10041248735065a3c5441681b71bee09348b0424980aa39e402b8f91017602ac37a8dcf049609247e19147054a06dc0e182ff1e2a0f7c80a4161822611942308455017a02ac38487b702c2407ca0790331c3216cc27884a3205a12f41e8c401090d058638487330e16044c230821700ae01540b08e19109635ac7398f8b01da473c808893707a216a42da903087a3085c089846100aa39cc07691290e2e00e405c80211a6a36646c281111b66060c1e84d35817200842538d8500f6060c0c483d1a15e3b641f183d0926f085c089846100aa39cc07680571f161c2c8948709007211540128017205601b4200934f1b9e3d5c7e085e1087604440c18dd30959212e70c8455017a02ac8e4821702161cae02a81548b6b071426cc5270259058638487330226118422d8463042e015480d90191cde03b40b085b31b723c3c293882682c3044c22d84611b8a4062089c455017a02ac089872b1a6a058422484d882c334d4395811308aa02f40558161204e11bc26cd1c920410f4696d817882c334d439580571f0e044c22a801700460cb481080d502c21c248dd93111ea90586395821700aa39c40768455022634d4196902101aa0f442d49025038a12e442583990b6a077c05580170e661cfc095832b09b24cbc1b386c51b620e3c1c68ed5011e05840c48d8089b3015c7c38275058e50021e8c72b08aa085c08980551ce234d4196902101aa015c7c383d1204a071425c89371fa6136416390b328021c2249bc72b042e015473880ed08aa044c69a832d204203541e89025038a12e442580bb015649a2425c0551ce2015c7c38353201e0b4c197884b228d0f463958455022601547388d35065a408430d852f00ae3e1c2b9812709b627dc6a283d107320cbc1a9893687a33f4c0ef900f07be25f41e891890d6135163958455022634d4196902109b6015c6ec8f869a6b085c02a872b02160552395c113042e11546a28d8d1b5a1cac7fa846d08e23fcc7fc835b1aee032402b8f771a6a1c2c8dd8d551e9134d606480390e2e01f2395cdad08aa36340898217007234d40768d710e560d6c70e8275058e42cc384870b226e44a46aa8e0d041e095c2f58d99086618ea6ccc0ab002e48ac048472b88aa02f405580170e561c542789355214535c669a80ed01a6042c05c80571b321c546f58df91ae211c47d59063058e42cc384870b0e661c5c8e7904707ba4c8c6f090709ae3034c05c80571f4e35c483082c721660f74384870b0e2e4c8c6f0906a9bf3440c8504deb9b3611c46cb4d999a6a034c6a2803908aa366470e90b30e161c5c03e8d9508da365a6ccc0bd015613cc6cc8d551bd5366625180d30072016c384870b0e2e3554a1282c700fa42ac6cc8d931bc307149a44d3581a600e422a805700aa3954745827508da3a2402d870b0e2e0d6c03e8d3486b702f4055801706b612a49aa4dad829a044a6c6c113042e36340a68d5c9b1b042c22a832d0a3535c6069805700aa3a2c7d3904304ea0b1ca0f4d679ace119c23590689acf413423790529abb3574236846920993576827846720c935161f593e690eb070ca0c472b8e2a12a446441a5834a1b12089c1131e221cac6f88f068e57085c02a81131c7e03b402b8efb0172008485982c70e1245c439991cf1e2e1cac0c188751a8a4d040bc8f0306ce4c5243ac21702263c4439581830216015c77d90b30e121c2c3ae9137058e09d401c84550156005c047809110ea3c94237846b1e4212a478d487580ae3bec02a92371de60ab47818151247e4562395c0551c7e03b402b92291df5044e10b803900ae01546f081131aba1cac05081b7037239c472a8e891cbe11b423784db216609d47458e8f0e121c2c35d91372252044400780f104aa37442a289f68e57085c02b80550e563e947448ff3056a42ca395c21701a200e402b805509b607ac3ac870d0e5a21d4859872b1ca921d602a8e5f0e5703b408844d980ae4f3c7c342b581da1caa089cde1042e034405c80ab00ae015401080170306062c0c281131f4a3a246ca8ee3036e023c0bc8367056a458c1548f5f1f9646ec10782cd23a50ad601080b902f20d9c02a8e8900ae3e947f98dad216609d48ee8709208245c49a093151f95044e10b818b03060344055805700aa005c2338875022639c472a8d351cfe02442538df11d0e397c6d6806d096a42cc13a87090e22202c3c081e105f1044e01081830172085c233846f10ea05e40c582b51bc211540558057002e044c70e8f871ace3e6c7d58091011e37c42538f771f4601b425a84d91ba60df46f58f351f2a0b248a044d98d7637c493f82b8822706dc10b81830042119c43a81850316034426c8d811be235dc6d6827523ba36349a081131ae1136615a821709b2) (ReplayFast.packedGroup 6 0x4e2143c1bf050d34d60658d349d2b03548f44e93a7ca3c02748c0d525693a260e292b29d0f0b3c95f4daf85a64a2a37ec0d50df9232626b8dae8083010403e489f913e2322742c1c127453a0e067807a9d030b7499f49e5871e279273fc0cf24f539f616782829cdf12f44214841838e2102733c2d122dd396e01b882e9bd7088c6f54d9180a636426c2c4b51b0939660ea87cc8493037c1244dc7807e371a72ac2df214d393607093549c97073c935481b8192206a724c38b219537de3748df69b4307546d04d498c06352221ec2e30879094e37282529c83075494e4e3f8c8a438a71dc6e521e538e617090989c6f127424d8501080e146271ac5f70de538ae0b8856c9c4f15ac34583869c3f01a403592d49c3b134c17280c49c3709cc13a8f4a9c331a141c04e1782160ca2706c5410b71382e10c82669c070c541aa4dfb875a1b726fbc3b1275537be16d826c9bdb00b400d82408e3b1c74000800d254d37ae19d826a9bd308641354de1893249526edc5c90bc9376606986f29ba71a2c1ac4dcf87fa113a6e2d25d02b1025607080949b73134417286470cd11bce95486f29b67084c9cd4db18dce1b7a2dbc5b726ca3aaa30fc61f0c4e34126d7c4611acd36b630e8629158d1c561c382a5219d0bde17b87149b4f369c65486291589369e315862715d936966548da38c3a32926d0c1072751366610782d304a9364615285e1047f086c11f4d8f83aa4bda6c6c68d0816361e2e980329b0b0ffc2444d778442437a6bac5e100a608fc32082ab0d6e1b126b8c1d3067e4c0a6b5ce3b04ea37a26b0d28f0789357e2ea84910c95355614982b89aa307ec1c986e907e935263408687222a34e616d826884930aa4026808e842f01a407a81bd226905862fb93b4822705841248113042e015402b84631cb2119474d845b1d063554726820f08aa11847498ea71cca0b1c13a90b31aa21c220b0c24902c2044c2a28d3908aa02f405584f708c201540a68e409a73357c2a2805504920584089821708aa015c01c84611a924f2472b8d391be2371c6f68e629a93358422a80bd015613dc068846100aa015c6a48e57094e37c43628e911cc601b425e82c721661c2440581b9037639f43688e949ac31154068846508c200e402a80bd0156015c012801709e2352472b8e97087617846b08e4a9abf05842a282490226357c10b4d698f6e121a6afc14d00aa015c01c846108ca37146a48e971cae355472582731c8203448dd87090e161c5c6af8df11cc5357e89b805500ae395c10782c704ae10fc9588d391bf638dc03480ef269d355e384805a9aa344dc9f482569a93015422d84611d0135162b584a09a6b00fc6d749378e021ac2425c5a525251f362b2817a887b0dcc86643e9836e035c3e242b586564c02126d0bf08a509261268e0304910936089846508c2116c10b8039049205840a680570a8a0fa4068824d056a3ecc7ce843d00b637c46aa93ee887b118422d80571f3a00e407680bd01721c2438587330f6e44a42da88271b323ec421e8441094e163c7d6855509110ad6068845b08c21f3415a884b126e37c47f4484ba376212a49bc7cd08c200e407687090e161ccc89488271b3210f42538df11ffa3d34036934e856b1f342308465056a400c1598dda8f9b06dc06880ed216609d416387090e1a1ccc89b8827088a110496442b5836e034422d846101da35546f88fe9216609d416387090e1a211c8b087330882209a126c45b08c211943e6824d1b2235546d1424d88ca118422d8057049a3ecc6aa8f9c849b062c03380d100720ad402d824d0e6a1c5c03d424d836e034401c80ed105a209c126824b087a110489a47cd81da1f34068846100ae35a46af827323761c2439991370b6a209c8e78da1088a363c9db86d91b491f360688461007203b40c587cd240e37c49f747cd81a2118401c80ed0f9a0ad4859884b9be23d3215ac18b05691f3603387cc87d3116c2308465007203b402b8e171dfa3cac1f48d5700ce03246aa8ef50f9b083c3e691bb087a4c5a1f4c3e91aaa3bd21f4c0571dfa00e4139820f07d2129c6f88f271e1201b4200931721651f36107827300ce03248dd87090e6644dc9a7812d087e028412b4331920211144894249842e03b4089810b00ae118c22d84610662092417b8faf20ae4df49f38fff01a642cc13a82c70e121ccc89b8d551eca4a1c10782570b6a3a7483b4249842e042c02a824902a116de0c581851a91092612483310b5a16dc089845b08c6015c7cf905b0f9a40d49514249842e042c198937d0b5a164422a811301da37e4124884b0226119423082170072118c05d805720fe3edc6d390731cce019c20090b30e124d3c6aa8f669097071426187618a4e37bc2da4331842e044c01c80ed02c2042c05c80ab00aa1d8419885270b6a1cd44ea815122520d8c915820a8663044c3b0833108c6085c23080ed02c2042c02b8055024e05440ef85a1101a1ed46e28faf1096263c6f88fff21661c2439991cf0799212e02b8faf07d63ffc13a88ba866327dc19881268ec3115405e80ab09ee044c2308463042e042c05e80b90ec2149c83b91030b1d1d8610b811308ca1184231810b00aa271435881511076077c398c8090b450d6e37385c0860b0f4c2d188090f65092605e80ab22c905860b080d101a60324089846108b6))) (q (ReplayFast.packedGroup 6 0x5b40d65351872a51e490a9350a8f30a4c1ca93a2a6a3172414986510c9a134424c84070bce1aa42f1861b045a1034012839528f2020415e82ed26a2197431f847f0a5e1ac441988390f0a1dbca3e830b06462da45479087175151f61c0947b8daa1a32a3cc5c90526193432884d100ea0e54a3bc663018a0efc0b48384a8eb1a4c4ca54738a06108428948c38dd615344614a0b8dd615445055471871e0efc0b48382a3fb139c8fe53fb877a4fec1c044e389d6138c06246c78d8e2d7aa37c52f25d151b624780329b0f17446c3546b884214621f3c3e710614b3629992cca88351043c154698996163aa33c6e51d5651742c75465811206c2a31c11d0a961452a30c3610d81517e1728e3aa5fb4bf4192545d8dca38ec2698eaaa8b7109c9e75459899e163aa2bc4d124661282818c4e120614a460b89290a8030e3ca0054558aa6514e31a8252a59b1a4c96654518caa513e2b9924a917f030c17288bea89b18a454e544b89a6163a45fc6e9117d512635186dca88f0e6471d544585ea2c6a473c8e70ab1510e89487c2a88343bc2ad543f8ae6049aa1ec39920c550ee17a8a80a87301340d75437883e178aa1ac33d07012c8e59182f515053c161d68f04a867133c24d543185d2099aa17c5730dbd4c2e2e3930a9dbb022476e5373803e022421b90cca0ff01bc03a80a9016e4dca83cc6a506c93cb683c8f2d0b2e41faa16d33f070150ae2a58252a853136c5c950f9a1f24d740d754258a662e52a11d19d0aea239aa10c1190a3149e62679278a83f2e8c2ba8ba0a82b189c3148a8ca81f0e0c1c28073267d502603880730709501e26990b0a8031b9436246c78d8e10cc5a1533f86360c7401951cb8b9a08aa874c2d326d91b1e9fe86c69e0b0e141c180730d0a43a2363c6c7071e4e943688f0526451b1e3639322a19f472c9f446c796861a2c343933f071e460c36390cea19b433425753e589921282363c11d260a4e94372868327d21b1c9f284aea67f0e3c18a83bb0d4a4ea41c0816928020a7499f935aa8030eec18a838101860b942c79016a7fb140499150e98dd20eb4874838527f70b9436e4bf98d261a545fc4f058d160e041c181d51e0a4fde061858ea67f1a2c341838f07760e046bb835d1c06051499f53ef870238fc34653e98dd20eb436f46c7823a146428193a50dd21b1c2509305099212c49f2c197029d4f6e203849aa7b30c6c2e6868ca7ab15d4473908aa79f04742a4851aa07f13ec33e903ea51f0ea494753c98216370281fd03f0a314ede85c823aa76b152c99f46c7862a405c8d584d10d8e103425053a9862a0eec1c153a3862a0eec1c0539f8d221a5460a539b89b6189c841449f880e127a93cc4d124971b949254eb787163adc3749278a6cb01240475355821614bc7cccf990d614d3e1cc8700a67f047428d532f8a32042c0c6532b8a6614dc6485323823a146298bc4a70a354c5635393038ba61a32971c04901be023a95fc6870d064afa964c53719194afe13186189eab07947aa52b58d120e02959c05108754ac60859382a2031d4488052a9862a0edc1c052a38a9214526c6c6a71b194a86280929d80a6013c28c4f059e0a0a72947c35f1c051c0638086aca5170c541c4525b85da496a89ad1350d553c162e68f04a50f0374047527f83ca33aa93dcd1f0a4e349a93cc3ad1c31188e22286230a6a49e20bac175077e15ac34186dea4f349e43574801900220c293cc839101e17e2935c1df25c549a612884451eed21462f485e5086e2142883c399220d45968b29092a4b7077c1e9524b8d3a1b6a91fc2090b7948de1868322a46710349cf522b89a20312914c38b062a0ea41c152078d0615aa8f4c2ed05710f3e3a987b503ca0e34863838102b60e6496783cf00ee0bb415e51d381c202428e7c22d0645472e3428e48a383132424d51ab87761a9436f4e199c321b7a8c4d0c722df0e040e9817a829f0d940a75165861a4f528acc4a30992144c2818501094144f63c290e2a26b20cc3f8908aa1ef132427b50f381621282871d0c9064a0c345ed50df8c5a188c57450d5a21a1ac2866c4a1099212c2865c5750f291b1e26886c7273e1282859c02f0941426694c85bca0eb0794839c4db0b45337e29b853519bd41c61cd8f00a0c71b94755505b822626aa4b5c11312d526a608989a8a0a34fec2f4504f805a00bc15180c309413fc605f80c11fe1239e3f888e6a083056c96a503f82160c9281ac399066540c627480c4a05f1bac362502d85da0f4a815d1ab0d5d407e0f880c4a03b103c25050178776405a80cc6e90db5405e35286e2a02b1a8c2e38618a0231a8c30c4ff1854600c42504fd7885223da7e7c3571f93074407f817a9f8308b42f34fbd81ca13da7d8d3d50d613eb63c393829d6f0eb475b4fa389ce16e27cec62f0b8e1a7c3074f99a81a20ca7cad3831ecf4bf41e94f5587a63d2e8c486ac900743bc4014f35803e0902793c1c907ed3c6e6e281569d6f1ba475b44f98b4613e43584f17a5aa43dc8bd4f0b8b4619cc1e94f058436179a781c4290bcd10ae21584b09c5338a48494f01a5d6424a77dc4371deb08e42f34ef38392031276ec43709613b6608988fc9dab0b6418348678226219a0c6c1e503193aee11082e105453ade37086df0d4636e2755c69d0dbd3a9e0e4820a9d3b03548e54e9783b2) (q (ReplayFast.packedGroup 6 0x403634188ff93da15aa47ec31306650cc64f7884f120214cc02b900d06623e9c2a48ed886631a8c19888fd0d06152488488fea01b1a9447786a312260944445500b80aa0cbc73b4ff781a207a48b6805c93ef116c82c49ef8d3a044c4d586830a9244244e049ed8172008496d86c5072605e2454c5492015213e42788a8938b149c413499d86260e6c199497d80ae015435394d90d120d72427c84f022626744f689c512f927b6351884e93670e3496c497d909e4f4c4f648dd8b8e015ca3e484f909e27dc089899d28aa27b2427c9ef0c42213c32a869102264e2c4ce88390e0623744be82f50cee135c4d989ed08523fbe2a4847e909f213c46ed0c311b93c1e11985e693e74b8414992b4938b18c44f6484f80ae213c80885cf13e5213e4be82f5015602ec183884f017a02e44f78621201a27147fb8fef13ee18e431f8691271620e441e87030f6a3c1c29786a507960e64371858f201710b496e49c5938a27dc7f7d44f024d271605580bb060e015c4be82f513e63ddc02a8e511fde148c4e24fef92fa27bc348938b10721c0c3b78113133a02ac05d830705ea1884806884f00ae27b42e48f071efa09fc23c8fc09e0f044c17a8621201a01541278fef1fea3f4c72f8ffb08f6053423c86571fe63c1c7f380d5036e00f48904fef822640342fb900b0cee11e406a8fef07fa48ea806c057201a3fe42fb8f8091ef10b447b51cf85ca4d6c9de4e87837e3a1a6aac08d095d03361c68d54808303340204aa58dca2a9284bc6a1212d35d623b8d74a36b0b5c8da51a383724aaa1f0c0e107c13d9e16692309d5717dc8d181609d2b06dca5b4c1588ce00f402e48279d2a118485e88270022000c9534bdd9ece432217dc2fd05f60312552c69d0db60bac75549438a8a16f22fccbf317ba53ec60b8e3b0caa4e7c26b94fd17ca1514373869d0d7a186c55282f50cee2084408881f0f0a2ffc7558b730b124bb44a189411186138c5f68667182a18ec34b84450bf2170c33d91cf230553ee5ee8bff273e1b9c4a189410d2654042b985850b12301c27e8bf309ce138c5f694fb0d5e20c43f29105182a540e35186670db954062a292ed29e31b9c2de4bdd8a8a4bb437385bd29fa2f941cc8bdd182e15149cf8bf309ce2fb43138b0f29e216aa5eecaa50a8a1b9c34e86bd0c364e7c26b82f507962c3c3d687b10fe21c0c33b86550db616ac5ff85730b0a0e341ca8c0717ba28eca7fc4fd02ba156aa7ed21507222c3aa7dc53517fd53c697686e7072a0e342de8a3b17ba15cc2c28bff180e1a4c27e815d0d5a43b42ad539fa5da1b9c42a52ed8dce250c4a094f1273e1b6c6d881cd05d64bb4a7cc0e522ed4bb69768c17273e53de37385430b714bb6a78939f1b62073437386db05d608245f2839903be250c4a08207018a133433285b90a5e4bb29cfd4f7273e305c5ff86930b0a301c27e857303be1b9ca7c81fd147553e6a7c855b02ba2f749728b0ea9f31fcc3fb88350f6a1ab433883d2a9ef08245f254f5a222439c86454f38dba0b949fd8385020a05ea9cfc6e70b5253c43608c1117e610cc0a3851aa5db4e7c97654f18d3a305c3518c150d1e1a0c373861d0d5a20cc3c28b0f25ca2f745b990c9021653be2a28514a5d74bac35654ed85be4ce2a75c3b50766031291fc545247d53a60f2859ca9cf193471c8618a9cb01bc03a84aea9c71a0c3428108a9c3172c21285e2a9bf52e42b754dd8e821c2aa6dc60d0d1953663538614a94b4cfca5254d78a02141488b54a5a122529401954d58b9a08dc2f254d38392445aa68c16f022a06baa67c1cd03515336019816d281d393e72787009ed33da41398fb8a99704740fe85450b7a06a46d08514a99310cc25854c7884a140c28c54c580e201cc1c354c38d8606c2a5cc0752971339e0b78ce6a9830b6414f54bf82163e62a5ec2d905be1932a4dc5c90bca526ca5dc0530bc53a0e0218e82a587074c88b5007805a4b0a7dbcfb704ea401aa5cc407006552de076812ca96b103424c54b38a8a146aa58c6870bcd1e1e3c38322a95f3f6413a8f8ca95b0d540a2835ca9570b9c13454a9832e066c0ac416782ce06ac0e58108a697149c9a54fe99fd2116c7f950bb8a1205bc85d94a7a86615ba85dc5690ad6126c0b790ba82d705ac2b554a5a91a04641c794a382da04240a181aaa943044c9eb889aa93f1a9ca4b868ca90b00e402e53d7a90a4f5c799549d82061a32a4dc5c90ca246b42f25497862e525a90dc04d243552660ec8156a90b09e4a425497863200caa4ac4cb09e1524e089889aa9230ba4134548f9fba09d47c8548da12200cc08c8514a91706c40d781f1222d522604684aca90f1a2c1aa5485a7ae3dc2a41c31f081503ee07d80fd0d1951fe080868ca8fb18bc34f8614a03f07e480f547984fa09dc7b85477835a05240d7535186c20d52843c30f061a2f62713c213050d339e284856a9803503440f4add87364122193c3950b920a4c326832702e2389c36c8384864f1724149864d0ca21344a3f8499081a101c2f194790bce00949a88075090a0e5432e947728fa020418582bd05da038c30d822d0d8a06b40d886e502b6042c65f8bad064e1e243c1876f21de157c27e8c0115ba421c6735481872a4852a3fd0c30b920a4c32880750c9a0e540468efb0862124415f82df046e0c1c05580e30066) (ReplayFast.packedGroup 6 0x14428955158d2a4e2aa89c293070a0e0434481051cb21942a88c0f901fa15aaa87c07305ca53e269fc18b030a34faa86c2d304b5521e34194869c6b131471a550b8192017aa84c66909a61b7aa83c69904a226728bed08f073645f26ebc6e929d61b7a6e5c5b901ca16f26decdbd1a25370e6928dc3030e375a6decdbd030e372aa80d5052a022bb2a82c6290c3a2ba2a80c6211a09234e46980c49adb09d46b653b980764ee2a7ec27d00c553ee01d805c8eff1d6c3bf54d984da09a41a19114a90703d4096547da1724aeaa37c0f502c5513e9ad829aa52f074c1be9296a87b133c9d6542f836e3fdaa0bc55502f5502e9ad90e08efb1df417c53db8d521902898c2c922614f26301868ca77309e402d539f8a4614ea9bfc401097a1132976c03700b94b66377854502b216f40a8851506be4b3e0ec9398a55713249ed52478036491a953c31306d949860ea81788487014c01984250485350603580691a8149462ef82428ee3345c68887711a29491e017843aa47700c40179482a01f3e1c197900ea4731bac2e0520781b2491a8bfc5c722fd469e11082e104cd4546965844d224300340099124a21f11749304337898e196a00ac015066d43c6249856ea1cf16142b550cf85d209b283cd0e7222116762ba859c8487014c121500d8d0e15ac2b7840f28650cde1998337038604b277fc4cf09311fee2be81630e821fea75ed0910a250ebe0fa83af07e1390e24b85689bb30c4c967839b0e96459c1b64dc180a652e2507c4a5141d34b6375854d0d792836878855a93df15cca1e83cc93db155c75a49e3858e376214bc29705161b1a4d7c1c900e203948a8495f839205e24a7d11504d52506039806f05762222499c03901de0614068816329ba0172490c1c50a4252da47fc4c3277121ee25b8523277121be03982e1018921ae25e8401089521a607781b502c50a7e14f829b0452192a1f1c0ff1cb10f661f183d90d89217e0e2923890930ff422c84149053038426484a50122007c24c45ff8b921932295c2510bfd14961cc942e8663034c02f42158d2636a20f3c10b13e106362e792e0829f1a7410a814f0a5e01540c690af20f2055a0c6c14f0d0651ba0a7c2150d1e1a0c0a7818d024e246c19886a30d4a283482d8945061a079c093884f00ae01542a492e9281642bc721859d1dfe1494414880483cf053c0c68127042a416c34181e68663053c0c6812713a906360a7818d0d3a27520c6c69d029e1a9410a86a3141a1a0c1b2818c83cf213c2a492e9281642bc791418d928a213c2ba89e70ae602ec05c805700aa06347388f87065e14ac1e28879281642bc788418d80ae015429394171ca5053e10a814f11f2079c347818d0d4a249c198896a831b213c4bc857512e5053e427818d0d1e085442481e510be0c346e0810b0656077c3548055029d217e341868f022621a4352885e90d31a9449548498d1e213c357872f907a1ed41e98577907620241cec6730b4506360f38573109e1a3c34188490d4a23bc8498833107620f43a6879910121ed448085790aea15dc482872f073a0e6c479887910b607942d1902b01b645e438b920702b64b3c0c6803f00f91cbe397887911e615ac189937e8e5f43ec42d452b80aa39b4293900e83cf1a94427868f0d5e20ec404886929d248ec41887e510661e14089886b1db224ac18692371b8213fc397883d0f6a20ec40481e70b42036c1e944ff81da13fc295472f808a044c088872f0e1e0172435c84f0d1e1abc41d880910d253a4341886b2546216a435c84f0d1e21a434182150d5e20ec40494e910bf01542a492e9215e217c0a8830d279121a610a868f0d06015447c892712d60c342a492e9215e443c6e04383871e0e0a19ac4c5041e3aaa198c549061a4f248814215929e0cc44f7884f017a02e437489af042a163c36b821713da1a3c35286af1076202441987850d0602ac00b88690ade124c861808f10f616744a08335270521a6357883b101202ac00b80910b3a24b41868dc1066a21a210bc6e9213908564f7884f066226bc374894f0d06277447f868f0d4a1abc41987f10156005c10b83910726023c10a892f1266248442f852982ba467210ac1130d1e1abc41d88090b3a166c06c80b90042445c41887e5078e0c348b28dc1008a08541cc81b9066a21bc43584fd0a560cbc75e433580ae01540c2818b1a59085634786a30d4a1abc418878f1076202441983c713c6166c06c8214842f1a3c35186a50d5e20ec40488310f1e20cc1e3900d07321b542cd859d01b2278c10a87f10f321a0449789212116494424282810ca6250210ac1130fca1e3c3f887990f0a0c341998335219e27344af84fd21164674864917b24a214a410a8401097a01141668216a19f09440db87f10f0a018c384870f0e661d6c0f49383030a4674a5b49e39266278c18691210665403686186e90d1e1abc41d88090b3a077c78e83f69d7b015c75e805d030a469a4d7c84f0a6626ba4eec6e925b5253e198884f13de48ec34785330d5e20cc2ba86e90ae6433c80681130f0a1a0c4a78999219215240858517085a2772867c1130d0602e401090cf254e05ec4cc92a3823a4a8a953c6831d6e15a291dc683022626542a48954935f044c4ca86830a5e255688489ae929f253c2ba8954a4630c3c1b6516da1d60db2890c251114d))))) (q (q (q (ReplayFast.packedGroup 6 0x39c6918ab901c6343c0738d23018e02b401d85eb00d6347c7489619059e0b4468d8d2b0c161834a4e8d0b2c3b149cb0dc6d91a4d52761a5813902025272b0cd1411016342c0da81b91a1a346c1a59304a25744ac02f561781ce348c55c8d1f01c6343c0db806b01ce348c0638461104e149ca7d8d270e121c3440595fb05a2579468d56158a4e576206dc1bb01b6343ab09c7c12b8a423468f85eb0c0e11442328d28ac2334648d28d10ac1f0044009812d0e72095ab06c7c70f9242f4893812d001e095ab05c32b069644e468556099a2a581e1528300ac0311842318d230b4a34928f6cd272c02147c8f68d24ac0b0d9cb01c18302f1580669395a90f822adc063844b001a001c68c805d06820cfc3868d13268a346aaffc0e71a46038c68780c7016202b468e8c1508ce1c2438987b70fc6361426f85550b22165c2c78d26abfb06e4164880aabf701ac1679160956f47b455b95f9828234628f6c1451a312af616382cd1a2e47b468a4ab782b20cfc68d8ab71a462ae625b8d1e956f343c09a80551a4a57e405480af01ce345c0ac83c906820d7c1b08d1304ea2af455b85330a6a2ae42728ab2abf304d402a832b1a4a05641a08d131a3e026c05284b308c612f42628d211a5601d406282e505be345468b821304ea57de12a95f5a256018aaf9c2732be334641a08d12a61f102c98755ef80ae4ee402d8d11006a086401e803308163472af6c1c32bd73464af4c3411a15579e33695e58db234aa897d12f03dd036e2308d1701b609e401d805f0e121f04af08d2b09a613446938d2110d6149c28f8d0b2bc7050c69255e18cda345aaefd32908c209e401d95d0abbb09ec01d92b8abb70f6c68c55d98272342aaebc66d1a5557563368d22aba719d468b55d181aa017aae7c3411a315736030827704f6344c7058d10ab97133c20655c9826a0d5aae3d1a72b8b0cf468c55c39d760df4ae0d1391a1956fe39391250fb2004c244440380d6100aadec32b2b7734549808d0cab47014c0d981bb037206dc0da8d271a36342c68684cb0b4a015403880ff0b1e4c1436b8563068e42e4ad14d5780d601b468a8d2109924c7a12dc25b0ec644dc0008d56ab7319ac69455b78bee13148ae8767089a004c0b055b581b60b5413a95b388c238d2ad8cd1d2557128c95548ed8002002c47651dda3ba342aad7c38f036156b6ad28d18ab574d8c68a55a99a32569e0a284631a4956960a08d0f036a4c1468655a3881600ca302c5f707fa131422946018c0a1802ad0c395010206c2acfc11d25ed567628a92e925ed566e22d846120ad566606881e8a18f0e348635597836e148c097559581da451aac6c06b2b194dc60649370ab171f542435589a6c64d7c15f548f8f8a5074a3cc01108953d6ea3c8f5b04e63e42a3cc27704f63cca9eec5510d7943ae7c58ef91f1e394c7c384b91389431e86381d3070135b60fb85bc9ac735b413b827d1ac535b66b68d7c9e7b51e4a474df3a7ba562c13a8df29b9304140bc4d43ab123cf223ecdc91a86186c87592e70a9211f2875cdc921d618a444e50eb8c4e37226e1d09321d6423a2dbc5b71b85564e45c956311654b9e21692e710c5280e7168a0288fb10b405b80a92b2213d423e559188665392ac7c541134d56361679146ab1709dc13e8de4aaf3151c129538f87165312786c07500e63c3274fc6850d12183a6b3c61b08ca359a6e4d5792b0d36ee9c78dba9a97352c74f81891b91562613b827d04f63cc2ac3ca152ac6282283fd07f08525392ac2c3152989560e0398071062a431a6a6c1891a995606039807107764a2aabfc18703d555f603980712af5482e0398071241555ee1c58384aaf3186ca1551f1906e47c474255378d46173ca9b5577860e0aeaabac54725e955ce018802f063d51b62808519023e04746c7811728d954ee2e3953a846710cc1199182a6071a8c9815571805e141cab7c56f24c215a2ab6c38d05520b741c381d3018955ae94684270a064332ab4c11d25f1559e1c69567051e50b2ab3c03302ee503aab2c5c9005e0a4c18e92e124aa431c26881770931558e039807524a93bd621c8ef4aac30a4c1c680cd2abf0afc06f8090aabb173411b9182862310cc04693f91aaa456418890cd023a531aa3bc37f0d190c46046838d02e251da086c311021a0c92aadc57312295566246864aaaaf13442b455558aca42c212cc20f04e60962aa9c69526d248daaa8c7c10fd1553e8f9886a8f731ee420c554da3e60182aa5c59109e9552625492c0aa8f035460a52eb8d2a4baa424c04710915516353835caa87173c32655418b9e54fe32e864ca3d30e6c84783cb050247a2a9ec3450d1954ee8d38618881b10342b084a0a1ab042c864852f21a954e61d683f29b1f15bc6c78568aa671a3430c91152a6554de32e860eaa6b118c7af523d803a48f2a99c2e7068a099aa98c4330bc554be32e8df6aa5b1b94889552b845a460aa94c4330a2553b626994ecaa4f19749254e2b892638aaa92c4d3099e4ab2308c6a30cba18426c6d4971b1923f612888fc9e7b3cf413a82731ea53cf679e82791f0107b62cb81ec9e1303540688f08aa47034c1628722aa4300c40148023003a0e3ca16551f84324aeaa8ed3b904f21df2a8dd24b24ca38ea86bc6930aea435a8f7c0ed036e47baa8cc3ff090e4ece9d98416aa2f) (ReplayFast.packedGroup 6 0xf1c1d244d9826e344c19781b3017e50646cc912301a6344468a8d17044b0a9494a4193826e344c13b84d901a2343c0e581c9039a342c6868d1b065e064c6d790bd000a1c3c11244d994f204dc68982770366347c2f8846522a20b4c68d84d9225a018a8dad35b054529e609b8d1304ee026c53c90a59a4e40b62618d1e95731c240314a79826e344c0d981d903b6342ca0c8d1a89b306cc0eb81d303b6342c98d84d91a4d0d2606993b8844b01842328d1e8327072c0e495c11a1504de09b81930396343c06881d11a1a075c68d8225017e016c38491712cb6573c0c94137832602fc05c80b3007600f46888d1d043209a413386a7069204dc9874283ab8a346a0c9cd0b0506064a227c0630447118c68f41939a1e073468d81cf1a4e07246868225017e064c133844f065634ac89c84c705ae1cecb2083f901a646d20c9cd0f039a346c0e48d0d044a030405f80b90166088c10c82211a2a0e241b4901f03ea286455381930ea21ecc53c902d05750a0e11280d1157234ac22782191a2200ec02d87090e221ccc3c090a51a360a0c3b99648a14b06cc0e9963d263604b255cc0d1044a06ccb13964f15720004001803b228e344416582d1236e345caa68d1495730894b2780d103662ae402d800926c12ae611281b301a2593c8ed913f1a1a0b5c0e98d1a844b06cc05f90a526ae4d8c1368d112caa345419582792be634ac03582d11a2e342c68c9659067a4a141128d231a1e2ae406a81c92636451a852d0a51a5206cc05f85eb0c0e18246958d1f098a571c68581d703a2072c68d8d0d1a1e0b5c03480d11d1a45e468e91492cae596e13391a7041a39f468a5657817202cc13195f3069204dc9878d10ab8f429469486071a56347c262965b2b8e349c0ed81cf2cad596e05680bf04ce086468882791a2e0c1cb2ccd1904f2345c1f583db2caf089468755c79a3e149c69585eb03660cac097873d0f9659442298059001a00448a382d705a2571c68d50a5815a02fc13d827d1a22346468b8e0b06820cf46858283214a343a227c0bf04d2181c68f8d29017e099c09a8d0b089e149c69381db039e0a0c687444f817e099c09a8d0b1a520cac13485eb036604bc39e90bd0f961c3c2328061000e113a6e7cdcf1a395956688827b04f2592669496491a2d160628f858111fd594e3fe87c6a36b46d468b56518a4e11428e4c47b2391593e19591a71a2a0b4403580bf04ce086468891412c4f131468f4225850634a40688d1b036602fcb13832b1c16099c8d3826d1a2208941118d150bd61824303868d1a3e34ac26295fb1d1a1c3468e94fb08c6142c6925627850634a40688d1b236e344413c8d172c9234acb138d1eac9302b405f860724de0c1c9b1964787220afab13c1b305ae1314b1385271a4e0754686931b2c7301a48a35627a83a453c035931d801a345422985eb26c546de1418d2901a202fc10c93571a3e17ac3038d2b098a3a349898d1c8507034468d81b3017e02e405996271a565924141827b1a22346410c8e0b26be0d0c19d832b0bd6182c68f868d08ca591c69381d51a1a4c6c89c91b70e7a42f468e87cb0e1e4c3c02e8509000e20742268d23097a4c72141d64901a2346c0d980bf2c720cac4118d110076099c8d3805b041a3454384870d1a3e0b3cafd91710986349c0ea82831a1958e606881b32c9e344401d91db00b6343438481d50e66349cb1c812eac9f034468d8d1f08ca591c0318d270e120754b26c7332b81592668d81b3017e345c164963f06561e9ab1fcd1b07920b24068951d9c1654746885627ac7e589ab21d3b91a2158fe06896431a1a0754693963f1a36592413d8d112c8e347ab24cd27098e592419588231a224504b25d1a700d63452b24cd1b01a206cc8aa83f923691e9e06883c904fa1e9c1d2564781a206cc05680bf08ca149c261871d05920b3c68b8d152c8b0a941815643ac7e06cc0348d1f0bda131423286f92c8209ec10c8d10ac8303d403481b3017e1c82b1fc0bf01320b4416b82cb1a2a346c68b822103ae074c6858d0d2a9a344401d827b23b658ee1958266aa9b208c1dc93328deb17b4232954d08a104961108d1500d608646888d0b2c760b9c2938d2703b608342f5963d1a56131437a963f1a420494691932901ce343c68b8279228158fe05882210446174c981840d8c9a103237acd111a16149c693820d0052008c06284cb099e348c6908125880200ec8e886fd0f86049437a563dac3a347ab1dc2211a2a0864688802900460b446959617216a49eab1cc5271a3d585e16296171a2d5776aee85eb219d58de0eb8138abbb0264b1b8d17104657746885637858a58c2b1ac47d2c66346cb1a95c7ab8e3452b19c2c905ae58cab1ac2c505a258ce68b8d2b01ce13348f15631a34e3452b17c523025634940db814d1a1d58b616d935f04da57cc688562b896a0ffc243424d849a04bab14c0090255589e3358d16a6b317ac1708d1505b6345c1748d2b05864d64b12c7ff0cb5003e0e1832f248645848b58767001e0972921c0090016490ab11c2c305b60b746898d1b04260cbc9d0c25d0e724e82b10c2bb04f229eab0fc3c910161d5439283f906560d041d092171a160d9c68691472b3203acb015619836e06e4a4ecd0b0696346a748cd1f0c0e34a4063803b08ca09ec02f870922e23a449848d169d23)) (q (ReplayFast.packedGroup 6 0x17ac3008d1f1a5209dc74e8d15157a19143238d271a42130c2ab95be9d3b027c109836924021d94742d1492331191655e86450ff9389e0f18e85066e03fc6868069013e06fc37b8d130202040c42087250ef20e640168e27157a345473ec2131cf9389e369868d0c8a389a742c1e3066e03fc6868069013e06fc37b8d13005e040408188410e4e1f646938e851a42155cb244e859a1a35143238e279c4e3452420d0a51a3e210425e8d20908319a440cc6430ffb1b4c34643378042009c09b80c701aa03142668d2283c703fc68681bf0dee344c04f80eb0042009c09b8d2b1d0a031c06a80c51a46132c2648d1f1a4e34842fb85571082147c69281e310320cda0f1c0d51a46132c69384c91a42155c04d87450ffa058c2bf81e30286343a420d34d2ca62102742ce851a553a462fb8d1e9d0b589c68f8d190dee344c2fb80ff1a1a01a404f81bf22c21c348ae95a71b312af615193bb05391bdeae786f68507348c0738d1708ca53f204fcabd1a560a0c32e809f058600b41344abd813e0b0c016826705ae346cae2809e8def00b41334283813e0b0c0168267013e1bdc69582d705051bde04f82c301d600b437b84cd09a613446918d1f1a4e348455e826f065611847428d0b0a4e217c85f886a9d0b00b404f82c3157a09bc07f810306a20d2c68d91cf2c792af633286f7813e0b0c0108027005a04dc06286f7054634541678d1b04d23a44b0846f7804e0b0c010809f005e006c016933f0dee09a43a4c60b29b51bde01780270042006c99f8367013e0b0c075802d020614240838d0b0942343469086f70bd6347c3a491f12c351d269dd8d7707111bde13783bb277a4a2a04fc02f003600840138d1305aa0b4c16382cd1a56346c68b8d15157a348c04f8e811a1e1bdc99f837d06e61d2438a8d110db200ec1398d270b2e029468f84611d391d2668982d31a360b54695961b1a260b3468a82d51a56191c69082d31a361bdc1be8d0d06ce029407585571d0a1d24b27c7d92c9312242008d1e8def344c1638d17026e009c161809f05a6346c0108e811a1e031455e8d23059a345416a8d2b014a026401682a321c20bf41e283190db2592469381031a16271468f409f9a260b5469584d11a42347c20084d31a4e0b3468a82c71a2e0b4c68d809f058603ac0168661053a0a8c152836706fa3444686820f1d0a1d0c01d86f6957b0b546958137099a2af2b24c6d50c8a1a32afcc1c50376342cafc8d0eac8718e4a808d28a62b0c5c95f9314a7430b5429385f727411e9e16f80c5060e134c93143a59a1e06dc19580c70152345c174813701d2346419e8d1b2c660f243d383a51a521e8c303870d2c834d5cb21520f836e03ac001931b2c06483ab1ec2cf1a29571e0e1870d01aa57ec68a87090f820024008880b05a6344cae39362ab57070c06a95f32c721c2438687c10e6604ac0088d1f096e2074afd85eb2b5558e606a962d80ba58a62308d1eabe7070c0038003007604ac688873d26be1f2cae3c5eb2b83207468f44bb89760b5c8b055899a2a01ac384880b1a32553668d81c31a1606e4a0ec1411a1d089616c8224866309d41984daf8bd636ba898c3c9226145de16f9176a32b0ff426284590bd611343e58713007a456c68791951a26429c9e2c2751a2d465601e83fd098a11642f5844d0f961c4c8ca8d1701a6017299dd5fb1a29465622c803d22b64654687515b81a20172853c5eb0caa039c689861305aa4f141398d191a220fbc853933b054a0ac468d80c31a2a428c10984f7028211dc6858d1d065e148c12e915b0c094f1668985eb1a32429c16c88171a294a563b691370f961c24226800700c149b694a81c70376346c68795db24d94a5623080d5098a0b44035872310161c9c85e87090f964f1494a85f71a264d7c6f78d11065600ec02f962d1a16149ca3c885ea52b01ac16884c501aa1c9c3e5880b0e12118494a53c581aa1c9c3e5880b0e1211842f59295a78a20728dbc2d105090a1e2f582871a260b6c183830307225622143c4b701aa04dc2fb8d2b09a60b7c36c8d1b228a452c0628d1500e2084c1438d0ca28b0b4c02a8d0b03860cbc9f383c7074a1e8c3d2914d2c521c8a6d7c5f709b34d8c68941b3a83a112a0c9d1271b6504de68f81931a4604dc68981b3096e136468581d703a207640e58d1b1a1a349c68782d300d2165c06c880b0fb6118426f4d99a28a017241fc45724bd13660c98d23096e04dc68981b309b2343c06c883f0a4e349c0ed81d51a36343498d82d3065e58e241fc1931a461364687871f896e036441344d98326348c25b81371a2607240e781cd1a1a349c68d80d50a4e20fa0c9cd1f0326346c0e98d0d00d2073468780d103b6349c0eb8d0b263604dc68981b3017e130c29385b520ba4d2c85e8d17059a1c3c68a91bb044a34420c9c1931a5204dc68981b3018202b405f82d309b2342c0e881d9039634346938d0f00d203446cc8d17236e1c7c3aa8dae8e3f06cc38f51b7878e4a126ccc4d91a16072c68780d103b2349c0c98d290366030405683c91b3236be0f785910b2a13dc23d8d249b33136468581cb1a1e03440e88d0d00d2076469381371a260b4c0d987550e3f40b440544d9826e344c19781b309b21c7c0978d0d03aa49ea26cc1371a260cbc16981b3017e1cec1fc912709b209d468b928514f3) (q (ReplayFast.packedGroup 6 0xf6c8c7433783c6345c0b08d0b038a347c293809f01d60b7c19b87c50b070424686802f005a01ac0368d150b063482307c5f704ea05920f1c0d302c2342c0e28d1f0a4e0424686809f005e00b413a81650bee34ac0f1806b00da345469082e50b07134432382a302ee12820f1c1611a16027c0e28d1f0a4e03ac3e24165a5964484229410982ca1d1c69581091a26058468581bd00d2347c04f80eb0042009c09b82df066e078c06280e71a4612dc9a591471c4e349a0f1c7471a56058468581bd00d2347c04f84b309a2134c26687271a42349c69187cb03c505963a38d2b02c2342c0de80691a3e027c68b80d30c1e1c9c3e5816509a2134c2668d211a4e348c0f1c4010a4e118422541659a2e034c0b08d0b037a027c034860f22f245240848d1303c634641978d1b065605942c18d150212344c10987471a56027c09b86cf23320d9ca1383c48b07347c0b08d0b0e8e34ac68b81e30212344c1978d1b0db2349c29380d3037a027c034860f0e4e1ea401785830aaa155c69086470941183e0b08d0b0212344c0f1832f1a361d1c6958d1f0986586a0f1cd1702ca04246898d1f02c2342c0108027026e078c25984b7018a4ca44128d0e83c7345c0f18d1b01a61d1c69581611a1606f40348d1f013e03acb0e916a83c7059406981091a26183c68f81611a1600840138137096612dc06293290886343a0b2c0d30e8e34ac0848d1302c2342c0de8d1f01d600bc06182eb05ca346c68a832f06d2078c3078165097a1554690866309411d1e0848d1302c2342c0de8d1f013e17dc26287ff0eca345c0698747065e39f468d47658ffe030c68f81091a2617dc0b08d0b037a03ac09b82d905ba345468d82132c460da419793a10a46399c3a38d271a4a1d9406a87411a46212c0b247ff9a3e042468985f702c2342c0758021004e04dc42087ff018e03540698601018a348c68b832f0996132468d8d191a4e34841ed922f23e134e6002913e8fff058468581091a26347c26281bd013e01a439287ff0bee196a420cd1f098a042468985f702c2342c0de8069013e03ac19591470c03347c0b08d0b01d600840138137018e03540628d23099613246938e891a41042601681090c02034c69c8d168c030424420802d0c02183a742c4cb0b4a163a420cd1f02c2342c0108027005a04dc25984c5098612dc6958d271a460ba4a7c91fb04de0e940624109805a04241738283ab8a099a084c16102b6538c016810901aa034c6918d17230a0b6c942831906ae0fac0688d0e821317ac0848d290c0e34ac14187479a3e1314307c1611a1601a40de845f81d6027c8a342839a3e34ac26281611a1606f4034809f1086345c06988408213346c0ad8d1f02c2342c0108027026e186c08482e9066e117c25984b7018a348c994828301ce343c3848d170e6644e4195963e88bf05840ad861b02120ba419b85eb1a1606f40348d1f013e03ac0108027026e1c94393880b0e460fe43e58709217a1d1c42f8d2709a60314141845f089a10046908e87074e34541b386471d750426a718e9f0c1e1a1c0844e7d85ba0b8c68b8d1501a609d42014e27865e351636c8d1a957b05846858021004e04dc93280e71a36478c1978d1291db017c00282548ec709dc47687628e731ce46d9484385b61d1e016963a8def45ac300c32b04d5078e3a387791cf9058668f81610c0234ac16f8d1705d2344c13a80ff1a1a0bac68d82e51a2a0da406981e3013e3464ad3814100c6343c38483c90f420e8a300c60101fe34340f18069013e589c8bc86099a320344a0e460181fe34340b086011a2e0b7468d82d91a2a0da416d8d130426027c74246019a3e180468980d3098a00b408081030c12346407f8d0d03c601a404f802d068209ac2f595a70df1182613e8d291a320d0413586092791180613a962701a6078c07f8d0d00d2027c8b08d1f2b5256da0f1c161018602bc07f8d0d013e00840138097038206d40df8d271a1e346c85a8e8105ce34ac68b8d1304ea347c71a95b508aa580427b8d2282c3347c0f18d2b0c02009c010813702c2031406386f71a2603fc686809f0bee131455e8d0f036a210a55ec0c72b664ca2421d5a922a1078e0138021026e058406280c703c6346c07f8d0d00d2040c080809f005e1b5436c868d1a4e070455e8d21097e155cb2787268c03347c0138021026e058406280c703c6346c37b8d1301fe3434034809f0c0234ac2fb8275098a345c7408d0f036a2106b1287248c0300bc07f8101020605840138021026e031437b8d1304ee34a43008841018e078c68d8d0d00d2027c36a868d0db2349c0e087270fb2210c6908abd8c863512322c33f1a3115c620087270fb212220b0c1610dee344c07f8d0d0206035419b8d231a56132c2648d1f1a4e15c469085f70aae034c0688d171a1e050c692851f214e335a1e8c3ef1a3105860f18d1b02c2346419f95a482c312cc05881e31a361bdc68980ff1a1a01a404f872522c21c9c893915d0fb2191469583d10992347c69185f7103a004c0b082751a2e576c18343d181fe343469084b300d2027c39387d907a2347a322c4b309a6134468f8d27108634820f1c0ff1a1a01a404f81bf03c60cdc32284b309a613443938d1f1a4e34843ec88438aae210a322c1e3066e03fc68681bf07321bdc68980690206040404f802d1c4e) (ReplayFast.packedGroup 6 0x46641b391172c1634320c9c40109821f0422685f71a2617ac3db917100da003c09b81931a2a39bc2aa81e31a2e0b6c134820d23320d9c1b491171a19078e8b8813701a64c2440595fd1a22070c0e381bf1a1e4d5c6858d271a1a030c7e481fd0b1d064e20084c10f8236bc226416188ca4c1a098c1bb269104a61e481ee813f039c8bb40219a1e008404f8d171be23462010c109026e008416f91fa821301d4083cd21097a347a04fc057013e344a010cd0f1a2e00842598137018a027c68986d9074a346c1e4802101360294a8e409f88863512010c2e905d6344c2218d1a801f00bc68f81091a1a0414083800f0966131426184bd1a56349c690856510321282007c1091a1a0584685809f01d60084013813703c6349c094800f026234ac2c184d3018a064c691932923fe343c1f48d168327347c23081311a56078c693819302c2342c04f8129001e09bc2c1834d23cd064e0988d2b066e344c0f18d270042009c0c98d0f29da4f120c9c00f026234ac2c181e31a4e09bc09481611a16027c07581b70f8904c60f18d27001e09bc09481091a1a347c0b08d0b004204c468b91ff1a46064c4138d0e8327003c0f18d270262345c09481611a160cdc689826f013e347c2fb87468263347c19b8d130bee078c693800f04de04a40b08d0b013e0084013827502ca06dc68791f92b6a348a007c129066e344c68f81611a16027c1258131080634ac2fb800f1a360b741718d171a2a09d433692011a461db43e5934d0c0a34848508d1c8263030c09483371a26078c6938d1f02c2342c075809701aa034c6918d17157a0b7c16c81311a56345439d85f70325100e09483371a260584685809f01d60bac1728d1b1a2a070c19791f4849704a419b8d1303c6349c0848d0d02c2342c04f80eb0aca3484036824b080634ac1758d1b03864762201c1091a1a078c69385651a42155409483371a26347c2fb91ea8497030c09481e31a4e058468580eb012e03540698d231a2e2af409887350faa1c72094c3371a26078c6938d1f02c2342c09b85231a4a04a406a80d304de348c68b80c30b4a2af416f82d90b1e34ac68a85f71b66506c38e41299a3e058468585231a4a0cdc68981e31a4e042468680eb0042009c12581b7038604a46878d1b0b521b643008d2b1a4217dc200840323f2348c40e87c7217a58bc68c44038b5202bc06190b1076605bc753424b866e344c68f845f1a36092c16e82e305d6345c68a8d2b00d6084c2fb82752781092e12585830c9234aa125c3371a261bdc68c832b08be346c68f81e31a4e0424686809f026e45e48a487210806092c13a8d1707b64c041e28d1506ce4662201c3371a260424686809f0806449468a820f06fa4c046889333078e1dec68b47218bee579237bc45f1a36078c69386f72bc9117e0b08d0b066e344c04f80eb065e117c37b8d2b0b06451a37bc1611a16027c07591470c93347c19b8d130bee19540f18d2702123434017806b00da1b2468a8d21099e159425086492021117e19b8d1303c6349c0848d0d1a3e00bc061845f00d601b468a8d2105ca15942508d2b0c9217dc80886c888bf058422f8d0a866f1bdc0b08d0b066e0b6c68b80d305ce346c0e193588def078c693833705c23454035809f05b6345c06981611a160b9c68d81c30e4e1f6438e880b0eaa030c09b86f71a1e0f240e1858f0b2207ba38ec1091a1a347c2aa85651cde348237bc33705c23454035809f05b6345c06981611a160b9c68d81c30e4e1f6406181e31a4e04246868d1f0dee148c69285a90c0242c469085551cdd1bde19b82db1a2e034c0b08d0b05ce346c0e182e11a2a01ac04f80eb005a1bda1a6c1c31a890cde0b08d0b066e078c693826f013e03ac016834d0e42070c68d802d050518062679554869b347c23081e31a4e0424686813700da0004690805d099e1594389858f0fc6164426f433783c6349c13781091a1a347c0b08d0b013e03ac0108027005a04dc69191f90996343c0db83370a4634942d2858f0aca34840368720866f078c69381091a1a347c0b08d0b013e03ac3e2871d00da116c6908d1d0aca4282137c021004e04dc06380d5018a132c69141e3805a078c689833705ce58ec0f18d13066e0b9c0b08d0b038a347c29381091a1a041c082809f01d600b442f873d0f9618048b5806b00da003468a8d2108a60df42f58ebb04de19241a6868c8c0300b4300433783c6344c01683370e72034c68b82db0c0318042f582688e73346c39c8d1f01d60584685833710be1cf43e5914d03c6344c0e2852702123434082809f005a45acafd800d1a2a114c17085eb04de1a941ab47399a3e03ac0b08d0b066e217c39e87cb229a078c68981c50a4e027c39c916b2bf64c7239cc1091a1a041c0698d1705b653642f58600866f078c68988431a2e034c19581611a160714016826b26b2099a0f1c1611a16078c19787651a35078e0f18d171a3e0cdc69585f70e72058468581c50a4e027c0758601248645aa3b2c7651a1e078c68b8d1f021234340b08d0b013e03ac1958d1907b64c0468a806b01a2071429387c48ecb078c68b8d1f066e34ac2fb87650e73347c0b08d0b01d60b6416e8d151a360cbc39c885e8ecb0584685876501aa1804691832f07a2346a3b2cd1f066e34ac2fb81e31a2e05846858527013e1d1e0078d1b1a32)))) (q (q (ReplayFast.packedGroup 6 0x9bc69185eb1a5218fc68f82870697576c831428384e6083c01d86172ba109be0b281619d2234aa05bc5eb05b64d7c9b180b71a464a14b238302816f17ac9b18d15026e02dc6958d1f24da0a1c69340b785b64dec05b8def00ae1e9a084c00f026e11f40b085eb0e4209bc689810926be1824688803b1a3e17b42328d2b00be134426987091a42349c3e0886b1a32149caf4961484df05842f88d1e84b3096401d912a82c334640b0826f017646c2137c0571a2609dc02a826f1a360b4c227416188fa003c09b816104ee09ec6898d111a32478c411821906860d04259833b04de4c3c68e8e8d1a3d058638a861b0506184c14187151a5611f430d813723c612cc68f8e9f08ca1d1c69184c9099658d46908d27080205843e587130696208c688803b00c10d2e20081610f8e1e94036846505b60cac1a886f901a209bc687834b07d2463a3a3c46508fa003c06a87471a22208c10c86a7261e347426c803d0f961c4cae8428388fa0a0c689810926be344430487471a3d1d9688a82688e8f119401d84b3001e04dc95c805f1a421c2426787c11a4e1144b288739abd65852141c7151a5611f409b82d50e7203141418d1f098a1c9a39cc2d50966182468f872788ca1bca304c60904dd1c5623e8137013e0b7c69180c501aa12cc26884d31a3e348469391d100da1f248ae91270cca1c8495c803b1a224d7c68993452402346c68a8661266610f41be83790e291c8613b827b1a264d7c688471d87be343a37bc2d92c891926165916087430e840bc460582f2343226cc4b708ae48921a6cd1f1a260b1c06a84b3001e04dc3368d2b09a2134c6908d2700da1004230834d0e4a202c8b091270e1245742259615065623b21a6c1bb038a343c685834d10d61f2c389806281b70bb469584d11a42134c693806d01aa12cc10c82211a22345416280db0e4a1de49844351838a071ca4e4109826e18148f141079a32041c68b82db059e01acb0c80d10656015c1a084d91a16348c084914f2b1a4c6c8ff927a8213039c09b84b30212478a083c2cf050201acb0c80d10656015c007813705da0d4413c8d191a22587c10c86490e3a017437b8d1d00a6041a38ec057001e00d401e8d1d020f52e4083464987921c2432487a107430d9c1d046f788b6347a324c00f026e1c2438787a10eb6485cacc96031a190d46b0c832b1a2e034c00781372b8a346c1e4864906a234641a083430676342caf7920f26c1192668d8d1500e23434945836911290d46b0c832b01a6003c1b3831507421e8c1fc870d22aa57bc1a88d0a8c0b37bc0738d230b07346426cc32b06820cf468595ab1a35117e13a80d3243d113e68581c323b9088e2628d250596034c23182231a2a01ac2278d1304ea38d2227cd2508c646946f48d1b0682342c29181c3291d088e16580d304464d8c2c144038b92179a196c03b0596034c71a805f1a261c2402b917106590e9668a81b92bf50cb609b82cb261238d468a886f1a25088e2318e3509b105960b284031a2e34a468c832d074a344c13a82c701a6113c2f58d1f0446349423d86bb0c82117c379845b1a3a1784688820f04ae44dc38493b888bf40b469380210c91088e6948d1f0bd605942018d171a320cb41d28d1304ea0b1c68780d30446018c4f18711205a1e0417c8d2707923512227c1650806345c6948d19065a0e9468982751a1e034c22791b91a4a018c388878108be11dc68f8d1d0ee6346c36c8d27205a06ec2ca858088bf2b1c31f836302a20d845598a8d02462a741e4830d064a1a648eb444f88aa088c31f86bb1a490e96057860704da0d041d28d0a82cb13346948137089e100c68b82c71a52117c68c832d1a1e034c26686051a4a11ec35d84f70c7e16942f58d271a3e40b40dd81650cb7149c324c1451a1518166948d190806345c22f82c7065a343c06984cd026e14bc11180630e1e1c443ad87810c0a11dc68e803d0c921dcc68d8dab018a196c03881b51a19196e2668137018a355c084913e8c930bac3b98d1a8c0b034c266813709ee2274a498591018a0bac68d8129837204a222fc4cd026e117a2c1c2751a250cb6266813701ca0cb422fc275089f344c221c2e90c0e4dea196c5831a4a039406984cd065a113c68a870922e2117c68982e90885160e07284cd2391117e09b913722460504685832f1a360bac1ee8f66865b0394266813700e60b94a8791730226342c68f832d1a4a148c03191f308bd0cb623d832c88bf21ac6908db90c8e17ac9558dce888704dc02b860710de4d5c68a93091a21100e16f80e7250a430c18143e994f2346a1a6c51f2bc509be68f80d11a1e342c13785231a4a0cde0a68d1884df342c23e80d31a2e035469181370506347c232809b012e02641378d2723f6015c68982770be2583cb06844c84df342c1418d1f08ca026c04b833704de594402b85f11a250cde23287c70f9642f4389812f0b6a0cac00195cc8507034c68b809b05be0b6c16c8d2b1a2634542f782772402347c232929484df04dc06380d51a4611f40698d1722ee34ac0628d1f099205842008d2084970b6c14141e3849634540f18d1e84971ccc32a8485234e4d8c195834b255a570c68541e385ce1f4c8b884c103c64c24688824b26ad078e26087b71cde15543e98d1703c6092e2f5865a83c70b9c3999171001e04dc6f78269041a) (q (ReplayFast.packedGroup 6 0x34440718d0f0372039c69184611d1a1d8c68e8d291b220fac68a40db801e04dcae7813880bf017c68f40b7807a119cae840a3836e343a02fc00f026e017c0518107156e04e202fc00f026e078c19595d9032602dc02f8d1304ea0b1c06d8d2302c2034c37984631a4a06dc19b8d0e8447132416a41e380be344c06d8d2302c202dc13a82c70326034c379845b1a3a118c692845526da3444ad18d0f0286342c0e290ab1a4d064e02f8d1301b6348c0b080b7058e09d4069800f026e041c09c832b04b505862fb85f102ca34aa083c0db1a4602dc02f8d13058e09d40698d0b1a32041c2f581611a56059423287270986349c01081931a8a09d4197950d0ed244dc85e8709272e000c19841938a4605346924161816e017c6898d0b01b6348c163827501a638d4262860f08aa118c2938d251a4e057e2d290a8820f02dc02f8d13058e09d406981071a5617dc26286c91a724492083c0db1a4602dc02f8d13058e09d406981650be211948ab8d211b723454afa920081b702dc02f8d13058e09d406981372b6a0d3423084b71a56036c68a807305ca031402a8d0b02be211c083415f8386058468d40db80be344c05b82752b6a34ac1a680db1a360bac0af81611a164a040388d0d0382586a0b0c1c52c35057e02f8d1300d612dc23080b7058e09d4069810681b7017c689821300d612dc23080b7058e09d406980db020f202c55c40db88c202dc02f8d13058e09d406995f70386110a02fc0b701b60ba469595d501b60b8468a82e91a5602dc069810708aa057c688805f04fa34a468c847b08ee347c6928d1d232a088a02fc45505c2345403582e71a360ba469582c301a619ac69484771a3e3474262803d00be473438481c7037e06e40c98d271a1a343c69085ad0c01057e01d827900be1c248b89308820f036c1748d2b016e56e468f80db05c20ba4695810705ce346c06180b701a60bb40b0815f1a221dc419683c90546343a0b0c2791a22057e10c9312820f347422d815f01b60b8405b82ed020e37a4b108d10820f347422d803d02be036c1748d2b098a0b8468a806b05ce346c16180b7020e343c0b082791a2234640a6822282c3034caf691cc82bf036c1748d2b098a0b8468a806b05ce346c16180c3016e034c2f5860304c2058469082d51a3a00f41fe845b02be4ada0b0cd2b1a2a01ac17684850802194c0af8ac908b6347498982bb150d057e2f584c501a609e46888d192626347422d9195089a34948ae814522c2070c68540db80ae02dc069813701b6348c8a98d2100da347c0af84bd080209f413c8d2902ca344468c8d2b26ae4694705834106760d0c16585eb0c06346c685868d038645848ae844d08c6116c692850b1a39057e06d8d2300ae02dc09b815f1a4e132c062847d02ca34ac0b08455065a34449ab8f0d1171058626584f72c0222720afc0db1a4602dc0af846508c605946928d2b02c206ec0e28d0f0286342a0b0c2cb080212f403680d3001e04dc8b0915d02c220dc39c845282c30b2c06992c70e1217acb20415f897a01b406d8d2300ae02dc069815f02ca34ac16581610df247342f5803b26ae34420b0c1c71a36078c55c415f816e04dc23e80c5099a34ac2f682cb2bf2455a06dc0b705da036cae98d2881b702dc06d81098c0e575a06dcd1f016e0bb409b95e104d2036c9bd40b79a2e0a1c30981091a52057c1a58d1f02c2348416a8d1d08b6347c0848d290696057c0b08d2105aa34741fe81651a56131405b844d044a45741e8824d060e346c68782d901a20e9216ac47705fd093668f810902be059469584c51a520d2c05b827307a20c046888d191a360ac485184f708f611dc0a08d251a3a342c29183fd065e070c12641619a3e04240af81651a5613141a580b7080205840688d0f054611343e19149060e0b6468a8213236d08962628eab066a084c68882251a290a8e22a846309ee16cc692416180da04240af81651a560b5468f84c507a20c1c68c82d92a9a345439282132431057e1a58d1f016e04dc69182a31a42057c68a80732296478c689835100aa342c0b086fd05a60fa20b0c1b7038605820afcd1f016e348c1518d2123a21f24893860902be344c1668db3089e1bf4221c32b2b5a342a0afc6090502347c05b8d23054634848e887c30faa0d2c0848d29026e015c6a482db11a6110c8f1865325f634ac03882d11cde343437e815f12c918261518d211a3e348c3048613a31a344a304c0b723a21f0c8a48213238a46dc69542a39a3e348c25b80d50696003c09b807523c6344c15183511a2a0c1c8e28d1905ba34ac68d954d2bf61d9c733832b065e57621a8c13727ce452a151c34b026e01d48f18d131a3e12dc06a80b706a234ac16f80c500460154685844f1a2a191c15183ad228a346a227c4b701aa34641ed8d1b2a9a0cbc1f5d5fb0ece36ca1a8c4b708c2035405b82d506a209cc6888d1907d60f6c6878d1b03721bdc68a95892bf645746cc43e9abb6346a1a8c0d52b650d2e0618307050f353c68c428388c25742137cd690e11058638e8d1a816f02dc689826f238a0582137c0b71a2609bc937816084df347c1a88109016e344c1378d230bd60a1c69382830696590a141cd23096e115406a81091a520a0c68885e1054a347423f8d1507fa01acaed8d1b268a457468c865b08950d4608480b71a26) (ReplayFast.packedGroup 6 0x12b420384a085ab1a4c66c42b59bfe0e02152c6930d22335a151c69315b10a1e34986910cba335a133c07500ae0ba491542618992129424e425b80ea133c99b425789ce12c212ad3af0a31092e0ea9458846b5244326422587260e2c0bc41e38c3a2f420dfc057037d064e149865082cb124c3284161895612bc09bc0e1011d0496344868106a9042625c81c71015041e175933c81b7035c32440a587260fda050c1d3299d017e25289fd003e470201ac0d92505008602694b8801f03444e2400b81be0aa499a4005891a4ab2001c00b0656008468980db1a16000c02f800510463444b0b9630800b002c19580211a26001400180a500be031c68b80e905960b146958d151a3e059484695dd0c3617ac3068d211d1a4f0cad8400b8042344c06d8d0b000a000c02f80c7001e002c68b80e905960b141648d2b1a2a346c68f816504421194a7e81072c9a1c22005c0211a26000c06d8d0b00be028468d800b1a2a585c68882190495002e0508d1b0042344c00580db1a16001402f80c7001e08840838d0d23b600d401d8d11054a08ea050c05f01ce348c0108d130016036c6858003014a028406395f300b61c24ae39402820f4d04ad092fe8043008468c40a386ca1aec0a8402180be031c0108d1123761c2c3ae820f0016027601d82348043000c1698d1b058e345c1ed82cd2c11002e001800b1a260b1c16982cd04e6345c68d8d151a2234641ed96068017000c052805f015204dc0058d1b059258cc68b8d230b06078a005c003014a0272002c00300be038c68b82c91a360b1468a82cb1a560b1c68980a501b6342c68f80050e125874b09400580be038c68b8d1f00060b2468d82c71a26577cb0840038006347c06d8d0b00be12dc26284c31a464ca469580211a4d000e00580051a26000c04ed5c501b6342c02f80c7015e099c136911d1a2209e468b80e701c6348c6878d1f024a209a001c0db1a16000c051800301b6342c0e28d2700160014689809d02c2345c02f95e72651000e00580051a26027406d8d0b00be031c89f80030076451c688832b0325027606d8d0b00be031c057800f026e01ac034809d0002002468a8d0d00b608841be93410e124bfc399812b2b420f649274005820e017c06382251a2e09541e3877d020e017c063805b021200040024255844a345c083800b04aa001402f80db1a1606dc6879329038a349caf3800a8213017c06d8d0b036e343c99480c7021100161128d17020e036c685805f018e202c8b0913f20ba1c243b3800500c6095c2228d1e84ab036c685805f018e01ac034809d1a2a343415a876a844b041c00580db1a16017c06380e31a1e06dc3b58d1906560f6c0b0806b00d256ea0b0c0db1a16017c0718d0f036e039c69180c710161c24084d62900c5041e00580db1a16017c063827504ee09cc68b8d291a22346407380e307b6348c68781b7020e202c8b0870922ba58e40038003228e0944ae0410781b6342c02f80e31a1e06dc03580692b7a041a005c0db1a16017c0638d1b0386002c68b80e71a460424689832f283209dc9b68d2902c23442084c00b1a2e042468d81e39046344401d805f01b6342c0738d230386031c8d38d152bf61c34b1c400b8212002c13c8275044a344410c8d128017017c06380db1a16346c0e1800b2832344a005c109001600ec68881938432017c05782668017036c6858d1b0386017c063913f0212346c06d8d0b00be02bc0358001001634540c98d11043608940f18709226e09547058d1284ab0cbc12a422580be02bc13a82671a25078e02f80c700b5064e08480db1a16346c13c81931a260cbc4474193ac96042606d8d0b1a36070c02f80c70156003c19581931a26078c035806d001234546908221021234746e08d1104b6348c073822484b7003c0358d15044201b4690805f0156370468880090656036c68581c3018e160c112c2251a2d09362d48600844b04ac89693b88213078c00480010656036c68581c300be031c0848d1701ce348c233936100b904260f180691a1a01ac68a80090656036c68581c300be003c09b81092652343c1e4812b23261cec0c183f90741042608487c1049a4d8a084c709255e34a4084936283c70cac06d8d0b0386017c06380af10164584384875522ba4534112858303c6345c68e80b704f234449ab824d9a3e17ac26c422581b6342c0e1805f018e003c09b8d232652039c6878d1722720f248d18d0d2c0a56620f1c0db1a16070c02f80c710161c2405580a9001e135c2c18d1701d2346419d8343037e3444aef8d1e837f086498741938656036c6858d1b0386017c063941926da09dc13a8d111a52345c0738d2302c3041c40591470e12000cb16410780be039c69180db1a16031c03580091a2a04ac6c890bd1a3a1c3c60a40db801e04dc09c95f101b6345c68f800f026e04e455b832b00be031c1238275058e041c2fb81611a56348c074846103f20504031845f0e1244dc8f6825500161b6435291611a36380c0df8604820f036c68b82c704ea347c007813702722adc02f80c72b521bca06dc00f026e04e406d86451a35036e02f80e31a1e039c6918d1f001e04dc09c8ab70656031c0dc80db1a260b4c9b68d11020e17ac2fb85f11a5634a40c98d1d2bfe3054690870d1b724cea0c9c5e10c76590c23c89fa820f017c06382d326da))) (q (ReplayFast.packedGroup 6 0x170c521839514dd29762a492f494870e54534887f110629745328a4314a929761ca8a55072a29742ba84fd11ee293429885c70d8610cc8c19241095e136c24288e694870e34521477d8a32179c08f877c97a70a442eb822a8b870e541c68a350b862972538c5492215290e219955d28d9170e5388a690b86042c5218a6509fa15d45378721149a136c29893ca9487140428c8bd314a9170e53885c3148629525e9c43314dd290e5378a73086618122e1ca4321921e0c877869714d20c3c53284fd21161bec2428a6f0b8629545398eb323052f466ed84290c7d2f3631f9272978f057453c4bbf873649dca834bb783aa05f23cbc39b0f2e29e25d5c69521012e768809110971f1a4431286ac96ff18c4a09432d8d8619749d5832d2a8513e631384f896e710a42014b0189a21262563c1cd089d2af603782ba95730574a2090c8941b28349534ab78d520d923bfc0d705f21dfc0f74a9b8192493253cc39b254d28ce3448319286d209675f8ea31d6220947184a0f978628c40f28b8a94170b4c1678f6c93fb4e142b449e3820258da4e2c117023e00ca239c6af10721f443138472934f04cc6c64811836a204238ec0e50e3924ce0da8932825f06dc097448f891e55c248cc38d2a25245e035952291ff082496c4819805a20621d9c0bf076523b613a93468bfb15242fe48d38dde48fa41fc4b7107d22fe0739270917301bc8f246118b9e184244ac21f24a121be0698f0890d30324976485f806e542a425c4c9141d211e28f88fe87eb061443443af86be0eba1d2c6e707e906860d083a487a306541e8484380ce35020c0c1d1030121060709548906f086c6ba4827877a53ca411c38f2999188e349862290431a7c30c4819803642ea1d9c3b3117d20561c58f0482eb16340ba424b8aca092a3d5c04f0f552046065957e8fff06f4a4147e783ea0fc23ecc04d080e129c21d42ff89920bfa3e9c565216d1f26172864725a51f0e3418dd28f533574231959a8f4b112481047a389ce10a4255473b85ce09b2390c549134d0c160f2830483c71e945e98721176e2eac3d28bd30d26078c5e385330d5620cc3a6883b10121e8c51987c317a21e945e986ab107620240f18bc70f52078c5e384db0e762e723d1c1e3178e1e945e985330f462e3c0f294e90b4616742b984db177e4bc45d58b9d0a02056c213932e8f87078c5e38bab0f86136c3e447c397561e945e9869303c62f1c29986ab10721f443e190830f93516c5ce47c38f4a2f4c34981e3178e14cc3558b0110661fc42098d55090a422c9fe8bbe8f4b1b943d28baa8f53168c0ef956916011e965e687a508664ed23d2cbcd0f462e3c0f18bc7146607943d287c30c6a1ea23e1c7c30d0254c23e1c7a3171e078c5e381e50f4a1af42a987a995362e7417a84db06091e9e2a594608f4b2edc0f18bc70a622e74a2a8bcc8f47430c58043f38dd20fca3c9c69911f91df608b86cc8ef7460469d47738d3e3e749e8941305d2382a39dcbcd1fae2eaa315c5472215188628092a28bfb047c21785168a57098c11541e38e762f4c0f18b9d0c5634b431a8bcc83c71cec5e98773176e2a6c31586210e762f4c375869b0aa2282c35e8b8f03c60bd432a8e3b07320f2c3d7879310222f3431785fd17a1078e0f18585177e13f454d862b0c421cec5e986eb0ae62e3c9ee852b17a218bc5e6452b85ea14ac40a88110fce2084882846d0ced14ae34d84450a5518ae39d869d17a5188639d8bd30c421cec5e9861b1a5a18aa3bcc69d14151dce84b8b728ee3150c28a476da12e04e23b5c543212e1da69cc925d0a291d9e20e851287cf0f9c35547638a8a4ba23a3c6a527520c541dd8fce8e772c040f18585177e2edc27e86930dce15cc39086ad10661fc42ad92e5213e2dfc0ae8a328e73171c8c141e38dce078a310c69f153618845e847278a9e3e8a315c62b17391c9696e92ab25e518ae3158a9a8e4318a454d471587364a9c0c28f0083c715142de81e304122e3a0f1c5bd03be1c5483186df08be2f4c35281e316e64854580838d25d60e6c5bf47158b7216f46e5891712321c7438a924b17a51c5648c89171b9616f42dc871d0db61a3c9bb871503c63d2a38ec4cd020d1c5693585bc8df30f049d546f78a024a8491646f38d160c5418b817929bd19ae2478423095d196e2c586612031194e32e92ac8c9301ac8ba46458b6646f230fc51b2436170230bc2990455184e1b093f286d33db41b48f8287e70fcc36f432d87320cb2307c6e9071654e2306c5331a7518260db81ea8c0b14042498d8f0a31180e30390ce87eb1a8c2c386650db50fce37483f507e653b436e460185ce499a2c1c6ef25b5136626185950a3e112caa8853a88bf1a8c36f444fa44e1b7a04dc7c30e16112c04d805c8887132424c43f981824d4a1f5c38d05265594193918887d303e40bd43db8092474a1e8c0f9039205ea1d2c0dd074301240484351900615621a6c651057e13449d7434b8c3e36921a1c34304f209cc77b43439dde09d4776433b86fa368219bc293071a0afa13dc27b1f7609cc7b5427b84ee09ec79f43358c524e2c17a9196866310d428c432d85020daa151c69319a60a1e14386930d2a19e434786e70dba2fdc1cc83bb076230dc63382a319aa0bd41e587ad0f320dac14085ff19b10b561ca81aa850f0a1c16a42e18962) (q (ReplayFast.packedGroup 6 0xd0c19983071a850cce089892b06863b64186889b002e008c1168241246e23743c189a50f1e1a64128833307321a74372906327ba50fa1a1c113132a0cbc35d811311361c9c05d80ab00ae015418382f51342237437d89a484ef09dc197834310a509de9e682770bea214e2a489248beb09dc19783438c6a0d9213bc9b5017602ac18388f310ce17d41978727017a02e402b8549221229c41b2868311861ae442781270b1e113c9728885068607942ca885304ed23ce2a484270901225e1868baa90cf17d41978147017202ac105814d25ea563c4da45f5912e10144798f1d0bea219c2a980bd0156015408e945b02a207f442784f5024e36e429385211fe923ce202945b138223be372909e912f0474390872705ea22ba43fc395011a0b0213bc057002e008c7be827304ee3d3c9fa900890cf219c4ea82530c6a2722433c55313a9214e17a885290b7025c02e46fb84a239447bb85231ef91a6e37394488beb0d941974405956e0cbe1978867017202ac02a85490e56055c08e820a865f219c02b80550a9e0cbc20287c312a91016202832f12020154433854f02ae07f4395810b125e17d2197c05510ce153c0ab81fd03be1cac0858727080a02e402b86fb10b61a6c19788ef06a61f0c78983992b3e23cc8738b9d12090cbe0ef88670e4e0cbc1cc8f0125d6148c290861b204a392c241469b90ce1a6c725847f085a243237dc4050d260154433854f02ae07f4395810b0be91a6e02a8e711cea147c73b45f58e4e077c02b80550bea0d4c352839906b20f3418592fc8beb17d4433869b08fe10b449c469b90ce139c49645f58dce1c9c0ef8867061a4e0c84087850c361eb42418481079a392c44b440590ce11549f9805700aa15243958157021604740ef891b215e16444ea887f128a0c3434d93830f06249c1cc832f1ce2394c73a851f0a3a14fc80586fb0fd2392c2fa84050f822074739492782161c9c9f98fad128921fe08e887f1236042c05c805700aa1f0c789959f12ce439c864907913cd225e216839908be5412433c727112e4fcc82d8927109e3844089805502ae04742978867132a07943bd8e3d0a4e3c42493c0550a8a055a44bc1df112e104c9f9905b022625ac49589470e5614bc2a29093109e2654493883b0a0220242ce899892d7225c209805700aa1f0c49385450a25249e05c80ab124d225e08989a10e4e4fcc44b896b03be015402b835307321f0c82d8113132a25bc395852f25dd25be08981492a52264a4b5c0551c22055c2a28511023a213c78781e510cd225e02a889702ae044c49581df00aa05544a3c10b27e6416c34a87271db20c348408f9504fa524a44bc11313424fcc82d892b0d2a14bc357883b1012225c0ef81490a8a213c4ca859d1332140428c84331325225e9f9905b022624ac34a852f0d5e20cc3c28e1102164e0c76c432f912e015c807832f0a463e3244bc055112e39b42919012924f4c8c105489780ae015444b48f980ae528244bd00f1cf51c9e4b58727017602ac02b8017004623e44c790d30c6a225c183824127ad23e647c896f130e1c9c05d80ab00ae225c1838b8f27ae20cc116878522f6251c4b98f13124d25ce91b88f892df3a7c39380bb0156015c44b83071e791c9e44b8979017602ac1838eab131e25cc4b78727109e14cc4c0854912d5260602b8fb68e4f1b9c4b7872712d525be4b58eb312de563c4c0496f92d63acc373814723fa25ba759c96b017a02e42c7854912de442c4b54eab92d651544c04e9f8c62260274ec0571d23173c744c65d202125e62b9896b12e63a24427857512de29c44bc4e8992d61b9c393c72712dd3a1e14c83869cfb0144a1c4e79852625841c286890d8a1b3c9704e678a024252732d29f251e4c1271ac68d06fe513a497c6930d2a24ba4fbc58b25e1232646489f720d138c6325865105ca513a713c65d1f390fb621983ec9c3b10a42f147a78d421e9a6ddc0fb0a1e1eaa47ec5cd04321792382c39b11fa1c145c7400fa072409c26190271e2a40cc0078e789a7b34f46dd4d4b80e23bca69ecd4b0316061469e4e0b9e5e166483e41b39b221b8a006d48f001a06ca6ffc1b703863c626a3c06700da351a6f8c561099e52d2692c5971a49374e26284509b9f0e341c04dc9a12214626e0cfe30a463f8228bc6870a2d36e673185931cc936ce4e285169b2336442c747b990161ee220cc047083136be023907a9b571b9ca814da58d1a141e2848507006536660db812a9b231b9c36e4d8d807e062403d4011802210626bad285018634426b4c5c1039e16e238ec6e71b6216f438e85b89abb064c26892e09aaf012c1204d49840e03a26a2c213059a0a126a0c2cf050934e61fa94dd1a2934b62eb82910c9934ae1c6829305790ad615a83889a5301cc70e4d2780d24782692c4b501b204c49104d2383a60dec6e44d21815a030427b4d1f8baa175c4e24d1d875a346e1c583809a33346479585931e5934662ca8f2c9a2f1b74a7686de9a2b00e4068805a9a2701ac16291609a23039c27b4d0f852617fa686c08d2199342e116917a8b870e542e18a5499a71a942c28db0982b0a4411545c3872a170c53748838782540a3bec6870a02140ca9f84a08b87170c1ca887f110655743be8239212229a62a295288efb0e54219887f1106460c343877c948754a434391828b87) (ReplayFast.packedGroup 6 0x15141054c9f82d20bea4ffd1030a2a1414a454057a206145428d85050a0610ec4ff804d00ad273636f94070db9269610b89a50dca4e944e649a5934a2cca30fc11d0dce07f42a2861f036126964e6838f242a0474642808d13ca06bc0ad89a493ef05c494889f70dda38da5d5c49325212e7691b9383045a2ade08589c8939b27344778b3294670f046d54a058d3a1c7492549ff9cfa10ea4f3c4930ca527366d389a9195232744e689d58a6632324e6c11d185232a462c8b9b061e1ac47d8883d045a1ed46428b3313934be492d887e938b197484d49c1852219421b6c39506d926d617486e28143530c22780a10dbd26be90282b89357327c2998c8e934b269465449a98dce06a24d3c6870c3106a6a658763023a15140fe851b0b8216f402684a91b4206a24d2cc9d191a4b3464b49a1875a1ba49f4944b0db92666720817b063a4fba00bc0171b75265600b8dc89327005c694498f802e352a4c3c0171b49141e00b85068e3b005c38e4981802e36ca4bec0171a3d1eae00b87aa92f3005c68b4973802e27124b7c017134d25ae00b8a328de7005c37943f3802e0fca12dc01704b5259e00b8d8692ab005c8a94021802e00824a5c017261d027e00b809e820f005c0834947802e55b24a2c0172acd24e600b949e8d9b005c366492f802e375a496c0172a35090e00b82429257005c75e4927802e50b217dc01705f5249600b94ea9237005ca7c4913802e26ba411c0171045243600b901e920b005ca524901802e52e247cc0172919138e00b84e291bb005ca4b48cd802e40c245dc017267d22de00b940e90a3005c428441f802e107a45ac017229522be00b9338914f005c98f48a3802e4cb244dc0171d01224600b92c483e7005c0f9488d802e47e2445c0172169221600b91fe818b005c06244e5802e1392019c0170065219e00b909090a707947d4484f87ba4b823bdc5750ef51cae2e794e68e4f02fc0568303075d0db604682be86d70c3c3568833107a1e643da836d06d60f2c0ae828105da10c452546fb8d0652d46f892748ddb0e3473c46c185264ad40c946bf88724e5428c45f5a97a46a22a9c55306fa43c22a9c4930db2193a241c9151c561a1c2498165252e15b2223c63f0bc9101600b85071c8600ca1fbc5db0d190f7e34683dd802e467a1eac0170b0a36fc38e8276865f19740c642778b0a4c320a7c3bd0cc61b72093c65d26ed044e24989150ada42742848178817b0ec46a840ab8b0a53c202bd4d30361009631d82528047038c76a4017804a09dc1b18017215a009200bc0170a86009200bc277004a1bb400b8057029e154c3604017802e044c4d04017829e00940938573109e005c13b80ab088e015c47c949300460f7c83140ab804a09dc35f8057804a0d8c13b405582164202012c02500aa524c42988ae80ab015c02a847b0155015601288bb0c36009413b83d51116044ca49832f0d221ab44198785017a0d7c44693830216015205ec88b0e564ac405e43d58c36015c26b8025015611dc96e83d5114e213c05c88a287ab139c4da40bd84ee4f1c44640bb885a100a02bc0ab004a49242a480aa80ab152402a83d502aa053c02b40aba9260096012811301562332012c025015602ea05cc53321ad02ae861827680af09dc37480bd01720154055402580ae009421684050c7102ae0a8910307ba4f7a012c277004a1ba42a4814f017a02e496e858f284e1b7a02bc0250a9202f405584810906109c27a402380ae015401182731df2034487540239de23d642cb8f56802f005c3748276802f005c011823b218209da05dc0bb0156015c00b8023060608ec9eb43d584ee153c9be4025804a09dc2fa83d524290f9670d8f3704f23de2012c2770bea0f942a78727017a009437d858504ee1bbc10491fd093202ec02b802307ee0e446ee85c10536350c23b88630d0e19445a143e587ca4852393c58304ed1bee46982768beb153c13b80550412055a1a1c2731ca10cce2aa8498865f22d4318889a835306ac72681a884ef0ccc4578023002e0cbc13b8333048217d41b080bb0156015c18386391a850cce13b86a5068609dc393805700aa219c17a83330f0a1eb41e5839906ba1a2c88c854906850cce19986fb065e09dc1b0891b061e3c4c4b346fb86860cbc13b83610666246c192810b0e410cce43383430df6186c2fa82770e4e015c02a888512260bd41998891106620f43da8fa90796077c1cc835d0d121e1419288b7021611e40a848b79f820c8a448c6ad0d262732442c72710ce0bd45c7883d0f6a0d0c13b805700aa0f2c1cc835d0d16152488c486786861bec30d85f5065e09dc1b088bb111622d434886ad10661e14433822d22f63c4c4484867885a100c45b46fb90a60d0a2fac34304ee1a9c2fa863127a517d619782770bea0d843938a05115e18a417a87010d2627222fac27707320d0c4be8631080b3a744ff434386863a744d44343865e09dc1b0905b0226226c1a1863f02262684116872700ae015413c85e528261a2434089a506ba1894348934e86870cbc13b8ed906c2416c089889b068610144d28b8f10661e148bd8f131295101608986a727a626821a1c61b0e4e0cbc13b8ed906c2416c089889b0c7e0bd4353833306461e3441e94750d590cce02b8055061619e4727427784ee044c20289ab113624ac05d80ab00ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ab441d880914a6330c63f839d83ca0e747aa45178a9210b428b85e6931b1a54337898d0d5a20cc41e87850f6a27dc5ce81e293ef3cfc4c68cc90d2a19bc356883d0f6a20cc3cc8395023a38f40f19553045a47a46618cb3191230cc26d89f7017232f24c6c98d18c6047463c8fb7846610ccaae8fad84722652656c22d2aa5261e2e3898699070e6c87f4c7f98fe14dc29a8cac98ff31fc2998c8299bb14dc29a8cdc8a9f153c2148fa389ce11fa7cac6a90c7d3de631f94d49d2f58dc74b86de8c3f187c4d44f59823a0e34a628f5912e53dae1cd8a79030a4baa7a5cf4b2592336a7b3d5912aba3544a944f5986360a3c1c390c707d13cfe79f8f578d8606a61c781a89e9714d41b5476383fa0e540d8808725f21d8c2a292d69e7f07f408e854503564c140a8441f883e179a79bc501294e4bc2797c8670d163c141478247206a373a795c22d021608ca78ec5e127f13c6643f802306d93c5609081190d993c4e1288b8c9e1f4fe448094889e1302040624e0d89ce218c36184ab2b963832782c867051e4efa780c38d24293bde315956a82e7009c0b94a4b8dce292a6c6c0cf1b191c1634887049d030324993440d899e103270dc0d91c3507b606c81ec90a3351c4284ccd8d0a3332360c38d0d81206601788189b931b9c6e44d478b963a024f1c0691a8d0d1e1a389e29de7140ca35434d869a1932379c3190de51bd626286f4928f01bc4a34827817e209a3fdc1c10ff51dce31787729de3035cafe4035837600d22c0c4c30b01096613982589dab535cace4e1b896e443a0f6c1bb03d925169058944924f50244934ccd8d163b548734b9b8a1e1a32451c3bf077a228a563cac71b610b5608e82d48cdf19bc5cd49878d46261a337c66f1c7a386a184c2b306111bbe2a786ee8cdf19bc70d861b25ce2e6a377c6ef231519c6377820923f919be30e86710cde377466646718cde23dc70d466f96be19bc861867119fe31e45368ce30a660c12777c6930d2a2fea776c42f009e146a750c8670ecf152428a85490ece25ca0ebc1d903ae1b7a6dec6950d22303a6a6d17b246e2f6a45bcc3f0aea30ea0b9c38d005e006c49388b7051605cc0624d3f9b7a34fc6a68ea097fb1a445fe4e9f8d0e50843664e4b8a924b725fec6930d2a2ff270dce1b1b5938ae1ca94a293fb1a044fe4e1b9d3e386c3548c291c560d9431385c71dea186ca6a847d29c200cc2f2822d10ce178c5f686a3282a005c3469165020214bc0aa4e2b8c4e3a7c70d861b0b8e179439b822d282a392c8b286291c553b666dc91029dab16146918db0933307544cc4ebd88de11948104e4b9852513270dc6a91b4d30a630d8c290d4a386c939842d1c953ace05f93f69d57109447c47f589fa1fd2725cdad0b8e11f430d94e11c96178a70dcc291c3630a423e861b1b5a171c74f94d51c86178a74fc61b185236b42e39531168538de2ef8e369d3b42dc36d49fd8d0e16144fe82769d03108c2f14e7b8786572273cc5ff24aa198424c4269a6c609a273bc6a51ceb0d7c1aa4e738096013c0d8490d921a06c2738c6a5134a1b74174835c9c8710947214e6d82162652727c5070ad139364338d1684d309a416d82b89b5b189c6d64e4b8c2a098c721c5c7087235b268bc97329dd16fe06084d30b72345c2df4235a6c608d271ec42d279d386e21685491c3538de285868c9c572b042998ac29c37186ca70847d0bc61a1c2e689809c2310e43664ddd88fa186c1f6d4e108660fb42f18dd78b9a25ca6e4c6a50786162436f4525a9d2149487d4dbb883a23e26d1d0df1b450a7e14f864e99434cac6504db98a02363a6d9c5010d1936ae0a8833f02b1361e65480329adb219c49c4359829a050c1ac43b9878203121dbc3b7077203126abcd510a2a144c21089729aa3140c4338973086a146a2e8c5d30d0e17444b985149a970ae46ab82bc9953545c28a4ca783b60312652d26309a637da05ec35f0179156e373855a89cb16242724c9d8cce199406249d587622752614cc291735325e0998032990b23743464c598c2238e4aa04c298c3654dca824beb8d2632ba5cdc62915d527ce1c689f28877021c21d4b33811a06b202bc057011a27fa562cfc906b9292e2c48d6c8c3f0e3c30f477b8a661dea3f7c7ef0abd234e2c288d2941b0ec46fb835f013e0fc24eac6a506be0fca4d2d5090db90dae1b590c316650dae62c89a50dca361c1b549a5995226941b58ca71666361c149838d065e1b9c9d1834b194a32746a58691045a3d5417680cc934b269452549a385ea2b021b5c36b18b11cbe352872e86d726946a8836b0dca1e9c4d186e50f4e292c6148b9b193a2fac56281e505ea1e5c7ca815d0216440c64b49a3934a292c6d58c29134632345f58c97140a13f41cd815d0ae62832397c3991b611c76433851486d735444d2836b195232744ea872e8ab71c7436d436b9b5626946148a4b1952325c0ae8b9b190a329c599836b0c3654dc1a5436b861e323427e869313461b9c356908106d620cc085839907361fc428a8beb0ab61a0c9d585730e3936ae37385012206439c2c290989b4b1a8c4b3868c9b0f4b94599472f9952292c64e8c8d0e5e07943498d7f8ce240aa6a8c54b134a14bc2a28da70e5f32a462c8a4b193a1ac40f2872e9a9732a45cd955317d534a69b88d7e9a3f1a8c32e86e29a2f) (ReplayFast.packedGroup 6 0x111e352844718c51d1e352831507760e344a28ac5224a1d1a1ebcdb70d5215141eb8b43137e109421684391ef23932631c68d1bae1452292c83d0f6a20ec4048cc318c614945294d53817a2d0c66f842d0bce446434385cd0b96260266fccb30a6a3222650ccdf1941192e3258df10dc534fe131835c89ab44345a1449f8d0e3c5428c40bd817a10b42a483d7a962144a092c49f09a902f638a80bd02490ea600d812129150bf61d78e42824b049488687151ada171c1d482fd0bce4b041c882bf00e6171c2f386a71dea109437988dd1d760f5a1d4cd6d0b8e049488687150d520ea4a6083af26d6390c8284d3d9a7a354c8748d3e9adb049488687150dd20ec43528df705be5422379c28f1ad9049638a8125076237dc8a183f12826181c1a99487028604ec28a452b876244421d7c3170a550ea6353831507524bec9148d771cca5512092c2172286443438a83af0dd20ec43528df724c632944d2911107e20ba4858812506aa521c2f386bf0de5450e1af8714a22308241af83f087af0f5c6a78354a21b36dc38a84030b921094ab184391ada197498a43f387621a941f94e2b917623e443380330a2238aa755cef51d551ff62f38f151e0d1c563fe910d0e2a430c5a1510d8d52376c201842d214742ec31f4bd1874a1974351865304ee4eb23fec7fd085a428c5e883910bce1a1c2e585cd0bfa44444c04bd18ffa10b42018b42930315244c047fd8ffa430c8514bb1a21a2e3a3fecb431bb61aa431f8bd1168508165d88537284907d60fa820522010d361c682930699141e24993ff02ca0a4401985070ade245408287fc8eff0b241e4877ea27f0a4469692550cbe1262896d561009a0cda5d8cbb10a6a2e62895cf951bb542ee2e490baa147079c8518bd11bb505560ac8155039604e2851c1e71b6f376c20186a9214530566db8c14a24f4d8c12f89ae958b2b149dd5125a6c650d2891c61b1bb619ba2b3d2850ace5222890c29106992ca65948a8887cf1a4c1f3511d919a12c2887c6c30a8a372a150d10f0d1906ce0d982a0a23301cc03780a9016a55da888c0732035443e1158866a21719742ff5101aac642fa87dc3c3077143de2d284e3078236c2875c7a906d5435e2e7861896530bd45944e898b923a22869d0c702f542fe331866101890c260258308824f1a8c32e81270dba549491a50bb8d46197430c90b58cba42be8d39542a14f079426d85370b454056242925497a319746db901494772f44201479783ca1e5a4e7c9cf147509ae1358db711f942966ed8403214710b431f5031815640c41ea50999a0229bc0f28c7a888f1a1c2235093818205e282dc61b24e619ba1d9c3b32661110e27384429fd31b9c32e9543024e1a6c146905a9f9f3f3c7f4509189c612b273dc6a51cf5421600e808ea0fb2a943344fe19fc20daa83cc4d10db5293e26d8a4ea0bb1944325866326610f6e0d083db0b81416e2c483c4848b426c12286dca0870f144d241b38536438405f80c30cc606ca81ed2c3222e0754370503b885e27c22c6c17d03a6075436f416b8b1a05aa81cc6610c9540d6ab08049066d0a0e01d828291c3163c47050338d261a4467050318d064a64873502d8c3a303a6e8c31307363742815c387204a0fa2814c0510092095a812c38103a60e1a811ca59088a29aa809d02308d2404a811d03b08c640f278dd4991e35407e87b84aea037557c15c5019a10a322a807c02f201d404e22d9042a01f125cab7500b892219422d0c4db0b413f8e8ef8d109fc318dc3d242db85b64e9a7e7c46708c23f9a7e0c4db15a13eee7ff84611fe936de8d386030bfd2ffe289959110cd17be6db8bfe8bdb17b42f785f1205117b67c385ed1f253a7e74f8fb89f5b3e1c2308f8a9f3f0b9414d4f3f8c9a193c03a83dc9e773cec13982751e9d3cee7be82791e753cbe7b284611ec1383e2318e0e9d7b3e9c2308fae9d3f09d48044e0d9f3e116c7d34d67807200dc0014cd381a207ba464cd6711913046297846908c64a9413c8f5c8f4b3af460844498f4a1124a024c7f89de1ea2608d03308c2409a5ffcbff2035303616f866897ff116c8114bf3887204844f84be5ab2210cc74f480190021ab251dc2332b2210cca6390cd00962654aae808f0162038425090dc8bf31b9c2fc86c48ef70eec6694763823a1d8a2fcc4271c190e760b7803283cf0e742fc8c1117e60e745f28715147630340f2866f03c610cc5e38bff045a14cc3bd8f9903ce301a5f9c39d17e51c561ce8bf318221c545874c11873a3042627c1b91a692f5e8a1808f09d617025e3d5910466460c08b811f0d9927de8bd8bd6931b3eb47834715886604746aa93f9298e27c49f2439d873a1c540f186950cde1ab41869081021620cc3c29237045a08cc5a14715873a2d7a28bc07300de4dd21cec51703c60e7418686950cde3d9c29790811e5645921cec98d0a2e31e434a866f0d5a20c43c788330f32078c18690810216554c1168a5d14da0e742a294ef0a3610d44fb836b19c6313c29a871493ef1a2c1c694c51e5d0e7634a866f0d5a20ec4048cff1e960e7228bc5170d2a318c33786ad10661e140f193830216554c116830d131a20c43c787990a8a38bca77851b199210e452989bf1e5e32f45e38c328a2f332434a8c630cde1ab4419878503c64e0c0859553045a263428b86950cde)) (q (ReplayFast.packedGroup 6 0x2584863909528f545ae2a092f4a2af02bc05683c4a2ab08b48a9d1830179211625a884486f70dec98c51518e661f0429384c328f216d2722c03d00ba551c0688efc86870d0c6b5827904ea39120e6c1cd039e418a1a1cd6b0a460d0c723514fa64a0b748c8514ba0c638ec2c490be92bf16a44af856a94ff29fc7e6c2f5163d3f1e7e6845b1f8d451e32e90d6a28b38ec300924aa287030c8ea4f1f9e3e116c791513fa34e37bc15d512ba4661262893c2dd1b9d448616e8e3aa0871b9434e91212085449639d90cf1c754486060858920f9176618c85d8824b04942f4c4330bd1443e9b48328a21b1434287847ea20f3e1c2618f8ea1ef0bd454250d3a05a1dec43150b3851e0eba011c2bf00460b0283ed07d2495420e9b194ab070141e615b84aea077144c2128972949f293c5245035847210e4828502d8b9a08dc2f3477b8d0e3bd443342b58dce37243bd82b48a171a942ed850a9c9b15147268867084a144a815c11d203f10cca5943e99cce0fa4a7745618ac2163a80dc4932add403e5e380bc9ef314047bc500b8826420a7f4c43320a13de695093b6995317249ff4c638a024b74654842511ba318a708ce11093d28362ed849e846b086411a48f98a0217246d988f90d7e2372377c423086e2372285c4390a16109464242099b92082450686ee9eab0e349d44da78602369c3208f529007200c2ce4f358cba1caa1f9c39107e53c565af8b3f0b9e549c32e800527fe163a783d01f09dd3b660ae8bc09cfb32942c792628243048473e85189d77048481d4e7789223552732c3151365393e18a8e03071a4fec1dd89a48097012c09b4abd8d4a2af2701c315077626ca6ebc185233936ee18b86a5222a154a6bfc4e908fd35de2ba8af699bb136c05c4c97852210121abc6a711ba52b41ab8263192d26ae66e89aa9adb0a3ca904caf9b921a9487b4621823a0e549e78621254610bc20e86870a0a219c65791208753021c1d44d5d85d618626a8c7fd0842124415684ae957b0eec701492b80e62af2215cdbb12550226044842a9a7b0a441b64ce7892200ca0d6c08d072a3c641b6887f25f206b41468291250a03e418384ad273a12c2202cce7080934660b681150355337e85991168f5742e43d5831f24650f7e43383de999b096c83c4249849234aa663cd5f0c9a0a640194cc182365192657c2fd29160ab4328864d09a252d264fc0311e692ffe11e84d494a342fcaac49b989263b624d3d541234e1842451c5491aa21d9a045c38d05260cdc04580850ffa01bc45d8927204a228c85f848d0c9d25ae19b89a7011622ea2bbc2992055120e24981930d821a1c24143e78a02556a1dcc0bd07ce30a452883b91982135463081e5195e1a4c299860d0aee3d521f3c3e7017a13546308a51077233045f8869503ca32bc2998d7e87cf02f426a8c6114a20ee46608bf103ce0794975839b07ce30c21dccbff017a332405e86a518521b9c52889b9077225ac90a8b3f195e32e41c6869309fa30c4356815d10661fc49bc910e97ff02f426a8c61174e079c5f88bff0c361aa4a9b8cc697ff485434a86e70d5a225c419810b0f3253bc71786870df6194459f8281071a423c61846178636185a52dc42f0a35294e1288bca93fb1b9c1dc46578cae17ea1dccdc90d4a42fc36d93ab0b0e0ee21f3c3e7167d269e4d99107019924e62e7893892d727f46668db2928f0cbc7f44731907614dc398490d985240b230bc5d70c2d23e6280900e903310cc5ff4311864e0c421d7c5d3075d1036343840c8ffb175480545bf816216fa38ad3931219015e1ca80568aa70ec473b440591b61012241c55309051bce2b98d188da30c5c4b545b781be251a26ad0c309a9149614989191c31135605e8b3e888f197434d43e78526558489690350036007c4f882fd0d12434c4b042fd8326357424c424985261b04abd89f309a2327a0fdc629150902960fd80a4824755cc91940bd817a049426a911916fe171c2f387150da2337c38a81250b8e13542f380bd2232390c1d784251dea24e446e86a71736048c1ca8447005a0bf4a4582a90a16098c36885b682471c5409285c709aa179c05e911916fe1a9c36891230246337c35882490d861492124c4d5024a171c2f38ef5017a446438a842511ba111c36882fd1c8600b40bf89390a16098c1d786a71736294c1f382490b6f3cec56a43e78582008c2db4123824a171c26a85e70e2a02f488c8e43005a3bd4212844705fa05fc49c850b09f60ebc144826316fe23743538b9b0da20cac8918dc9074a48542ad80c5134e0abc2b980c7040e1b640a881231a7a296c66f83e685fb171c2f384251dea1bcc17e46d18b8e3bd42128447227e390a223d3870a0224e21ebc38f2745059e4808e4e824b049471e8446824b0f5c22380bd0e2a1aa489584ef1ada0e549c887fd0872109446e86a51032427c1ca863f04d21794a6a86870d9a23e408c81670d4a52b41ac83c10da21b3cad08125018920662128439270e237440c4d6da2562d0a40cc8190d9a36ca6a9d0c513252516373909f0c3d09a689382688e8f1a4c34889d0856b1a9418a83bb275639c44d2813305ca0ad2223cdb71aa6111c2f385cd0b9626fc4b98f06888f0f5c6db8b4322461ac438a86a5017a1aa421c842d084a1d1c4df88dd0a4a1b0c80d8ebb088e142ca5683c12369) (q (ReplayFast.packedGroup 6 0xa0c799407d8376031c384870f02621d6c03e40b7816e1c4c3f18780816f01e47c584b905fe031c05b84de8f030bfc03c8f8b09721e0205bc0dd1df201e47c582ff018e00d406f8f7101620b2416582c51f063e4c7b68647016e126c36a9232816f037c7b882c51eda0b2c7c980791f16021425387c91f0a4f5c05b483780f23e2c25c82ff018e494c17f88688f9b23b442f4781818e137a01ac7df0fb61c3401a800100b91ace01b82ff018e4dba2b1cde70e223e2217fc0791f5901f617981ee80f3031c07380e101ca3dc46b28ef900ce00dc03c8f9300fa0d2402e8a9b1e6611542b1878111da52bc7c38dcd0d66178441b87170c823db417f82c51f1212f48bc478188c63e1a388c183030e3ad407c87cc8d97396475a4563837606e47c7837d8db23e0a17cc13f1ca501e60708d65006e031c03c8dcd00ba01f6385871701c2359401b80c700f907861be8f6c80f3039c7b882cb01c2359401b806701ca3be40638f87098a158c7c6846322b61c2438587111de2202c38b87811f0606d40db8eb51ca61b2c799807903c24f5c17c46cb81ca056407f80e5015a02a46e28347069e252c205821f002d158e7c384c501ce3dc4165865501c2359403380e51df2031c2b191790e2e1aca35ec5111bcd158e0728ef901ce02b405781bb037206d40db8f8f1f063ad472985a51d0a092c982856324ae04fc1dd929f2b42225414f93d7150d1ace2888dc71bcd1a8647e94308cd71b9434e924b24ce1b722b3c75501a6166417a81ee8a13136c805416f811a3ab40b7849327fe34b432786870d121a0414690f10d96252c16041af835e0a0482044ad861e1ac442c8fb1156e20f2176d0c90f06459c187839506da21fc14082ed06de2f740ad81df166510c635d8ff482df05bc28490f088532eac36344238d424d421cec39505820ae40438c96862308b489142d98d3e1af213dc27b132e350a0fec8a7132636420fcd1010cd1045684f811525f20e5459980f900e2430c04681f906da10c48c5919b0cd60c4488b41f983f2045497c8395166603e40fe8071011a0b648c584230cd63554919837f1fe24c6216cc11525f20e5459980f903fa01c4861887f05b24dcc36685e7084600cc14784ac85b321fc16c8395022a2ccc97c80f903f207f486181710ace46d20fcc11525f20e5459980f900e21a0c34286811df607e442885e70d6610a41ce46cba91222142b444ada336445a0fcc1f9022a4be41ca8b3301f207f4038808d2316108c3358d55095a3fc488b44ad822a4be41ca8b3301f201c48c58d470d6608dc0fc86811df61a14341828b02d202241cecda50c7d07e63408efb0d0a045497c8395166603e403890c3011a0db421882372316466c787866b250a449c88b4115822a07e408c81fd83fa172477d9563231634f401941fd884639da0fcc1152ac63eda08ad0c3011a0e540f881f91dba4fe42569135084604540d78f19046e462c0b6816f073a413c061918f086104560fc93f9084644d408a8cde83f307e40fe907f07d907e686181fd20fe07e478c808d072a17848c594d11a1907e60fc81f103fa430c0468395030600ac6a384230cd635544aa84c90d8a3c1c68284551fae1b2c145843107ae478c8e2836503ce28444da8e5b1b0217dc6b249b59cb6362a365c1fd005e522c09d8147216226d435286cb1a5234260f38c7d182e0e6c62949b5a46655cc1e089b506a5341686186351f7a3c7478c4cdfa186462c78c439d99be19ac1ce4ccf8372202a5b1c1710dd928465088d08956f08b43da8ab694232d8c5088d05199e343c5e34ca78a02406a48cc6c112323ada044c8cd01123c3a055c5450155324e14090150abd0bfe25190a105fe13bc91e9247273a4362648c0d12265323e7d782751ffd323630382e926ad0d0e1a18f3a98af159477f4c238996329a5f4ce8f0d763a2a5cace0f1d79208e21b8822965b0e2c18a938f13a92b068e38f2693471a4c0c64437886e100c9b948238d9a46fc411434d8b920c9c1498403069a05948964997a2863032292c38d03ee26920c6cb95165a06348618c5683ef0c9c292418d992232340c68c8f03ee324c348861d0d5a20cc3c28b2d0c7e376c116955322f62fa47018c2283ef268c5608b2d031a323c37292e518462efc3d38be8831b063432e8c90831b2cb4648818d0d4635720c6c1f7192632441b58ac10c5206346118d2d172a1a9c86b8247132e08b48bd87890ede54bc13f82f518ad265e64889971c86100a6aed543234e435a1e2c68d051e1dea0fbcf9d06d506fe0fb81bf0a021a1c34186e5039a519c3d383c505ce35720dfc1f7037e367270ad0f71649367637281cd25ca3c526b4cf2f08da54d20fbcd690d0e425c0fb8207074a327406290110d360ef48a24d3f8d161a0c69f46159b3a38520dfcd690a961a0c343862f0c2a1414345851b037e45fa6b4ca03146718bca1542af874a372451980c48347150437384272212139c2e085f925ea1b1412b868b0b7235a481484ab03460e5c06e9241055e219c206826717a5462e11c8237006546266b3805ca30b034403151818bee13149e0517780da12f48b051758c0645128b9d4570c3144d603780750959431e299913484930e3437483ad049214926a8c9610d12064a687c2371aa225cc7db4927871a120c2e48d0f05263bec3fe89271176) (ReplayFast.packedGroup 6 0xe840638f8d0086164406a846d094e15e426f421d8586031201ac1bb01b21f7c3f080350e1a1d6c434806329f6334c6b282ef1e66458c7b841a19f224574386886900ba018c6b280071e7a3d6c40e85ed05be461a021cf8703423e340218f8b08ba0874085818d0a3e148c28e8f8f1ca6047409d81d924ba3be42cc899f1732292411f836b0d4a318a11fcc95157a2ae4613421d8342010c23f845503423e340218f8b0002109c287841d1f0e08746b292a30741087643487130fc608742918e530276386c77c421d90d21c3c3f587090e66089c29d8f890b32164c77c8f8f0276315c10e8e528343010c7c5851102533e1403ec467007a01f4aa34043800204a40d08f85008652547c38f8f047e37340c6852705f108fe7c78f871f1a116428f818c808706847c2823f1f120ffc094800108aa04741d08d65008610543df871310d108fe0948001047d06860948001034208fe26484f4834308fc22a812900023e1c2888f8d1f1206847c782ad899613d20d0c4010a3e13641138ef90342359214dd5510a7908fe09484ee844f118c0f6421d8ffe3ad20f6d54f10d104a609480c78292031c77c41299f1a04a47c292dd03da115401e822702763be48ad821d0e15089e01e8f8d1ca6055c2bd83d11f1e3ad429087ff0e6a08763dd841a83db3e1c22c818d0a46147c7298f8f03b251a2094cf8d084e10cc7c3846306d5031e2888f851b9a034401e805d00fb3d447c340798cb23e4a010c1431ca500063598d6501be3dc40108f8f02523be40dd80791f16165c03e84b900020bfc06380ad043a3db40f682ad27ae46143bf87090e1e3e0c3ad837b03de3ad41798d26843b06ec2cb84b9122e344c3ad870d03de0bd48c241ed8d66359406f8f7100423e3c0948ef9037601e47c585970972000434486850d16031c0578227053638d41bc8eb51f0601a4898407d80424bc403e818300f23e2c0108f8f0972000405681051a4605e47c1837f038e3db40f68d6501be03747b88ef9122e165c1e4875b19a507b6000807d03060414056817906fe348c7c18a0b00423e3c0e380791f1600847c784b9018e381a03ec07d1aca0bfc72d41098ff215fa03ec0791f1600847c784b900020bfc06380df01ba3dc477c859700fa0d1c7c183f107920b240f6875508a2042494d897e80fb01e47c580211f1e037477c859705fe031c72986090eaa45447c3402180020bfc03c8f8b018e04a477c828300423e14722803d0e121c2c387873f0e2e1d6c03e8eb5043a3a0c7fb81eb1aca164406f90c51ee215541e481631f0603d411f421d843a359401082f11f0901f60108f8505fe01e40948e450e121edc1be80011f1602b4082817b1cb201f210ec0211f0a0bfc03c81291c8a1c243db837d1df200047c580ad030e087475a8f89020a05ec2aa8d8486fb060c0108f8500f23e2c73f82f11ac90a0e0dc81b71f0608fe1a38e52804304a411f802102ad08760c5844a8263148c38f404192663ad2010c1291df208fc72981b7000201e47c580c71f0e12dc14180df009a3dc4020870d1a263db4113813100da01a47c48eb5020a0082098c1291df23e1c14180df1ee208fc72981b700f23e2c25b804d00821c341be8f8301b61b647c94041800201e47c5813100820874988437d82523be47c3828301be3dc403c8f8b096e0bfc77887090262158c020423f82523be400082ff00f23e2c06380ad068e040409c8f83062e08fc6f3803900ba3e1c38484b70506037c0108f711f1201b4778423f800202b4080813905fe02a402888dd083a10941b54129815a02bc05888910d66359203ec5551b0a3e22020c2ff10d246146b280df1e7900063598d6500f23e2c06f8f71047e01e47c58f87096e1acc6b280411f1a037477c80df1ee201f417f812922b64614000837d03723bc42b3412980f23e2c3598d6500823e3406e8ef90b32037c7b8807d018e1c3c3ad86d902523e0a2bcc4b51f11112e3888de6808315e46b280791f163e1c03e82ff016202bc05482831df222bc7b8844b008219d42b18f848ceb0bfc33a40419ee23ccc09891a10081158e23c85e106d50a0e6b2803700f23e2c25b82ff018e0a0c38c87d70fbe137c2c890c50aaa031c0568dc700f639bc2b1467590d21c2c3dd803720f515e603e82ff018e0bc47c2857900ba00e435e45798e1201f406e82f11f0a3be406f8f7100f23e2c7c384b705fe19b433a8f931f2211e41be845187320f2477883f112d90bc606e8ef901be3dc403c8f8b1f0e12dc17f80c7016202bc01e8e8d00ba17ac384870d0f6e19b47c986d90cd23e0c0dc95fb2c563db43238f8880fb01f41788f86889701e47c586751f210bc67c780ad015e02c403c8f8b0b2e3be44488d65006e038c7b885931f1a12e417f80c710361c648ae870d0f9a217c09882f10dfe15e441f84511f0a17ac2f084790c75105e4358575091101f67c7807d106e3592141c2ff016f1c34434407d9f0e3e3c03c8f8b01be3dc405b807d047f19b47c9407d9f12100403c8f8b1f1e0bfc11f807d1f0908fe01e88450fbe1ef420b407d9f12100406e8ef90376037c7b880791f1612e417f80c7016202bc03e8f6d058a344c37e915d0bd619d422586691f22147c92a8f8d08f20daa03ec04d1f12037477c80df1ee201e47c580af00fa04c415692d3047e1784a4d4131a7ae)))) (q (q (ReplayFast.packedGroup 6 0x61464840f780423be403b8f8b01b200047c781bb0b2e03ac0f581830122007c24c803f000e27c2075c03f1f0a1d643869546812b00fc7c284571f0d01de0108ef9012a0032010c00d000201dc6b280210992129411f40219f1600847c340cf8aaa1282010c00d004212dc00680cf007e3e14aa387090e661c3406a80010b6a3e3c2d4824b04b63ad41618069037a4582067c0071bce03b40104077807e3734003803f1bce01dc75a81891f0a011c417407780ce00340038de70286394c076824d1f1e071403b891305863e1c883852701921f1203bc00d0286394c1268f8f000e379c076803f1f0a3e2c7c38457096e016e2da85270e7a1f2c92f403f801a001c6f3803f1aca3e1c02d8f8b05f2033c0c581891df23ad47d691890e12050c7299151049a3e3a02dc00d099211d4178403f801a15240268001094e02449ae800d213e00fc7c584c90b6213c201fc001094e4d740268091080e1f640038de70072060c0068f8700ea118406a805d0e1644a408880eb01da03bc0198e531d6a53540e8850b0271003607e8f8f007e3ad40068d651f1a1214000805b00ee034c7c58f71099212941848f8708c604ec0c1954b01ed04ee28f884107723e1414d884681fb001c0068d65262e37c4065c0070a2900fe0068d6500ea00040658f8f099e15940ea80c5007e060c72c817d005a006c0178105011e1f4c4d9828b071a222c16e8e331a9500fe01f8f8b1f1a00346b280cb1f1e133c2b293af1f0a001c6f380fd1ca603b499087290f8221ec7c340fd81963e3c0068d6529520f8a06dd0bf109d032e01f8f8b090a01de06a805a807f00fc0039102807f00040068d65007e3e3c25284c91f1a20a49d78499032e3e147c383fb1df2116426c403f894a01d42b281d518ae0984017801f0baa445c04990bf25c100360038de700ee00fc0068ef90196062c0e38f8f01b63ad407e8e5323de164412540fd8aca07241f140db801a3be40e38f8f000e379c0c582f91f1a054c0ec80db0e5a070206dc75901b500367c68f8708c621a400681cf1d69003624280fd1f1e15942bd848501fa3e3c2b28f8d1f0e118c26780c91f160be40c183e32162394c29184b7000e379c000859102763e3c2b2825b0b5e2edc161800d03861b141ba8f82827712dc0e2813a838f121407ec0c900b73e347c480071bce00e402d8f8b08da164c25c8097a4a60172020c0071bce072c0e880411df1016e7c680010992016c27a84c9000e379c01c8001094a128c6b28f8508d2017441787090306062c0c487a10e663be475a8921131e3a9c72982c3078e0f6494f8f8306ce071c1d1405b800e016c251851a80b73e340038de70072025c02d87090f821ccc3fc89211ca603f41b48f8481fb16447c690a10aaa15cc03a80071bce00e400082231f223e1c883851f0dea15f47c981c724263e0a04bc00106f2088c79e8f5b06123e1c6b2809701fa3ad21bccf8d000e379c01c8f8508d2017438487c106d3211c7c34347800e379c01c84c91f123e1c231851f05ff553c02e42f99f5a396a178c4a3012a191477c41cf8e161c5c0e7423f8b6613d20e7c0071bce062474041c9ab5e060204ac1c91f0e13240038de7000203440e787090e1e1d6c11f81830316359404888291082025400f85651b9a126c7c791511ca6074494f930512aa0a4c1c692a8847f132400084f50b2216940f581bb1f1d073e06880071bce00e4264800100ba115427941c9800e379c75a80ef030a06d401c80d1039e1d643ab870d0e8201740b181c91b99073e7c380d1000e379c01c8eb5036a061429784c909ae121400081eb0b2213c422a847500ba24cc7c287090e1a4f543e0873301b61ffc92f8e5303b2441a0e0c0071bce06140779321038105e66e38d6481b700044aa84c9000e379c3a1920d01b63dc445a82dd06d1036e0da800112aa05e47c98f87036a01a426280da82f30b7c1758f7102f23e0a0e4c5552141054e0ef80070a5e054a0bcc0d723ed04ee0768760812f130c2648591000e379c0008077007e04ec77c85b30392263c7c682c30a3e073c04b81c7038a3e0c72982e301fe3db411f807b030605e41b3846323121c248b887c124b2466211fcf8d000e1c648ae88470381073e7c680070b0207066fc8f848277019c26180071bce00040dd80cb031644cc0f582c30eb225548a681d11ca6149ca5b40fd800e379c01f85910382062407b8f8d0b66382477c40f7800e379c07784c30a3e1fec2aa90a11f0a211ca219320818f001c6f381d9039e07547298ef91d6a06143044043aa8e470c42240079f0e001c7c280c71f1a0474021859108b2144c07e80f71ca6148c9cf87e90f821ccc8a8886b0ffe3e3c3658f8881ef001c0638f851f1a116409d8ef9007a03447bf4007818e3e3408e80430b2200047c380071f1621046b2806701ee3e2425e823f10d2032411387090e1e147c291875b1f1e394c26585ad03b23be478d88111d6a01c497b80c5076e0b0c6678f82847f3e1c06384631f1903de7c380c71f1a118c0038f8b023a21046b28f8710d21c3c3ad87eb018e3e3408e80430b224e7c29d8e530a3e03dc09d8f8f1cb23ad44088ef8800f001c6b280c71f1a11b49b84007818e3e3408e8001074221042538f8b1f1212d406a846d047e1f7c3ee870d0faa01740038486847f04744208f8b0002) (q (ReplayFast.packedGroup 6 0x3be401081cb01964e640108103000e379c01c818300163be40068f891f0e10040369487006a3594037819700823ad47c580ef01aa01f402e8f850e121024378820d006501061e0888c806b002c77c800d1f123e1c20084bd05f221a42bd87090aaa0102010ce531f0e00347c480071bce00e401a8043004221aa021c0071bce394c076800d1f123e1c20084bd08aa3eb40218f8f0b6a562c39a4043801642ac77c40358086394c7c3800b1df2149c2918f8f1f1a00d422a90ab1f5900d60038de7007200347c48f87080212f401a8f8b01aa09bc02e40359f0e002c77c800d1f1215ec01a8555095239bc6b280b70fad010e0038de70072394c076800d1f123e1c20084bd00163be47c28dcd00b63e3c03e8f8b0af615549d98e6e806b002c77c85a900020ab2010c7c70f9642f4389885b296d002e010800b1f1600347c480351f5a349201ac0431ca600d40058fad0e1a002c7c580d9007f001ca428de6806b002c01a8d65007e3e14026806f00423e2c2cb80d9037615cc00680071bce00043ac81eb03de060c0c282f3011e3ad47b882a9056603fc7e48167277e15a2021c2c3001600847c5859701b206ec00080431ee2011c8a68759225d011e0038de701da00842da8f868087001c6f380ed0042002c7c5859701b206ec17981ef0eb23e1c8a685b4807f00347c4802100163e2c2cb8042801700fc0068f8900163e141ff80071bce011c01084bf037601b406891610f7a373420a40418f6e122201fc0770132001c6f3800b1f0a011c0068f89004212fc03c845500ba1c247c38e8d0a3e45447c68e5308f600fc0208f911ee211f404f85ec80f3002c6e6800b1f0a00847c380071bce011c04c805d0e120b0c0068f89097e000474691510bd6394c0208079099a07e41b54041801a3e240e889ed008101de04c80071bce002c7c28047001a3e247c38dcd05fd00fe00082c9058a0b2c7c18f6d1f2601cc909400b804206ec0038de7007e002c72980771d2a453485e87590e1e0254161809903d20f1c0498d14812b00840058e5300ee001c6f380ed001a3e2425f81bb00da03443e240778a4e3e1a005c07708aa00fc0068f89004212fc0dd806d01a2025475a807103a2031c7c880eb1f1a002c7c3855508023f240c080f1192245dc2ba915d08a617ac31f86b7274903c60388001058603142668f9305ae0b440f08f8281d703440068f89004212fc0dd806d000216541a3821d1921002e7c380951d6a077c005800d1f12034401084bf037601b42b8400b81fe0744038800700020b0c06284cd1f260b2c16b82d11ee23e0c7b6928526820e4c00581b0818f11947c3409581a2001c6f3803f001a3e2401084bf037601b42ab8d3907ea1d1439f87230eaa0b0c0f483c701270bbc9428f7080ef00fc0068f89004212fc0dd80071bce00e4068805d0e121c3c3e087b70eb607ac7c38401082d00fe0038de70306062c4208d64805f21247c240218042077c0038158804300bc7d68f8f004200040af402f9f1e00840038de7000200bc01c80d100ba1c2c38b803f0996169427884a902f100fe0038de71f1e00e4068805d0e121cfc399800d1f123e1c25e806d006a359403b8e5301da06dc095880b007e07540ed8eb51f060e7c90640779f1e00bc01a8d65009a01bc010818d1f0e00347c484bd0802001c6f3803901a2017438487c1089a1a5c297806d0002076401f81b5050606e475a8f8301fe4c14445834f1f26102c2f98033041a1bc407880f30cfe13fa01fc06f001a3e2425e84010f821134036800110160b0c06284d300f100d60038de703160be2017c00d1f123e1c25e8f85000e379c023800d2a323e22010c02108aa00347c48f87080212f403680071bce000423a84791f163e4406c803900ba11f40d087090e861f04399844d0bda222c7c181b91de257ec7b6899303aa076475a8e5301de0614906942f22fa04aa010cf8508aa3e1c0068f89000e379c02384bd2a3100360068d6500423be40038de7031600fc7c280471b9a20ba006cf8700423be401784a51f16001c6f3803f1f0a003475a8069036a024c04a803500ee01d400082c3018a076c7c182d714160b247c98f710c8e0aa4842829c812b001c6f380211df2003475a81b500d200d403b802f094a3e2c01f8f8500ea00049fc81ab071e024c16180c503b63e0c16b8a0b1f26191c84d409388ae12dc1fe80d9008e1ee2006c035001a024c0cf86c50b4e092a049c077000201d401a81d5018a159472c8bb70036023c1de8172806b00bc2528f8b007e3e1422b84b700423be406c8f8f01d606ec2cb81eb09be060c01a4077805e12947c5803f1f0a115c25b80211df203640038de7099e122c7c780eb0376165c0f584df030606143ed8eb522a23f24729402f80423be401f8f85000e379c00080771f16036401780c10966133c7c780eb0376165c0f58183030a024475a801b2a8e05ec3848555021100be7c380771f1612dc01f8f8507fa025407b857300423be406c80071bce011c24295471d1a1c243e0873f107e1a5c017859104963ad403480ef036a06140878163241a1bc484484fd061e1714415402f80ee3e2c01f8f852a8e1c3c3ad84b701ee008477c80d9001a01d40038de70002031c06282c301fa3ad4125856518ae169c24e802f003e103c85f903d25c2024a07ec069036a) (ReplayFast.packedGroup 6 0x9fc1278b7b10621f94419878506460ca433d867d0d220cac4ac8c39088a441409d862282872c5c55790c305ea307209dc52d098e0714aca410f8262312c6138aaf0c5a04bc35888330f0a2dec0988c4b188a171c8a9822d12b60ca40858c2f1f6e2c5a010c1311896309c557862d025e31145ec86950d5620cc3c2810f0042311a087c10f026304c48228c1c82630f1c62286e5185e10cc2a5851b023a3d9c1cb86c4825f31142978b171ece30ba087cb7b021e2aba010c5c70042454a095c6a9021e311c5ec85c70c5204a66569152821f3114625862517b217ac6248cad1b6d04266d99247247a0c7a055c28d0cd50086116923716f500660558dbf0b0a1b9c717810904020654873856d0d060064666802082131614717951111a61b9c084810f158e40c4341895e821f16146df86e702ea043c341856921ce04a42dc8dcb12260ef437090bf0e4904a60a48e2e821f38bc0a483d48213161471786e71b9246ac97b92f08207144c28d868b0a0615dc4b940ff885a416a078c42d01e103f691d92b281ef2f340f140f38dd24f8a078c63124e503be31782d881d71cdc11e40d9a97a480a06ad09701b2161c129863b276a035206cc6eb0d3a16f42d68ac681ab16242d690970bba03542d58151072e013c81688191c9a02a427940d58d3a1db49cc947e8197079c0f18d0922d2314a063d4bb0bc902de18a8ac48137172c2f34099a23646b46f0409786ca17ba04ac47108c6411a049c3ab27c101f61bb86c480f351cc6c34077aa6210ccac8849e80e31974351872a809b2dcc05e40478b92064c11b82392aca125c0194043939e10cc2a2811f28e63d9c020d0cd011e43cc0b0403f8d2610cc82d80b9218e135c24290dc807b09440004035872234bc4ea4013872a02340d7836c80231a4440085fa80132d8401a80410c82002470a8b2507a61eb43d78785106a1ab433c86930022042c1928bb28023297459f40098082190422a86390bd600fc70a803516c208f41808043008e0d94004801122b61c2438587c1226e1eec01e8e47068204f419f8f311bbe3d14169825d002610647a384771e9a20747a4403d88aa456c38487332b2e3d22008c03d00723d1c6ef8477027a3d347a481311c8d002600482311509002622a804703be17ac297800902a20d0419f80d122b60964385870f1bca3dcc3dd875b037200447bd84771eea36bc7bb40118a5e08f4903818325ea0ee2004c0d108aa011c09e80090bd6456c12c87090e6600443038ffb2b2e39aa008ce512b2e3dda004c455008e04f422a85eb22b61c2438687330012004426295971d1a3972008d15b0e161eec38487331fce397c0088d9880131ccc2f5845504b204f42978477009a3ddc7f98e5f067a06dc0978d991b82002425d404d8e661f0432a85eb26fe565c7308075080e4c544b9404783be17ac297823d1e86055c0ac803b01a2456c12c870900021f043038fdf1fa6374c262844d26fe147c74683fb1faa3f6c7e88075023e3c6c287896e8087077c297832b06ca0564085889715f9010601f8e15006a2d841808fdd164a0d940208043150a08f47ee80471cd23d4c1188d4304c60344195852f009a0174384873322723b4c038805b9aae2cfa026c4631ff1011e1a08d42808700d470a8b61164a0f4c3d788350d5a1a4c5a4404180820f4c3d788350d5a1a445ae404183be3f7411e8f530a5e034402081511cd2042c0db8043048e0cf49b18fe51f7e0b3c5428afd04222d743488b8f210220e4324867b101e195a021cd431f022ba443a86910e0101061958341067e3e048748fe4807f38545b08035047a0c04358883d0f6a00fc592893707a6010431c8fdd20120d940a5814506563804734882d0e6a42f48a4870f1a2a350c57e9363045e35047df40419c2a00d418080411fba3f642a48640808338545b080350d6220f43da803f164a0f4c41c870306020d9419580410c8240240a581451c0239a441680d10e6a42f438b870f29f62cfc5af8dc71afa010c33b90030caa1294956404388c23fe2020c937073215245018b3f14ba355c2138513027a34fa01fce15047a0c046d385491e9d00d60fd8b60805f18e4240402183e600662c2827705d636c2006c26d0d464e9a005c6e91bf5001e3798e0b1e5900060058ef900423e1c000846302863e32000c0071bce00bc00c8001001a3e247c3800b1df207b44358d650f961c4ca4280d307c23dc2017cfad1f1603540068f8900023e1c43587cb0e2600fa00cc0011f0e00347c480071bce00647c58fad0072035417f40198002002c77c8021001a3e247c38401000e379c0a180391f1a089c2318d65013621043dd802e8003002c77c8f87000e00d47c6851f1f1e00047c591030af5000601a802100163be400381cb00024e6428a40019f0e00d47c6802100163be400c804108c6001c6f3803901aa0174384870b0e2e1edc03e8f850002072c10581330086359402690c3250d010e0058ef90042072c7c3800d1f12001c6f38d8d1d6a505c73740419f0e00d47c6851f1f1e002c77c800d1f1212f42c885ad1f1611740038de70072035404b403580163be40a180208033002c77c80210286060c7c380071f1a118c28f8f8f0086006c0aa8019290e032a00cc01900163be401a80411aca3e2c026812880873e1c7c6851f1f1e3e1c7c684630016))) (q (ReplayFast.packedGroup 6 0x31416e866d1d7d067e206806900d61a340cf83391d81067e03580691d9a180475888210d9217dc762419d83a623bc05081990db201ac0348ecd0c9a01a403585cf0bae1b2476285f729563ac20ccd2790dca1a7412286471c76076c2b0940a8143074c372869d11de02841228647249638ec19d940a8143074c0cf86e50d3a1b140ce819904960edc050419f8dca067c36241d387a208a40e994d728c508a61e888ef0dca1a74034806d00d63b1c12282e3053e01b4034806b1d8e23bc1e890e104363abc1148e391d721b9434e824507821b644e28ee9034a17d47548ed104e23b5c1ea8ee70b2a22aa1eac6c900d201b435d8ee10be23baa1e8c8ef07821b9434e806900da01ac71d83d11d8e3b6c71c82451f3e38fc75c821b034a17d47578ea91da209c41e4889887a3418c6d0946287831b9434e806d00ce01ac6b989e3048a0f048318e3b1b4238fc71843c18d3a019c036806b1ae6278ca05833b1b3e360c6b88d93060234dc2938d791f9a22921dbc06700d60d846b743ab92c20a4c18e8385077e036a1d4c9491c3e23ea1d1ca7911e106a681786eb03510e7e1cf855e8743387c48e439f89fa275a1cec9891c3d0e4682290c311d50dfe14986c10d9e193a1bec6870a0a1404281834105fa07040194379a59a0de4845437ba11e2674641881686f3056c2428d5086ef0e541ce8e73080905c60b889f086eb4b4442e426184c2055a1b6ca5518ca07946624369868209021b1cd6904e62e521aaced917010b068d982c0869f0ca40f143418062175c1a0434780e60bfa1a0c29105fd0c7e94e8240862301d467342ff8c9a2c0432842f98646055a095c15322f604aa179cd6d0d8d0bc66838cd1022a2d92177cfa104ea3fb216cc47f21d50b5e8d38def05710b3e867908d0c990b2e8468deb0e76346a049d1c70125009e01392468593383423484631f350ace159906f08b6417a159c46908c6415214ec5310b4109fe24d956e83d7226c4bc40958a5e09fc02181eb0a6a1cdc14e823d012a2d0a14ec1ed09aa19c41b5429ba6d644420f5c52f03d607b467141eb808607ac1c8827f0a5e08f404a8cb28507471c3f341eba42a09fa04acf6720560102021c29d13a60a7413f801903ce372435286e70b2214bc354855b0b0e0a0c14d8cb3242a355c1568f57062e0abc0628043078207ac12f863727560d5404a82f705be04f40a0889f15d621047498d63189e37ca156c20709d6215214ec535053714bc141829b06d50a0e13f85f905050a6e6448f67166d0a0e66489bf03862d0a020d473139e10cc08f92dd008109fe297866f04fe042c14d8533050608b40f68cfe853714bc6718cb31ece2d32141c5330d26443c0ab427f84fe0a0c661427f8a6e14cc0c6872104fd0a0e29792f5194109fe671853319fd09de2828503231607b2137c6a5071a4ea41dd93a3235607546a986dc84c34324010425d85ea291a12dcf3b1ad60d0c29c87e90f8221ac1f2425985be4482127c92d2336027a126d44501a908fe8bd80208463042c0d84185a4620614864422789b614c42cd4027805a009c6ab4223856e069c9b2421d9bae1672100c67903f730a435641f38d2a439441a923706221ab20f7d0e5106a0c8c33c938a83db290c05e41eb815e0f044fe8e7083d31534a2941e1845a042c0e8c2330179073e2e4953082e30e3c280929110f205c40e7840728661bb487c40238046530a0e7c9e50851072e0ec815082bf1ba40af4047aac6011a0e4c6030d41071e34990c6838b37a489f41c3885a434a0e0c395075106f61c78d18837706f4a3741b1ab223eda0d7d59107d9001632f8004835726645db41a18b9a30520cdc04917ad065e341864a832b539488e418ba05a26320c4c4cd0b7d060649f800881ab03540bd93b506d610cc55f40d586d603545e38abe81ab286c0bd889d045a2a340c0869d06d606243b9818b1586065486d85510bc22afc53d8ac9242a05cc15b80d5096106561b1817a8317062454e92370f0a1eb43c58809061a05ec0c583631565062e0f2878707a60e6483185730ce6167a0c4c36102f506060bd90ad0a9605ee0bd8abe82fb0cbc8d6910a80ab0634187869308663edc82d805482f72b2c44e836b151a29ec6ee8f67178e3edc297822d297d05e659c8115191505d66f6817a82cf152c881415f87220eb40fb415795f6430c0a9cba501ef03dc5e140ab8cba550419780aa81ef078c07b8bc515f6171c77d86a3121619740ab8d2d006603ec7db40f78bd6057c5e18ba502a610cc07b415382ce2e2454a82f502a6184c5b7416797862e9457d890b02cd05ce08a892682cf045449381e282bf2f0c2168bc302be2f2457d902d03c6013411c854910322e920a9c1531711058e372869d1c9d057ea2a8bc282b342fc2ff400b8cba1a8c005807082af19746af41558a0227c47568605033643c20a9cbbf0041050e2e4801f08723bd473c84032662417406184988277123c28341319c8251da023c047069904be96e935513e10086622802102565154625412b825e04ac5bd412f825e04c4625412f96f630a40978c2f18721a4c35688330f0a0ca41168bc7188904be085802114ba30ba095c12b155d043e70286bb1c41008662281311896008402cc22d201d00866138aaf0262312c316812f0042043c62386910d5620e43b7814300b2) (q (ReplayFast.packedGroup 6 0x1a40368119074623d208cc06d00ce08b4008879900be387c49186950d5a448c0d3406d80221e6402f81fb0d26240c70f895080cf004402f8067020e023c3c2811900da23c411481d080db1e140368107011e004402f8695246e1ab430d890f0b92011ca7082fc80db05d40368119011e1e140838065124e07420bac06d0232041c0478785064e074208cc08f1c06041a036c01100be019e03387990f0a0284034806d14f2387c478406780ce07ea047c08f11c503e634988d4811f041c02f85c922a608b4008878500be22f491b832304022302036c8f5246e248a033c7990f0a01a4035867906de0c8c47a401180ce01b400887f10e9a041c05083c700be3c040a9837516c6240c1bc890680db019c0088799020e028402f806500d201ac47a8a7906de23c418586a5034e17248a98ef50d1a08dc4334067917a00463cc8e1f0022231403380110f32041c036822d034e10cc201406d8f32387c3c283290216072c0d3406780221e6470f894c802305d446881750022019c219823c80cf1e14008822d0652042c191867d02ea27c446c87f100d201b42af4011820e1e140088435080640fc04784930fe2019a047c785086a40fc3f884af009227c4033c06900da157c4ef4011820e004428184910baa108420840118f0a05d413280110466238a008c065048a00440328107053225ca008c30d0cf6017c083806500ce023c008884301f20f74019915304e1023e083806500d201b40358ec70ca203e41ee4011820e019424684a7080624ec0088033023203e4047911f071202bc0cc4067861a19ec032823300ce09bc253899504e3004449d426f80da01ac7a083211be9019e033806b1ab60c84001401180be30a40838065005a185c2eb83af198e091c3648655002109960ba80a100be1e141e386a9064a042c1198008848b1a2c185832502163bcc19888ba82eb028441e87b50f0a041c0328293048a1ff44b58107071a120c0508229052608b4194832302160c2c4b089b3204a0e641e681df25f205d2122c1070f0a26dc114c34d045a0ca4191810b061606c40cec04707d5041e08388330f320674500810710661d3405088e9071a48544fa92d110fa04544de41f3862a4e8c1eb83890d86390422f41d38b8e199c132901082cf074c02f40a180be02840b381d38d2a063e349893082cf017c0c7938b0d5a22c431380ff01a9028602f8c29031e059c050952f0d5a1a4436440a1985202820e8c93b246e243a0d3c90f1c3e25720c7c167031e430c0d341cb836225320d3c1a711d106a611681d0834f017c47188c10b92454c4198785045a48dc45e419f801636da0c7c18f02cd06760f18e1f12c5063e0c790c31179063e41987991c3e2cb486188c482cf232c0c788330f32059c1d48e03131506463bd930a831f017c0b38c290d5a1a4c4ba416791f6232c494805f03ce01944c1816703e61e6c1d4892712e1059e02f806900d60c9c08a8949033a02f2083c05f0cde028604a86b080bf017c1c880a11195017e050888702ce028402f88df25a21d443d9885280bf041c37580a100be0e440348551110e0c0417a801911c6292c46a81e901de0fa446786c9088a3b3a0b3c05f10ae0286083805f00da059c37280a1031e21c443b885d10da422c3fb879f1c3e4b94430418f820e028437281670722063c0c889d912f64b440f2874f0e961d4487291670f66387c4ab826f126a4e0c1e6810b0732152c831945d28ce42c40e541918722028408386e500da06444bf897521161fdc3cf92e5075106461c881670142041c0c786e500d201b40c889c709fa157c3fb879f1c3e4b94010419180d201b496881e50e961d4487787b313de15720c7c06900da019c48388fb02ae240c0f284fd0fdd028608386e50d3a059c02f806500d201b4033854325ca156c2b981910fee1574438890712ae387c1ce879d02161d440c781df0141064608386e525ca059c02f839100d21d4c3cf83a90322387c53c909711e10646034806710c2063c0c881df021602820b3c19f02ce041c37292e511e9067e08381d3035201a4033819f034e1e2a0cfc19f2705074e08386e502ce4b943d389228353059c083805f10c21b94972416780be06a442e839d0216059c08341a9820e06a400c8157033e0e720d4c1a900d2019c9688dd90e96459c70f81070dca1e9c47841a9820e017c1c8806900ce219447d8e1f0f3a069e3a88191033f042c0b3419d845a3c5a083c8eb1426041c0ce874b22ce0e844b484831385067608383911322017c440806900ce0644968810b1c5e27e2083c05f11020e444c8806900ce27a4083818f25a227e40ef819102161b9c050410780d201b43a590ef073d028642a8545296653bc42090a10b7a39044f1405f80be23ac02f89c300be0454503405f872206a4a0088ef00ca01a4035869d0dca074c93c80a100be418c9258aa5033a3b2c0cf9157020e3a8c421806900d6212c764859711bd067e1e18198833b191c122419980ca0314195806900d6210c760889101be0cfc19e882480bf02840e988ef0dca1a74034806b0332017c71d819f033a0d84760419f80d601a476188430c8606942fa8ea31d7e0f24465419d8246210cae594330d8a129c0d3851880bf01a403580a111de074c0cc8843033a017c76486d91d9a076c93c869d00ca163c0cf900d0106) (ReplayFast.packedGroup 6 0xa8e8bd8b1285171a2c18589530a31081647b828b0b8e454c35381fb107620241518157040a50a457a82370b3615cc0f189bf228e347c3bd953c85471a9c14f81e28517564414586e7055a0aba145c5c722a61a9c0ab828b050f2bdc01f8286851756442e391531a1e078a143cf7915f1065e32e85c7062a0eec0cb930a83f707ec61486b1012a1a4c33c868f050e1b9c145952f088e0e641dd829f18d230ec56d86c521fe1c1c196429f888e0e942e7801922160a7c90a843d23050a7e32e893f1d120d14895428b98521ac40fd90330e8e14bc3488693169609dca948cb0850f07ec61486b1012a1a44349828720661d1c4d5804d1696343c658428798521ac404a852f0d5254bc32e8f0d050e0a2caa08d5705220022145cbeb03f50a1e61486b1012a19748858f0d0a5e07ec34981ed01e2086c0c68d571c8631fa13fc2391df602f2138c23d077109be8e38e7c84cb3b9422d8ede802300448c0401580220052053c011014d0896008880a842b00448a042098b0e07f2100c14b089107ae8b390ef02ba324c96a41dd9bd20b5a0e8c77b207614520e5cfbd07e106a66dc89f0819b1a740e685890b761aec86d40938126033484b8c04819b024c01c84550ef21a7419590db0c762d4c4a38cf481271de4372869d0aa2425c86d80ef224a024c06681a9031e072c540803924d22d520e5c7790352425c58541a9a12e15440d48f6717dd06a62a881a91ece317a0d4c6e5212e15440779125007206a40e58f671975072e22280f683533d9c56740f784a20bd47bb40cd80722b646338bf719ae0bd41288b47177e3df47bb8cd9186e116406685e11ee9024e372869d0ef2466c8a1936703d6215404f892c811310c47fc405985ea2a4a02ac9cd012500e601c81cb2186022402a8059190202f41c68517047208dc750405980aa0e34861811500b23f5c28b817303ce1a941dd93a300d34d8c05b405980aa266c0b98c9880ab430c07b806900b2266c02a8c2480d303dc0348c81017a08b40d4819903ba1e3441e938b0d5e074456f41dda46e27da0ccc1fb10661e148bd8c2c80b3016407f819901e20a9202cc66f00861ac4419878500b219e41528323045a2dfa0d4c8f70549016602c81dc83331ab44198785009a558c1168329085a042c0c54069833203dc1438f01035201a4116828703ba558c0e141dd8cde1ab4419878522f63102034c6e7009a01a405e86890d02172c3d194571d3906a6612817b061e18a49c590811066042c3c281a90645075637381e70d4a37241dd83151eaa4eac05b90950e920ad2044c0390396430c1b580891e0232e44f081a281130dac86180f718de32e466a81d5071a33ac4f0860d0a6620cc41d883d0f0a20243da81dd173a30141dd8e0327460c547aa82f3051602220eecceb14be079478541d599d630fc66a8533042a042c52e8cb883a314cc56c4067875a019c48c41cb8332326c01c81cb03a233dc11b8239197e152440c41d1817633da009c0130e0e27220e5c19919f50226a38816d011100e60cc8b59039607441b380f7165e2c845a981d5031e2a0459d8fd716aa1a445c78701106620f45ab87850f6a01347d4822d0372554c19a832905a600e406883a722be01720eacc290cde187485d8b5483a3066407b8b2f001207445ac804d16ad07465ac822d16762c547eb917b15022ec45aa41cb81ee06645978b5316b2072c0e8866f0c5218740058ae283a32c2caa98897045a042c52e80bc83972cb45ac8b15194a072c3938e7c83970a1c0fd88330f0a45ec11680bd009a01a480e87a281ef06645cb8ba303962f0454980f728b628ba07bcb8705ea074407b82a30dce4e2c41e87b507a6077c8fe41d183ca3ea43d78835171e2eec7eb8bbc83971ba48608af8834f3294931835f04120fcc393858e833306641b58c81133610cc597955d0ef6152c2894199833251545dd41998a8e3a64a2a86e513c22b846378b5319720bd484f95750d8a297c085838d187e068c93f8bdc831f50ec590417d817a10dc5f2915282eb456424d41679a9e0c0208cc5e5083e18fa083c225271903e667d8a7318a653fc67440a18b16555c370408f82ae421c17c406da236401c13f406b84a22c42034cf030179019e1d683930dd209241498e1913e602041c281d5217d019682d8f9903c5017e85f86d503b90046032805f002220cc03381fb0d26272a032c069020e017c008883300ce07ec34886c90b9e1a3c032910b0ca60a4403586310da23f5c06393b1130e44aa035c05f002220cc03381fb1346041c02f80111066028403381fb0d221b2432e86930f5a01ac34d839921fe2292035c05f00ce00444198c290d6214dc0fd8693138d01a602f80111066019c07c81fa80cf0044419810700be019c03486950d5a186c30e86c90b9e01ac89180c702f901ae02f8069002220cc34a86ad0c3a1b240338107065e238a034c88f00be00444198b8f0d92019c083832f2a2a2302033c0111066017c03389230d2a4e2c4494067802220cc3c8810700be02840338695133a1ab4123861b0c2218743644067802220cc02f8067031e1ab2033c8f100d601a478b822d00be448c49d4011811e041c0368e03020e019c116808f00da0cdc1a6801100be1aa4032811907722d8c043816706821ab4357852f065e10ac1a541198116041a036c7990142))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0038df70cc628ec9ab85530d161bbc0e98518800f017c2c183ad001e001c37480551341017e00a819f002a1724005801f024e003c11686a92a6218fc5fe8a5d021619c49b4808f06520a1a00fc00f002a001c37480bd003e017c5a185c920ba1bec09190b9036639e202fc015000a0ec4652801f017a003c00386e900be26940a1809880bf37dc1d880b505d2446c73a868b253a237200fc6e9001e160c00f86c7029e0eb49f48007014a4314181401f802a02f400786e9075a1b749f4957d0716001c35481ab1c922054868868b063a002c12192732236260431f400f802a1ba4342805f017a003c1c583ad1c920374560801b020d003e00786a50d06080c036801d003e345a036c01500be02f4340800700da446c8d682fe81bb46b468e405f801e005435186810d52017c2f186710c7d017e2198014801f0054351806d1b6e001c07583b3223639e434195290d4a0054351806d1b6e03ac00383b30bfe1b54340911b1cf2049c06e900700be04e488086d320ba1234341800f02ce052c099825501d104ce8dc81ae801f0fc407380df0962178400740dd802a1a8c0368db700be001c07583b30bfe440488d8e790cc6558c06e891b2991017e00a86a300da001c6db80eb076617fc0fa806d002a001c07586a31b6e0ecc2ff91c7015a1b4c36a8217200e05fcab183f100be051409e884c824f186c70e8dac81d7005403686a30d0a1ba41c583ad1c9236dc8038ac1020d01b635280950d0200548aa806c806b1b7c26986dc802b085c00a80eb024e19c41d880071cfa0d7c01a8282824f03ac0fd883313ba03ce1dc822d0f0a2e9c8bd8c3081d7430c13886e9000e00544ee80f301d6049c6de90c30d52540452e86ad021620cc89e8afc821b554c5f840eb802a19c407583b881e7430c5af409f899a482200ad0c313ba05ac354834b013e36f435688330f0a005457e90e3021623fa00acafd02d60dac86f809f000e0dac0b580f30dd24f6c7a58b5b1fc64b6c00a40f39e962d6c9ed816b1b46001c04f8dbd06d61aac41d880901e6043400a8afc821b1ba41d6860f27c20b2c0ef814d028208f42d1904b1ed23ee474d84dd10e900566de86ab10621e3c41987f10f0a0bcc871804506422c644648413161a289c5428b5316ba04342948251045e136c239843f002903ce04f816b1b7a4f6c6d186ab1076202426b85a30b3615cc37480f30dc2433c11e8d43150903ce003809f02d636f46d181df01e61aac41987990f0a0dac1cc813316320614513409f813e07fc13783b1194a0d7c0e5426f86d64f6c1af87a483ff027c003826e813f0ec414d816b0dd237246fb86a90a56027c93e8fe082d7430c0b583ad27b631645af416b8dd21a8c36e865d21822d7a099cb71177628c40ab8b7d0a6e0c4c0ae916d0d55044e09184a0800f430c0038217022615cc4ee801917fe04cc0b5810b14ba07fa179d17b22ca2f6a0ffceef06d61e545ad4133842e27740038bff091e1a941d88df7270e14046dd813306be355c4b9833100660d5c2ec41338a021a944f38663194e1d94099831906b905ae777816b21c61e3441e86ad0d5e19bc29789b882d73bbc0ab879503c60dac21381548227277437482f305f205ac0568113000e0bcc17c832d02d62ffc0ff80ad11b60e4c17d808105820dda0b5c32d11b61ba4492892f0dc21a0c0b590be865b125496f865a85f3001c37482f313ba0be436f83b502260ee486186f685f3430c17980070d06245413842f3a186001c5af42a3828e14520a4c2a315e90286002863e80db078c8b28b0e800f4e1c28086a90dd222a4807909d13ba001c2f089f125ba052c0a481171b1e01b41da83b12b3e4bc436b87aa80db17844f890c30a02006437480a107e234449719333299218fcaa0806c800f430c0d786e9201e427400385012236401c03690931e6d001e80781af1152430c950801909de08b4280800b276e46b46d686a50bfe1b4c0fa80070a5e1ac4419878515ea48dc8bd8bd4800f001c17b8b3085c73eac2378fa4847f08fc0ab42d7ab961b6a100c20115150b4e6588bb505a61e3441e8ce116962744aae877b2a5214bc16b861b0d62152c50842d7835e3382169cb4b19c206c40858329054b08b45e3429f8a32531c7154125824a28348a9428b845a45fa100cf1316cd07ce5b582511769026e212809a83a7013c9db41978a064842063c2010f51020e06391ac800b020c2e386a7062a1a340029583040a1dea002c0830b8e454c0cb88f70106171c35383150d1a36cc8a983bb03a607cc8d792d32992001414f865d1a3e34846c841978b8e1a9c18a868d032e0eec0e992d303e5081611b90b2810708142e381fb10661e148a9822d01060a2c194810b054a0b5c4e742a583f620cc3c282a4851708140fd88330f0a171c8a9822d22f60a2cab189648517171c8a98237045a08140fd88330f0a0b4a041c5c722a608b410281fb10661e140418237022a0b8cab1837d05150b8e04181150b8e454c10281fb10661e1411682dda2f630ca169c77b0517171c3538e4305161a32041c2d705a6564404142d78d4e3cd2041c8f7040a07ec41987850b8e454c11686a705a610cc88d8f79200e0a2c9b980331c2e098c21986a71ef2446c86680830b8e14648b990dd257e133480f84f685a708140fd88330f0a171c8a982a5845a) (ReplayFast.packedGroup 6 0xc142d182f5100a1e145568ae11502432408581b1159d064626d852f0a62094c30d8ad903ca214c17a87b10f661c0c404867728a2167a0b1ccf718862d6465f823103ca2f7417a8ae4824733ac0ab8185008600846368123180600e45a884550c26276c67881450b9233ba091c39b0072067c6788adf05ea048c824828b19d9010e0218ceb13b62d4465b892719dd010e0c2819100861b949728b208087064401c845502c6010c0e985eb035618eca1541ab82c6010c0c881d903ca06ac3c29237045a07845e38cbc83c3058c021819103b207940d58785246e08b4201834d08662cea0ecc9091776078c5d1817315f1074e0e98bbb177a389c0f141d383ca06ac3c29237045a074c67c8cf3069a2f1c5a041d3946633d41978b5283571eb440283cd073200e483184db118d010e0b18043030a2db45f08c03153e214c3d68785180e0764602419182c6010c0c281d3035606445b68be11806214c3d68c050f0a07661148b0a832306ac0b181d9030a05940f0819102ad0786a8a883d0f6a06140f08853170d07863148185025205920ecc1d3035606140b18c73178233c442987ad16b21e141148cf683a7061402181e719f506ae0b18043030a06ac5c38c7317c205940bcc179025106ae01c81ab180630240e5c1e50367136c29b84f8835700e40c281b30356059467b41b39782055c34a86270d5a079426d8730835700e4572819f8c4e04a20b1c043030a28bc51b816314ca059450f81918c5204a20b1c043146e287c5318a2f030a29143728a5f1c4e29840918a2507320e340fb4131840a0642021c0430262184c67841318086067c1dd81ab03ca04c467d8e6516b104c601c84db0d4a0eec18a81851c76418c2b9859f101a1ed41e9818f1eaa373c05b81630c1604c20d5c3bb14c63994512419f877606146388e651641010e0c2819f1c0606ac0218c708357067c7018cee80870614021803903f620ec40484db0b460794531419f807207ec41d8809030a2c845a890a7144906760028a3a831b34b41884185a08a05fe00390c316b105e631380ff01a905960b2808b18c10596195808b18d2291c0f386951716059463a85330c1a38a4419883b02161fc44048a5d043a03546378501122a15cc3ca41658656022c4c2801503cd03ae2eb802d05320c6c075816522dd05de2eb802d003a34b46638396802b15146ab85d7005a00743738a4b055a294485f80150189022e0bc85eb0d5218e40bc817f02ee022c4798bb301aa111429a902720da05342a28a0f1e49022e34a832b03ce05e40bf81770d5a20cc3cc9553112e08b40c28a591ed630ec0458b48830b05fc0bc8177112e042c52e86a9065605e40bb80d5088a0d94813417f877208b40bc81772aa62e9a0bcc1790c360cac0f389a72a0905e619581e70d2a1ab4419879902f2554c44b822d077205fc5358f6b189a022c5ae417f8656079caa9822d0772225c08586a914ba05ee320953682f31a5419586ad107a1ed40f3817917960f2c1e98399088e283a0bcc2f5152d05de2f5950482d714040b5831500be40340bb86cd0bfa40d20b5c9bb2aba05a42e5897282d30e3418a86a5078a4e8a09dc63f2a61049e14694bd0579035609d80d48027042c00940d5824e0dac3b980d5024e0dac2a58b351ece321a0b3c54b1ecd035606a813b8c26049a07bc34103a103561b5816701ee05a47b38c5506d603dc0b48f6701aa0bd45f38bbf02d60dac07b80d502d23d9c09d8be682d7049c1b586e50d3a17ac0918399191230840a7852482d3152c09340f782ce2c6c5828167024e17ac06a9125049a0c04a15825100021aec7be8af302460e640b48e51031a148c07b4169a0c604f496781d9220653bca33413b86d60bd45df8b770276078a0b3d045024d052608a80bd047208dc0a285cb120904a6aa981e1112d049e0948b3706d604a4093814917da07ec4198785191206c408582a5069d05260f1866f2aa6225c7958c88825304a41b54133823a1c52094c1490b9204a409380050c7e04ca0a4c12702521724ab1814584fe1a948a98005046e18fc43394e1190904cea988b2a8253172409490a32a622f9a094c12901aa049ca8a883d0f6a320c31485c922a608b4aa98af302762dda094c17b024e04cc2e48629028a04a45c14145800e049a09dd56302e62e4a099c00717bd049e5cf81270266293203bc63f00ed049e093836b1956172409d8ca30032326c0c684fd03d61e0c8bd952b191504ee1b58cab0b92049c1b38183135a2ce40a28c8b1df604ea0a2c14518b62ce40f2836b024e326ca7a810b0362322a093cc2b024e2ce20a2d0c3167104ce0bc836a824f26b41b58cab02e6322a091c69921fe43f487a4107800e1aa4701800881072bfc578825114e901d62e486a91b6e18fc041407380e601d432840eb86363a1a074c38f00aa060c00386a9064e0a4c19780811a560afc9af86392a0a036e1b28fc31b12000416682130e3502061c7806f0102021c1d5816d02d2036a06ec08d0e2902960fd88330f0a02f4116814881331fc45168b79174253fc5d1408f85ba078a036c3a50dce220c6e48019055e138c04292bd2121017e0b9819c80ab001c0f3401f9f82035200ac2951e7d003e37490c116c1001e8618015003e2f1c0038015003e085c00789cf03a614340204007802a007c00786a92ac6)) (q (ReplayFast.packedGroup 6 0x47e2ac87f321ca09841948a0f021102d6372907d1d66308c4d24073816602d403988e082130d442cf40eb807e151c74c928d0d0e55d4a2a802f047a0e5c9b28ef7059e185a01fca5d0216040ca2d80eb005e047c09b803f210e2fe408480ff210100fe0178103023e516c52e80eb021600fc084c007021100fe08f8a71007204dc09a802f01fe04a401f8b08826f047c52e810b0206516c0758a71007200bc0ab81370212079c7eb826b007e0d9400081f3152104de003811f826a2c0c08f813516c1047e213945b14ba047c09a8161090a03ac2a485130d0e13ec085810314e200e40209183169e08b451483290f0643bc0f5908b004104d6538803901d6516c0818a5d0216109ca7288a3205a430c017810914de42645e794f518a104260b28eef17b6302c5fd8b710a6636a2081c42710c61a1c05c40f5872a2d82075d45b009101ae30690ed06f101265388039005e109c07a806b000e0154a72804925ca05cc197837f02ca24342428c0b038e2fea024c427005e01ac02a94e500921b0c07588a2809300bc03580550a92109c28986830d16053c02484af032a0efc36e86df0c8e39041c44049884e4bd4024813708fd03d6213854122d648543738257071a066a035ca71084e03d4a7285490206355c1c5838d02ee19745b08a11005e09ac1b28a8900d6000207aca71084e152452e851328e601043458f5916c102e62fc8073002900be2138fef14ba045c21385490a261a1c0178073023e1a0c34583df279e13a405c9365094a270205cc0b9005e297408b811f084e1524289868700e61a0c34583df04363cfc10c84e109d242fc09a90fb06b902e60178427095e13a452e81170a92144c3438073023e1a0c34583df1c963c0c05c8295052208844668727026a00241b087c281730f7c79f82a104be099c0d392851cf60aec1b08008805f109c2a48a5d023e4f3c01780b922b2058205cc549084e11fa017c02f084e15249e780411a0e15244fd402f8a92109ca728d5728e6392c52e85130d163d649e780410d0e1a0c08580390d5230a40fd88330f0a00bc13191730956135c27382610172078c8648c3c805f1524213802e80cb029c3548065035e428c02a40419ece0102063c433018e0352032c00701ea13bc053810900ca035435485e106ca1e92096c2f701a903d6053810900ca178435480d50a8a001c313836501ea40da032c163021208b4053812d29661514085851325ba1a1c2818167012a01920b3d56305fe086c72641638212029c21c804f296604b627780070d5203541b284488213029c05e87391f2a17a207ad41101a9029e00380a718d2001c0538be30d2a035407a8c750a6e1abc41c87d102ca079c08e90cb007205c44f8841302124e6c63b41098b9e279c351810881eb001c0538be302ca187c00380a717c61d8c0b240a7800e079c06a80a716e224f407a86e717f614d469d88330f0a2c3484f92e51a9a08b400a83b881eb029c5b880d5161a302c29b80f501d2189c5ed84ad17e103d660581cb1471029e00380d502ca1a540c1816302ce0e6c7a586af1b8637448388833106220f40db87990f1e1ed4953899d079603d416382131a8a035c3ba87770c9245343a281bb025a029c22087f482cf058c003816501aa3d2c08e86950d5e20f43da88330f0a05940b38b1916fa2e74618416781d205c45ad8b490072189c66e4163800e25140b240478906011a07bc1c9215d010e212843911b900e601c845501ee010c0b194010086047407b854b00ae2d4a0b1c0f700864ed421988ef167503de0c280f70086059c08a80bd02fe0e5428b816303ce00e422a81450bbe127a0c2c16319e9059e5ab816381ee058c0b38185153e2a4c0cf8038830b03dc0b3816302fe063c5f0951510661e140bf80f700862c8408a8327017a08b40c2418f81ee18a40b38163008605f4116818f0d2a554c19a824704a23a245de418f80862c2c08a8bee82cf058c0bf8ae10012301407b9515107a1ed4418878f10661e6434a817f18de059c61f870506f5059e02180e901ed058e021817f02c603dc0fd883d0f6a20cc3c2816718de2b845dd82f507960e647328c3f22f608b40098cb882cf010c0b1832702cd06160bf8b8722f6306a0b3c043022a2e8c07b80bd045a07ec4198785064619e40cc416381ee07ec41e87b510661e140bf818f00122c845408fa907960e6459d81630086077c57c9563064645ec1858b15071e0e0414c8cc1037a08ec4114163845a067207bc0f7197d048e30f86c681ef03dc67b401380260bb207bc043022a2d6204bc031053239e2049c54501ed010e049809713d6010c67d8015197d025e0218123012e058cac8955d0ef629a20b1c097077208dc02189b10a8a074204bcb3b0086061421986a90a8a06bc2a7863f01aa001404b412393c2010c65c801519e9024e049804280b3448c0f690d50465010e0918043030a016460d81850072058c6398c6f1642059c62f4163830a2e1c29b862710b231bc590810b0362317a02cc12302c628bc5d7803909b614c402c830482c7010c0918163147e0c3c01c819114ca14dc31388591f62042c11683b90466297a0c8c0430246058c091803909b6287c17a8a5f008628fc0c88e2714c5064650f8873030a29845df8a3706c2295c2228fd3049e40820b1c1e50072136c0d981630322) (q (ReplayFast.packedGroup 6 0x54c0bc8aa081af022c53b817914e9022e3548ae71546002455d94810115033628085030d0e0d1c1be40b98572036415f409f892a40e2049cea5223102362b4803880874bc401c4013808638da007cccb001e282400a8d06801f003c6808013019a426401780d5011a14c4672408d805e035406684db0b46201c5b087cf1a0e33944f38493090628441a585090351004e0098093002600e4672804901aa29bc0078d01179e31ec50485750a62027ca74878b101a2d8412283cf0526341a009c039001e3404628801314de426401780d519ca14c440185288027314401c800f1a022f3c63d8b61002608b48bd878b101202340c185c3023a27fc97c81df0171033650480cd0d862d846838ccb02de1984331811d01b9033607a86c48127024c68340b98a5e1674672409f9012089c680409396c2282419780811c06092450881c518260d9401e8aec8123020419b405b82d2177cac186a502d20eec24f80b680a7560c0b5816880570e3418a8237051e472c97d8268804b1dec14f401bab060c5409840118a86014c008801b006200ac212805a80371bac0498855004a024404994f70db200444fd80d504a6180c00d820706c622248a58a8681270094048825313f6014c301801b215a3a6400886eb099a027c0e681410126482204fc0250122014c4fd82530d3a02e42c4809f0eda4e6408083f7004d027e01280b90b12014c129801113f602443018e9900361a743758151013e187c1cb85aa813f143c266809309e64acc05493d912e5024e1808433055a18ec64e89410686235a048d0ad1d32014c4fd825308ee033422a860300220c0400d80190d3a1bac3548591085e1daca7b802f10aa50f4103814704b602443b88941277e3a82012c2530022009431a802f167d009602989fb0126449406a924b0b1238ec00d82531d32004434e86eb0c3e1dac01285db08720c04362839706e20dcc5cd82a102a216b41b18940804b0094049c0530dd603bc01380111c761a74049850f2a6623942e84093a49616243b68e9902a206fc3b8405380a600441298635008a139c59f40539d32004406a804500a638ec45f92a51c2a014c74c801104a6011471d88bf01aa006c84b86030206027a029c09300a61bac4a1409381aa011485683ef0036024c84b80110dd6162406b84e314fa040c89280ef167d035e06a8045215a0fbc00d801105ce040c542809f88062a1a049c0292276040c4a04053808a16b49258a0529ca027a00dc253002208f42f0804504a6004411e85e12236014c8039381003228142c485870af61db400d84991686094c00890ad047a177474c801920ba025c84b88130145006e00c84eb219a006c0ac405384a6004411e85e1008a038490a82230a35004637580112482014c0088543215a094c00c86eb012638ec8d280d7193e038c74886c50c760aac221864e81c7024c925801101ae327c00c90b71992150c049924b002242b412980d70032014c2bd8e3b234a230c257863b2626174c80840d780a6024c92585871c76150c129801100321a7437585e10d8a4b9415585ff01ae13aca7284af21f6044a06bc09300a6492c37592e503d2150c2c38e3b215a3a64279836122ad024e02980110a86094c37580930db2035c07781e9046e08e42f086c50556038c92a9563229613ac6f8851281c7133433480af103213ca06bc09300a616242a1825300223a9406b863b0cba32742758cc881af024c00880531d4a139427386631991024e2a1809301731bac2de40938a86014c26680110dd607342d680e5154a281475280ef03f1014e008854304a63a6434e804500a617847528c9f048242e410f92390126115400b81bf0c75024e2a1804501aa024c00880530a86094c2f08241043e02e2049c543008a004402982530bc2004400c8369199101163d4847f01a900462a18011008a039c0719238808b004412c85431d320c1a008c69d1256004415d80450122150c2ad4091803216241044045808a1bac2a1809101de3a6484b89471991024684b809109da01142a182531d3202bc49580190dd618ec9728093208502460088d48808b00442758d4880370314453945e8023150c375909f1256006434e8a050b12161c02280af1d321bac06b801101aa006c0d192c080371bac1298635212e3e8c1ed858904a642b474c80190122006c3b682d90af6028a06bc38d104d011644880c501c248e2008d097125628142c38589215a094c74c80190d3a1bac8ba8011108217041b18b951ad2051c103889103fa0b0c022846d08c600ec3af8fca808b083c7dd8615008a034c6ac4011a12e24ac34e8a050b0e094c74c91750dd600642c685890c3642b42c887a9059215ec41480e103fa031408194b3027a047c1328f1f1f8e06d410992a50586035c075901305d60acc0088be920c23d842608214823f0b0c23484631f8a3d7401d875e8207304479d40eb83721dfa05acc6918d631742e48977163e343c8c140a1814206ba03bc065000a01da039c02f00ed00fe00c8038805f00fc2a38e99251a1a2c343868309f655d4085862b00725154017842702061b9488993cf1afe449423f84d709c201cc45180b50d8a03ac9728bd3045a41e4242811f0ae6418c1cc813502ae00848b4815d14cd04d601c857505a604d419487830f1e22dc56d879317f504d601c85751765) (ReplayFast.packedGroup 6 0x140401c400180561aa4003802300021a9400280090b92454c050911b235a3de417f40058046001c354800900020154010802b01422fcc0a140018046001c02a802100561aa4032804700023aec0a180088003011c354800706ca01940118005005600242e4804d01fe10b4135822d223646b40008083025e0bfa011c021000e00ac1ca8517004601940238620804700841ca802b000e145c84f805900ea00944be86870baa175c991831f035a10ec011402580420e54015805700aa009408d80870382049c04f871480af008402c802b000e0e5428b807500aa047402b40258056008400383950a2e016403a80050d5218fc352909f004a04740429245046a1a2c066835925f102161ca80b904d2350c154802280eb1aa42e4814480b300841ca802b000e145c017862080ab008401580551c0603a202ac0550042001c3548e3d001101560158021000e001435480b700ca002403a83d680430084015808b0b92558c04286a9028a0192010c02b010a022cab181c3011601540158085000a03fc02c88330f0a08a4010405983f62ff43564021811e0ee4116808b00aa0014012800703de1ebc01080590f1a20f40fd8bfd271500860108c1910a628f2047c02f000a1aa431f802b039e022e0128007012e023c0fd883d0f6a022c52c80b510a6336a045c02b010a023c3548005012a00bc31e81fb10661e1402a8025000e025c701883d0f6a02948648c2901aa02640458f4b1076202441c87d10fe2029c63a8cfd088a3ea417a90ff1ff206e469a919b228635d46cd88b904e60b8a053c02f01aa02f429480a7007231dc2848154817b035412e902309b63fe46ba9068814f14a4a7483e70071029660f8c4510a62902045d17b0115026604b8095005e3d2c06a808f03f620c43f288330f0a00ac0428e0300aa00141168ded047e0c8c8bd8ca70cfa30ec62688b72209025604781fb10661e1401580851c06025402a408f800e059402a8005004a011c60783b90c4a023a04bc0850056006404b80a7008e15041dc8eed06d1025e042802b242a0e34373800700aa07ec41980930f0a27f415680958772342c618408f845a043202ac05503f620cc3c2802b010a001435486a51c06023cab185c922a623e40a28077045a02640e1941f047d023e0158055000e2e2c48881fb107a1ed40128fa9174e00545074055800a011c1dc8de9045a0094354800706ca000410082f5175201545b4408b989a3d8c2228c3a810b001401580250d5218a400380092ac617246db8077045a401c042812903de1ebc58e8b0714461a9405288531ef2025c59e8813048652ca042c6a9000a001c004802b0b922bd403bc02f027501b617a8b2680ab18941289197171d00160158005216a3a42002c055000a0214036831503f620cc002802b1c5a0c6418b830b0d165504329828100ee30c407987990f0a0dbc0ad8ba7024243244808e6c810b1aa45ff800880db01b400286a9000e002203bc2ab072a0ee2036c02b000a01542e786a70d1a07ec4198db30a06033417e80f280ab00bc002802b0d5205ea002c00500a9016e0c6893e80ab0194078802a808f00bc032402b80aa00ac02380070d5200241ca921519fd0156015804719fe00ac35480070012025404980550d4a19bc01286e7003237240ea8cc9005e1b14320805b018606242c38d610069016e00c805b00da372437380c50df20b7c174865500ee0b846578e9e80ef0adc13d405b8162021427582e08057015403b808b045a02f4002808f00aa00ac0028077011608b402381fb10661e1400386a900b604aa047c05503f620cc3c282b5011d02f6050805481171aa404583b880ef011c02a80d700ee05f405e8739270e049206bc315077656041c1816d1c2205a40914077845a07ec4198785135208fa035d29d276d011e02a81fb10661e14354804700d6001405080bd045a023c02dc237062a56041c680532106016a035c047000e009463c805500d607ec41e87b51f52077cab48cc880d729b402a81fb107a1ed4429800718f1011e00386a9001200ae02a80a11685009601280d7005601940508a7c805700940178a7c804b035c03b80250056011c01c806b01b200ac03b80b79c060192015c0d700ee0e3435480dd00ca0c54ac2801b0056420c35283bb0292014c05b40dd805e2b5206bcad300ee00bc053810715d501de03b8ad300ee001c55d80dd01ae2ac401286a9005e03540538537185212b400440dd804a01dc51080d7156216440038abb02ca079455181fb106620ec3c2880922f608b41dc802f01aa3d2c839407781ae009403b80dd01c6035403281fb106620ec3c2880900b228640039075154d038e06e80d700ee0094017842d01fe02f4358822d106620ec7cc812f0f0a1fc4404803922f6286410e8aaa81bb009429b853301aa03660178acc80ef38f403b80bd045a035c03281fb10661e148bd8aa880ef1aa4017807681af2a5c547802f01420192045c02f1fd1009604580d7004a028601786a9014100965478025077208b406b808b03f620cc3c2832902162b4445094ef0a8a09dc53e40d795ce22cc569801515d5009606b8395242a009206bc61f004b2a0c4568ae70116055c0fd88330f0a045405e822d046e08e411f83290216009202cd17b045a016405e408b800e035c045959301b2070c03240d98116)))) (q (q (ReplayFast.packedGroup 6 0x50402e8db50e1e148c3f58082809f00040268547019200dc70985151c42010c02e870f0fd601d404185950a46388c6da8361259d013600081011c4a043c0718e1280975154000404980ba1fb4041404780760182021d3f30001004685680008017000401f800b0086152c37280ef1715002e0008043008e152c37280ef000200440ab8a9700162eca023d52d0001010e01f80010022055c0218b8d05a62a64005802f1751010e01f80010022055c37287a7224a152c02180b50402011c01f802f1709008e0118766808f02e40538fa680870004008815703ca152c12980470c76030c0218af50866290ca94851b009e13ec0028161090a35dc0844047800200bca2a8ba68087000400881570a96094c31d80c31ece13bc5d080b9014e4192005c2f50186002a020c0d51ad500fe822800080570364015403581d641a2015c0dd01d2414a010c02d02710056227803524464a4a007c00128aa13ba004d06701c641da003c011000300240038001178e01a4007400b814e0c12003c0010016002421980070041002e02c802100160024ac880148017002401781cf0866002c045863f0602428c038865d0056405c69080f0807b1a2c8128e67070d006628180050d86058406784d105ad002e00790c300160062011c5490a06219c4b98a5a803704b42f080448033002400086e900ee00bc21990c10d0e1a040359050802703fc00290b8800f026449f85c90ca20b942f38103095e4cc4039804a8003021c04a804100b2172400380010046017c0c9832f2aca0c6c04280f680030064003803f008202542e48059010e00040028ef50092023c861822d046e014c07c80b715ba019435280132645001e00c801b00460c3c003804900b2010404a808700aa13f40f580430f060c948bd810b045a062c5e890a48037016402080951c060cbc0af806506ca015c04f803d0035010e02a84fd000e01240208095003205740f580430f06342c05d400780b201040038395004648540268217019a01542ba804702b601fc0ef82d480ff010404a85c900b23bd40298019061e021c03f839b00ca0244a63810b01f22f7203fc3cd0f0e1ecc11688090176030c2cf404780b202541ca92151c7a010e026809700fd00060268041012a172402c80870306001435f90c300a600040828023061e011c04880650f2e0e6c0ad83cd0f0e010c3d9822d0ae6202405d80970b3d011e0428046820b172402f8105032500d601a92928143038c790403980720282082c0851175040e04c84aa8203035c70940ff805a0c6c868821b204a505a07dc0e91b2d036e07180bd1b29026e07180bd1dc502463528c84811f026c6ed80bb214a24e48514039a86600e2040c03305323cfc32884d1066501fe053942280e701fc003838f242a1b1c03995410d461974a9d8007011d01ce003800900e6016203fc007071e48541eb82972b0a2cb43638299275205b4352831507be51c403f90170496060203fc661217e01fc099406780de3c22003c007071e060c007832f0122380c14980812a02077431c8ea500ce036a05bc77b016d001e193800681f3014c17a801a81ef462c08c408d811a02840829260817f1b94831945d134a02fc94940f58ed2054203ec07d014103ce002851481e3132c949406188aa018202ec45500b9018e22a806281071154041407588aa01d206ac45d01a903ae22d80d481d3118406a40e388c6035206ec46701a9036623780d481af119406a40cb88d20352062c46b01a9030e26d80d4817b11b406a40b9888a0352053c53101a900e62b58038814315bc01c4099892600e2042c497007101a6ab18d0e804b08dc012405faac6017a02dc4c902e9015e07b826a808f10940cb402b9f9e0352012c1a11bb5006600c81e30012172402b865d00ed006605c804700ae02640f18085001205cc01585c91df60064654805b014201a43fb879f14f2009435280a680d3015c04c81e3010a00240b98019195224fc24280a10072157c27e80688173430c04c40198032026402b8115001102de7558512814f03ec0d840a59e221aec791400180020db2050c00106a9027e0008a108133000458140978002406204ac0011995023e0008b608117000459440878002561a042c001123d020e000853c80eb000429f406980022ee2032c00117e901660008b4480af00045d64055800232d2029c00118c901360008cc48093000452a404780022e42015c001170100960008b748047000461a401b80022b5a00cc0011469003e000800f18fa430c5b2400f8002003c00c802307760c540108dcf000e1a9400d80690042006402980238002078c60b830d0032001c53980231a0607946748009004a00e42ba8cd10092273c06a810b27da0a72012c00119d2001c5398d031152035426d8531060a0bd457740238dce006400092e516c9006600083c7142a008c0128d03003208b45b28cd103863fa2012c0010046001c53981e518a60f1c0f18ce9004a3424015857319a2273c017810b01aa43249f5829c805700040f1800714e6314c011802507321a94371802b00830004668402b939e2f1c0d78041027e32340a58352804b00040f2830f0f0e0a9466840198002314c0f1917b0f0643bc0038a73003200e40ae80f9019645a42b9872e80470004683402180022d92004c001001d001e00082f0800b) (q (ReplayFast.packedGroup 6 0xda014c01d005e030c2c88039021600dc854802909ed00e6021802f009210cc01380470a2a1a0c06880350c7603240a8401d805e012400e403580e23a5a018c5910086012497480050d060474023807101a200c406680148063010c038804703e2075c051402b80860114026802b006900a62668084803b02a40068d5680330244060809c8023036402b400d803201e414c801d005200b41ee805b00ee186c01888bb0162003402080ad015e019c3288655090a01a4038800700221a3497284fb000a020494991ab027218ec051826d148610cc063822d09ae008401c80d300da2a0c05388e680db0bbc03680b9019641aa01cc08900f9008601c80cb0041022604f8575007d01f608580ef06521e243818677150615d4069407980ee003431d8019001a02c40568069000e02749f893d880cf00b4014801d07ba0a64326405b8032014c03892e4803301dc0278018804303ac0444019815a010400c8071000e019c277802100b60542033c0ad002200b402080670032003402285e1015e09b4020810b006e020c035843300e7001c0568ed5023a293c03c80df0076007a035c10b018600da02dd55d0d8a047403940198c7600360068263003a00c401488dd0176006400384ef00b600341318031005200b400e89672022006436c806b11ba1a3407080b100620014257808f019d016e014802d003a259c0358031001a237434680410a1e36aa00cc00d04c60074018802911ba00b44b3806b00820114346850f1b5602ea006c00d008202b400c850f01e90066006806b015a011407380e100320b04361838d000a001c00a4019808a0384006868b00ee01ac05880af00520074038800709de016c9d286c5095e1df400c864701a9019e09c80a280b7015411e8029005a00744b380b7016a2714115400d805200740189303117601c400686c5011601ca01ccfe701c63faa006c011008201dc01680ad0272028c085800700e201ac018801d00524c0c45d8015015e003474890b926b6015406e8067271201f401c851300b6129c01b808300f229b2041c0bd01d2029203cc07901f6061c0748ee480f3036c0c3809a80bf002c02f4067816202b405780672511002600480bd01d241aa020c0e50022010402282a30a1e0322020c011008e01e201dc03b00823cea03cc0e5008a01dc31d85e10022025c0a3800700e201a405880ad01e61454362801525264efc1b980828077323c0718d6a806b00d401d406381423ca201ac0c5006900ee82c80d7209900de03c803b008600dc0a5812d008a010c03780370076143c046806301c63d7a031c03b00c603c407182791fe503c601b850f0076010c0378063008e0b6c07182731f4901e6021803b006e052c096806f00c6011c03c90570a1e02347b2827904e63ffc16d8fae811b1784a3e4079808600dc0a584130089018e0218037029601140468043006e051c0a5803b025a01bc08b811d0a1e564c03c8063159a287405381e51e5101e6a9480790c762bac88a8e90811b010c01b814702960d6c5418ad11ece2b9a03ec07d011903be08e800b142d02fe0a38042807f00fc5914015807e0052000c0bf00010296052800081bb00fc4d740d984b20002049c03f012501b601f806c81ab00fc0bb40d3807e29fa044c089000102ae000803f01550346a158000814700fc05140cda8020002064c001007e06fa05dc423000102de000803f22e902d601f866b0001027e01f8fcc813b41f40004099839a000204bd1250001025601f8d74812300fc227408faa4e0002045d4630001021e9da8000810b492c0004083a0c6000203fc03f231d01de129800080eb38ec0004073807e0e5a038c6e5000101be35a800080d71a7c00040698d3a0002032c5470001018e01f8ab480c300fc630405f807e28aa02cc03f0415015e01f830680ab18bc0004053807e0c02026c6bb000101262a58000807700ec026404786c2000201dc00100a600dc021804706c20004319863500861ae435a813d028e015c77e80d1007651f4024403b807e3dec180803b05621b1201dc03f0d163dec18080d12286015401d805d0e1245c402f8f6f00b208448a785b706ce0cdc8cc8c0d05a23ed202fc2a70d8901667cb8f6f0422350202bc0010c6618d402186b51bde547c9b18603129e1cec1368f4d1cc621bc80282c3007637fc02e8709044a4b1c2638ffd081a400202acf391bde3d32023c04700aa00043198635009e294c5b84055808e09cc0298c01000200fc31a8055005e318202ac0010c3619dc32a83290f0a1eb4a2390fe808f00fc00086350c36014c0238a97281a1eb440f86770caa2aeca2383ca808f01543ae870b008d0156107809c80a70004a2a802f00a609d456940538002034c01b945500a64aeca8f820d04363dbc162805500c61c248b8828480ab0004a2a80432a3e09f47d986b5221a51f2029c0d3006e0134027910d00930004021813d0c661ad42a3894f1e723ebc7d28e570076148c024404f8c260002026d579000100de000804d0a8e094c000804d0a8e145471080431c260d8401b85230a3e36d49678e22806f000401f804d005e151c28a86830d0e1a2c28d842f0c6600dc001804306c2013c6fe86b91c42020c3f5870f14fe0d249208de2809f01bc9a18def06120a8201bc001009e37540268547019200dc7098e210086) (ReplayFast.packedGroup 4 0x1c42898045000a0fe400a40339082014401f808d012a0aec495935b0065004e02f82f501dd000e216841d085e02fc28a8505009e002404980330026000c144828f0169000e20e80bf01e614543418009085e141421680930066004c1068041009e00c4038800700ea01dc04c8015012e11dc1b383bd1e0a0e3401e807f2482000a009c04f0062433c20e80bf01e610bc28a85050d0610b40048093006608340208071000e01dc04c801508ee011c1b38f05071a0a3c00981a50007060c6bd8d6700ba1c2438591710e2e44a403d8003022203b46988d33059a4662010c0210085011e72a804280830504021403f80de010a01cc04d008500c60218031009a051c06485148063010c0a680768053020c031400d89ee00ea004c04300a6012400480d10c3600340188029004100c6003800901a248740188bc7167900c6004800716b500a6003803e801b0024003804b16b50026014800900962cfa005c00b145900260148591009213bc0618037021603cc28d8515006202a405680b1001a4a4c4338009087215d45a4403180860124061859109de00dc0858031008e00e43b4805902a100e602180c30b2213bc01b810b0092011c01c809902a100e62778037021614542828683006900a600e802f0186012401885910052146c08593651e0e))) (q (ReplayFast.packedGroup 3 0x18ec018800d015a00743b4803d01fa0542006c0d10c3601240028011001a021c28d80130041003600880090126013c068863b006201242e880b7000a001c034923b004e00d430c81510cca03bc00b800c800b013c034800524760064018803f000e0124004802701a202dc0558093006a17440a88619002e03f408e850f0cce0074019805700762baa002c03f009e001c03480710092144c002802b1a42005200cc04101a100060348071009e0064003801503b60002020c63b007f013c0348065005e00240498023005a00d401e800302a2042c569804f21c601843c287ad009e43fc5f8839b186100f6027800700d2) (q (ReplayFast.packedGroup 2 0x2dc08580bf00123d9c0078029006e006c00f8073002200ea002c0d10006012c003803900123d9c007806b0003000c027803900120154003806900e203cc28d8515002a000421c868b0166009438e4003809e01a4002800d00ca00bc004803d0126000c011802d006a054408e800a801b013c034804901a2) (ReplayFast.packedGroup 0 0x201c497280088003001c02780030096001406880390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37693 : (runProg 6 (evenMask 217) (s37693,get4 s37693 0) p37693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h54 h56 h64 h68 h76 h84 h90 h99 h106 h107 h110 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7724,(R u1 Z4 1)⟩,⟨Z799,(R (R Z4679 u50 50) u53 53),Z799,Z799⟩,⟨(R u1 Z1672 1),(R Z5479 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z7126,Z2640,Z2640⟩⟩,⟨⟨Z287,Z4115,Z7851,Z287⟩,⟨Z1023,(R (R Z5065 u22 22) u84 84),Z1023,Z1023⟩,⟨(R (R Z1868 u68 68) u99 99),(R Z5655 u38 38),(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u121 Z2955 121),Z7267,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4278 u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5204 u22 22) u53 53) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5841 u50 50),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨Z651,(R Z4446 u50 50),Z651,Z651⟩,⟨(R Z1495 u125 125),(R Z5338 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2426 u63 63),(R (R Z6994 u28 28) u99 99),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3550,Z7586,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z7749 u28 28) u99 99),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4915 u50 50) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1743 106),(R Z5521 u38 38),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2673 56),Z7163,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4148 u38 38) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1074,(R Z5095 u84 84),Z1074,Z1074⟩,⟨Z1923,(R Z5689 u53 53),Z1923,Z1923⟩,⟨(R u121 Z3048 121),Z7294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4314,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1296,(R Z5239 u22 22),Z1296,Z1296⟩,⟨Z2196,Z6895,Z2196,Z2196⟩,⟨Z3385,(R Z7469 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z689,(R Z4490 u50 50),Z689,Z689⟩,⟨Z1574,(R (R (R Z5364 u38 38) u90 90) u107 107),Z1574,Z1574⟩,⟨(R Z2479 u64 64),Z7028,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3606,Z7609,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7777 u99 99),(R u1 Z41 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4973 u50 50),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1770,(R Z5562 u53 53),Z1770,Z1770⟩,⟨(R (R Z2718 u84 84) u120 120),Z7197,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4195 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),(R (R Z5129 u84 84) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5732 u38 38) u50 50),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u122 122),(R Z7333 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4354 u53 53),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,(R (R Z5263 u22 22) u38 38),Z1375,Z1375⟩,⟨(R u106 Z2279 106),Z6920,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3443,Z7506,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R Z4546 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1597 127),(R Z5395 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2506 u110 110),Z7059,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3642,(R Z7647 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z4067,(R Z7819 u99 99),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z956,Z5031,Z956,Z956⟩,⟨(R u4 Z1825 4),(R (R Z5602 u38 38) u50 50),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u127 Z2865 127),Z7242,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4228 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R Z5166 u50 50) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R (R Z5802 u50 50) u107 107),Z2057,Z2057⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7377 u99 99),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z620,Z4403,Z620,Z620⟩,⟨(R u76 Z1430 76),(R (R Z5301 u22 22) u50 50),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,Z6955,Z2332,Z2332⟩,⟨Z3495,(R Z7548 u99 99),Z3495,Z3495⟩⟩,⟨⟨Z761,(R Z4628 u50 50),Z761,Z761⟩,⟨Z1641,Z5435,Z1641,Z1641⟩,⟨Z2602,(R Z7088 u99 99),Z2602,Z2602⟩,⟨Z3692,(R Z7698 u99 99),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7728,(R u1 Z12 1)⟩,⟨(R u76 Z803 76),(R Z4688 u50 50),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z7143,Z2648,Z2648⟩⟩,⟨⟨Z291,(R (R Z4124 u22 22) u84 84),Z291,Z291⟩,⟨Z1050,(R (R Z5071 u22 22) u84 84),Z1050,Z1050⟩,⟨(R Z1897 u53 53),(R (R Z5659 u38 38) u53 53),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R Z7273 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4284 u90 90),Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5213 u22 22) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5864 u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7439,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R Z1499 u125 125),(R Z5345 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2437 127),(R Z6999 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3568,(R Z7591 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R (R Z7753 u28 28) u99 99),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4935 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,(R Z5526 u50 50),Z1750,Z1750⟩,⟨(R u56 Z2684 56),Z7168,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5104 u38 38) u84 84),Z1105,Z1105⟩,⟨Z1963,(R Z5696 u50 50),Z1963,Z1963⟩,⟨Z3071,Z7301,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4319,Z512,Z512⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5245 u22 22),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6899,Z2210,Z2210⟩,⟨Z3412,Z7479,Z3412,Z3412⟩⟩,⟨⟨(R Z700 u110 110),(R Z4498 u53 53),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1580,(R (R Z5368 u38 38) u90 90),Z1580,Z1580⟩,⟨Z2487,Z7037,Z2487,Z2487⟩,⟨Z3613,(R Z7615 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3911 u90 90),Z7787,(R u65 Z66 65)⟩,⟨Z918,Z4995,Z918,Z918⟩,⟨Z1782,(R Z5568 u53 53),Z1782,Z1782⟩,⟨Z2764,(R Z7208 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4202 u22 22),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5134 u53 53) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z3243 127),Z7338,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u76 Z585 76),Z4371,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,(R (R (R Z5279 u22 22) u50 50) u107 107),Z1381,Z1381⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6928,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3449,(R Z7515 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4598 u50 50) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1614,(R Z5401 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z7068,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7667 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4078 u38 38),(R Z7825 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),Z5040,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1833 4),(R (R Z5619 u50 50) u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2874 u120 120),Z7246,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4239 u22 22) u53 53),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1174 71),(R (R Z5178 u50 50) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R (R Z5812 u53 53) u107 107),Z2069,Z2069⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7385,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z628,Z4415,Z628,Z628⟩,⟨Z1461,(R (R Z5316 u38 38) u90 90),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6966,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3503,Z7562,Z3503,Z3503⟩⟩,⟨⟨(R Z779 u12 12),Z4643,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1646,(R Z5445 u107 107),Z1646,Z1646⟩,⟨(R (R Z2612 u118 118) u122 122),Z7099,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3725,Z7707,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3787,(R Z7736 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4704,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u99 99),(R (R Z5495 u50 50) u53 53),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2661,(R Z7152 u99 99),Z2661,Z2661⟩⟩,⟨⟨Z295,(R Z4134 u84 84),Z295,Z295⟩,⟨Z1056,(R (R (R Z5079 u84 84) u90 90) u107 107),Z1056,Z1056⟩,⟨Z1903,(R (R Z5676 u53 53) u107 107),Z1903,Z1903⟩,⟨(R u57 Z3020 57),Z7278,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4292 u50 50) u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u57 Z1245 57),(R Z5220 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2177 106),Z6887,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3357,(R (R Z7446 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z5350 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z7011,Z2454,Z2454⟩,⟨Z3574,(R Z7595 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨Z878,(R (R Z4946 u50 50) u90 90),Z878,Z878⟩,⟨Z1754,(R (R Z5536 u38 38) u50 50),Z1754,Z1754⟩,⟨Z2695,Z7176,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4167 u50 50) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,(R (R Z5109 u50 50) u84 84),Z1113,Z1113⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5720 u38 38) u107 107),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4335 u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1361,(R Z5251 u22 22),Z1361,Z1361⟩,⟨Z2247,Z6904,Z2247,Z2247⟩,⟨Z3418,Z7490,Z3418,Z3418⟩⟩,⟨⟨(R Z704 u110 110),(R Z4524 u38 38),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u127 Z1586 127),(R (R Z5383 u90 90) u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2497,Z7045,Z2497,Z2497⟩,⟨Z3617,Z7624,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R Z7800 u99 99),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5006 u38 38) u50 50),Z926,Z926⟩,⟨(R Z1790 u3 3),(R Z5575 u50 50),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7216,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4211 u22 22) u38 38),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5141 u38 38) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R (R Z5748 u38 38) u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3247 127),Z7347,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4387 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1387,(R Z5285 u22 22),Z1387,Z1387⟩,⟨(R u76 Z2287 76),(R Z6936 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,Z7519,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z742 71),(R Z4604 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5408 u53 53) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z7073,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,(R Z7689 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4091,(R Z7830 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z5049,Z971,Z971⟩,⟨(R u4 Z1838 4),(R Z5628 u53 53),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7250 u28 28) u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4255 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1189 56),(R (R Z5193 u22 22) u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2078,Z5821,Z2078,Z2078⟩,⟨Z3317,(R Z7401 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z4427 u38 38),Z635,Z635⟩,⟨Z1474,(R (R Z5321 u50 50) u90 90),Z1474,Z1474⟩,⟨(R Z2347 u125 125),(R Z6975 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z785 76),Z4655,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1653,(R (R Z5458 u38 38) u50 50),Z1653,Z1653⟩,⟨Z2623,Z7104,Z2623,Z2623⟩,⟨Z3735,(R Z7712 u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3822,(R Z7743 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4907 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5510 u38 38),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2665 u99 99),(R Z7156 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,(R (R Z5083 u84 84) u90 90),Z1067,Z1067⟩,⟨Z1919,(R Z5683 u53 53),Z1919,Z1919⟩,⟨(R u57 Z3033 57),Z7287,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4300 u53 53) u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1277 121),(R (R Z5229 u22 22) u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6891 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩,⟨⟨Z681,Z4482,Z681,Z681⟩,⟨Z1553,(R Z5356 u90 90),Z1553,Z1553⟩,⟨Z2472,(R Z7019 u99 99),Z2472,Z2472⟩,⟨Z3591,Z7601,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3862,(R Z7766 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z909,(R Z4960 u50 50),Z909,Z909⟩,⟨(R u106 Z1758 106),(R Z5552 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7184,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4176 u53 53) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1124 u118 118),(R Z5120 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5726 u38 38) u50 50),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,Z7326,Z3115,Z3115⟩⟩,⟨⟨(R Z545 u107 107),(R Z4346 u50 50),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1368,(R Z5256 u22 22),Z1368,Z1368⟩,⟨(R Z2263 u42 42),Z6912,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4532 u38 38) u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R (R Z5388 u90 90) u107 107),Z1591,Z1591⟩,⟨(R Z2501 u110 110),Z7050,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3632,Z7628,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4056 u22 22),Z7810,(R u4 Z160 4)⟩,⟨(R Z941 u3 3),(R (R Z5023 u50 50) u107 107),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1820,(R Z5592 u50 50),Z1820,Z1820⟩,⟨(R u56 Z2832 56),Z7223,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4223 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2036 56),(R (R Z5792 u53 53) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 Z3257 127),(R Z7357 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4395,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1391,(R Z5290 u22 22),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),Z6942,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,(R Z7528 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),Z4623,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1635,Z5424,Z1635,Z1635⟩,⟨Z2556,Z7079,Z2556,Z2556⟩,⟨Z3670,(R Z7693 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4103,Z7844,(R Z268 u22 22)⟩,⟨(R u4 Z982 4),(R (R Z5059 u22 22) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1858,(R (R Z5639 u50 50) u53 53),Z1858,Z1858⟩,⟨(R u57 Z2941 57),(R Z7255 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4262 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u22 22),(R (R Z5200 u22 22) u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2082 u120 120),(R Z5828 u53 53),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3322,(R Z7413 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z646,Z4438,Z646,Z646⟩,⟨Z1484,(R (R Z5329 u38 38) u90 90),Z1484,Z1484⟩,⟨Z2408,Z6986,Z2408,Z2408⟩,⟨Z3524,Z7582,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z795 76),Z4667,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1657,(R Z5474 u107 107),Z1657,Z1657⟩,⟨Z2634,(R Z7121 u99 99),Z2634,Z2634⟩,⟨Z3750,(R Z7716 u99 99),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,Z7725,(R u1 Z5 1)⟩,⟨Z800,(R (R Z4680 u50 50) u53 53),Z800,Z800⟩,⟨(R u1 Z1674 1),Z5481,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R (R Z7130 u28 28) u99 99),Z2643,Z2643⟩⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,⟨(R Z1044 u22 22),(R (R Z5066 u22 22) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1869 u68 68) u99 99),(R Z5656 u38 38),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u121 Z2956 121),Z7268,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4279 u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5206 u22 22) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5848 u53 53),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3335,(R Z7427 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z652,(R Z4447 u50 50),Z652,Z652⟩,⟨(R Z1496 u125 125),(R Z5340 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2427 u63 63),(R Z6995 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,(R Z7588 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R (R Z7750 u28 28) u99 99),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z4926 u22 22) u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,(R Z5523 u107 107),Z1744,Z1744⟩,⟨Z2674,Z7164,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4154 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1075,(R (R Z5096 u50 50) u84 84),Z1075,Z1075⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7295,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z493,Z4315,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5240 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,Z6896,Z2198,Z2198⟩,⟨Z3386,(R Z7470 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z690,(R Z4492 u50 50),Z690,Z690⟩,⟨(R Z1577 u63 63),(R (R Z5365 u38 38) u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7029,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3609,(R Z7612 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7778 u99 99),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),Z4977,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1771,Z5564,Z1771,Z1771⟩,⟨Z2757,Z7198,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z332 71),(R Z4196 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R Z5131 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R Z5734 u38 38) u53 53),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),Z7334,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4356 u53 53),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1376,(R (R (R Z5264 u22 22) u38 38) u53 53),Z1376,Z1376⟩,⟨(R u106 Z2280 106),Z6923,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3445,(R Z7512 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R Z4547 u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1598 127),(R (R Z5397 u50 50) u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2507,Z7064,Z2507,Z2507⟩,⟨Z3644,(R Z7650 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z4068,(R Z7821 u99 99),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z958,(R Z5032 u53 53),Z958,Z958⟩,⟨(R u4 Z1827 4),(R (R Z5604 u38 38) u53 53),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u127 Z2866 127),Z7243,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4231 u22 22) u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5167 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R (R (R Z5803 u50 50) u53 53) u107 107),Z2058,Z2058⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7378 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z621,(R Z4407 u53 53),Z621,Z621⟩,⟨(R u76 Z1439 76),(R Z5305 u22 22),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z6960,Z2334,Z2334⟩,⟨Z3498,(R Z7550 u99 99),Z3498,Z3498⟩⟩,⟨⟨Z773,Z4630,Z773,Z773⟩,⟨Z1642,(R Z5437 u50 50),Z1642,Z1642⟩,⟨(R (R Z2607 u118 118) u122 122),Z7090,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3696,Z7701,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7729,(R u1 Z13 1)⟩,⟨Z808,(R Z4695 u53 53),Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z5488 u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,(R Z7145 u99 99),Z2652,Z2652⟩⟩,⟨⟨Z292,(R (R Z4126 u84 84) u90 90),Z292,Z292⟩,⟨Z1051,(R (R Z5075 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1899,(R Z5661 u38 38),Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z7274 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4288 u90 90),Z440,Z440⟩,⟨Z1235,(R Z5214 u22 22),Z1235,Z1235⟩,⟨(R u106 Z2164 106),Z6884,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3352,Z7440,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4455 u53 53),Z663,Z663⟩,⟨(R u126 Z1530 126),(R (R Z5346 u50 50) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2441 127),(R Z7000 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3569,(R Z7592 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7754 u28 28),(R u65 Z30 65)⟩,⟨Z859,(R Z4939 u90 90),Z859,Z859⟩,⟨Z1751,Z5530,Z1751,Z1751⟩,⟨(R u56 Z2685 56),Z7170,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4163 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,(R (R Z5106 u84 84) u107 107),Z1107,Z1107⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5703 u53 53),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7303,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4322,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1341,(R (R Z5247 u22 22) u38 38),Z1341,Z1341⟩,⟨Z2212,Z6900,Z2212,Z2212⟩,⟨Z3413,Z7481,Z3413,Z3413⟩⟩,⟨⟨(R Z701 u110 110),Z4506,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1582,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1582,Z1582⟩,⟨Z2488,Z7038,Z2488,Z2488⟩,⟨Z3614,(R Z7616 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,Z7792,(R u65 Z67 65)⟩,⟨Z919,(R Z4996 u50 50),Z919,Z919⟩,⟨(R Z1787 u3 3),Z5570,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7210,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4203 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5136 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R (R Z5741 u38 38) u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3244 127),Z7340,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4374,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1384,(R (R Z5280 u22 22) u107 107),Z1384,Z1384⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6932,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4599 u50 50) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5403 u50 50) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7069,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7668 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4086 u107 107),(R Z7827 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),(R Z5042 u50 50),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u4 Z1834 4),(R (R Z5621 u53 53) u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 Z2885 56),Z7247,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z387,(R Z4247 u22 22),Z387,Z387⟩,⟨(R u71 Z1175 71),(R (R (R Z5179 u50 50) u53 53) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z5817 u50 50),Z2071,Z2071⟩,⟨(R u126 Z3302 126),Z7386,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z629,Z4422,Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5318 u90 90) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6967,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3505,Z7566,Z3505,Z3505⟩⟩,⟨⟨(R Z780 u12 12),Z4644,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1649,(R Z5448 u50 50),Z1649,Z1649⟩,⟨Z2613,(R Z7100 u99 99),Z2613,Z2613⟩,⟨Z3729,Z7708,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4715 u53 53),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5497 u50 50),Z1712,Z1712⟩,⟨(R Z2662 u99 99),(R Z7153 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z296,(R Z4135 u84 84),Z296,Z296⟩,⟨Z1058,(R (R Z5080 u84 84) u90 90),Z1058,Z1058⟩,⟨Z1905,(R Z5678 u107 107),Z1905,Z1905⟩,⟨(R u57 Z3021 57),Z7283,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4294 u90 90),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R u57 Z1248 57),(R (R Z5224 u22 22) u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6888,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3359,(R Z7448 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4470 u38 38),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R (R Z5352 u38 38) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2459,(R Z7016 u99 99),Z2459,Z2459⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R Z7761 u28 28),(R u65 Z34 65)⟩,⟨(R Z885 u22 22),(R (R Z4948 u53 53) u90 90),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z1755 106),(R (R Z5538 u38 38) u53 53),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2700,(R Z7178 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4168 u50 50) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z5115 u84 84),Z1114,Z1114⟩,⟨Z1977,(R (R (R Z5721 u38 38) u53 53) u107 107),Z1977,Z1977⟩,⟨Z3102,Z7321,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z522 76),Z4338,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),(R (R Z5252 u22 22) u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6905,Z2248,Z2248⟩,⟨Z3422,(R Z7491 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z705,(R Z4526 u38 38),Z705,Z705⟩,⟨(R u127 Z1588 127),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2498,(R Z7046 u99 99),Z2498,Z2498⟩,⟨Z3618,Z7625,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u84 84),(R Z7801 u99 99),(R u65 Z71 65)⟩,⟨Z932,(R (R Z5008 u38 38) u53 53),Z932,Z932⟩,⟨(R Z1791 u3 3),(R Z5582 u53 53),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2771 u125 125),(R Z7217 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4212 u22 22) u38 38),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5142 u38 38) u50 50) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5789 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z3254 127),Z7351,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4388 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1388,(R (R Z5286 u22 22) u50 50),Z1388,Z1388⟩,⟨(R u76 Z2288 76),Z6937,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3458,Z7520,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4608 u53 53) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5413 u53 53) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z7075 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R Z7690 u28 28) u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,Z7837,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u4 Z973 4),(R Z5052 u53 53),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1839,Z5630,Z1839,Z1839⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7252 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4258 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1191 56),(R (R Z5196 u22 22) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2079 u120 120),(R Z5823 u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3318,(R Z7404 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z637,(R Z4434 u107 107),Z637,Z637⟩,⟨Z1475,(R (R Z5323 u53 53) u90 90),Z1475,Z1475⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,⟨Z3519,Z7579,Z3519,Z3519⟩⟩,⟨⟨Z788,(R Z4658 u53 53),Z788,Z788⟩,⟨Z1654,(R (R Z5460 u38 38) u53 53),Z1654,Z1654⟩,⟨Z2625,Z7105,Z2625,Z2625⟩,⟨Z3737,(R Z7713 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7744 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4909 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1738 u38 38) u42 42) u50 50),Z5513,(R (R (R Z1738 u38 38) u42 42) u50 50),(R (R (R Z1738 u38 38) u42 42) u50 50)⟩,⟨Z2666,Z7158,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z4142 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R (R (R Z5084 u53 53) u84 84) u90 90),Z1070,Z1070⟩,⟨Z1920,Z5685,Z1920,Z1920⟩,⟨(R u57 Z3034 57),Z7288,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4306 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),(R Z5235 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6892,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3378,(R Z7461 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z683,Z4484,Z683,Z683⟩,⟨Z1554,(R (R Z5357 u50 50) u90 90),Z1554,Z1554⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7020 u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,(R Z7605 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3863,(R Z7769 u99 99),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4962 u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1761,(R (R Z5553 u50 50) u107 107),Z1761,Z1761⟩,⟨(R (R Z2715 u84 84) u120 120),Z7189,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1125 u118 118),(R (R Z5121 u50 50) u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),(R Z5727 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3117,Z7328,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z573 76),(R Z4347 u50 50),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R (R Z5260 u22 22) u38 38),Z1369,Z1369⟩,⟨(R (R Z2264 u12 12) u42 42),Z6913,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3428,Z7497,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z714 7),(R Z4535 u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1592 127),(R (R Z5391 u50 50) u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2502 u110 110),Z7054,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3633,Z7632,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z4058 u90 90),Z7812,(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R Z942 u3 3),(R (R Z5025 u53 53) u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1822 4),Z5596,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2851 u53 53) u63 63),Z7224,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4224 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5159 u50 50) u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2047 56),(R (R Z5796 u50 50) u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7364,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z599,Z4396,Z599,Z599⟩,⟨Z1392,(R (R Z5292 u22 22) u50 50),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),Z6947,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,(R Z7529 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),Z4624,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,(R Z5425 u50 50),Z1637,Z1637⟩,⟨Z2589,Z7080,Z2589,Z2589⟩,⟨Z3689,(R Z7694 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4106 u53 53),Z7845,(R Z269 u38 38)⟩,⟨(R u4 Z986 4),(R (R Z5061 u22 22) u84 84),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1861,(R Z5641 u50 50),Z1861,Z1861⟩,⟨(R u57 Z2946 57),(R Z7258 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4263 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5201 u22 22) u90 90),Z1210,Z1210⟩,⟨Z2083,(R Z5833 u53 53),Z2083,Z2083⟩,⟨Z3323,(R Z7416 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z647,Z4439,Z647,Z647⟩,⟨Z1485,(R Z5333 u90 90),Z1485,Z1485⟩,⟨Z2412,Z6987,Z2412,Z2412⟩,⟨Z3545,Z7583,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z796 76),(R Z4674 u50 50),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,(R (R Z5475 u50 50) u107 107),Z1659,Z1659⟩,⟨Z2635,Z7122,Z2635,Z2635⟩,⟨Z3752,(R Z7717 u99 99),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,Z7726,(R u1 Z6 1)⟩,⟨(R u76 Z801 76),(R Z4686 u50 50),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1675 1),(R Z5482 u50 50),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,(R Z7132 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z289,(R (R Z4122 u22 22) u84 84),Z289,Z289⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R (R Z5067 u22 22) u50 50) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z1871,(R (R Z5657 u38 38) u50 50),Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z7269,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4282 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),(R Z5210 u22 22),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5855 u50 50),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3339,(R Z7434 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z653,(R Z4448 u50 50),Z653,Z653⟩,⟨(R Z1497 u125 125),(R (R Z5341 u38 38) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2430 127),(R Z6996 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3564,(R Z7589 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7751 u28 28) u99 99),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4929 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),Z5524,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2675,Z7165,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4155 u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R (R Z5098 u53 53) u84 84),Z1103,Z1103⟩,⟨Z1954,(R Z5693 u50 50),Z1954,Z1954⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7298,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z506,Z4316,Z506,Z506⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5241 u22 22) u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2204,Z6897,Z2204,Z2204⟩,⟨Z3388,(R Z7472 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R Z1578 u63 63),(R (R Z5366 u38 38) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2485,Z7030,Z2485,Z2485⟩,⟨Z3610,(R Z7613 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7779 u99 99),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4983,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1773,(R Z5566 u50 50),Z1773,Z1773⟩,⟨Z2758,Z7202,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z333 71),(R Z4199 u22 22),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z5132 u50 50) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5736 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7336 u99 99),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4362,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1378,(R (R Z5266 u22 22) u38 38),Z1378,Z1378⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6925 u99 99),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3446,Z7513,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R Z4594 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1600,(R Z5398 u90 90),Z1600,Z1600⟩,⟨(R u57 Z2522 57),Z7065,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3645,(R Z7660 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z4071,(R Z7823 u99 99),Z194⟩,⟨Z961,Z5034,Z961,Z961⟩,⟨(R u4 Z1828 4),(R Z5606 u38 38),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u127 Z2868 127),Z7244,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4232 u22 22) u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5170 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R (R Z5805 u50 50) u107 107),Z2061,Z2061⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7379 u99 99),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z625,(R Z4408 u53 53),Z625,Z625⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5308 u22 22) u53 53),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,⟨Z3500,Z7557,Z3500,Z3500⟩⟩,⟨⟨Z774,Z4631,Z774,Z774⟩,⟨Z1643,(R Z5439 u53 53),Z1643,Z1643⟩,⟨(R (R Z2608 u118 118) u122 122),Z7096,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3716,Z7703,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,Z7732,(R u1 Z14 1)⟩,⟨Z811,Z4702,Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5490 u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7147,Z2657,Z2657⟩⟩,⟨⟨Z293,(R Z4130 u84 84),Z293,Z293⟩,⟨Z1053,(R (R Z5076 u84 84) u90 90),Z1053,Z1053⟩,⟨Z1900,(R (R Z5674 u50 50) u107 107),Z1900,Z1900⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7275 u99 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z446,(R (R Z4290 u50 50) u90 90),Z446,Z446⟩,⟨(R u57 Z1239 57),(R (R Z5216 u22 22) u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2166 106),Z6885,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3353,Z7442,Z3353,Z3353⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4456 u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5347 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 Z2443 127),(R Z7002 u99 99),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R Z7757 u28 28),(R u65 Z31 65)⟩,⟨Z864,(R (R Z4941 u38 38) u90 90),Z864,Z864⟩,⟨(R u106 Z1752 106),(R Z5534 u38 38),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2686,Z7173,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z320 71),(R Z4164 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5107 u84 84),Z1108,Z1108⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5718 u38 38) u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7307,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4326 u38 38),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1355,(R (R Z5249 u22 22) u107 107),Z1355,Z1355⟩,⟨Z2213,Z6901,Z2213,Z2213⟩,⟨Z3415,Z7484,Z3415,Z3415⟩⟩,⟨⟨(R Z702 u110 110),Z4508,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u127 Z1583 127),(R (R Z5371 u38 38) u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2489,Z7040,Z2489,Z2489⟩,⟨Z3615,Z7618,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3939 u107 107),(R Z7798 u99 99),(R u65 Z68 65)⟩,⟨Z922,Z5000,Z922,Z922⟩,⟨(R Z1788 u3 3),(R Z5572 u50 50),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7211,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4206 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R (R Z5743 u38 38) u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3245 127),Z7342,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4379 u38 38),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1385,(R (R (R Z5281 u22 22) u53 53) u107 107),Z1385,Z1385⟩,⟨Z2285,Z6933,Z2285,Z2285⟩,⟨Z3452,Z7517,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z739 71),(R Z4602 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5404 u50 50) u53 53) u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z7070,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,(R Z7669 u99 99),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4087 u107 107),(R Z7828 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z5043 u50 50) u53 53),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1836 4),Z5625,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 Z2888 56),(R Z7248 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4248 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R (R Z5181 u50 50) u84 84),Z1182,Z1182⟩,⟨Z2074,Z5818,Z2074,Z2074⟩,⟨(R u126 Z3303 126),Z7398,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z631,Z4423,Z631,Z631⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5319 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6969,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z782,(R Z4650 u50 50),Z782,Z782⟩,⟨Z1650,(R Z5450 u53 53),Z1650,Z1650⟩,⟨Z2619,Z7102,Z2619,Z2619⟩,⟨Z3732,Z7709,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3791,(R Z7739 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u1 Z825 1),(R Z4716 u53 53),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5499 u53 53),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2663 u99 99),(R Z7154 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z297,(R Z4136 u84 84),Z297,Z297⟩,⟨Z1062,(R (R Z5081 u84 84) u90 90),Z1062,Z1062⟩,⟨Z1911,Z5680,Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z7284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4295 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),(R Z5227 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6889,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3372,(R Z7451 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z679,(R Z4478 u107 107),Z679,Z679⟩,⟨(R u126 Z1546 126),(R (R Z5354 u90 90) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2461,(R Z7017 u99 99),Z2461,Z2461⟩,⟨Z3579,(R Z7598 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7763 u28 28),Z35⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4950 u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u106 Z1756 106),(R Z5540 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2706,(R Z7181 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,(R (R Z5116 u38 38) u84 84),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R (R Z5723 u38 38) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3106,(R Z7322 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z525 76),Z4339,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1364 u28 28),(R Z5253 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z6910 u99 99),Z2250,Z2250⟩,⟨Z3424,(R Z7494 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4530 u38 38) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),(R (R Z5385 u90 90) u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2499,Z7048,Z2499,Z2499⟩,⟨Z3619,Z7626,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4054 u22 22),(R Z7802 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u3 3),(R Z5010 u38 38),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1818,(R Z5587 u38 38),Z1818,Z1818⟩,⟨Z2825,(R Z7220 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4219 u22 22) u107 107),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5144 u38 38) u53 53) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2024 u99 99),(R (R Z5790 u50 50) u107 107),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u127 Z3255 127),(R (R Z7355 u28 28) u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4390,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1389,(R Z5287 u22 22),Z1389,Z1389⟩,⟨Z2295,(R Z6939 u99 99),Z2295,Z2295⟩,⟨Z3469,(R (R Z7524 u28 28) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4614 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,(R Z5420 u38 38),Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z7077,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7691 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4094,Z7838,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u4 Z976 4),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1855,(R Z5632 u50 50),Z1855,Z1855⟩,⟨(R u56 Z2897 56),(R Z7253 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4259 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1200 56),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2080 u120 120),(R (R Z5824 u50 50) u53 53),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3319,Z7406,Z3319,Z3319⟩⟩,⟨⟨Z641,(R Z4435 u107 107),Z641,Z641⟩,⟨Z1476,(R Z5325 u90 90),Z1476,Z1476⟩,⟨Z2402,(R Z6982 u28 28),Z2402,Z2402⟩,⟨Z3521,Z7580,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z790 76),(R Z4659 u53 53),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1655,(R Z5462 u38 38),Z1655,Z1655⟩,⟨Z2629,Z7112,Z2629,Z2629⟩,⟨Z3739,(R Z7714 u99 99),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7745 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4910 u38 38) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),Z5514,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u56 Z2671 56),Z7160,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4144 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,(R Z5090 u84 84),Z1072,Z1072⟩,⟨Z1921,(R Z5687 u50 50),Z1921,Z1921⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7290,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4307 u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u121 Z1280 121),(R (R Z5236 u22 22) u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2191,Z6893,Z2191,Z2191⟩,⟨Z3382,Z7463,Z3382,Z3382⟩⟩,⟨⟨Z684,Z4486,Z684,Z684⟩,⟨Z1558,(R (R Z5359 u53 53) u90 90),Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),Z7023,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3595,Z7607,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3864,Z7772,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4968 u38 38),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1767,(R (R Z5555 u53 53) u107 107),Z1767,Z1767⟩,⟨(R Z2716 u84 84),(R Z7192 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4191 u22 22) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),(R Z5125 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5728 u38 38) u53 53),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u122 122),Z7329,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4348 u50 50),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R (R Z5261 u22 22) u38 38),Z1372,Z1372⟩,⟨(R (R Z2266 u12 12) u42 42),Z6918,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3430,Z7499,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4539 u38 38) u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),(R Z5392 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2503 u110 110),Z7055,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3635,(R Z7636 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R Z4059 u90 90),Z7813,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R Z943 u3 3),(R Z5027 u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1823,(R (R Z5599 u38 38) u107 107),Z1823,Z1823⟩,⟨(R u127 Z2862 127),Z7240,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4226 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,(R Z5797 u107 107),Z2048,Z2048⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7370 u99 99),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z609,(R Z4399 u50 50),Z609,Z609⟩,⟨Z1393,(R (R Z5298 u22 22) u50 50),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6952 u99 99),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,(R Z7539 u99 99),Z3489,Z3489⟩⟩,⟨⟨Z754,(R Z4626 u50 50),Z754,Z754⟩,⟨Z1638,(R Z5427 u53 53),Z1638,Z1638⟩,⟨Z2590,Z7082,Z2590,Z2590⟩,⟨Z3690,(R Z7695 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4107 u53 53),Z7846,(R (R Z270 u22 22) u38 38)⟩,⟨(R u4 Z989 4),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1865 u99 99),(R Z5648 u53 53),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u57 Z2947 57),Z7260,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4266 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R (R (R Z5202 u22 22) u50 50) u90 90),Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z5838 u50 50),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7418,Z3326,Z3326⟩⟩,⟨⟨Z649,Z4442,Z649,Z649⟩,⟨Z1487,(R (R Z5334 u50 50) u90 90),Z1487,Z1487⟩,⟨Z2423,Z6990,Z2423,Z2423⟩,⟨Z3547,Z7584,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z797 76),(R Z4675 u50 50),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),(R Z5476 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2637,Z7123,Z2637,Z2637⟩,⟨Z3754,Z7718,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,Z7727,(R u1 Z7 1)⟩,⟨(R u76 Z802 76),(R Z4687 u50 50),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z5484 u53 53),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R Z7138 u99 99),Z2646,Z2646⟩⟩,⟨⟨Z290,(R (R Z4123 u22 22) u84 84),Z290,Z290⟩,⟨(R Z1049 u53 53),(R (R (R Z5069 u22 22) u53 53) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5658 u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),(R Z7272 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4283 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5211 u22 22) u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z5858 u50 50) u53 53),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,(R Z7437 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z654,Z4450,Z654,Z654⟩,⟨(R Z1498 u125 125),(R Z5344 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2435 127),(R Z6997 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3566,(R (R Z7590 u28 28) u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R (R Z7752 u28 28) u99 99),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R Z4931 u22 22) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1749 106),Z5525,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u56 Z2683 56),Z7167,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4158 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1104,(R Z5102 u84 84),Z1104,Z1104⟩,⟨Z1957,(R (R Z5694 u50 50) u53 53),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z7300 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z509,Z4318,Z509,Z509⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5242 u22 22),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z6898,Z2207,Z2207⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩,⟨⟨Z695,Z4495,Z695,Z695⟩,⟨(R Z1579 u63 63),(R (R (R Z5367 u38 38) u50 50) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2486,Z7031,Z2486,Z2486⟩,⟨Z3611,(R Z7614 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R Z7780 u99 99),(R u1 Z44 1)⟩,⟨Z917,(R Z4985 u50 50),Z917,Z917⟩,⟨Z1779,Z5567,Z1779,Z1779⟩,⟨Z2761,Z7204,Z2761,Z2761⟩⟩,⟨⟨Z334,(R Z4200 u22 22),Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5133 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5738 u38 38) u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3242 127),Z7337,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4370,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1379,(R (R Z5277 u22 22) u107 107),Z1379,Z1379⟩,⟨(R u106 Z2282 106),Z6926,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3447,Z7514,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z725 7),(R Z4595 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1606,(R (R Z5399 u53 53) u90 90),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z7066,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,Z7663,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4074,(R Z7824 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),(R Z5036 u50 50),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u4 Z1831 4),(R Z5617 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u127 Z2869 127),Z7245,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4235 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z5172 u50 50) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R Z5809 u107 107),Z2067,Z2067⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7384,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z626,Z4414,Z626,Z626⟩,⟨Z1447,(R Z5314 u90 90),Z1447,Z1447⟩,⟨Z2339,(R Z6964 u99 99),Z2339,Z2339⟩,⟨Z3501,Z7561,Z3501,Z3501⟩⟩,⟨⟨Z778,Z4642,Z778,Z778⟩,⟨Z1644,(R Z5443 u38 38),Z1644,Z1644⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7097 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3722,(R Z7705 u99 99),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R (R Z7734 u28 28) u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4703,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5494 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u99 99),Z7149,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z294,(R Z4131 u84 84),Z294,Z294⟩,⟨Z1054,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1054,Z1054⟩,⟨Z1902,(R Z5675 u107 107),Z1902,Z1902⟩,⟨Z3018,(R Z7276 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4291 u50 50) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R (R Z5218 u22 22) u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2171 106),Z6886,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3355,(R Z7445 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4462,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R (R Z5348 u53 53) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2449 u107 107),Z7004,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R Z7759 u28 28),(R u65 Z32 65)⟩,⟨Z866,(R Z4944 u90 90),Z866,Z866⟩,⟨(R u106 Z1753 106),(R Z5535 u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2694,Z7174,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4166 u50 50) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,(R Z5108 u84 84),Z1110,Z1110⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R Z5719 u38 38) u50 50) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7314,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z4334 u107 107),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1358,(R Z5250 u22 22),Z1358,Z1358⟩,⟨Z2242,Z6902,Z2242,Z2242⟩,⟨Z3417,Z7486,Z3417,Z3417⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4518 u38 38) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1585,(R (R Z5382 u90 90) u107 107),Z1585,Z1585⟩,⟨Z2490,Z7042,Z2490,Z2490⟩,⟨Z3616,Z7623,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R Z7799 u99 99),(R u65 Z69 65)⟩,⟨Z924,(R Z5005 u38 38),Z924,Z924⟩,⟨(R Z1789 u3 3),(R (R Z5573 u50 50) u53 53),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7212,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4207 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5140 u38 38) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5745 u38 38),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3246 127),(R Z7346 u99 99),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4386 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1386,(R (R Z5283 u22 22) u107 107),Z1386,Z1386⟩,⟨(R u76 Z2286 76),Z6934,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3454,Z7518,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),(R Z4603 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5406 u50 50) u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z7072 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3654,Z7683,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4090,(R Z7829 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,(R Z5045 u50 50),Z969,Z969⟩,⟨(R u4 Z1837 4),(R Z5626 u50 50),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7249 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4254 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1187,(R (R Z5188 u53 53) u84 84),Z1187,Z1187⟩,⟨(R Z2077 u120 120),(R Z5819 u53 53),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3306 126),Z7400,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z632,(R Z4426 u38 38),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5320 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6972 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3512,Z7573,Z3512,Z3512⟩⟩,⟨⟨(R Z783 u12 12),Z4654,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1652,(R Z5456 u38 38),Z1652,Z1652⟩,⟨Z2620,Z7103,Z2620,Z2620⟩,⟨Z3733,Z7711,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R (R Z7741 u28 28) u99 99),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4905 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5504 u53 53),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2664 u99 99),(R Z7155 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R (R (R Z5082 u50 50) u84 84) u90 90),Z1064,Z1064⟩,⟨Z1914,(R Z5681 u50 50),Z1914,Z1914⟩,⟨(R u57 Z3032 57),Z7285,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4298 u53 53) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1276 121),(R Z5228 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6890,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3373,(R Z7454 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4480 u107 107),Z680,Z680⟩,⟨(R Z1547 u90 90),(R Z5355 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2463,(R Z7018 u99 99),Z2463,Z2463⟩,⟨Z3589,Z7600,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R Z7764 u28 28),(R u4 (R u1 Z36 1) 4)⟩,⟨Z897,Z4958,Z897,Z897⟩,⟨Z1757,(R Z5551 u107 107),Z1757,Z1757⟩,⟨(R Z2713 u120 120),Z7183,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4174 u53 53) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,(R (R Z5118 u84 84) u107 107),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5725 u38 38),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3114,(R Z7325 u99 99),Z3114,Z3114⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨(R Z1365 u28 28),(R (R Z5254 u22 22) u53 53),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,Z6911,Z2259,Z2259⟩,⟨Z3425,Z7495,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4531 u38 38) u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,(R (R (R Z5386 u53 53) u90 90) u107 107),Z1590,Z1590⟩,⟨Z2500,Z7049,Z2500,Z2500⟩,⟨Z3620,Z7627,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4055 u22 22),Z7808,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u3 3),(R Z5021 u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1819,(R Z5589 u107 107),Z1819,Z1819⟩,⟨(R u56 Z2831 56),Z7222,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4220 u22 22) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5146 u38 38) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5791 u107 107),Z2030,Z2030⟩,⟨(R u127 Z3256 127),(R Z7356 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4391,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1390,(R (R Z5288 u22 22) u53 53),Z1390,Z1390⟩,⟨Z2310,Z6941,Z2310,Z2310⟩,⟨Z3470,(R Z7526 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4615 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1634,Z5423,Z1634,Z1634⟩,⟨(R u121 Z2551 121),Z7078,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,(R Z7692 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z247,Z4095,Z7843,Z247⟩,⟨(R u4 Z980 4),(R (R Z5058 u22 22) u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1856,(R Z5638 u50 50),Z1856,Z1856⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7254 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1201 56),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2081 u120 120),(R Z5826 u50 50),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,Z7412,Z3321,Z3321⟩⟩,⟨⟨Z644,(R Z4436 u107 107),Z644,Z644⟩,⟨Z1479,(R Z5328 u90 90),Z1479,Z1479⟩,⟨Z2406,(R Z6985 u99 99),Z2406,Z2406⟩,⟨Z3522,(R Z7581 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z791 76),Z4666,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1656,(R Z5473 u107 107),Z1656,Z1656⟩,⟨Z2632,Z7120,Z2632,Z2632⟩,⟨Z3741,(R Z7715 u99 99),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7746 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4913 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,(R Z5515 u50 50),Z1741,Z1741⟩,⟨(R u56 Z2672 56),Z7161,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4146 u38 38) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,(R Z5094 u84 84),Z1073,Z1073⟩,⟨Z1922,Z5688,Z1922,Z1922⟩,⟨(R u121 Z3046 121),Z7293,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z4308 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R Z1282 u90 90),(R (R Z5238 u22 22) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2194,(R Z6894 u99 99),Z2194,Z2194⟩,⟨Z3384,Z7464,Z3384,Z3384⟩⟩,⟨⟨Z686,Z4488,Z686,Z686⟩,⟨Z1564,(R Z5361 u90 90),Z1564,Z1564⟩,⟨(R (R Z2478 u46 46) u64 64),Z7024,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3596,Z7608,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7776 u99 99),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),Z4971,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,(R Z5560 u50 50),Z1768,Z1768⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7195 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4192 u22 22) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),(R (R Z5127 u38 38) u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1992 7),(R Z5730 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u122 122),Z7332,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),Z4351,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1373,(R (R (R Z5262 u22 22) u38 38) u50 50),Z1373,Z1373⟩,⟨(R (R Z2268 u12 12) u42 42),Z6919,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3441,Z7500,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4540 u38 38) u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),(R (R Z5393 u53 53) u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2504 u110 110),Z7056,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4062,Z7814,(R u4 (R Z164 u3 3) 4)⟩,⟨Z954,(R Z5030 u50 50),Z954,Z954⟩,⟨Z1824,(R Z5600 u38 38),Z1824,Z1824⟩,⟨Z2863,(R Z7241 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),(R Z4227 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5165 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u38 38),(R (R Z5798 u53 53) u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7373,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z615,Z4402,Z615,Z615⟩,⟨(R u76 Z1426 76),(R (R (R Z5299 u22 22) u50 50) u53 53),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6954,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R Z7547 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z758,(R Z4627 u50 50),Z758,Z758⟩,⟨Z1640,Z5431,Z1640,Z1640⟩,⟨Z2596,Z7084,Z2596,Z2596⟩,⟨Z3691,(R Z7696 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z284,Z4114,Z7849,Z284⟩,⟨(R Z992 u28 28),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z5654 u38 38) u107 107),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7265 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4270 u38 38) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R (R Z5203 u22 22) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2099 57),(R (R Z5839 u50 50) u53 53),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7419,Z3328,Z3328⟩⟩,⟨⟨Z650,Z4443,Z650,Z650⟩,⟨Z1490,(R (R Z5336 u53 53) u90 90),Z1490,Z1490⟩,⟨(R Z2425 u63 63),(R Z6992 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3548,Z7585,Z3548,Z3548⟩⟩,⟨⟨Z798,(R (R Z4678 u50 50) u53 53),Z798,Z798⟩,⟨(R u1 Z1666 1),(R (R Z5477 u53 53) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2638,Z7124,Z2638,Z2638⟩,⟨Z3756,Z7723,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37693 ok37693)
