import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 83572212269080) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 112162400288808) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 720650713075810312) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080093924) (lf 7674728331454972461094) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 79791760533807327459983364) (lf 125353386082356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333091880732508196) (lf 8486529189186280128556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128107132035269) (lf 8781316788803793485836) (lf 128107132035269) (lf 128107132035269)) (lf 25233924184)) (node (node (lf 12013707411) (lf 837753097467265048) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 123158994042938) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 7453232284685629177876) (lf 123709085573321) (lf 123709085573321)) (lf 3326231)) (node (node (lf 1270031589404983306) (lf 109961632350260) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1414162721943142426) (lf 1103463281693196296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 999900282681540634) (lf 141302345490641) (lf 141302345490641)) (lf 3260743))) (node (node (node (lf 1138823) (lf 1053925885017407512) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 14631403560) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1044926382142177288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458493610) (lf 936849889374634032) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1400971) (lf 1053942377691824182) (lf 1400971) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1053947873035026484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314784459) (lf 828759097855049740) (lf 129207314784459) (lf 129207314784459)) (lf 16040845503)) (node (node (lf 85772108734610) (lf 123155503284248) (lf 85772108734610) (lf 85772108734610)) (node (lf 12886352046) (lf 123159933616192) (lf 12886352046) (lf 12886352046)) (node (lf 679957) (lf 7674737328758622568468) (lf 679957) (lf 679957)) (lf 3227943)) (node (node (lf 103914386186389) (lf 123157785837626) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559197) (lf 134704134553680) (lf 12953559197) (lf 12953559197)) (node (lf 15772459235) (lf 891800693055733792) (lf 15772459235) (lf 15772459235)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 9060122664) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 119858310578220) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649892996) (lf 1071957875511640072) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040943847) (lf 107764488273988) (lf 16040943847) (lf 16040943847))) (node (node (lf 253969) (lf 14631403659) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 1035953265466703924) (lf 130304007577771) (lf 130304007577771)) (node (lf 936861435992506508) (lf 5903633724897170210836) (lf 936861435992506508) (lf 936861435992506508)) (lf 3252619)) (node (node (lf 12282159251) (lf 123159933288472) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 1117012567778066504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901657) (lf 738672808166719510) (lf 8120901657) (lf 8120901657)) (lf 3457325)) (node (node (lf 2080595991) (lf 128656551936106) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 6124985639985762959368) (lf 106115691372703) (lf 106115691372703)) (node (lf 130307497681093) (lf 792723700276658212) (lf 130307497681093) (lf 130307497681093)) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 119858311290924) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 981894681472860204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 5534689831825006821388) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 891820484265033796) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 774704908015599640) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1053954475205410870) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1044923084412551188) (lf 14027448519) (lf 14027448519)) (lf 3244301)) (node (node (lf 101715094462613) (lf 125354795368488) (lf 101715094462613) (lf 101715094462613)) (node (lf 828762948696850582) (lf 126458871365734) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 192420910841886) (lf 101165136805910) (lf 192420910841886) (lf 192420910841886)) (lf 3244351)) (node (node (lf 1318945) (lf 900814488306286632) (lf 1318945) (lf 1318945)) (node (lf 1441187619047604256) (lf 828744803935240200) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 7231916401692590342182) (lf 131407277777095) (lf 131407277777095)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 819738704393715736) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 119859250151464) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 828752500516749320) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 1044943976341749798) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 136348770959412) (lf 110511187370117) (lf 110511187370117)) (node (lf 58827831877675) (lf 864791188308672564) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 7305586270103599759372) (lf 936859236700815496) (lf 936859236700815496)) (lf 136905574121656)) (node (node (lf 14161207443) (lf 123155503185944) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1117012566838542394) (lf 16040583343) (lf 16040583343)) (node (lf 123159329751244) (lf 6494019607249497178132) (lf 123159329751244) (lf 123159329751244)) (lf 3293467)) (node (node (lf 102814874558611) (lf 125354795368500) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 134705744773128) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668560) (lf 6494001599448057430048) (lf 140752589668560) (lf 140752589668560)) (lf 3195211))) (node (node (node (lf 1204363) (lf 10470088756) (lf 1204363) (lf 1204363)) (node (lf 55528894275619) (lf 126458467762216) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 828759097586614280) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726093) (lf 1044939578966261808) (lf 15906726093) (lf 15906726093))) (node (node (lf 1206973497100812292) (lf 900825487650652224) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 14631403572) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 882806691430170636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140753462083774)) (node (node (lf 1237015) (lf 8412535036313332006936) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 1026943873228505152) (lf 3959857203) (lf 3959857203)) (node (lf 565269) (lf 999880487445659668) (lf 565269) (lf 565269)) (lf 3408169)) (node (node (lf 103914654638221) (lf 123158188490816) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356244535) (lf 5460866824533992112136) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3391845))) (node (node (node (lf 4630683653) (lf 105562176487464) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1116987273641361452) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 882780299661443080) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943791) (lf 127556637884486) (lf 16040943791) (lf 16040943791))) (node (node (lf 647215) (lf 125358956437604) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1008908583326662710) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7010438369321756573716) (lf 1695823) (lf 1695823)) (lf 3449251)) (node (node (lf 18143619768341) (lf 1035951069798907928) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 1117015866312949832) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 747680007421476886) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 6375596055) (lf 128657491460202) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309487) (lf 7010429355525432049672) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074085041039229124) (lf 936849888569327652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457393))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 123158993928236) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453641) (lf 6124985642184786214924) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859763) (lf 999906875724726340) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 864776900563173400) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1053962171786805302) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 7010501419716539875348) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 88520954912905) (lf 819749700650844204) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184567) (lf 1053967671760863332) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 7674737329858134196246) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 10625612834976808763408) (lf 1026915279751708712) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 7674521149379438624776) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 1044931881713664038) (lf 127008828350631) (lf 127008828350631)) (lf 83571943604235)))) (node (node (node (node (lf 548883) (lf 900803497418096664) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 119859652853800) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 738665111585325064) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 127554489614374) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 900803497552822404) (lf 119858982346806) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102816082665643) (lf 1026920777309929524) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 6493992581253686394892) (lf 1663051) (lf 1663051)) (lf 2105533)) (node (node (lf 1220629) (lf 6715389545532692463640) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 1117015865373425722) (lf 35737416605737) (lf 35737416605737)) (node (lf 679955) (lf 7674638249566820237332) (lf 679955) (lf 679955)) (lf 3244321)) (node (node (lf 6862900449933387776138) (lf 837769596718497846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221082) (lf 1103490771094913056) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589553824) (lf 828759099197227040) (lf 140752589553824) (lf 140752589553824)) (lf 3178833))) (node (node (node (lf 1597587) (lf 109961632899144) (lf 1597587) (lf 1597587)) (node (lf 29139809902597) (lf 126458870415400) (lf 29139809902597) (lf 29139809902597)) (node (lf 125907840344261) (lf 792708307113869320) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906480301) (lf 891809489148756016) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479093893) (lf 1026926277217255488) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 125358956118068) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1071957875780075532) (lf 114912724082829) (lf 114912724082829)) (lf 2105537)) (node (node (lf 10256632912558071889926) (lf 981890282084106264) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12282388627) (lf 8634103152771341254720) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 828750302432985110) (lf 14966907031) (lf 14966907031)) (lf 3162411)) (node (node (lf 846764701413228684) (lf 119860190478408) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356211743) (lf 6493884492663606050824) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 7305676355290286866468) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359079))) (node (node (node (lf 11074084997) (lf 125351036780551) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 981886984891351084) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 891787498916200456) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449747505) (lf 15570763864) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695883) (lf 125359359058020) (lf 1695883) (lf 1695883)) (node (lf 103915460010125) (lf 8412580088802280210486) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 6051225691885624573972) (lf 7449747535) (lf 7449747535)) (lf 3178761)) (node (node (lf 48930482233367) (lf 94568469332008) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107957911) (lf 126458468597862) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060489244826) (lf 1044928582104989718) (lf 122060489244826) (lf 122060489244826)) (lf 3473717)) (node (node (lf 12819112095) (lf 128657894113386) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 7674512142180183867400) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 7674737337554715590692) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391859))) (node (node (node (lf 1368199) (lf 102263909990452) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1026940573351444524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 7010429357724455305228) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 999907975236354118) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 123155772538904) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1053965470321688630) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 738671708655091732) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 6789122479188201341064) (lf 112161730035756) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136352328261814) (lf 1035953273654001764) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321375) (lf 936831191771381782) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 106113677910169) (lf 105557411659816) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 693629115311538184) (lf 106115557105825) (lf 106115557105825)) (node (lf 1044962122311188646) (lf 891813892429758502) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 85772108619800)))) (node (node (node (node (lf 1138821) (lf 123155503996952) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1116998268757737512) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 7231871349203642138632) (lf 14161600707) (lf 14161600707)) (node (lf 131407411962027) (lf 127555698245674) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 123157516566539) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 119859652853812) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 828753600296828940) (lf 120410416455883) (lf 120410416455883)) (lf 140753864851644)) (node (node (lf 86321931657363) (lf 8633850929201975492632) (lf 86321931657363) (lf 86321931657363)) (node (lf 91880723694654925561987088) (lf 9150485886046581620800) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 855765298966937620) (lf 14698569923) (lf 14698569923)) (lf 3227941)) (node (node (lf 88521223397525) (lf 119858982518838) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559227) (lf 134705745018918) (lf 12953559227) (lf 12953559227)) (node (lf 6778806307) (lf 936849888300892192) (lf 6778806307) (lf 6778806307)) (lf 3277145))) (node (node (node (lf 872488965) (lf 15033663627) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 1053967664244621352) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878649893058) (lf 891813890416492552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449960527) (lf 127555160703024) (lf 7449960527) (lf 7449960527))) (node (node (lf 918820095354028164) (lf 123158725222472) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1351104630041640972) (lf 125359358771252) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 8191246158425383026700) (lf 114912724033677) (lf 114912724033677)) (lf 3162371)) (node (node (lf 10268893331) (lf 981894680130682904) (lf 10268893331) (lf 10268893331)) (node (lf 29140480991253) (lf 123159933681736) (lf 29140480991253) (lf 29140480991253)) (node (lf 14899789974) (lf 1044923084546768918) (lf 14899789974) (lf 14899789974)) (lf 3309867)) (node (node (lf 2214846491) (lf 14631403676) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 5534689829625983565832) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603336999258325028) (lf 7010555471708161441828) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003))) (node (node (node (lf 13221601413) (lf 128652189450280) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 1008911881190506540) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503777987) (lf 936823495189987336) (lf 15503777987) (lf 15503777987)) (node (lf 974947) (lf 891817185730150462) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 136354475335800) (lf 1433759) (lf 1433759)) (node (lf 8707655931444491223180) (lf 981894682143948854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 6051252713483388846100) (lf 6375989319) (lf 6375989319)) (lf 3293449)) (node (node (lf 48929945329673) (lf 105563585773608) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 128657894506602) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1044931880639922198) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 14966579355) (lf 94561490010152) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 5903633718300100444168) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219110) (lf 127554355396644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 15032811527) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 1026943871886327852) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 7674512144379207122956) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 127557308186704) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1116978479696379928) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 981890284365807674) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 828753600833699860) (lf 5436416017) (lf 5436416017)) (lf 3211543)) (node (node (lf 828750302635278472) (lf 1035922482765021228) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 1117019166458445926) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 828753601236353050) (lf 14967070927) (lf 14967070927)) (lf 3227973)) (node (node (lf 123708011454621) (lf 125351036878888) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 6493974564656153624584) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608659657) (lf 999900283486847014) (lf 128108608659657) (lf 128108608659657)) (lf 83571943735320))))) (node (node (node (node (node (lf 155653) (lf 819738698689216519) (lf 155653) (lf 155653)) (node (lf 1008911880453079192) (lf 119858981683240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933327044768) (lf 6125057697579801018376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108541542600) (lf 882796792335859750) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 79791760605864921497911300) (lf 125351036878859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508168) (lf 8634103141776224976940) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912455598217) (lf 6051207673089068548108) (lf 114912455598217) (lf 114912455598217)) (lf 141303956185273)) (node (node (lf 14161191059) (lf 864774695634141208) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 123159933567034) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 7674593213570546450452) (lf 123709085556937) (lf 123709085556937)) (lf 3195163)) (node (node (lf 10404224882845061103626) (lf 13691486260) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559979) (lf 1103464381204840456) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025113761) (lf 6125057710773940551712) (lf 123710025113761) (lf 123710025113761)) (lf 3293511))) (node (node (node (lf 1204359) (lf 10470121512) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15034056744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (node (lf 1062978719843958954) (lf 101166881636400) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1663115) (lf 112162669420602) (lf 1663115) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1116998268757737524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 7305703363693911605260) (lf 129207314800843) (lf 129207314800843)) (lf 17181819102)) (node (node (lf 83572884127876) (lf 1026904284635496472) (lf 83572884127876) (lf 83572884127876)) (node (lf 12886352044) (lf 1026940574693621824) (lf 12886352044) (lf 12886352044)) (node (lf 729157) (lf 891794095985967124) (lf 729157) (lf 729157)) (lf 3260711)) (node (node (lf 103914386186381) (lf 1053944577855930426) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 16443572408) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 936836689329520672) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 9328558120) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 123156845461548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 7305766411889671651336) (lf 1630279) (lf 1630279)) (node (lf 131407411994831) (lf 1071964475802632260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 15034056839) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 1117018059967332404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 6051207677487115059220) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3260675)) (node (node (lf 12282224791) (lf 1026940572009267224) (lf 12282224791) (lf 12282224791)) (node (lf 169328347742228) (lf 1026943873765376072) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426767385) (lf 6494001593950499291158) (lf 66526426767385) (lf 66526426767385)) (lf 3522861)) (node (node (lf 4228112411) (lf 15034171548) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 6272559592575707807752) (lf 12953575607) (lf 12953575607)) (node (lf 130307766132933) (lf 1044931881579446308) (lf 130307766132933) (lf 130307766132933)) (lf 3375473))) (node (node (node (lf 1105927) (lf 123156846141484) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 1008916279237083180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166964805) (lf 5682263784414951669772) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 1044943978355015748) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 85772107939864) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 123159933534262) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 6125057704176870785044) (lf 14966989007) (lf 14966989007)) (lf 3260685)) (node (node (lf 88520954929289) (lf 126454307012648) (lf 88520954929289) (lf 88520954929289)) (node (lf 855785096552431766) (lf 128657894621290) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101321435) (lf 999900282413105174) (lf 15101321435) (lf 15101321435)) (lf 3277119)) (node (node (lf 10625612834976808763408) (lf 112161729118248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926222913568) (lf 7010438362724686807048) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 7305703377987562766374) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 837753102903230488) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 123157785034792) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 7231862342004387381256) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1044946175365038118) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83572078723204) (lf 837769595577647158) (lf 83572078723204) (lf 83572078723204)) (node (lf 90067113590792198824411146) (lf 112162400288820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 1044917586317459468) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1153058410180968632)) (node (node (lf 12013756563) (lf 1026904284635398168) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1026943872825851962) (lf 1450033) (lf 1450033)) (node (lf 123159329751240) (lf 765693306419363860) (lf 123159329751240) (lf 123159329751240)) (lf 3326235)) (node (node (lf 120407060603027) (lf 126454307012660) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 1103463281961631756) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709957996704) (lf 828753601639006240) (lf 123709957996704) (lf 123709957996704)) (lf 3244363))) (node (node (node (lf 1335435) (lf 10470121524) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 128657491050536) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 7231916385199915925512) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906726061) (lf 7305793455477668479024) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 119859653435456) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 15034056756) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 891813890684928012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 15973728446)) (node (node (lf 30238650343447) (lf 8633895965198249279512) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 1035951072483262528) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 127553281654804) (lf 14967005383) (lf 14967005383)) (lf 3424553)) (node (node (lf 103914386137229) (lf 1026926278626541632) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356244527) (lf 5534653800828964536328) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 7305658340891777351716) (lf 15504007331) (lf 15504007331)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 4630814725) (lf 4630814725)) (node (lf 125355399856260) (lf 7084369473998944649260) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106405347334) (lf 1044942874816839688) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040911055) (lf 111063023157322) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723245044590002182) (lf 126458468032614) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 8412553067204515938358) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 7305586274501646270484) (lf 5436465227) (lf 5436465227)) (lf 3482023)) (node (node (lf 13745439023113) (lf 1053965468308422680) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 9150639012831959007304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 1044926383081701398) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 6375858207) (lf 136354072854648) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309471) (lf 7231790284410349322248) (lf 105015911309471) (lf 105015911309471)) (node (lf 9003074085041039229092) (lf 101166076330020) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3482023))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 1035940076024807468) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 6272559594774731063308) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 127556502880324) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 900805697582202904) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1117012566570106934) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 7231862348601457147924) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 101715631349909) (lf 837764099160358956) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 1117018066544164964) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 891795195497594902) (lf 1843423) (lf 1843423)) (lf 3408193)) (node (node (lf 88521357631641) (lf 1053936877918584872) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691323553) (lf 675614716802023432) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143297191) (lf 8781442903887011250214) (lf 131407143297191) (lf 131407143297191)) (lf 9060024331)))) (node (node (node (node (lf 548899) (lf 112160387686424) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 123158187737128) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1044925282630533128) (lf 14161584323) (lf 14161584323)) (node (lf 130307900334251) (lf 1044957170481479718) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 109961364447366) (lf 119858982379574) (lf 109961364447366) (lf 109961364447366)) (node (lf 129204361732267) (lf 864793387331960884) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486230763019452426) (lf 7305649320498383061004) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007277)) (node (node (lf 3556974613) (lf 7084324427007554584600) (lf 3556974613) (lf 3556974613)) (node (lf 3288703017) (lf 9150620990736868098106) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 792714904183635988) (lf 1794259) (lf 1794259)) (lf 3277089)) (node (node (lf 8043492070650799079562) (lf 864791194482769974) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844155546) (lf 1103478676735262756) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 7305703374689027883040) (lf 1859683) (lf 1859683)) (lf 3211601))) (node (node (node (lf 1597603) (lf 13691486347) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 128657893703720) (lf 55528894308389) (lf 55528894308389)) (node (lf 112713432342661) (lf 1044931879700398088) (lf 112713432342661) (lf 112713432342661)) (node (lf 1067481769849749676) (lf 1044943977012838448) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835717) (lf 1035933476472012864) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 126458467762228) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 7453376395475658784780) (lf 112713566560397) (lf 112713566560397)) (lf 17249018081)) (node (node (lf 10256632915856673923078) (lf 1008911879848329240) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12550824099) (lf 9150620994035402981440) (lf 12550824099) (lf 12550824099)) (node (lf 14899888326) (lf 7305631311597431685142) (lf 14899888326) (lf 14899888326)) (lf 3195179)) (node (node (lf 846763051944411276) (lf 123158725361736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11732417495893935570990) (lf 828739306377019400) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1876069) (lf 765702102512386084) (lf 1876069) (lf 1876069)) (lf 3457383))) (node (node (node (lf 13221568645) (lf 125353386082344) (lf 13221568645) (lf 13221568645)) (node (lf 56627600613411) (lf 1008908582655574060) (lf 56627600613411) (lf 56627600613411)) (node (lf 13893181639) (lf 8191246156226359771144) (lf 13893181639) (lf 13893181639)) (node (lf 24696963152) (lf 127558248497246) (lf 24696963152) (lf 24696963152))) (node (node (lf 1302663) (lf 126458870685798) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 8486367065097252634678) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 6125012668180596998164) (lf 5302214727) (lf 5302214727)) (lf 3211529)) (node (node (lf 48929945346057) (lf 10469408808) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091751) (lf 136354073247864) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 7231916392896497319958) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 14966595743) (lf 136354475507832) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 666607517547266056) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 891802892078989348) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 1630343) (lf 105562176487476) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 1035947772606201900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7231790286609372577804) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 127556637098054) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1026906487148806168) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1117015865104990262) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125297862) (lf 1044925283435839508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326223)) (node (node (lf 720660063086346376) (lf 119858311430188) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136351858475160) (lf 1053967672163516516) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967070927) (lf 999881586957287446) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 123705863954585) (lf 13690634280) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 1044919785072312328) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071984270166769830) (lf 909828290939273254) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 85772107710475)))) (node (node (node (node (lf 1204357) (lf 1026904286984699928) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 119860189790248) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 7305658325498614562824) (lf 15235342531) (lf 15235342531)) (node (lf 131407411765419) (lf 127554758049834) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 123157517262902) (lf 614411) (lf 614411)) (node (lf 102816082649251) (lf 123158187737140) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 7305658327697637818380) (lf 129206509478091) (lf 129206509478091)) (lf 17248936159)) (node (node (lf 86321931657349) (lf 819738698689445912) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751783085) (lf 119860459208768) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 7305793440084505690132) (lf 14698569875) (lf 14698569875)) (lf 3309861)) (node (node (lf 88521223397517) (lf 123157517402166) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107373) (lf 134705745100848) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 101165807894560) (lf 7181492323) (lf 7181492323)) (lf 3342681))) (node (node (node (lf 1409359877) (lf 136349911965816) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 1117018059967332392) (lf 55528894275589) (lf 55528894275589)) (node (lf 918844288368394372) (lf 936849886690279432) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960495) (lf 1071984266475061296) (lf 7449960495) (lf 7449960495))) (node (node (lf 918828891447050372) (lf 1035937874518523976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1351106279510409228) (lf 126458870415412) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 1044943974596919308) (lf 130306155323533) (lf 130306155323533)) (lf 3187075)) (node (node (lf 10671562903) (lf 1008916277894905880) (lf 10671562903) (lf 10671562903)) (node (lf 169328347856932) (lf 1026940575230492744) (lf 169328347856932) (lf 169328347856932)) (node (lf 122059885166742) (lf 6272631657866327261206) (lf 122059885166742) (lf 122059885166742)) (lf 3375405)) (node (node (lf 2214846487) (lf 15034056860) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 5682263782215928414216) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848296484) (lf 7231916400593078714404) (lf 195719848296484) (lf 195719848296484)) (lf 3457387))) (node (node (node (lf 11074183301) (lf 136348770959400) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 8412580083304722071596) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 1044949471886704648) (lf 15503843527) (lf 15503843527)) (node (lf 974899) (lf 1044943977952362558) (lf 974899) (lf 974899))) (node (node (lf 1695903) (lf 1035953267681312868) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1008916279908171830) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 6125039689778361270292) (lf 7449731143) (lf 7449731143)) (lf 3326217)) (node (node (lf 48930482233353) (lf 13691486248) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 136354475901048) (lf 105015642742935) (lf 105015642742935)) (node (lf 192420910841886) (lf 8781442895090918227990) (lf 192420910841886) (lf 192420910841886)) (lf 3391803)) (node (node (lf 12819095703) (lf 819749693805658152) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 6051207670890045292552) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777123) (lf 828755801064947750) (lf 131407277777123) (lf 131407277777123)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 15033491508) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 1035951071141085228) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 666609716570521612) (lf 128107132035271) (lf 128107132035271)) (node (lf 206716307161176) (lf 1071971067906162768) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 774702701744554008) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1008911882130030650) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 7010510426915794632724) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3227927)) (node (node (lf 828750302635262088) (lf 1053936881274535980) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576050203) (lf 1117021365481701482) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 1044926383350136858) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 123708011454617) (lf 128649974415400) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 828750301493461000) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136904835915977) (lf 127555698212902) (lf 136904835915977) (lf 136904835915977)) (lf 83565568262155))))) (node (node (node (node (node (lf 286725) (lf 819738704125280280) (lf 286725) (lf 286725)) (node (lf 1008911880453062808) (lf 123157516566568) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602263833815416992) (lf 6272631650169745866760) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136355080093896) (lf 7674737338654227218470) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 79791760605869319544422404) (lf 125353654517812) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1333091880732491784) (lf 9150611975841031946284) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128106595131529) (lf 6272568601973985820684) (lf 128106595131529) (lf 128106595131529)) (lf 140754200461544)) (node (node (lf 10403111059) (lf 112160386908184) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 1026940574290968634) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 747678907909849108) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3244315)) (node (node (lf 102815008792731) (lf 14631010356) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 1103490769484300296) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490593) (lf 6493992592248802672672) (lf 141302345490593) (lf 141302345490593)) (lf 3342663))) (node (node (node (lf 1335431) (lf 94568470110252) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 15034171432) (lf 1351717) (lf 1351717)) (node (lf 6778560579) (lf 765686709349597192) (lf 6778560579) (lf 6778560579)) (node (lf 1071985919098699946) (lf 127555698294832) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155085) (lf 123157785665594) (lf 1155085) (lf 1155085)) (node (lf 8633913991695816810634) (lf 119860189790260) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 792710506137124876) (lf 129207314768067) (lf 129207314768067)) (lf 17181819070)) (node (node (lf 85771907383428) (lf 7084369463003828371480) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466419) (lf 1035947773948379200) (lf 1466419) (lf 1466419)) (node (lf 729109) (lf 8191246162823429537812) (lf 729109) (lf 729109)) (lf 3309863)) (node (node (lf 88521223348365) (lf 900825489059938368) (lf 88521223348365) (lf 88521223348365)) (node (lf 864795044787617948) (lf 134705745215550) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789603) (lf 127554086961184) (lf 15369789603) (lf 15369789603)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 1026915279751774252) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027628456416746422278) (lf 855758701897170952) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407411994799) (lf 936857586492899398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385035) (lf 15034171527) (lf 385035) (lf 385035)) (node (lf 103915460059277) (lf 1117019159478976564) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 6124994653782087483412) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3318163)) (node (node (lf 6715326495144419672198) (lf 1035947771264024600) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1035951073020133448) (lf 1499191) (lf 1499191)) (node (lf 1549304248486395928) (lf 828753600967917590) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3178801)) (node (node (lf 6375596059) (lf 125358956576868) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 6493920521460625080328) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 882806693040783396) (lf 130307766132901) (lf 130307766132901)) (lf 3408241))) (node (node (node (lf 73735) (lf 123156846174252) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 9150485875051465343020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 5903624713299868942348) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 936856480538820676) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 819740904289386520) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1026940574022533174) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 6272631656766815633428) (lf 16040730831) (lf 16040730831)) (lf 3293453)) (node (node (lf 101715631349911) (lf 128653330300968) (lf 101715631349911) (lf 101715631349911)) (node (lf 855784546461073558) (lf 136354476015736) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025195727) (lf 855766398478565398) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 1297054836638023696) (lf 119858310512680) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 106115691421881) (lf 7231799291609604079624) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608413863) (lf 7674638259462424887334) (lf 128108608413863) (lf 128108608413863)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 864774700399067160) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1053944574500093992) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 7305649318299359805448) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098570) (lf 936839987864404006) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 900803497552822404) (lf 864791193073483830) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 119858981683252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 828750301761896460) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2105589)) (node (node (lf 14161240211) (lf 1053925882802274328) (lf 14161240211) (lf 14161240211)) (node (lf 3288719401) (lf 1035951072080609338) (lf 3288719401) (lf 3288719401)) (node (lf 123159329734856) (lf 7231916391796985692180) (lf 123159329734856) (lf 123159329734856)) (lf 3178785)) (node (node (lf 120409073885339) (lf 128653330300980) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 1103489670777962516) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 7305658338692754096160) (lf 140752589668512) (lf 140752589668512)) (lf 3293515))) (node (node (node (lf 1597579) (lf 100066028249142) (lf 1597579) (lf 1597579)) (node (lf 24741763391493) (lf 136354072559656) (lf 24741763391493) (lf 24741763391493)) (node (lf 125907571876035) (lf 7305703361494888349704) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 882802289893998640) (lf 15906676941) (lf 15906676941))) (node (node (lf 1206988890263601156) (lf 119859653468224) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941055131685) (lf 136353133035572) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 936849886958714892) (lf 114912724082885) (lf 114912724082885)) (lf 2105593)) (node (node (lf 84022336846697872777953286) (lf 1008908581313396760) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 1053965470992777280) (lf 12550856883) (lf 12550856883)) (node (lf 14967005335) (lf 828747003898052630) (lf 14967005335) (lf 14967005335)) (lf 3457321)) (node (node (lf 720662262378037388) (lf 1053947876390813760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244511) (lf 6051162634893771505672) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442819) (lf 747687704002871332) (lf 15772442819) (lf 15772442819)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 109960491499560) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 981884785868062764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736546106338197510) (lf 7453376393276635529224) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 114361558040656) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302667) (lf 126458468065382) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 981890284097372214) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 675621313871790100) (lf 5436465223) (lf 5436465223)) (lf 3547567)) (node (node (lf 48929945346069) (lf 1117015863091724312) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 15034171596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 6494019608349008805910) (lf 120410684874907) (lf 120410684874907)) (lf 3391797)) (node (node (lf 10805829787) (lf 125359359230052) (lf 10805829787) (lf 10805829787)) (node (lf 12819325111) (lf 7305577260705321746440) (lf 12819325111) (lf 12819325111)) (node (lf 9003056068993060733092) (lf 127555698196516) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539313))) (node (node (node (lf 1122439) (lf 1116987274916986924) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 1053954474534322220) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852101) (lf 6493920523659648335884) (lf 48933703852101) (lf 48933703852101)) (node (lf 134155586912434) (lf 936857580050448454) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5435957257) (lf 112160656261144) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1026943872557416502) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 7305649324896429572116) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 101715094446217) (lf 864785696924631084) (lf 101715094446217) (lf 101715094446217)) (node (lf 136902151184537) (lf 1117019166055792742) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321375) (lf 8191246163922941165590) (lf 15101321375) (lf 15101321375)) (lf 3440961)) (node (node (lf 106113677910173) (lf 1116987273641295912) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 1044917586049024008) (lf 106115557171377) (lf 106115557171377)) (node (lf 1071984270166999238) (lf 855785095410728998) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 100064618266635)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856969080856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1026926274868150312) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 6494001586253917896712) (lf 15235326147) (lf 15235326147)) (node (lf 130307900137643) (lf 792726998811541546) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 106507) (lf 123157516566535) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 123157785034804) (lf 102815948431523) (lf 102815948431523)) (node (lf 1486246156383641610) (lf 738667310608580620) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 2007229)) (node (node (lf 3556941829) (lf 1008900884731887640) (lf 3556941829) (lf 3556941829)) (node (lf 4362477613) (lf 981894682815037504) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1044931880505704468) (lf 1728707) (lf 1728707)) (lf 3326241)) (node (node (lf 8043618172539944263818) (lf 900819991501799478) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 846779546229620890) (lf 134705745002532) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 1044931881311010848) (lf 6913040483) (lf 6913040483)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 14631010443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528088969221) (lf 136354475212840) (lf 55528088969221) (lf 55528088969221)) (node (lf 125907571875973) (lf 8781442887394336833544) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 936845485422542896) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 119860190339144) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 128657491050548) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 7674737324360576057356) (lf 130305886871693) (lf 130305886871693)) (lf 17249018049)) (node (node (lf 10256632915856606773254) (lf 8412580072309605793816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 119860459274312) (lf 12550824083) (lf 12550824083)) (node (lf 14899888278) (lf 7674566193072293806102) (lf 14899888278) (lf 14899888278)) (lf 3244331)) (node (node (lf 846764701413179532) (lf 1026930676673052744) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11732417495893667069982) (lf 7305541231908302716936) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 195719848542276) (lf 1044928583044513828) (lf 195719848542276) (lf 195719848542276)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 126452897726504) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 8633913990591875072044) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486189767) (lf 1044943974328483848) (lf 127007486189767) (lf 127007486189767)) (node (lf 24696963120) (lf 7305793463174249873470) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433735) (lf 128657893703687) (lf 1433735) (lf 1433735)) (node (lf 6936768500368374268044) (lf 8633941017687197483062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 6493947549655459119124) (lf 6375989323) (lf 6375989323)) (lf 3227913)) (node (node (lf 18143619751945) (lf 100066027552808) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 125359359623268) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 7305703369191469744150) (lf 120410617757850) (lf 120410617757850)) (lf 3359031)) (node (node (lf 10671579287) (lf 1053967667600113764) (lf 10671579287) (lf 10671579287)) (node (lf 12819292319) (lf 8191020976244990836744) (lf 12819292319) (lf 12819292319)) (node (lf 65428391780423) (lf 936838888352776228) (lf 65428391780423) (lf 65428391780423)) (lf 3375481))) (node (node (node (lf 1122313) (lf 105562444922932) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 1053962171115716652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614661) (lf 7305577262904345001996) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121147447) (lf 999910174259609674) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1035913686403563544) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8486529194683838267446) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 6272640663966070390804) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 828750302635278484) (lf 123156846313516) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116998273120780440) (lf 1117018066946818148) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 127553415872534) (lf 1827035) (lf 1827035)) (lf 3178821)) (node (node (lf 106113677893785) (lf 14630158376) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695665) (lf 6051252706886319079432) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071983720075411622) (lf 936849888703545382) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85772108652568)))) (node (node (node (node (lf 1335429) (lf 1026904287253135384) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 123158724673576) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 7674593206973476683784) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458690250) (lf 882806693846089776) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1155211) (lf 1026920779659116598) (lf 1155211) (lf 1155211)) (node (lf 129205167055019) (lf 1026926274868150324) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221763) (lf 765688908372852748) (lf 120410282221763) (lf 120410282221763)) (lf 17248936127)) (node (node (lf 702645114753925252) (lf 864774695634239512) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105564995961004) (lf 123158994092096) (lf 105564995961004) (lf 105564995961004)) (node (lf 729171) (lf 7674728321559367811092) (lf 729171) (lf 729171)) (lf 3162407)) (node (node (lf 103914654638235) (lf 1026920781068402742) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685107357) (lf 134703329247300) (lf 12685107357) (lf 12685107357)) (node (lf 6913024067) (lf 127555698163744) (lf 6913024067) (lf 6913024067)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 94567060045864) (lf 2483101701) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 819749693805723692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 101164197281800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927759) (lf 891820490707484740) (lf 7449927759) (lf 7449927759))) (node (node (lf 918828892453707914) (lf 1117002667811340360) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318390292645) (lf 128657893703732) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 999876089399148556) (lf 130305886822541) (lf 130305886822541)) (lf 3195139)) (node (node (lf 12282175639) (lf 123158993764376) (lf 12282175639) (lf 12282175639)) (node (lf 169328347856916) (lf 1035947774485250120) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901705) (lf 6493992586751244533782) (lf 8120901705) (lf 8120901705)) (lf 3391789)) (node (node (lf 4228128799) (lf 125358017052772) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 5903624711100845686792) (lf 106115691405471) (lf 106115691405471)) (node (lf 130307766132963) (lf 7305703376888051138596) (lf 130307766132963) (lf 130307766132963)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 94567060111404) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 8633941012189639344172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 999873890375893000) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 936853182003937342) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 9150485880549023481910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 7305631310497920057364) (lf 7449862223) (lf 7449862223)) (lf 3178765)) (node (node (lf 88520954929301) (lf 14631010344) (lf 88520954929301) (lf 88520954929301)) (node (lf 855785096552530086) (lf 1117019165116268646) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 192420910841886) (lf 891813891356016662) (lf 192420910841886) (lf 192420910841886)) (lf 3440955)) (node (node (lf 14966579351) (lf 837764092583575592) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 6124994647185017716744) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608643271) (lf 828759099599880230) (lf 128108608643271) (lf 128108608643271)) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 15033524276) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 1053965469650599980) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8191020978444014092300) (lf 114912455614601) (lf 114912455614601)) (node (lf 25233924214) (lf 127558247759960) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 83566373699608) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 981894682412384314) (lf 16040468655) (lf 16040468655)) (node (lf 114912858317001) (lf 7231871355800711905300) (lf 114912858317001) (lf 114912858317001)) (lf 3277079)) (node (node (lf 1269787) (lf 100066027552820) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 9150621013826612281444) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1827023) (lf 1044928582373425178) (lf 1827023) (lf 1827023)) (lf 3211591)) (node (node (lf 864779649745649816) (lf 136347495333928) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933595545776) (lf 7305631303900850290696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835899593) (lf 1071957877524906022) (lf 136904835899593) (lf 136904835899593)) (lf 774702707851493400))))) (node (node (node (node (node (lf 548869) (lf 819738698689216523) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1026920777309929512) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 6493992579054663139336) (lf 1597507) (lf 1597507)) (node (lf 136355080077512) (lf 891803991590617126) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 79791760605869320014209030) (lf 126452897726516) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 9150620983040286703660) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 6493929530858903093260) (lf 128107132035209) (lf 128107132035209)) (lf 140754200461496)) (node (node (lf 12013723795) (lf 119856968302616) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 1053962172055240762) (lf 16040452263) (lf 16040452263)) (node (lf 114912791199944) (lf 1044926382947483668) (lf 114912791199944) (lf 114912791199944)) (lf 3277083)) (node (node (lf 120407194837147) (lf 15033663540) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 134699301928968) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345375905) (lf 738678305724858400) (lf 141302345375905) (lf 141302345375905)) (lf 3162443))) (node (node (node (lf 1597575) (lf 10469408775) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 125358956118056) (lf 29140078338083) (lf 29140078338083)) (node (lf 6778593349) (lf 1044928581165465608) (lf 6778593349) (lf 6778593349)) (node (lf 15906726117) (lf 1071957878195994672) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887652990688889487364) (lf 123157785698362) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913990596238000266) (lf 123158724673588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 1044931879968833548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17181687998)) (node (node (lf 85772108734596) (lf 1008906382290108440) (lf 85772108734596) (lf 85772108734596)) (node (lf 3691421747) (lf 1117012567241195584) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 936830092259754004) (lf 5973254165) (lf 5973254165)) (lf 3326247)) (node (node (lf 103914654638229) (lf 119859653607488) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 134703328460868) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 6494001601647080685604) (lf 15772475619) (lf 15772475619)) (lf 3375461))) (node (node (node (lf 2483200005) (lf 102263909990440) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 1035922479140732972) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 7305793433487435923464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 108863999901766) (lf 16040943823) (lf 16040943823))) (node (node (lf 385055) (lf 15034171531) (lf 385055) (lf 385055)) (node (lf 103915728511141) (lf 981886985562439734) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027648652) (lf 6493929535256949604372) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3350935)) (node (node (lf 1253401) (lf 1026943870544150552) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1053965471529648200) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 4228112407) (lf 126458468204646) (lf 4228112407) (lf 4228112407)) (node (lf 12953575583) (lf 828743704423596040) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 891813892295540772) (lf 128108474179749) (lf 128108474179749)) (lf 3441009))) (node (node (node (lf 188423) (lf 1026915279751708679) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 119860459044908) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852103) (lf 6051198665889813790732) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859795) (lf 1044949475913236548) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 837755302798901272) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1035947773277290550) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 6493992585651732906004) (lf 13893198023) (lf 13893198023)) (lf 3326221)) (node (node (lf 101715094462601) (lf 94568469397548) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1035953273251348580) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321435) (lf 882787996242837526) (lf 15101321435) (lf 15101321435)) (lf 3350935)) (node (node (lf 1297071879269629968) (lf 123156845396008) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115691389105) (lf 7305586267904576503816) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 792724799788285990) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 864774700667502616) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 112163071459368) (lf 3422871587) (lf 3422871587)) (node (lf 13356277955) (lf 7674584199774221926408) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545429098538) (lf 999890383050309670) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 109960357789828) (lf 900819990092513334) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 123157516566580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044949476249731208) (lf 7305631306099873546252) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 2105581)) (node (node (lf 7748434236364146507923) (lf 774702702281457688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 1053965470590124090) (lf 4362477615) (lf 4362477615)) (node (lf 680003) (lf 7305703368091958116372) (lf 680003) (lf 680003)) (lf 3211553)) (node (node (lf 120409073868947) (lf 136349911810100) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221098) (lf 1103490770423824406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1153045214564843680) (lf 747685504979615776) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342667))) (node (node (node (lf 1335443) (lf 102265051504698) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 125359358771240) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 7674638242969750470664) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 7674737344151785357360) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 123158188318784) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 15034171444) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323595) (lf 101164465717260) (lf 130306155323595) (lf 130306155323595)) (lf 2105569)) (node (node (lf 10256524826167014998022) (lf 8486340027006813945880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388643) (lf 1117015865776078912) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 7305604289999667413014) (lf 14161600663) (lf 14161600663)) (lf 3522857)) (node (node (lf 846764701413228692) (lf 112163609083976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356211759) (lf 6272523563778688778248) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772442787) (lf 1044926384021225508) (lf 15772442787) (lf 15772442787)) (lf 3539301))) (node (node (node (lf 10000343173) (lf 15033491496) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 1008906383632285740) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512067) (lf 7674737322161552801800) (lf 13490512067) (lf 13490512067)) (node (lf 1076488969238724782) (lf 127557308973136) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433739) (lf 136354072715384) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 1008911881861595190) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 1044917586854330388) (lf 6376005711) (lf 6376005711)) (lf 3383707)) (node (node (lf 18143619768329) (lf 8486529178191163850776) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957927) (lf 125358956970084) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489244874) (lf 7305676347593705472022) (lf 122060489244874) (lf 122060489244874)) (lf 3424565)) (node (node (lf 10805829783) (lf 126458870857830) (lf 10805829783) (lf 10805829783)) (node (lf 12819325103) (lf 7453151213295266594824) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 7305766427282834440228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359091))) (node (node (node (lf 1237127) (lf 100064618266676) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 123159933452332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 828743704692031500) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040053) (lf 1044949476047454278) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 119857237655576) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 1035951071812173878) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 7674584206371291693076) (lf 16040714439) (lf 16040714439)) (lf 3260687)) (node (node (lf 101715631349897) (lf 900814493943660588) (lf 101715631349897) (lf 101715631349897)) (node (lf 105565532897432) (lf 1117021365079048298) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101321423) (lf 1044943975268007958) (lf 15101321423) (lf 15101321423)) (lf 3473729)) (node (node (lf 123705863954589) (lf 102258474123304) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 7305604282303086018568) (lf 106115557171361) (lf 106115557171361)) (node (lf 1071984270166999206) (lf 882806693175001126) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 85772107710471)))) (node (node (node (node (lf 1106053) (lf 123155503964184) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1053947873035026472) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 828753600028393480) (lf 13624729795) (lf 13624729795)) (node (lf 131407411962059) (lf 1044931881982099498) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 123157517230134) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 112163071459380) (lf 129204227498147) (lf 129204227498147)) (node (lf 12175328513094792527882) (lf 1044925282898968588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941693)) (node (node (lf 10182836929063844724740) (lf 8412490000317058220056) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362477609) (lf 1008916280579260480) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 101165002588180) (lf 1728659) (lf 1728659)) (lf 3195173)) (node (node (lf 8043618172539877081226) (lf 112162401124406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 134702523793446) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181475939) (lf 891813892027105312) (lf 7181475939) (lf 7181475939)) (lf 3342673))) (node (node (node (lf 1089541) (lf 15033663623) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 1035953265466703912) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311429) (lf 882806691161735176) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449960551) (lf 999895880608448560) (lf 7449960551) (lf 7449960551))) (node (node (lf 774704907278172292) (lf 123158725189704) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1351106279510458380) (lf 136354072559668) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323589) (lf 891789697939456012) (lf 130306155323589) (lf 130306155323589)) (lf 17248821441)) (node (node (lf 100615582834835) (lf 8633941001194523066392) (lf 100615582834835) (lf 100615582834835)) (node (lf 837769598262853778) (lf 123158994157640) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094483606) (lf 720658409657204758) (lf 14094483606) (lf 14094483606)) (lf 3260715)) (node (node (lf 1302559) (lf 1117002669220626504) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 630578720528236552) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 195719848542244) (lf 828759099465662500) (lf 195719848542244) (lf 195719848542244)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 126453166161960) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 981890283426283564) (lf 56628540153895) (lf 56628540153895)) (node (lf 15503794375) (lf 909801897425715208) (lf 15503794375) (lf 15503794375)) (node (lf 24696717360) (lf 7674737351848366751806) (lf 24696717360) (lf 24696717360))) (node (node (lf 1695879) (lf 128657893941354) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 918844287360761910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 1044919785877618708) (lf 7449731147) (lf 7449731147)) (lf 3260681)) (node (node (lf 48930482233365) (lf 102265050841128) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 126458871251046) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 792716003695263766) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522871)) (node (node (lf 12819095707) (lf 1117019161895043174) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 1044916486537379848) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 999889283538681892) (lf 61029808136231) (lf 61029808136231)) (lf 3408249))) (node (node (node (lf 22541129293829) (lf 14630871092) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 1117012565899018284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 7453151215494289850380) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798647) (lf 999913472794493008) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 1053928084913078296) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150620988537844842550) (lf 11879702699) (lf 11879702699)) (node (lf 5436465225) (lf 6494001592850987663380) (lf 5436465225) (lf 5436465225)) (lf 3162391)) (node (node (lf 828746454143238280) (lf 1026915283510263852) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136352328261784) (lf 1053968771675144294) (lf 136352328261784) (lf 136352328261784)) (node (lf 14967070879) (lf 1044957169407737878) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 123705863938201) (lf 15032811560) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695649) (lf 6125039683181291503624) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835916005) (lf 101166210547750) (lf 136904835916005) (lf 136904835916005)) (lf 83565568262151)))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 1053952271081603112) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 747672310840082440) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690218) (lf 891813893100847152) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1269899) (lf 1053942377423388726) (lf 1269899) (lf 1269899)) (node (lf 129205167022243) (lf 1035933474257109044) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206375243971) (lf 1044928581433901068) (lf 129206375243971) (lf 129206375243971)) (lf 17248805055)) (node (node (lf 702645114753925252) (lf 119856968400920) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11879694508) (lf 1053954475876499520) (lf 11879694508) (lf 11879694508)) (node (lf 680005) (lf 882786896731209748) (lf 680005) (lf 680005)) (lf 3211559)) (node (node (lf 86322065875085) (lf 119859250954298) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 134703463465030) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 7305766425083811184672) (lf 15504023779) (lf 15504023779)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 94567328481320) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 864785690750517292) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 127555697967112) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 936856486981271620) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 1117002668079775816) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 136354475212852) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027697860) (lf 127552744783884) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3227907)) (node (node (lf 100615985488019) (lf 1053954473192144920) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 1053962172994764872) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973286937) (lf 7305649325995941199894) (lf 5973286937) (lf 5973286937)) (lf 3440941)) (node (node (lf 6375612447) (lf 126457528680550) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 6051198663690790535176) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425509) (lf 7674638258362913259556) (lf 128108474425509) (lf 128108474425509)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 94567328546860) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 9150449846254446313516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 127552476348424) (lf 1646665) (lf 1646665)) (node (lf 1666396739890462770) (lf 7674737355146901635140) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 927837191354269830) (lf 85772107841560) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 8707709976289488437388) (lf 123158994010166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 720657310145576980) (lf 14027448523) (lf 14027448523)) (lf 3195149)) (node (node (lf 84122774184073) (lf 15033663528) (lf 84122774184073) (lf 84122774184073)) (node (lf 855785096552530070) (lf 125359359737956) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 192420910841886) (lf 936849887629803542) (lf 192420910841886) (lf 192420910841886)) (lf 3473723)) (node (node (lf 14966841503) (lf 864785690750451752) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 6493929528659879837704) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 7010555472807673069606) (lf 128108608643239) (lf 128108608643239)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 125351036878855) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 1117015864433901612) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 1044916486805815308) (lf 128106595147913) (lf 128106595147913)) (lf 206716307161176)) (node (node (lf 10403094675) (lf 819738698689347608) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1008916280176607290) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 7305658332095684329492) (lf 123709085573325) (lf 123709085573325)) (lf 3293463)) (node (node (lf 10404224882845061103626) (lf 105563585773620) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814629402) (lf 9150639029324633423974) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1826975) (lf 1044931880908357658) (lf 1826975) (lf 1826975)) (lf 3227975)) (node (node (lf 1008894837821505688) (lf 864791188308672552) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9445602264933595545760) (lf 7674566185375712411656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 7305793449980110340134) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 83571943833624))))))
set_option maxRecDepth 524288 in
private def p31998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bb603280cb00ca1bb43e986fb1f7e04b27f7c3db03c53fb62068f308eff032c37687d30efe3f2a7f5c77b0da13fa6032809b0d8a3f327f3c7cd0ee61dc41f14fe581f607047a04fe39f2a07a27f0c40d1f81098e13180ca9fbf0bac78d4fdd8efa1e263f187889fb7028417b80de8dd3019406586e90fc21b440418005054912ae05184aa9fb301c417c80de9faf11bc27d4fd38386025c7e94fd581ba0c7a791c3471e453f4e07d83471e813f267e484aa9fa300e40554fcd899601942068fcc9f9f01947e6c469088d3f1e7e380ca9f970194234844a9f93009c06f4fc78dda1b5404146f38de6032a7e2c2ab063d04be032814f025d3f0e06c831e9f83182c24b4fbf868a09ba360c0650d813e5e0a78f968fa31ba406542a5854a097a392c7e50fa2197a372c0a70dca1c927dec06504f600f403f4fbb836e03647a8c3b51e8b0f641904f2380ca3d143d1872504ba003c0028f229e8b019436c86ff1ea1098e7a282629f7301940a781328ec71ef43b14fb781b20c827dac2ab06393cb600a80cb1e5a1af239cc7a30e713ece06e850a8ef31f4c3bc4fb184260b6a7d7c0fd1ef11e163b387849f5b0f9c19046c78d8e032a7d5c21304891bae37580ca9e5f0dec0658f2f02fd3ace06584fb1d661ba27d4cf6f03c53ce61088f389f4f05ac1bb4fa580ca038405380811f471b543704fa181f604b2145c37b05153e7e04c828a9f3b0a0439687dc8e9b1f943a64f9b86220f8a7ccc3f31f1d1d6e3f2875a9f2f019407481bb03c604b47cacf490e213c463de873686833c441a04f938e721b963d186e49f230b2418e4f8f85f20c827afc09d05923d7a7c6c1fb0b213e2e3ec876c9f130be41374f878ea21cb63e5872c9f0b0c5c1ee47d98fb61f62378c6f101953b9e194833c8eb30ca41bf47318e623b9c18c46cf87ba1b3c3ac4f8386520cea7c0c3291eff0dfc3ac87e70faa19f27bec16301153dee27280de9ef301bc0ed835502893da61948f689eef0a34399c0cb1e5a1cca7bac7e10e613dce10685d704c93dc63e987209edf1c4436ac7d30da93d86034827d1ec13db6033812e9ed7053c0f14f4180ce3d027b4c33b1e160dfa7b3c7e70eb13d9619d8f639e2219f2046c04f01193d8601d807e8e9b1d3419d46df8fc61b7a7afc057016d3d4e04c8069041a3d4c146871f1ebb1f8c3994f459e8a1c827adc1f908091c760348f528def06e406580a90d8f1ba43f086dc8d8b1e1406586c70de51aee38e87250d761b1436887830ded3d6637680ca8d83032c37486ed0d761b04368877f0def1bdc0414f578fa61dfa7aac7250f461e0a7a9c20d04bd3d4603f800302593d3e0288ec48e8f029c18c86df0fc61d1a7a6c0a31e97137c06f4f479e8e032a7a1cf4301953d263e986fa9e8f1bec7a2c7d30dd93d0e3778edb02593d0606586ed0d821bec09a47498d8a1d2237bc007088d08d63f086f6846308b411a823114893ca60338f289e7f051c0454f3d80ce00f4074814f1e7701fc3e4c0cb0f921b4279cc30500e20d4c1374f378f7a1c1a78fcf1f0e393cd60e0812c9e671f8438e47038fc61c0a3bdc7e10ef53cc606586ed0d821dfc2224f2f8e063cb63f186ea9e571c340f24195813e0652794c0fb1e4f032c37686c10df604ba792c0fd02891bf637e87bd0e453c8e096807f1e431bdc78fc7e10da11bd63f186f4849f02841274ed181463b4278ec6c50e491ede3f287b6854b1c9406586c50de1093e18082a4848f091c00e824e832f027c0cb4f1b841a09720cbc105032d1d1618c80cb0e8a1f263f086e8812301b404846cb8d961f2278cc01f00660912752c0531d493c5e04f81968eaf0d9c09e832f06bd1b3636687569e173c2c3ac4f15843608743364f138cde17ec3424f059e0a1d62788c7d71e1f1f943a646c98fb21b243b683dc8d0f19bc35a83690d0d1da676980348d9f1b3c3b44f0d8ed21d563f387549e171f9c3a54f09864e0cf2783c10b0cd93c163f387d49e0707e42c84f0187220e4c19982a29dff3bfc336474f8fb61d3a77fc02f006216c277ec22106060a8a77dc6611d2d3be618082a09def0bfc1514ef58c52128425f4ef3803600c421d4215842a084c1ca4ef187220e54050821306020a8a777c3bf07213bb6298852b021d3bae036808a9d63105c7584ee98146139c20b84aa9dcf1f843a24ee587360e52771c6b11dc30e7c34c4edf88ce3152046c06d02d2023276ec7811db71ef437e4ed988ba3b5e2ee866c9dab034406b80349da7085410b866c9da313a42554ecf89e2037a766c6670a691a2e35a868a9d9701b40b7808a8f3b1f843ce4ec982ba03f408f4ec781a60802762c06d090e023a761c66f0d153b0633786869d7f160c75ec4e30a153aee036808e9d7301b4242808e9d6f0fcc1904eb589f61dec759c7e10f213ac605184e7094d3abe2c386989d5b160434c4eab83a607f40ff8ea98d6e1a6274fc0a308223a7a753c4e100e611d4207845c9d4b01b4241808e9d4701b4270847d08b93a86036848301193a7e25684df094d3a7631886631d370e8c34c4e998cc63a5e1d086989d2b0c0c1524e9384320a82748c67d0b6e3a3e3eb87a98fca1ea2746c6310d313a2e33581d503ae0d7a744c50101bd3a1e08681929d0b19d433f4e83862a195a740c32b07520df213bc21905fe09da73fc3150569) (ReplayFast.packedGroup 6 0xbec18f505f814e417c0f24eb980a63ae285dc1c7068e04b285cc5130ac6153a85bc0ff039a06640c850b581ce0114053505b8c4e416a859c191032a04342a750b1839e0fac10150af816a06c280ac5af202942b62d8866ca1570b3434c50a98ad61622853c41b083219b2852c78508893cbe04c82ed1e5d1cce04c82ed06f61cca851c415087542861fc83f10d31427e270845ca07f0b3c81f509d86ca0dba84dc2091f7a3c7c12e41178456045a84cc47708b9425e03781db01bd42562c18202a127171c303509187da1a62847c6af0ad61a9a846cfa3015142260e79088a11707740a2508987e605940fe50878c52188a786cf0d07b942160b38f7900363baa841c1db05f60f9c1aa83d6a1030bf418f46ef80de1bba83fc3eb20dd41f62c18200a0f71ac4352507987d60c8283bc2cf0d3141d60ef83d6a0e70dec0e18182a0e30f9c837c2fb064141b61de80dea0d70bec0ef8ff09d9f077c767471984160a3438c823ea0d3169c311506788121112832c62b05b940760ed806f2039418e0f290618152417e36f870ea0bb105421f4ecf86123b3a82dc5a10c453dbe7b781e4a0b309242df866ca0af0ca41be4f0b9f063c2c1be5055868a0f5a829c6d1046a40e2828c33b209f3c3c3b583dc85a30b4c1688698a05f40bc368504d806610f2825c7870de61b443c28083000e11127cac1e51f2a3db2795c7871e55085610a8244a09300941225047841a3ccc7ba825d051e0d141bc83d6a08b13bc207845ca0870f5c18486a2a0831024223503f897602ea81ec62b05ad40ee07e8144a073070407d8f6c85b313bc06f42d585b21a5c16a4217848a085c31150379db63db281ac6290d3140ce2e3843ea063040c336502f846a04ba816c4b9017540ae31582da8e630264156820b0e6140a637090279e923db220ac415082619b2812c05705a612f405d502380fe3c8479a50218d060dc2807c6ad1d814006357856b0d453fd603f86d1046a3db27f9c7550e951c6638c87349fd305a47f0c04f1dd53f5e17282790e8f039402182b30e8d3f4e3918edb02693f460a78f349f9f142c80785069f833d2409a4fa59eaa111a7c0c0fb02693dce36a87608ddb01c4376473185c61cc23a3c0950e8d1b9604a86e48157025405542a580d20a92131c06904c53d4e33a8f808def038c37b4ed980e63b6279ec4d31fd11aee03586ba9dbf06ec79e476585da1d92145c09905151f9e0768fd68fcb026c7e047e381363f822b0c4dd0ac11f861788fd28fb701ac7b947d3812a3e923e8c1bb20011f3e0398ff48f9701cc7f9412f837604ba3e0c4cd1f9d1efe04a8fd08f7b0bac7a947bb88e63b7a041c065010501fe032807e810b0194042408180ca0202043c065010d0976034825c815b0254056428d81320a320c0c0970301060e04b8182889301ac224444780d6111a053c095014d11160358444889b01ac226444b80d6112a130c06904c10996034826484bf01a412f413580ce04d2098c067026104ce0338132825b019c09644938136124a24ac09b092902a604a80a8851f026414744978136125a045c06f01151cae3ed872a8f571f6c3d5473d8fca1cf235fc7d30d7d1c663e987188f0f1f843e846b98fc21ae23b9c7e10f0d1dc63b987708ea71dcc3a947438ee61d0a397c7730e5d1ed63e587ba8f671f2c3d947ad8f961eb232fc7e70cbd1ec63f387b48f4b1f9c3d847678ece1f023d1c7670f491e6e3b3879a8f2f1d9c3cb47a18f461efa38dc7a30e351e663de87a08eef1ef43cc47138f7a1c4a35ec7e30d791c5e3f187768d871f8c38b465f8f9e197a00ac6c300291afe35f80148d7b1af400a46b98d7200527d4c0e900ca3ea27efc0691fbd3cd607d80671e6905fe0dc817e809b01347754f8980e23e227bec06d1ef93bf60508efc9def028477b4ef981423be2345c66f0d15129e05184a6817f027405f40bb813a02ea2e5c6710b9509be038826e8953028c254427380e209ca138c07104e109d603882748553028415442a181420a82151c0a105453a4e0508e92854f028415346858cde1a1222ec07308b905160378144812701b404940b9813a02e205bc09d016d02f604e80bc8b9319c42e445d18ce217422e6c6710b99173e33885ce8d1319bc3444e87813e3a1a0c9c09f0325064604f81909f5f05847d7427780e209da80fc6af0d3140761848f7a8e631cc4146501b8c5a1a6280cc15b03c9405e03781cf02ca05127d4cfa900fd3c960e7806f02ba3c920bfc09701f205fa80ac5ad0069404e25c8506a0231d443a0c7cb0e813d860758f60a01f12ec757500d80de073c0b18144a01718c416b500985ce03bc1ed83189f7f01bc0e781631f7d1d9604c81c306f61d92803c6b7073e3a3279fc04d00da3cfa7d0c1c300d20d1c7d05005812e1d92788c05502391d960c1828f0e0f3c4438347218f461d92201c7210fa61d821fdc4030d220fea3c7c7670f1d3c6e0288eea8117013c04546e585ca039478d82af0dc9400e04a80e50566010c053500181ee05240964fff813e07647f84ffd84663a42377c1cf01bd032e06586ef1ff71ef43d0855a8e671ccc1474e9581423a52750c0531d41023e0368051011d3fe637780ca9fef01447654ff588fe023a7f9c4e101bd3fc627180de81571b1c0554fbf828a006c7be408b82be022a37dc2fd0641)) (q (ReplayFast.packedGroup 6 0x48de06b850aa46b1b5c3c08469088a001c040523385ca0a92918c6bb04bd48be15482a3065a48b61cd8390a45710242318444a4530824913c2f304bd1de63bc878aa44b3b5422e522389de1172910c5a70c49487e2f29194a43b0bfc160831ea43712cc90cc411094d485e2a48f16a2930efc8a452159e2a09ba8acc37b055e48540c18003001e456290ac7091e6e1ce4371828b000a029a909c39d0d31456617191589f0307047c0521180ce0724378520f87d20fbc1c7520d833602da905c515083e19b2904c2eb04c9481e0e38134a40b12642b952039f161a02900c58922be3a228ffc4eb0c2e107c25451fd83de163a897c399225d23ce4c4811311e52206037806d03f605ca414c1131051214e8fe8853045622028fec239045e21028fdc07104e200ac06f51f98fae1ea42da51f787321a628fac6730cf53b8635b8ee0a3e7180c34251f1884e47be2cb85b4a3db0f0c8dd51eb8a26153c890853a868347ac3d685b70cb219741a0867ca3d71d443ee833f23d3196c33e51e7894213128eec59f23b947962d082930c3d478e31b859b0c1947861d18631016a0b6a8efc42d086a00d28ecc059017d41a605180a120d1229e3d587c6906b167c22b85f0905f20d445391c9105d20d641191d90d6e3b048ec88352396233a8eec5f90b91476e1d386a4a3b3468446351d78146027c2a951d3805609ba43ec3370cd920d643e88349ec7140c2c8489b8146028482d809d005a006431491d290fb472444d867523920e8404e809f0366044443e8f631dcd4756358901a90e31f5c419cf0f1dcd208e411883310e220928e9c4c50986140c21f51cf867a46f63a987df0cfd21c68e48864906700ac8e78833237a43644384833a3a618c441951d3873e474604e8019014200ac12582dca39f473c1fa839f088319c422051cf873e46d604e80a105b60b5431791b4a39b16dc8e3c7ad0ea1222e3eb867c90e30e7c41dc09d013e06ca411d1c71076208c438888aa3930e8404e809f2391470633a867c90e3211c33a88711ecb08ac416c3271ec920ae3a78f829047471c41d91c1105a208c415867504563d8c7c151cb8146027c2b38552a39307e40d851c786da20d41d08838a38b0a243074839813a00a400c809f024606ca3fac7f5022620aa41ac0a3106a42e441c51c3a386054c1a38d04a3872f240a98d18907720ec8e0c3a1013a027c0d891bf83ea0dca8dec3a1013a028404f82d507e606c28ddc6b10d4d46e619082d48bb7176c33650d1873e027400c80a100563b8c86882dc8ebf1ed43af51b78b3e19b28dac0190056092a366c34b0d9a19f28d9c5970b6d1b3636687dea36315ac2c651af8a16130a8d0c0a3013e46828d6c3a103ea06c28d5c1f507fd46a604e809f03ee06c28d3c0cf063d469635a8ec0a3473d8c19e51a18a2615d42ab519f85fe0864138519d9e4204b28cdc2f92329466602c80baa32f087c110866ca32b0844138519381760e8c05c46b980d2082435c5099881e42628c8c3f30639463e26b840d0bae11328c6c5d70895462e87d84aaa313026c26a8786a30f0bc40e58f58a30b03ac0768dbea307054c0995181857e02ea8bfc1d101bd45f61f98322a2f7074c06f517985ee0c7a8bbc4e10a0d45d60e882fb07d60f5a8b9c5bb22e33a3c33e515f80de457a2dcc5970b7145be8a880df013e0e528b0d16106e91ee63dc860ea2db19548b5c6cb0fb945860e89160a2d3432c222516798f6054c63051658c4a18a42535161a2c2080a8b1c14b02b2355a8b0c6b306de3b028afc0730a71457627786a2a2b30abc8ac515b80b6048a8acc0a71f263e7a8abc4d70c16039c05486dd0ee612528aac0e122a700e4054515181420c0406f514f9dd23ac48a6c6290c3d452e182826e8713042c1c491498aea3c5a8a3c0f701f6318a8a2c10b1e2d3c9e0338f26a287017c2e3824a8e0b03dc0e090270e0a060a8a0c05f006944fe10582b11f3d44f635786a2a27716a4336513985c6082c156828ca26f0374138801d1d75448627391209e8f06ec7a38132a26b075c1c5830107ad44ce1c58ef8a2631d3c3b6512f87720cb41c7512d816a06d2895c5950b6d049e35a86988243049c00d8120a2531acc34251278bfa1a12892c6b522470db47605121882e1172220c62f0d3110e621c801f0881447e3658656a23b016425984110875446e0f0858ca233025404c90f6a22f02d40c681b2a22b199c2e585c900be104c21d5113831a444625085548ebb1d743a78ee6a21f04f41af510d85323b92885c5a10c394426250854ea20f04f429a5105831a1542881c5a5006944063eb867ea1ff16942d18034a1fb063487dc5130aa143e61cd86989f173e2c1ef41ef83de037a87bc315056d43d62728588a1e70c2432750f186121a9a877c3a707bd43b614c861ea1d715d435350e986520e02873c2130545439604d809921c51ee63ec87b8a1c7165c30850e1813a037a86fc01b048943761d080df013a06c286dc0590171436602d824aa1af1b7c3be50d5888e3fac04150d383a63fc2868c6710495433e2d3861ca19b00fc232844721973fac0404e2d9c5a38c42388e2a9c5b11942358e2c822f011c08b50c985fa1394327500d820a4032863c09f0ade159c06f8023032515ce2b990c58a26153a861c1d5020a0642860c631098942fe2a48e86a17b) (ReplayFast.packedGroup 6 0x221c1258c1104f230c41f38c45068e21bc119889c903721cc03687bb103619bc0398071004e005c012845f201e1ab43428bff0d0e21146288c1f08c2312442788b1049610f4608827918620f9c1f686a50d3218c484048458d0e01cc038806f08d222a46b58e0707d2205c72c807d068e21125ffc0d3040622a440b80d3040601b4600806f17d6008c00b814902462f4a454c8a9102d236e039806d18ba11a473848a980e601bc2348d6b029e3682439c7bb1036403c1b6836b0d5a1a14427807300e2005c0128873115211a470388b104f6092c6e948a981aa01c40368017004a307c458824b11b521ce06a807100da005c01288a9049621cc60f88dba4da3042454c0d500e222c42fe88a906420c5c6f3487381aa01c400b8025049621cc6d6827f19c121ce06a827b04fa0c846e047bb909e1eec35a91230d0e1ad4342926124c91eee40d84f501a601cc0368017004a1eec46d820324be21ec2468bff0bfa092c439925d102d2ffe27a807300da12342fe88d091b70dac807487384660354190806f00da21cc6038d3d1b6e054c1b5881690e7034c037806d04fa30245ed836b04062fd40a888168f77206c27a807300da21cc3dd848d0bf6496a45dc32720a11eee439881b01aa01cc0368017004a1eec12588b708ce11cc6068279064230b2459c31707c51eee039806d11621eec4478257247622ea458c5f724b521ce40d883d10e622c43568685116e035400b80250bfa092c1908854916313d433c807300da22c424685fd01aa0c8400b8025049649141b78147099a03b441e92350eee1512458c83d116d223620490cc90e7206c41e86ad0d0a0354038806d0642305443985fd111921ce036807101aa0c8460a8017004a092c601831710e608cc458485580e601c40368c1b10a736ac13f8de2907b01cc038806d08ce11cc60d481ba01e495c5ff836b107a1ab4427868510aa206c06a832110a60c5c457485381ae01cc038806f1bca142c429853690370354039807100da206c2fe8c1d1c0a0c842358de5111b0c5c454485d8466368a429c017004a092c06b8071004637946d384810a12214c6f0852719ee049474e885c90ab496c2fb8017004a092c06a832110aa09ec13e8dbf24b2496a443c5f70bfa490242ac0d5064201b400b8025049621546038c0f24b2221c12b83171165221e18b888c90ab01b413c8c2f24b22154119889d04ae236a42ac86f04ae221a41ed00f17fe0dac8af86ad0d0a495c06a806d002e009441e85fd0642092c69a884f10aa369613c827b1861368e8958d39a38e0cea69ac017004a092c06a832100e201b460f8dad1bce09fc427485580da30446ea827d1a692126039806f1ae239b41a385d71cba1a8473d483d8d5a1a1433780d701aa034c039807100de01b401380170642142c62c8d711c1a39b471a827d10922114425834708ca0c5472e8e65107a1a841eb8e7b0736175c42a8e8d08792ffe5ff88169a6b035400b80250642206c1258dc099c30c846f34bff81a6495c101806f00da008c00b92671b4634d45ff815102ae048c5dc4bff9a6a01bc0368023002e2ffc5ec881b029a048c6704d3580de054c0ad8d35103634e26d1d26f24e2368c40d8da4a4e301bc0a78d71103635d2937c06d18b2206c62f5267a4ae034c10180d500da005c012824b24ba499c6a0926b109e49b613c8321186149ae13d884e9a8301bc0368d411822053c6c3526781a6080c92e8017004a092c06a806f00da008c427926702460c849348bbf029a2f6a934c27d02b2339a933c0d500de01b4011801704f609e4091832124c72f7c0a68bc4a4bb005c0118d8f0246498a6c7c07100de01b460f8d49029e363a92bd00f00e201bc0368023002e1ad41b6868524ae499460f8e0d1a92206c3ff814b0246341240dc0d724b91ffe3ff87f900e2005c012824b103608cc6d652658046005c091881724c701c4037806d24c62f740ac8cc4a4c701c40368153029a2f0292bc6b50d0a403c1b4836d24ae498640f85fb24bf205c29f88b6a4b7225c12b88d2a4af403c036925724b6316292ec5fd0a15496e037806d17d60da41b686b501ae03540398023002e14dc342812317a620a492c8805029230041f486a50c9e14243148e98a4b3035c92d5257a01e0db40378023002e495c6b881231a4e052c40b5257a01e495c1b4836d0d6a035c0378023002e1a140918ccd24b2201492dc5fb0a15496603781551a6e0fcc8b1827d0226210292bc0d70a161ad4342836906da1ad406b80d300e601bc0118017004a17ec2fe8805049614240a5814f0a6e048c66f8cf103fe214c13d8e9d1079495613d8dc09c6f0c8471b481f912e234c12b884e900b1fe440f88049a63034c037814724aa49640a9815b24ae34c292cd255028e034c0378d61029e495c6cd5255828e034c92a9257a34a080a92ad25500de01b461e815117c149560368bfa9fa73f4c132525381a6080c1d081fea4a30f64924524f84f230ca896c3a3225949360c681ae903f095c40f524b8d5a1a12924c0d5064121a61cc8400905320a43f8485d90ba08ac1198868a48f01c403783cd065a0d92922c07100da305c6ee827f1b51490e13e827b1b6d49064478257117548fe009844ca47b09f43fc523b80e601c42cf85f09b8f01cc0368c3904f6371a91cc017004a092a42ac5f710a9))) (q (q (ReplayFast.packedGroup 6 0x1b42a18c39015a31422c2c2c3016d0b3604c820d0d7905fe07180a8815b01b4039806f17ce117c0a68527188e05fc93688c500da01cc5c280ad0d320fdc76382c58b0a457a056c06d00e601bc5f380f700e2306c069802307de499c7b686ff0e4202b45f7819124ca0de462182f1068e0eda056c06d00e601bc5f380f71eda1be436f8027002e10ec0388c1b012e02b45da911d097202dc6268c4f058a0b342658c2d24ba03cc79440ad80821c14056837905560e920bfc45f00e601b42938c47118a14f40378be7029a03dc08880d5241a2ed4020817f10e62fbc0d981c107463db437c86df015203948c8417f80da01cc5da811117fa06d4071817e90e701b40398b85033a1a641fb923901a601cc0368c530b0a080c43988d8a41b117c013801708762314038807300da306c0378be7170a447425c80b5189a313c04d84cb212230b417280f31e4e06ec0e08bfd241a2fba936c06d00e601bc5f3814d022249ae0b987f0a3234644616526581a6008c932526780da01cc0378be701a6008c0e381c118862fbc932c19d070a06421f2c8c50d3105fe036807300de2f9c0dd80f700e2306c06a80d300c60794388870f1e921c0c3e890bb068a310c1f283d706f20e140bf8beea4c3005c01282d10489497e06b84bb0a0d497617282eb1845496e1fa83209edf053c7b7807ea4b3167c2e452578fba1a02848d24907eb0fd484842498b8e092292ac20904b9493e1f39248a49b0a24740524580e601bc333853aa483034c0118f1724770e740c94c3788d6118c61b45438a8648e62ac915ea46703ac13e82e50f0e3c9c368800300fd46f635b869907de163261dc0731876391e723846b08d23932723ce4708e6391286bc06d21ae46f42338c5a9ce7398c2388e72a38711942358e6aa1af11ac86b51bd80da317a86bc4691cf1433610682a49f5b08e41a18e5da38e16ea5d3cd1d174d1c76175871c9a37035c68d4e5984f6426a6d5ce5701d601cc0388dab193600f415987bf1f4601fa72bc30b04fa215261dc07300da30e461e8467187539261cd81909ba731542318c4a9ba30fb41904d2984f248ca692c151037607a22a1c5431a4715ac8af4d21855e0acc6024d1d804e005c338843e9a3712dc2834ccb81aa0c7a62ec18d065a0e425ead1bd1dcd23160138017087e18b421d483d9b3211a46cb45438f76236429e806d0a8631742ba88c48a871eec46c853d0a86117c06b8469107a392406b80711a6a142c7068887a4d6375241ec46508d2117c06b850b1cc9150e3dd88d908be035c039806d0a8614f46288e6108de39622a1c543107a13d43dd88d900e601b4012853d110e205241ec54301ae117c285883c979b1f5c7878f08907b01cc038806d004a381441e8c4e978f0d1c72b4b8d804e005c21d488798a220f62c08e5d24d61ffa40ac07300e2381c41e8e048fff374c2398dd08b0339bc2398e728a87150c039806d179a160469084731a451bde2b188148b0301b40398543179a349422f8d411a4611c468d806d00e62f340378ccb1a46054c2c18173004e005c2b1843b0ffe12e437b45438a8611ac695854308be160491b8886970309f4427488788ca11a468e888719c233ba443c07124d6340a2c0c45f0a86119423584690b011ffe06b80d300463c5c0c9839d202606d22c0cd290ac6349c5c6806d00de009c00b85810b06347c6668cdf02e61ffc21d814f0972221c37bc1ad0fe1150e0368bc717aa150c3dd86b317a61a1423384631f5a2f4437b8bca8a8701b45ea85431702117c91b90cc970301bc03690d702e5150e0368bc72386119c2318bd117ae2f2c7d686f7102e150c46c46f780da2e0422f8063004e005c2b190d70b023a7c69a87ff08762ef45e78bbf0972221c04d84d317521bdc5dd51c380da2f4a7d6c06d00e22f0406a82f105ca2f247d68bc4a1b3197c3ea50d78b0643365e9846717a141463c08f571db63d640048f6ca067167c2e546f780861bda746c6670a6d30869278c209cf7181c302859f0b9d16d62ca85b49ce30bc47914e5d8b8e436272cc50b1cd939262858e789c7b3c3c1a14b8d804e005c338843f17193686728846b1c91363e72284651c7d350622f92369a6b009c00b90329a63490c9224ce18b8e48e266ec07300de34cc0a58cdc981f128430e4c03859a0c725ffc34705e23d1a458c631016a131a454c6c5089922762068492911f0704794488781a6008c0c992131e2d21c63a687d690df21c43404845847216ea420c013000a435240dc39d24991c5e01f808108521c5c369481188d211bc71e480d8da21dec2224805a1ae02a23ffc027002e170c21f468b86d21a2a3ddc80d0d6a1a14427880d0d0e210440d88730f7601c4037806d0046005c3ff8811111e34c442288b11b1e35241f4814b0246470a3ffc80d0d0e21cc3dd85fd0bf6211440287fe908b213c40688410f7601c400b80251a62092c4228d8f1b5a0fcc13f8de6908b09ec13e8d4107e63702406c8731082206c3dd884f2496035400b8025108a204440685fd0642092c3ff831724a921160698203002e00946c7827b1a82092c2fe88b69083206c43987bb01aa01c40368017004a307c80786ad0d0a210445b85fd064230c41258c1104f2213a420c06d0046005c42287f91082048c0898bd2908b1a1c038806d183e01bc5f58017004a) (ReplayFast.packedGroup 6 0x236c34f83e48fff01c40368c1f01aa0b9475b8c308fdb01b45c380e701e6230c5db8c31097a42421f8c06d01a614141008705170e01c460f806305e20d1c0e383f11e8603cc8488c308e0b025404b8bb703362fc2282c07100da307c03183f307d230c462282e501e60d1c0e38f430fd20d9c3f642c580da005c2a1845f01a6051c0a48c01058a31242308c590a0a2ed41014505905248da162c06d0a8605246008147170e02b406982c50406494c1fb869907e3117c46242c588be150c056806d029230045c382c507ee0fbc1f242c588be005c0368543028e0524600850518b2034c0fe81a9118a01b45c382c50d3106a6266807100da307c07b80d501a6018c01281a9033a0e8c1ce8bb717e20a8404a80e7038230941758f2f1fca415462240ad8a8601b405683f10296053461e43f1802e01bc0368be108d63582056cc3b00da02b400b83f1186e30f21f8c45f01ae142c2a1806d015a117c0b88bb3008201bc5f080f7176a2fec0dd902902fd05c606b9012815b02b407480eb01c2005c234846508be05c47108e1d19422ff46c84171815a038400b846508d6117c06b81710a0e32bc25c8e4082e301cc00b8469015a038465680e9107a2e8406a8321063e0fe41f89076815b005c234807300e202b40b88d8f1bea393c7de8ce11b9105c62a180ad002e119422f80d701aa01c40b88b9d1bde3ef47b08dc51c3a0c7c19082cb1dc2142a0b8c543007602b403f845f02e209646708d3084b3346c68e80d701aa0c842858ee1063d05c60398da0815b30ec0568bc70da208d436985430076005c235811108be01c4037806d00c605c43f487051b3635846fb8c030fa206ec07b8e4b09a6103412c47058a8601bc3688235002e11a46cc8d5f037603dc7b6425984b21af22c0c1c91ed9096612c8786815b005c232846b1c81005e0568073002e1c1422f8e470a0b2ed491b40178e0a02b42a1845f00e601bc5c28b8f002e458c71884731c5e38cc0398bfd194603840388de30a0a1b4c7de8ce11b791416070803b04931b7c054401788be2e3c68e87050a8602b401d8073004e005c0758249029621542828bfd102a09f41728f610da61b0c67087ff0412426c1a28b8d097a10fc2d9823f055602dc0d4869907ee4082282c07308be035c00b88370b022e4428291931d5d2156124814b00e601c442a8cbb1c123d8436986df22a9300e0138017095a10ea42ac249029603ac5c2803b08be01cc42a88151ec21b4c36f80a9196a11cc65b4855804e005c21d8c0319c22152601c4ad029603ac01d807f0da21b4c36f8ce11b560b940548ebf00e6018c65c8cb303924622124c0eb007601cc22f807100de005c0128d471ad609f423981591ad201fc6b786d30dbe2ff464480a705560acc1248d3e97fb347406b80171f9e12e48c94b8f8e0a02b40398bc7171d2f9e18a83e2978f35045dac58322bd20a60fd81f910512e7e731846f1cdd2e4622f80730b02346c7394b8f971e11cc2388e5e971f39842378e6c970b0fcc9244b81838e39c241bc581097239ca40bc1a90d311c16056854300e61c146cb88171b2620dc66582cf00e62e44848483780e600ec64780e1106e1b84054483780e601bc69980f700e236340888cdd1e9242ec8388d9e902f150c056870500e604440388d8d04fa3374036881180de05cc3fc4705815a01cc03787051022205c0dd8d6908e635aa40bc0ad0a860554039807100de205c7028d691c5e03dc5c04817815a150c0aa80e90076117c039807108de079438886d500fe215440b8f611bfe34d4704481780e638ac69a8e32902320dc05680e90a8600ec039811101aa01c40378b85171e2ed45cf8df11aba205c40881bb1ede06d46e390251d523e425dacb8f015a11cc2378b850a86044422f80d500e6009c00b8bb507ce0c74896843b1cc12ed622f8543015a2e3c2378705102a11cc5e380f724a22ed25e3c07300de35aa5dac155007601cc0dd8f971f520d1c13d8e551cb634d46e74b8f8e0a02b42a1807300e201bc7228e051ad203dc92483d907ce2f1c7cb4b85815a150c0aa811100de01b49354b81a05e3d8241bc7050d22164440b8b810a8604445c281ad106d2e1634a86910d2e02b4930884f10aa0fd45f34b81815a01cc0388b8f170a326c5da8b8119452ed6038807319361a5434b80d507ea213c18e827b058e324a40bc0ad0a860554088806f00da05c440b4b858a862e3c5c280ad02aa00ec0dd80e901aa417c41b8f6f05560e8418e8bb510a92e16039806f1aba2e146444b8f81a6008c00b81a31c9202da5c2c69701aa01cc0378025106e0e741d182a110c6353c15782b117091c1622f80d700e601bc38281bb037206fc6978d6d171e49045f7c5670a152e3e38281bb00de01cc0df8d6d171e02b42a1815500da044422f8d411d5a05cc92f81b50fe12e1634a8073176a2e146de4be781aa300a42ace5700e62154439c27b1b791c1605685430e0a1c4443986d502aa01cc038806f17ce351c07b902697cf0554036811108be035c0378f6102e61fc428380d500e644b425c831f1c5921ce056854302aa0444037806d10e606d49354873815a150c0aa80e900761c4436a870f0dbe02a44394bb5802e41225c2c0d507ea0c72439c6950d2e01cc06a80711956326c7b0925b19451c16056854302aa03a40f240ad80e6)) (q (ReplayFast.packedGroup 6 0x14a41a1501383c20f8a804c4570a653f96339867c9f9f08e47cbc32706753e5633186989f230e6419683b907213dbe8e3833e9e8f0c2c16b4f3d89ea1622797c23322553cb626f84a89e530f343534efd865a44ea77bc41709ce12a2438c32710e13bc626f850a9ddf12ac26f84c69d8f00c42554eb5873e049a754c6ad0d4d22f600b88bc9d2739ec2e84e7d85ee0aa273bc02f00620aa406e84aa9c8f036406d8e469ceb1d6c739c17d21d1205601888149cdb10c44584e6982260cf272fc0271cbd399633786b30d31398e18583e29cc304f429c4e5f81ae12aa20fc41f0955396e1e686aa9caf13d43294e558d621a8a725c59f0be9088611082130b95392631a91da9c8f0aa401984aa9c8b10c48ee4e4183aa04140c94e3d90e21a0271bc3bf237538d6275920b095538c62fb92589c5f165c62641f183e20db41ff4e2d9c7a1f5a715c035066a383e28b866c9c13145c0874e05a2620f8a6ebc01f049537560e684009b9f115c5ce4dc9804a035415441278cde049a6e3c2130b9d371628185889b5717ec2f74da18862173a6cfc753067936665e68e849b2f10dc12185ce9b27073406f4d8f886e131a6c6c0671e8d35ce08988f09ae30bdc1904d6f821600d26b6c21905fe0aa26b5d0c30a7535a617391589acf06fc7ca4d6183863cba399c1c30e651b9603486e4910313ac44046c589b21b1237bc0e30ded357e07692349abb144c8834d4f80d2461a6a3c0e920313506267855e9a7f077c1c44d3583b2431a699c0ed1e792e1e27a8b86902718ac40942cd80d20b32698d1c31ce534be0e281829a5307dc2c64d1d89b6463268dc0e70151338617d917e99bb1abc8d84ccb873a445a145c2ed05151f9626b87e48fc7134c3f14561839615823edc2ef0fb51f4e01c87d29807086c60148c38996230a424c2f910910f960ec83e4997b0bf475b4cbb8c56479265cc1d320f91f4603387d0996f03843df4cb387323bba624c6b1189132b6313910a970707645c14ca38d663b02650c1d9217d326e30c8efc99271ab43524c8f85fe3a4a5d0c5d7174132262a8866b07293166278830301bd0ae611c82b898af07e42c74c538bee1a12628c21104dd313e196835c989b08cc2db4c4987861a92623d1db07b9310e117912a98770be413a4c37805e006c1254c25803600c421f4c03869e09ca5fec21104e52fee853909e97e3129c82d4be98b42189c2e54be58192112a5f0d1650c3d2f1e32b916b0d012ede3358360976b3c840404bb387d24582224c40908912eae1569008974f13ac181861b0c9d2e864209230973f08349044b9d8a2615d42994b918aea43ea5c7c6af0d4d2e3602d8124970f11a45cf4b85872a0af477845bb8b76229e45386549707043490b49778dfa04ca4a8c20905e2097246dc04f01fa057c08f48c58b5600d2461c40b0925221e2f092229103186c8c54569890e02420f7c56903dd21ce10c8ef690ab075c1c5830106aa04141eb8f170a264524299485390a609f443948498bc609d241ec1051ef120de31485ad093e1872414c829106e259c1198976906f08ac1178988905325444b0823912a5205600f812290270a6416b47ff83ea0e8435883fe8ffb1b0c38f47f980b202da3f8c46d01ce133475a922a8fdb1e5427d47e9812e03ec0e08f2c8d8b025c03581c50d8a48aa382c409099a42d437085439eae111212cc053090a02420b8c6730b2a47e433e40638b2a436433e40498bae489a00bc06f08be150c00b804900c611ac2348d71246e01bc0388049002e150c031846b1a92117c03684691ae211946b382591aae09f408892391ae6160c0b98d3702aa1fe2031c06f00da117c5f5846708c62fa45f28bed1a3605c412c8bab17be018c8af806f00da2fac5c181110b063ab40b98bd919c2055c5ed87f105660e8c3fe46f78082418a35cc2091a511416364868087cb152c0c942c58cc614ea0bfc2450b9d02b676e844c8093150c07b8017022201c4024846b08ca11a40a5817f058a435c7068e65015a22049248e3501d63d8413e82e50da208d47998ce11baa426c104825f0b02212473b40ad82fe005c024846908d60b142a180ad0d5e16441f28b851c690f960388e0d029648f2162c17f0a8601240a580f7022201bc03683e502e648e437b845f002e11ac2328ba7015a39a460181711a3646f416243e5976a05fa162c0170a8600ec23580d500e239f47078cbd1cea38dc04a840d1ec21b4435c8ce11bad06a63dd88d882ff117c06b850b0092005c234846508d6117c86b8e6500e2383469a88868093012469180638f7614f446c40498a8603dc00b811108be01bc03682c5035230040b981bb00c613342698c591eda315c37c8c030dbe3124024881302fe12c45db4063858a01b42a1811100de06a40b987e9180201c460f80ad002e018c1a383e518890fc6357859087cb06ec038806d183e03dc8388c3105ca03bc79340638fd206ec0368071183e03dc22f80d500c61f4437c83e51e8603c407180ef18b22edc61881711892102402482cd184a0afc18f43e580e201b460f82e505e230c49278c4483532f1c0d482018d5e42a20d4c0ad002e2f1c3ff854301ee0b140368c59099a14142308c4901a6080438287ed1e4e034c0368543015a03dc1628017178e3164266846118920fc46228505040206a45c3845f0392) (ReplayFast.packedGroup 6 0x2ad41a08a74a2cb0f348474e5f873a397c01091650d021f5c3d491f1254629828b2c59722ca0084357839d1cbe15ac9518f29154a2a34213867521514ace31a90008b7343f401042d98b724acc010832d066a19ac1ce86af0ad6400484783cf07a20b6445ec1f719b90b6695a8145240214ec45e82d8a56b0064091883aa56700841968d298d6615ac694908ea5630efc84752a3873a1abc2b592a52546480287ec56321f93c0e35b8f02a55f07dc5d952ad845e229a2dcc0210d5e15ac0bf908f1e5234a45b78021073a397c2b592a50d5e4a8c84792011e5234a40bf8a77156e2bac5a08239064e109c2dc4d29994634a45d9858c8e871d0c15d52ab8f121e4a954c6b31e254a9e3598f62a2471acc89152a5873a0f440c28390a5470f3c1c783030d5148361e7920d071d4a2627f80dea2cb08e469c501995d2406453a5149a2ca16da462c66d0b52231269cd2570b6d16e669c85b88cff0f348a4429b8e7a1daa010c29b00424a2214dc17f14de0a6c0bf8b63155e08e433f865b25094a869468e7e853705fc14d8b64a5371dcc36e52578f5a495a86bd29b0d01424633a90908cff19fc291852521ad4a7e14382b4a53b19ec94dce8f23650a6e010829b251305fc5af429b853605fc5b15149865a4524627429b82fe19bc14d8a6f155e4a2457148a7862e229c8d952998f5e1ea43b887c507ba49c432a5297816206d27e4c0a31f9139a61938e68a22f08cc88b529584720c4415a4d578296355a949c6eb0f12230a948c5970c1d4a3e11991c6a51b1d0c8d9528b845628da760c36b1d811d0e3a187ae91fb08bc47e51c79f2e471c8d95289864e4a1e11c92859a7246ca7f3cfe70cad4a0e93a83dca503166c33b863704ae176293fc4f10d4d49f60b08165035d13f627e80dea4f7114c32751cda39a0cea93cc1af0362015409152778bfa492a93ac6cb0edd49ce18b8bc6a4e318d41d38c92a4df0c541898a10a4db0c4c32a526b8a2a19b2932c31713c9497e56980590365494618b8654a4130c5432a4c9b862e388a3e1c4350b99008601086ad0f850a6e356839d065a0f3490488451e52324c64d829a8f8746440bf8b4c8f4b1e943e14f01877e3c02922c5130cd948e627484a8804305fc0104e3f8b3e38fa918c22b1459485e2f6830704dd46de10586bf0e6a3e7a725c213242d390e2cf85cc9c7f115c2f64ad3817606ca22dc3b9189d0f8600e803308750a6e296866c804300845a642158ce246da010c02102ff15d487e402196ca18b40108431232205fc9338eef013a0a6c22d85cf048a00941ce8215030a497c1e780df09fa12fc34e8333033e211472282250d622abc2488371064638fc2918e3d0d020c9c3eb87d90f6e2b4c1f08a4c9c7f38fc70e86511c85116e1ce86690b4a0e3c918869f2489008622d8b91155e116c0108b9116c9008622d8b9124ce0e748c6862d23221ac491c842f00420e9c72592510a7a494c58b8a630cea0c543645239a47208542e74dc7a4ca253249dc53d0a8224ea3dcc7b90cf9116e0c68b65031a2abc1ce91910d6218b48d7818d24ce116c2178dc71c96494429e8b38a4a31a043eb8f0f144a46ec5374e4b864e2b8a6e3d20924a204f41bb445b831a18b46e3818d24ce18b422d85c90ba21694122445b831a499c0c2839d232218b43028e7b048a497c1998211079e1a74725845b22dd363e31680b11b1d499e316801f016210dc77752658a7e2d2285fc313217d498618982b4a4bf3eac1228333071d49761938675069148e633485a5227500861ce8391072600841999238a4b70c441ee5259957e14f455352538a7a2b6a8d7c09d014603448d75251879a49446274021813e008491b525180e221cc927ce59071d48e691c9230a23f447c3ee4e5f813e00ac89d4dc781ae397c28584be8537371c06a829b246105fe019801f0b4605fa920c4e909d645aa91ec59b0c6e183a91cc0d5054548de1c883930142396291ac09f01420e4a918c39d1cb200d40c4913a9cb30ccc19a803495ab0bc472c4ad395aa478c5694f01872602847805227840606ba777ceef0989485e17b82a29e031ac41df8f010726483618186a4a4130cb41e6914906c947e634786a4a3cb0e3c64d866ca3b719ac1e6835ea387104425451bd8ce20ccc2d2866ca37708ac19d4e458c5a39128c8c6710c5a484a1f0c315073a1cfc3b68e7f05760a1c052838f036a0e9c0f083e0a31b0cb41e68390908b0cb41e6838e868308e442285290681461e1158f96a2e718d432a51718c5a173a8b5c6ad0d451d3674887d70cba1d32422c23922e621148b2c65b1a71458e02a80b69c5b38b43405161847208cc4f351598b5619b28aac239046627b28a4c873071d442e333910aa2770e541c883010545445e11c89e4a21709ac2fa51038cd20e3a880ce8f0cf543be0888f08a1b308ac51750d7a04e16e2863c32d07920e3a6e3cdc7054542fe11582b48d931b2433e50bb865a0e5a854d17123dd404e185901293bf08e411989de9b8f16946e3509b80be10fa848c3270e4a440283ec32d225e0ee41b4887306b941de00e8f88a0c70f44353438597220e14353505f83c243ba82ac239209316543398e90a05f0c9c33b865ea05317442e584372205409e8e38342a043144c29948eb822623aa80cc23910e321c4742467f8cfe1f5c3d48f0f0b72)))) (q (q (q (ReplayFast.packedGroup 6 0x1d363a6867ca68f40c40915345a5de14ea9a1c6a30aea13a425353418cd614d299fc54112291e7e2ad81810e061e7a99ec629024d0f061e083faa67712942a753398a2e14da99bc36703ea0fea3a2c0f3099e1d1206ac5970f5a1ed406a85b6a18b15d4862529180de48dc0828034a1a7434c2708532a4a30a7414880209e97073404f8f4aa48f07340c850ed8c620c8a811c19f03253f1e0328fc69bc73c54139483f8142027416a883e9a8f179484c4c3989b248aa46cc4cd2455235e05082ff01bd234e269840d088923460df8d46916f04141f248af839204d2452c5a10c3d1eee3dd876a912f03ac041487b8dae0202431c0e10072408a427c39d0721207e26d820926391eee3ad87588bab11947334349982e175c61c4027804e213a0d4c32b07520d2206ad291044a0a1c16b402781aa21ec00b88b70f7623640d485f911a208cc01388d70b2e46cc7fe87af0cea1d4c44b8f83248e2292013c0d50c82009a0d4c0d500e601c42ea85f081ab035446c88d3002e22dc43d927711a216541198c4d0f5e1d4c7c188a5248e3e5c44b40d591a6009c31a86730cfa1f7436580d524a222ba06ac02701ae035432788d30ce619f43ee87b30c6a1f5c78781a9103e17642ca88d10c4e19c4358887b10c647dc45248638ce24b647718862835301c403783c3248e0d94452887b0cca4b648368862804f06a40138de311a619cc33e87d50eaa312444b881f21da0d2419588a5266b0efc83d50ed804e0e9c83d4e3b9c660a648814e338c5643b26f1c017116e01c403985f30bf2234401385f51892164c44b86752669009e0388073004e17d42eac07300de3a32013c8af062e01cc038806f11a6009c40f87bb11b219cc33e87df0ee20f741d383650cd614da013c1a911a603541908071115e0c5c6f5863711ae01cc6f185d51c66035c01386790c02181433e8cad0b42189c3ee872d22be15d414084a7044a3682719c07300e238ec71985d71bd14cd67fe887aa57717ac95d41f18d6a07c2999c0b52181315e35b8c569b2f18c46cb48138736204a8f3c62923cd4cc623d917691431ab445053058c5e4c12997c6b31d813eee17a8fba97ff01a45ff4f4380ce3d0a823c2eb208d41460339050a4d309ec934531d8bae3e94024516988de00fc04050f58e461b5c03f800504bd357e0a78d5f08d23b6c0978011000645a2878c097111d38167028ee695d30c6c06f489fa1ea227c1f84ae18d5e4c72450d0f10d45227e57088a1113e423c80083092512075c9708ae8a65b3bcc960532b8c9a1a9288fd11f0cf94ca686486a8a64f017421d50f58ad62e3c0e886af0d460c24450889f21ea037a992c6a5060648341c9810b03253e2e7c5867ca64712642a7532185fa45ea98fc3c7078a037a98ec5670b1d4c6e16f82dd06360aa298cc05301214c5e30f8c8f0be93f5e7118dcb195e3f5c6fb5315a5ea0c7a989c09d01461312988cd3118bd4c3e96a8e0ea61b19ac1af4d6981ca35a2985c5d10b96168c21d5309874207e40da53078a9e15542b981d901bd494e9298af2a60b169412085ca844308841545303839a3c5a980c1b5036203fc8ad52ff831604640d952fd86623c5a76ad1a11daa00d297dc035031248da8e2c59b23894be614482b4a5c3158c87d4e1584564b826d9c2ad07b9337e04f80a10729329634881b4993b028c66f4c95992a385465282b11b81325664a82ad0566327264acc95055e36ca97bd2d524894ad60c592b4a5eb0bdc17e861ea5e70bdc15052f180be172268dc0451a354bbe0ea810502894bb60eb8f16a1bf00bc86f4cdf882200d2666c53d15fd2fae5f58cdf17a6053c6664d379eda00243c34beb98022fac0aa8d36980305240a58c00a5d70c0415452e98c160a32973cc3d1c4609f46fb52e5860a09c2971c4ed08b94b8692d91311f0548e61bd89009dab146c0c58ed52472155276ac54f0aa212a40c58ed49a33061c2a84c45988a346296fd2d50cd94b7601d8080a58b1ec43075243881e4892604d2c51812490c6d452db84560a0296cc22b1f054b5e1a88536a5ab0cbc96a502d80b240b2969c0db08b94b1696992c4a5ab0cc401a484b802e212a95dc30704e148ce0349232a44f4aec91352d384fe09e460b52d1987e389413e8dfaa59f145c198866ca59b06d40d981eb1e2d4b2e05a84c286c704f41b152c98a664b1e335835c9acb2cbc29e8b16988b35940a58c44a58b37749218c28a5870cdc20a52c180ba048a95fc1870aa940c60809030a57b036c10152bb83a606ba95cc66d020e14da95bc20d0e654ad628d8550a5470ea445d4c898746168431582990c3e4a8c0c68c890d420e4a951d2a3256a168431582990c3e1bec8f052a38c56168414c86230c3e13ac25380270b4218ac14c861f0c4613ac05183a30c92037c1e892a2a56b19c4836c62b1dc50eee1dd906ca54706141c951b18d6e07e48d851f18a4642a2546c021073a15ac8478cdd22be0f441e781f710722a32848c4af0d31397672e833aa03314dc84585329f930a1c24886109cbf2a1c11c8ac4956b07dc2c84a8d8d5e4a240f7c58903de1642306c5970c1916e62758fc885b30b6472f832d151a16e455a4a8d9cbe0cb419282d90b722a349438597149a19d4848851f21512a362cb8a8d0cea3a1485487d70a3e1c9255ad0191569397e2dc82d91cbe) (ReplayFast.packedGroup 6 0x11fc2438c75196a175c2048fa526fd4fb63ae8092a6ff3ae4639809905e601a42eb87db09b610241a28fbf18ca31bc842816718e2024c22f8487088e4dfc63c53eb803e3b123aec16718dd1d662eb840909b6113211ec20b055a08f47cf875d0eb14fa6164902ca26311dc4434dc7a4b644c48dd493b9276371a7b5c52b1e2933060a9815902b63302643c0e91ed5320e64182b1055a321a641cc83055e34f29f3d33f14fd4f96470811312cd0a3e1bd828ea7c7007c22e53e1837604ca9efc05502491e4e3c98789092d4f7602e8124a7b708cc51a53d9a33e466c16e53d786ee0d7a9eacf2720a24f4e0088444987f37346fd827b187d262e47a81131315341e68a8bd704fa341a9e8c10b03214f3e4f889df14294f36234846118954f2e0298ebaa79319ac2aa4f059d0a3c1474053c7813a0284347869105b94f1615882af19cd337e1cc8cdea58b0f0c84750698c5641a274dc6311d35488605180a124411cee97c8289258a1cea770c62f1dc14f0e7ab88d2a35f18b48d7843126254f061968cde975f028404f832d1dc92eb65d793c1175a0ab45d853c1855e0ac460353bf819e033441783d6a77b3d5c223537f8f0a4dfa611c0a1013e30161cc8392975f2ebc60282b3184540a63169028a77700cc01883368b9318b42e44d9fa3de42a43d7865b1b3d372616e82df1b923f6a9abc0310a3215549ab854ea77325fc6268958a20344048f753b78142028c82d53b585320e6c05c82dca76715d435153b181ee04c2107c209041e0cea9d7c20904f60982416c675105945864fb8ab9045e290a86cd16121b229e29d6c65d06754eae0c68f90a75307e42c653a7853244ba3cdc79b0e291dd63bd8774a74b12e486d480581ce201446953a381da45a29cfc1f30ada16329cdc6650d2a033c66f83d69f1719d47c551db8a82252283ec113131d17be2f785f508ae181a827c62b0b4e187a3dcc59b0c6e1ee27a3cf8725b53c2e1c68ca123c92456320861e903303fc1f2438387523a041ee82871e8d0c96192864112963c2c4938819128e24249478920864b413c3568f0b1032251c4848383064a1a94351907d122a0c4c8ed83bf06dd476e4848915045e24b48ed894b251b4a3497c51db8cde169c98b861f0a564d8a83ecf0b07060dbc827866f064a3b8a827cf0b06e60e0a06ac30b01a93c2e40c89471212476c4908909070641f44a58641189224cc1bb831719260e9c8278f0aa0fb20644a383830b2e46cc3d387af0f621d4c7c1892d079a41f442282870c1e18d46498c4906ed41f61c1839b073224544998377129b0c5494c4383864a20644a3939f129a19bc3568909124208cc34c8383129646cc3d78753251e249c4a38909124208cc7c1892d073641f448a8247064624cc18a8db69e170f349cd4383a73e2534356866f064a1a6440c89471212248411985a70c82187c6498287074e0e0c49683291e1535ae6b58556a5430a2495053a1845e46ca2a3c41d0a8e12aa9cfc9211032251c9cf874c864b20644a3893d0c622454314894b12424a1c49e86310c521a5c349868f064a0ca4193892d124e0084794918d108a483465091970545392672483dca73f08cc484504d803a41328edc233124135be119874c9033009c40c893d23b6167c31685c9206610dc21786711282144c5c8866d1da635ba9cec64118914e6e7c1892ca73318bc2e552918d5a314a8edc67112124e649cd893d273a4e648ed86b11d3223c28edc933273a17dc4a689091032167c2fc939912761a043ef87710fae3c3c490837707ba0e9c9d08e2306520c9c191892d124e365c627839b108a476c13582bd252210bc73d539d8bee2534484859f0bf24e6449d86810fbe1dc43eb8f0f0ce219b4192893d273a4e7c4998921274346ec1f18915067a0784088912d1ae54e7e7718915237624829cec67127370c4c18b89151dc624ca9ccc62d12794c3e9878034a64313c499053978afe1a9a6d7c4f109d2433a610c6410bdd304e6d78c21182536be6d7827d04f6370a6d7cdaf04fe37a26bbc1c1038a35da9cac06501d60b8c7fc53938d2e06c29c8c0330056009400e839d249d1de620584970ef210a29c7c05701754e3609e8176a717017408e53898c560a641c9838f0cd2042c1f28622a70f18b42e853858ace38da9c1c0a106063dea210c49d084135f604c80971af92e8626d8ba0a7030384041537f837a03c4379527fa4fe193a9bec30305514dee33b825703511b3e74083a90d9d4de66e68e2504f237ea9bbc6b1263e1a9a9bac4630812083426d931c93fb28ec4fe823913d92b0e115822f1585474e8e980dea6bf00f49af5215807a02026d8c305242934860528c951a42301c2358dbc9a430abc690846b1b6143d613e90f4a6e73c541385371805e047297ac5a10c4e4bd29b7c0fb03014bd697a8ff0a6db0e840d8536ba32e0a829b4c1d7071642ca9b3c4e924314d9610c85e304e14d8e8cb8ef8a6c30d1c099535f84fe01fa9aec03901014d6e06d8506a387137c8e1437f86560dfa9accfdb225e0dca9abc1d9032132d626884db19694b0e019803125853f8e0dd8fe302594d5607881e4a6a7167c2fb85caa6a3086417f826e9bc7378c13a810901b205129a7c47d1d754d3623384fa914b189c452534b80ce01a41a65349860e09d28a4c13d02f11d363a686592291)) (q (ReplayFast.packedGroup 6 0x31b2a1ec34526a231ac177809901b209bc1088c67043a007413a8635036e50f475d941f08be31d426d93d501e231e424385eca87b2ea476f8c7f09b6179463a540d98fe2ea40748c71036e0364032940d068a31449a8827518ce31ac2f285e318ea320426d94230daa2ecc90a540d98fe2ea40748c7101b22e2ca068c6704fe31b48328c8105ea50ec63a85e504e2467c6358f6b013231f426e8d8ca0cb036c06c85e321020c84327919f073e4192a1dc1b705ea136ca08d0511b1a02640068c6b089a174c8cf540d98fe2ea407480d90422487c8ca8c750ba6178c64084db111a450c6394fd19fa2318aa02c2bd063d1bb607d8097036e0364376522ba80a31aa7e5c5d31f953f4e17c919b04ea45046334f7d8996102c24b4f1b860e13bc32740ad860a058c63281bb1d4a3aec639801d081209c42e980ad02653b2e004812c82c731fca088c751efa32047e98c7b02c613642668c7d18f2121c75f41639d7231cca068c691efa320483c922b1d961e0c6308f1d1f7e058c1a28f1b2876319aa08c47f282150ee104825d04f23f4e6378cbd18d93e061bd8182801f071c033834700163d647a08f71001e0992005c00900163f4a75ec2650dfa3e025f7cc8101ba134426d84dd09ae31e463a8c7d18ee116422b8ebd0b4e2fbc5f04ebd88ae3ba42b18ebca8730b54156827f13c150de1ed87870e1a0d5c6438c60a86b06ec0de943398c20d6c638543184160bac13d825e9e3f3c7c041542f9e423ee2a16c147029e41360a28c60a01b07240e281bf18c2318c632900d209a2ea2a15c5e318fd4fae63c903788f631fa2f4c5e90cd91b0e30482a8847b0bcc81b942b18ea138411e942d0ba63a8c9f58c7e847b01b438f87231eba1b0c76d81331eda0d1c00180fb228e31c404f808f03ae454463380df18d60bec11e8c6ca85b48a40478c66a85740dc17985d709b650ac8c78759089a31dc6398407095a014c21d542b8f021e0c76d8f1d1eda003c12f503788be11f42418c7518e6102426d8759263a1e040079036a6c331840dd8d37090e31fa69bcea518e63aec047897718ce31d413c875918de31b43c090711db64d84638497780a2319c13c8c6d27da3184637809302de31940dd814718fe0824034805318e6007c4438c8105e634dc63c9071213e31c42e9834712ee099269bcc610376024c0a38c7b01e211b426884fb0f2a1e447a48d369d67132c04d80f108fe3ae40498ebb18e6007c4438c81226e31a403482f318de059c63d8c6108da06ec759513788fe179489b845ca85300640518c7718fe3aec2438c7908fe474c63a542780da037aa11c09905da3d628a0c27b18de0d5c6344415882a45029afc07117164d7c03f8c67006e084401f8035082a31ca9b2c1c7269b31bc1ab8c60a3a7502c8e942cd8ca20b328e9c0f1099631ec9a693c30f2941e617082e305ca0ba46358c6926ca3202826d40b18da03cc13f803d01061b443bd8f2d190213ac4698c769e5b1944636484984d2086c10c821105aa0e6c1c79079043208441cd82dd0c5618c410d8ee504d209ac019802f00e206d40c9884918f23cb42b991d2909308641cd821105ba18bc31882ab18d6174c1bc8207099a212464082ef2846117c230904d18e5212610c821105aa09ac4248c7ea84b0f9c63754239f3e36c439a542189a23202a0fc01d28333aeca07c47f18fd3fde2f28c7e9d97503463482e500d63ae463d8c73081231bc0b78ff71d96024c6338037090e082413c8c79099a03cc46c87e90efa1e0c6318f5d0d863c7412e8345068e31c411e83e9226a31aaa06cf7d19020c1c2f18271003a50327bec6351efa3184a0c8c6d281e507aa0cd40f1d7231cc26d8c7b24561e0c78e8f1b18ce508417c9418a84331a417985d704120994637834707e641bc638541f8126121ca0ec65118f13df60b18f7d18f2506e24380929efb32040e7885518da3df400c941501ba5066190941787e631baa0ac06d1fb23f6c6348cb518d5504e0768082a823024ca07c16f18dd50367658c6ea817119c63d540986ae31baa03c4db089541de83b8eba8a8f13a42a35405a6a2500e1a98c6ea80310342058c7518e64ffe23c93caa19b026486653fd8132026c6358c7709be45429fdcf4f18fd4fe613c827d18fe319c5d486511e9e31e29fbc5d709b63d5c7b88447002601229fac0f305e609f49f9c4691741470e25691c2a7e3152c77453ef8396070c63e854b18c54dfe630853118f920f641e8c6ea55f31940de8ecf18e13c8e63091671e4522de0db81e1037606e46308c63020a152c45b8f17073a06d2865c07718dd3e961ed8c709b633d5c225456983b636c40a2801b18f6119c2358c79175215a463f4db198de059c69fcba9176711ac63d407780ee319480b8165020a318c0e18bb318e121563288c8080ef06e40df81bd18c631f4638852d171601dc6d88c6880ef14c442a8c6b18ea4bbc0b38ba918f611ac0a38077059b1a84640407780ee347400390ca80ef136c2eb820d01320bcc037806917164c74223827d04f61df43c18f570f0a31b46338f1d0db61f6c1a280771eb23e940a38165111a02046328c73006e06e40df81bd18c631f4638809f020a14b47698d3f082a00d203bc0e900ee319416680f5202d3e969778c630372070c6328c7121124abc8584cb598fe4fb422f8eb918e6) (ReplayFast.packedGroup 6 0x51c04941f1825e2ea4243807b18d2223c63e84150b02025c0048c6303aa075c6308c7104360d1c0f8488f911e0774630488f83b2318c0ef8c7100f631a41a38fa103e31bf40f8441589b2105463a41f198e201ec634812f17523d3c6338209090e03644a8826504f2174c637809318da374419081f10c0916060978ba9090e01ec6348069036e3fe476d93ed0b023182387c167012516060978ba902c6319403d8c690436451c0eb8bff18e1086e0db8f6c825f086c63881d103b6075c6328c61228e160476d812e8b0331fc10d8c7103be31f44ab81db18c2075c8a381d118ca03a4387858118ea1054631809700f631a403481b70dae3ef4633888f1ff1105626e84d51902105463b488f80f631a406c82eb05ca3c822c0c21b18e2075c631809703a2319407481df18fa076c630914712ae01ec63481b701b213642c09233111e3b6c63682eb0dae31ac7de940518cd1c3e22f848118e600fc5da8580843731fc03d8c69036e03641788e7118c207540ee81cf18c631f4632809701d250fc10d8c6d1e8a1c3c38681e88e1f01ec6348069036e46243c38c7709ba13646408c7508f6105620b8886843750fc7388c61039e3194074807b18d206dc13e83db03d239c463081cf18ca03a40ea8c63012e077463e807b18d20bc403481b70e1e1c347ae8787082a1364640821b18e939c6a1f807b18d20d1c0db813300f631a41a382f1036e036437f87211e3a39c413e8f5118d93eee1ec83b49ce301ec6348347036e036473889511fbe03ac6338f2198d650146364bab9e42021a4abc1d103b631940a78c6086b350fc03d8c6900d206dc79d809718c607540eb8358910312b428344158186032403d8c69036e137463e81dd03be0d667918c70851f0d1c638421b8186032403d8c69036e036c2ac84d518ee105c79181d518c6462c440860918d6083414741f381de03ac09fcc6502c62ea2069c1b703b6075c9158c60815b07440ed81d718ca3f44630407b815a01ec5d4940912ad01eea1f80d3015a073c63280e903aa318c0ed8c7100f6036403f86d10db23dd43a4813f04de4d44103821118d6319c5d5828b1f8a31b209fd4090159034e05680d901a603345c5803d007e319c639821104de0d6409f8414815b01ec630821b190202b45d48fbb287e50f40f940ad9e6a02b463f444ba80631c2056c957068a086c6408c6101b241cc63a80ad0ba609c400e803308963aea839c0d9283e3fd62f282709f77318403d81b701b22ea4a1f81f301d231ec8c18edb0dae021c03f846b007a31fc63a921f18cd086e10d92389e6b31844eec163281a319210dc01d043641cc775421b84362ea463081e1029e05cc7fa421b84220864635821b00f631940e681d118c60e5c6388c6f06f632f4376cc6b18ce31b416a82ad13b907ce63281d118e2074c63e81cd18c603640f9826f24720d146408f3509ba0bd437f86ed0e4203ac7dd41f398ca074463881cd18c601ec10d821918d60e5c1bd890103e6282a915d1471ed941ce4ab8163171605d41a79073214e50ea839c16302ea051c6308957068a31949f086f90e0614e463a895706a603640ec914720e608648cf922f2472174c2d38c81015a17b2839c1d918c631c48398c6a92af058c03d80d904de4d4410d8c6b2456077c0ec8c7118c606b41cb837b12ad48ae06c826f003a3baca0f813b0a7101ee06c922b18c250ac03d944704de00743aec75d1dd5511e915934ca85748ac63080d9028e50fc5d48eeb003a5024137522ba85648ac5d4943f00f550ae06c826f003a50ac0a38eeb287e2ea2a15c0d904de00cc03d942b287744dc63f542b81b209d4a158c7501b209bc00e807b1d764d446358099043a09d40db8c8109b60bbc2f6845f02c631942438c7901e24f52915d22b0ba6058c6328c7f0bc617946408c75015a50360a88c7a815b136c75c8c73068a058c63280d9281a31e42438093015a31c4a1d80ef18de31b41b38320a81b136c20480f108c250ec2238c710f02075c0ef8edb228e22bc63e522b81b209c413a801d00660d147758ebb028e31fc225c16318ca3ae489b848718f631cc63a8c7927c23b7446c407b81b22ea403d919504ea319c13f914118da112c630407b98fe2ea403281b701b2174c2f185e5190231d426d807b18c2076c0ea81cf18e2318c63282f5012e03a444686eb18e63d74915826f26a2081c635828b05560c4c18f8c6ca457034c0668b8b04d645041ac813f082a319a03dcc7f0bc632042f28c7509b62ea403d8ba901b209bc1088c6704fe31b4225c321175231bc13f8c6d07e60f9ca068c6480f731d464085d3036e0d1409987010f0a112c226807b001a00447a182f505de48ac638523981b24196a158270889311246394ff5975206dc1088c67007a511c8328c7103a2076c0eb8c6518c2451c0748ff4a0cb2ea41089447043231ac10d83a720ca31940e68c63072e48e2832c21918d62ea4108944718ce00f4074807f0db21d245d59064a88f319c13f906598fe419463654458e021e1422546c598f603640a3943f1752058c6328eeb02a200746308c6f0d8a31a41ab826e8d8b31eca1f8ba902c631940a88c6103aa318c17886c518fd510e61c855f8abe51063cc87808d8b056c5d4814704b231cc049847f090e31d463c80f10d8950fe63d916702b6073c6324fbb9f76))) (q (q (ReplayFast.packedGroup 6 0x2d1a765c60118fd39c6197910b22b104b626884db09ae31e463a8c7701461f2a001c14f0376000c7d440c5838e053c096942f015a0314040412d838e019c0568001000e000c01e812d18ce1c047a4919b0f0a174c3e08c750bd632046e8c4d105ea3d620cecc710396067463e4d6780d231ac04c8c710da21b543c38d4f18fa31bc0cecc71038e31840e18c63020a06f4632800900ee05941f9908906a2080c0ce838f0ac63c5a0f1c6d10ef6117c23d848118ea31cc63d840903c60bf464084db0bae111a0f1d07118e21b5c38983211d6e0f64632815b037a078a6a0c2f72809225e13e88969a6f06fc63a84cd288631ea036cc7318ea1024266806b0146117c056800909d234dc6408d4118ca359c03694271fb23f6c17d8c6918d631c42eb81bd277a508a6b3c4f50911350627a8163091134de27484f500120bf4a13848891b31e146398d3711b231d269bc45f015a34dc63e84cf09f534de63f885508be078405684ef00e611fc2f09099175231cc0ad91690dae1b6c389879717fe028c9578ecf1f4a07a25ffc0ad18ee132c27d4bab89de002417e9427003250623f0cc69041231d402487270f0a1d649e58c7283bf058c63284870126051c0ed8c7d037e0024036942912ae320426e8ebb1d7231cc7a78c670ba62eac634820905e6077c63a897704be3fec39141df82c631940a381db18fa06fc3f093ed03bd1f863f080489757121c0498f8f20ee0d9c637495785fa3dea4a8c27927f6319a457c40909b6118c2e984470f0a1b6c01f888f18ca22bc634877f27f231b2457c03f0812136c23185d3088e1e1436d8f5700d622bc63680eb04fe020463391671e720d5c638935100ee508c63548af88c600fc4478f9918c9223e074815b01011dfe2e984430c6a058c5d48009171631a42f982f30efe09ec6378c6720e23adc8be83f305960af41638c7101ba31ac757820d0406142c0b2848118c231cc1a382650fc33d543ac477f8c6a31a42e98c6f1d6e45f417b82ab209e31ac3de93750c1631cc8e18c768d8b1b140e58c710e67509483746c588d202b426d806b05de02647fc87870de63b6c36887850d8a1ccc2eb8c69233630ec6338345007a020c7e98c6127a622ba399c09905de136c03580ad0efd1b1603580ad0de61e147e5441985f20c7c19084cd09d2096c63b8fcd0f061e8420c8c6b05de1606305863e88330be415584e918ee3f343be8f5d08321e1436d8469073e02b415e935104320b046338daf263600f41dc808318e2450417a8c61038e34ca20cd19f04e2081e6358207082b0bbc974425b8ba6096c63482f918760c8418f839f27b218bc300836918dd096e12d8ba90ba61334056806b0012175c64084f105fa193c350860918e20e247ed80df18d6027c106873318c50e26178806f18c2071c1a38c6f197a492463283d9029e0ed43b087631e923b2c7fc425b8012058c632942923a631dc2748fd9284e31a417e85d7190109568cf8c6883b731ec63f84e3025e31d40b18c6500da00247a78c6703b631b47ed8eb918d650a463980df1fb241ac204846305fa31a46388c81037a207c65a81df9a6e31820edcea51e9e138c0978c7500da0024639840908c6077c63b80a301be31bc83c816318ca03bc1858c670e1e31840dd823d09b63204183830318d231ac16a827903b508f6828844483bf04bc63a8c7308c641e40b18c6501de026c2698c6f0e1e31840dd93d483b70ab44f0412f825e31fc0dbc01f0f9d04be971812f027f3fdc634413b80120b84a13412f89da14c4630852b25c6174c0048b8b027631e409780ad18fe178476c8c8105e643c40078c63071231c2097c13b18f21344097413b8a62034c097cc81110e31fa069c16318ca31840dd9361047900260698ba90012117c0978c7918f64f2c2368c7281a700240978c79018b11cc63d407ba2d231ca004cc7b00f631a40978c790012133c63e81df18e20774630834703a631940ec9147015a054412a8fe2801304bc63c80ad01a631940048c7103b6075c0ef8c61228e31f4a068d66801304bc63c80ad001203140698c6500f631a403481b705e23fe4389813b18c2095409f81e884ab03641ec83db064231b209fc1dd0d8a31f209dc07b18d204bc63c80ad05e2003a062c12f18f202b403d8c69012e031463181d503ae31840078c7081a704bc63c80ad00f631a40db8163039e07340e88ba918c2318c8a38c71012e0bc41a3943f1e8502b607680f1027d00262e980d318ea00245d4940f02c631940698c75025e01ec63480db08ba448400f840f083231dc26080910136051c09d8c6117fe31c40eb81df0aae2cd2004c00900f631a4178825b04aa31c44ab8bab015900262e980d318ea036c004835998e6426463f4009a87e04bc63c807b18d201a40db803f22d20d643688257046a1e1c04b800918c604b40ea8c60851f118483340d3825e31e426680d318c207546318097036e01ec6348069039e319407881db18e20bc47fc879903ba07c66a08c7c81a731ec0978c79099a01ec63480d318ca058c0e681d11752318c63880ed0fc1034e0978c7908ce133407880d30e021e5c27d412f825e31fa069c15100f631a49f080d3051d04be0978ba902c6319403d8c691716105463682e501de07c220ac48701b6036418f83210a16401c9ad41f1825e2ea424381f10437) (ReplayFast.packedGroup 6 0x1ee2b08ba9026a3b6c36b86ff1e3a117c063855700f631b406181828ac304d4380879702c611f423c8c6518f231ec46c8c6d03062eaca10407b80ee31fc23d847722ce01ec63c444b8896020a2abc27d112e112e002825c826b01dc6308135037631940b18ba9063b01dc63080f522ce04c209ac07718c203d409a418380ee318403380c701ea00c40c182f905f60bdc6348c7118d6071c04c8fc11eb202b463c903708ba174c90386fd173d060e01180290012037a075c12d190217ac1384079868a09ca03bc07700f232041838c69060631ac106801b05fa31b418e8c7f020a318c1848c7106f6041c1cb80eb021203d40178b8b0dda060c384873905160aac82c431d84fa1d745d4407981d601dc0828c63012e042408380c717160c7463682f705f231ac634844b00f232d45d48c7f0aae3b5c63a455798d201a426d86eb015a03a463c8c650efe31ea03cc44b0e3e01dc18e8c6d05f231a4034810518c60bec63882f718d60dec1068107072e03ac04b80c71ef61bac2ab8c750bae012465a8c6f175203a403c8c6502ca24ba2abc077063a31b408282fb020e18d477686aa889704146318077063a31b417d8c7105ee31ac1bd80eb01ea1c0c0c1431d863a31a46378107021200bc1ab85db04e50c769fc81f301d601dc06e810518c6025c018831d18fa13742258ba90aae31d42b085d30ad3503c22e45618aae31d40f986b918ce503c047455783e6175c35c8c670ca24fec63c444b81d601a40828c63012e031c7ac8f570de23c742258c750bae48fc024444b81d604146318097018e01dc06e8109020e00c45c583590717117c76c8c7e86b31ba47e385d3007e0d6218ecf7b04a207cc03b80dd0212041c0188b8b063a2ea43288c7f18f23d3c2438c671db21f8218ec0eb00d204146318097018e3d642988c7517664fda075c07701ba041463180c7004600a406081c50372070c63e8c6518e23b3c0b18ce1060a32045d48c6d18d209f42988c7517662e8203bc0290046002406f838b18e2112c6348069020a318c04b8107018e00a426480eb00ee155c2b08c75063a320480e84f109d617cc63c431da7f231b4637908307ce3b9418e45618aae112c63480eb00ee31ac10684c9071631c4034810518c6025c06380f509da139c2778c7d18ee32040e2860b0de640143c783790fca50045d4827d18de420c6364557889631a4075807718d6041463181090ac231d427684e709de31f42ab8c771902071430586c3145515862b08c79089631a4075807718d61324034810518c6025c0638569190213c427585f398fa31dc0e2940b1fd915a610684c9020a318c06380490bae1c9c8668785038a34bc63e840d09d231da2b0c0eb00ee31ac264838b18e2112c634810518c6031c01484e1203a138c63a8c8118fa175c0e290cc81d70e2c638844b18d2041408480ad1a3a31e464084e109c6137c63a85570bae15842b48ba901d603a46368c6518f611ac3bf8b3d027214048584569815a31e42708c8102c631940778c6d0ad2077c2f9456998d202b463c84e118ea175c5144561a7f21ccc6364077871631c42b08c6f06aa01da2b0c4c9071631c42258c6900d204146318097018e3fe43788f590de63cdc78e8f570f1e1584640856909ce137c63a8c790bae34bc009804927f231b4a1283209a5f1324a0584468ad304146318097018e13242258c6900d23fe479b86f30f1e15846408f591eae0e2c63880f5003600bc63b86c305520de46978c7d09da138c63a8c790bae10347e684471752117c2b4813701211b0e63b84c9012e031c03486f30f1e182426484948ac3132407a802f09de13c42758c7518fa31dc697840d0d850e2e2258c6900d204146318097020e031c07a802f074e070c2b08d1d1f523cdc1c584c909de13c427586f318ea31f463b878f1a5e10341bd8fa1092d0e2e2b08109020e2e2c1c580310ac234740828c630386112c634810702123d547d48f37074e03d40178fa50e163e046354fa580d22e2c304866d0c324adc6354f5597163e9463e84d518ee3d543364fa5971614c463a8fa509a631da7d4c561020a318c0e18097018e112c63480691a3a3fe401480230012132406f4fa58c9e185c3364d1d804600a400480ad01be139463c4561889631a401180290012320468e80ad01be31e427084e309be31d463e856118ed3e86304870b18d515868c794410ac13476640810518c6070c2258c6900d2025c0638f7b1ff23d643cc8f5702723e8463a87591a3a31cc22f93191a7d3e862988f998ac231f27bdc107020a137426d8c7d1dda31d2385c2a9245a0a8a225d40908951b0e24b83790d85176e5c5866d0bbe31fa225c02f04dd031e06382e1005e09bc06385db19020bd422545db818e0b8401790648717176c63f40c7801200a417080c70046037a063cc6905e632042788c7d05d631ac1788c710192031c17080f5005e191c15483790716318c697870b0f4615727aac4eb0c2e462a7a8c1cb00ee0d54638483d839207140e58c6118c631c47a8814710793d4626780ad22d23d1636d8f218f2e1f9a5ffc065099e02b43c387910fcd08765c5821d18f6320410c8c6b00660074790845d1a8e117c6398793229e144c78a479389a231dc5ff860b08161e4a790cc8118d6139c2298c770c4a182c7908f439d762ea2790c4732002)) (q (ReplayFast.packedGroup 6 0xd3e1a78c7300a61214637816701210d3e2048461099a02b4637816318ca00040b38f7918e211141ed87810e26079a18ec19118c508760dd823c843313342309040829f31d463482e500d602b42648651190213ac2788c7718fa026c206940b1e62000400481bf0392319463081631752234c3c187851e3a1b6c043844b028e0c72096c30b190213ac63b84f118fa502c206809b00d602b426482110432319c63582e31e624034062c1c9039650ca01bc03709de31fc10e8ff4806f00248fd400398de000c63682ed0132053c074834506ae03146308c791b1a0be400484c9025a3f6403b8c8080070bb41438099029e50d4074807100ca0004185800304fe31bc63f8c6706ae50dc1088c6109920d3c01b8081089231cc02f8556806f13240388001006e00fc6398557993a351c63b84d318e90d3e1ed834e889311c463d434f8dae1c4c6434003829e50d41a28c6d03e60004a018c7107b611246378357069e31849af8003233911266388c6b013e318c85d837b108d053e0a7934c818b0d141ab835318c20314638438b84fa0b940f9800100121b547b880870aae051c8b3831d868a0512166cc61038e3c8a075c4db18f60ba40f9846b01d631ac04c82cd18d24fe45d042cd98f611ac79c8bfd18e20d5c6309167038e4f52075c2e903e603ac8cf93f918d109be235847118ea31cc270909881a7034c634425f8b42173a0f1c03d05d207cc5d0808318d21b440388f7503c5095663581bd2845078e00482e922722e8463588d718d103ae2358ba104a9005e2728c7f0012078c63d8c7f18de03ac636826f059a2ea41728069002e31940f984e50012056c12f80870dae1c4c224848118e600fc1c5831d18e2204406f8561013e06e4631456189ca002406f93fd00ee3cea18ec15b06390e2e0f9838a889307cc2728009109a212c06f838b861231c418ec1bd1fdd0b3676284870126007c3878147110e076c29c426f89ca00240c18c6904fa25445d4401789ca00240b18ba9002e09f40f1cc6903070c1c2f191fa802f31ec0f984e5002e09bc63586d11eea078c6348307030509be0b18ba909ca00045c5825f010e020c8b38037007e00f480b8c7318ce0d4424085c720b9097e238846b18e631d42f0909883c700040048f330e3a3f7c2e98345202e31841a38c7106120fa43278609208d005e0b18ba909ca0024050830327061bbc039801718ea459c0438feb11a631dc5d3861b0ba6470c2244183801201c42f188d7232a193c6358c670c1244e209ac40f226103ae63f84e517160bf407581350a0e04fe637832107ea18c418f41358bc631a40ef8ba908be120463d8c73007e31bc65e8c6501d2078c44740eb85fa2e2c864832120da0c7a063c34506b60c847dd8c708057505c632400b8c6a0024182800b18d6031c63a85e504e200ac10e87cb18f1002e26b919f0ef6174c2f2800b18e9031e3b987e280ef00040158019005a028c63b8c7f09a631d42f0847b2449008e30d937c800301dc000933880171034226400181d62ea400085d300160d1403b8c61018e00c40118029171604fc634834718e231bc09a80c1039206ec0e0812b18fa319463184ed07d2042c086913519c231ac636820d04fa097c79986d10716021a09ac07718c2002c09f8c6918de0d1c63880eb175204d400085d3068a019c06380310036008c01480091716060c1378c6d0f960f9c63c83d7015a3964166827b18fe319c2ee85e10cda32040868c63012e1bc43d0863f0c120c8c1cd8b84859b00c40148023003601dc630800b068e31c406380010ba604d40758ba903060d140048c6f04de31b41f383d71cb21f2c63c80ad219a31ac89a8e0884df031c0f981350002174c0758ba904fa4334635807718c2002c1a38c71030631fc00085dd00160d14018801b004600a401780091716145c71583d726c641b4154418385f60c046368c6b03e609f4866413f9fee0002075c00108ae03ac03b812f0a2e14d209ac13f026a31c209fc00100160d1403b8c61005e0d1c63485eb26a22fbc13741358992000401180290012037c8a8830917dd03ae03b8f3480f731c48a88c6a800300c403d845d27d601ec03b8c61004600a40758c7d000206ec0e38c6518e233841668c6c800300c403b81351752459c0568c6101ea3db40008edb09a21b5c640916918e644c463f4135806201ec2b440eb8a2e01dc2ac8534800300c403d845d08be01dc63080c701ea03ac7b68f271db6000443d40eb80ee459a03dc07718c2031c07a84c909da139c2708c7d18ee31e40e4809b015a3c9c63089dd22ce2ea2005c07718c2031c07a800b099213b427384e118fa31dc63c81c9013602b47a0400b803601ec7a1800b18da07cc018807b08ba174c03b80c722ce0c7476d90f5027d002e0058c79006201ec22e8023005200240c187cb12ae3f6c5f7400b806201ec22e85d300ee318406380ad001631f463d8561175204d418e916708e631b437f8edb01d63c7436b8c6901020014132456182c604bc0a88c64826b31ec03b80c7063a1bfc76d91671e3a11cc36b85db0aae31a2005c0ad006201ec22e85d30a2e01dc63080c701ea2e2c0e484cf1e82025c0058c6318d2042c2f4407b80ee04d476d86d70ac22ea403d8c6901d631b481b8c7922ce176e0f9916918e6351c63f40eb805e00240c182f901d5) (q (ReplayFast.packedGroup 6 0x245c5827b0e660c8c6338c6f18e20b2c1638eaf0a16080c240816518f631cc6308409068e071c2268edd2305035e63a8025002e320426d81db081a00ac223877d1eba0c8419182f7055631ac1068414818f136c98e881f041a319c6a08c6a805701b469f4025800631d40ed800918f2009463b80d718d602847ed8fd918d200ac0378c6100da2ea409d8d3305e2031a09dc1bb038e04ea06bcc7503b601b45d48c79004a31dc7e687831e3a02b4103818318d20bac5cf80d71a660d148658c60830731d40ed806d175231e40128c771f9a1df43c4800318fe00240c187e31901081e0128c7718ea31e4103823f9f1e31a2103c28703b601b45d48fcd0efa3d74056820d05d634cc37d8c6f1902067420a82fb1f69009663a8c79099a01b45d48469015a000c0ed8065004a00ac635832118de0bec638819d1b62508a015c00924923f6a012c0030012028c7ec8c6918ea133405681db00da2ea4032802b19020bf406f802500de318406b8c6b0c360aa41df838918e1035e266806d175202b4032828718de0f9c638819d068e508c7b88b9e805713340368ba908d202b40ed806500020024179802b04f6319c63783f307ce319463881bd1a8231ac6b394231eae3dc422387db000e0d14a168080818f5094638402b80da2ea405693f2800731d406e802b063e132406e806d1752019400080090556031c34b832105820b2c6358c670132082c13d8c6918de3adc1f38c65036a31c407481bd00060bb43788c3b1f121ce4424828b0639031e06e832100932e2c06b402b83b631d40368ba9171600ac63c804921021bec2758c771f9a1e1436d81df007a319c16580d68093132463a806d1752076c0158c79015a11a435d884101ba2e2c640804918d2031c63b84e918fa1b14635921d0642035e1fa8c6e818f132463a81db00da2ea40158c7908d202b442086bb190201246348c7f09221064279402b83b6132406e80d701a231fc0368ba90012005c1908ff109be320418f8c7d18ee0e7c015803f007a31cc63384810b8e0b2c093860680570aac190802b18d2031c6338d4118d6182c3de40c7a4521ff411f402b881a0c840368ba9089a1df43c08f5d1db61d8c1038345018a031c6308fb90055081e7c49351040d031e06280c706b60bd4638423f881a0aac9148209103e1c7c11f845f1eba16cc30384151d6a0b0463541df88d2504a09dc13b18e1076e0ed8c690ba631fc0ef86fb1902175c63a825b22420d3c63c93311d4e4304191434f83be35c463f81df0df632040ed8c690bae31d42e9825b224231dc0368ba918d60d3c639909907b70374190434f8c16135c01f846f0ef216cc301425b88be076c6348c7f03be1bec64082f3001201cc23d847718f231cc12d8fdb069e31ac63e809907b50d3e00480731fb631ac0368ba9007e31e405681db18d213441a780a301be14c417d91671ace02021a7c79318f1096e27684e718fa31dc04d83da83bf076c63485d318fe01b45d481df21020c7c64080dd05c20bec17b85d718ea4264639803f04b6324c302425b98fe01b45d4845f08f631e463d80ad09a2359c10ec88f0055077e0ed8c6918fe01b45d4806500120c6c10e8c79015a077c12d8c7500e611dc639803f069e31ac04c82eb041a0f6c63e84ed01be027c0518c6318ee14c4265840b0fd231821edc47718e601b45d4883d17fd0d3e039800908a63f6a12dc1df03b631a418d821d18f2174c63f825b18fa0f6c1a78eca87b731e4266845f015a0aac63f806d175216cc11e8c670b8e0af46398c6b08120264a128c710a86353a0efc1db18d20c6c10e8c790ba631fc30281df18ea096c1a7d4251d5108f613d8209007a504c11f871b0db1077e63f85d30c0a00240ef84ed047a13bc640423d8c6a45aa0efc07303be037a10ec5d318fe002400b8c810bae31d427087cb08f6077e016845c83b7174c17c919b233e30ec190831f073e0b7431786871d9506de9d7803d1e3d058e0a3814482770fac632412f80a63baa036c06d18fd034e6368d4118cd01e618f82ab082901b60978c8100da31d423f81b7110d01b60368c6d20f201e463c80ad02c631941a78c6118f6003626681bb02a2119c069800d27a904be0368c6d00f25072069c15108ce0872036c16318ca50a4069806d1901034e03c8c7902c631940048bab089631d48e98c7680db3ae4639816318ca50a403c8c7900da3aec10d801f18f611b40698c75025e44dc2c5855e81a701e463c8c7b08da1344056816318ca0d3c63081bb0886474c204823d01a614e2036ceb918e601e463c816318ca11fc63a8d3723a631f40368c7681a731dc274813a80f30d3c243821b03b601e463681df0a7101e603c801719020d3c243821b1d76007c89b80d280f341e40f980171902121c1a78c6102c6319410d81db18fa13740dd8c751d8a0074029905118e61d642048c69089a174c03c9410869f0d3c63c848727d9077e270848703be4f8c3e7434f82c631941a781bf18fa14c463a91d3116e31da1a7c16318ca00241a78c6d28520f6c2258557190231f4274941487b7058c6328c7723a60f6c63a45578ab23ae4639816309ea155c23f87cf082e31ec2c5913708da157e50e897718d1155e2678eb918e631d423084090abe1112225c4eb05fa509a1edcc7702c63acc632434f869e31d4637847f0e1d) (ReplayFast.packedGroup 6 0x174c0c1871d18e63ccc01f86d10892225a012c00718ea009463c804900de320426b8c77006f40dc8904025804a31f4001800b18d20b940f9806d175209f401b82cd18e2001c63a807309a2132c6408c7701463b3a037c009000e31d403980491902135c63b8f4d0992000c0058c6905ca07cc0368ba904fa00dc1668c7122a22fba024c02518fa000c0058c6905ca07cc0368ba904fa00dc1668c71000e31d403980771d9d00de0038c750a6231f4012c4cf09ba009463c402b868a0004004814702564132003c06d17522ecc0038c790006002c63482e500da2ea413e81f31742009600b8c80800f110c001800b18d20b940368ba904fa07cc00493f5029e11a42668c81000e31ac050830301be01bc630802b0fd60092015c1c7009231c2003c00b18d201b45d4800304fa4fd46408443029e001c6388309005601246309097013e318c0e280368093072401bc6a118f900ae0058c69013213340368ba908d2000c172827d03e60096032904a800f002c634820d013213340368ba908d2000c172827d03e6019482584cd00da2ea42348003001631a4172827d004a09743938f330da2225c00390a4804b071c630800303e60d14865400b8006002c1838c81283a002c1828c7105fe31ac1838c8105c2000c0f9806d1752009422f802b18ce00dc63f8c6f08f6120463a8c7b18e622bc075403788be0c1c64081f300da2ea463f847b090231d463984db081200fc406808280570264032803d04fe0ab410580830da21b647ba874922723e7c18c83ad0c721e1a012cc7f1716009463a85e5213e106c9358c0318dd009600582ff18d602641828c71060e3204170800303e601b45d4806509b600940158c77238610442568e9f0c12229421e93ef00be1bc46338739227100ae00582ff18d60c1c640860b004a0374001806d1752012401b8c670056078a024c06d175209fc63380378422450a012c06d175231cc232802500160bfc6358003061600dc5fe943918cd00de0368ba918e6119401f802500160c1c64084db05fe31ac04c830518e20b84001803704fe319c0758c6e806f07cc0368ba926ca3f1a012c00b060e320426d82ff01ba000c0f9806d1752174c2ef8269006e31dc0c18c73007e1024232802521a900de6408c6b061601b45d484910c1618940128a1f08ca31cc8a18c6705aa0ab44f5402580da2ea413f8c6718de450c63988af18f5002e038800303e601b45d480650012009463c8f4d18ee026c01b8c750016134c206827f002e319c6378c81232a3ce4628835705d2174c6388c61038e22a201bc02518f201c400484e101be00b463f85e508f6427a005c02518f201c4001806d175200240058c7d09c6235c06f8c6b002e3204305803708be078c63391952442216201bc06d17522ecc426400b80da2ea45d984d30136009463c800303e601b45d48c7f002e3204174800b0d823f1c2e9803d232a319a005c06d1752000400480c5039607246388c61001605143688147010d009663f8003004a178c42a4025806e31d4001830b00123cb4138812d23f5000e6368c7f0006009463c804918d20be401bc5e5006d01260128c7918da000c039800900f2012426884cb190231dc17e80a301bd01260638079009231ac175809900da2ea4637802518f202b4636800300e6076c03280091eb23dc45cf834501a6320417e86fb01be208c1f38c2281a731b40ed804918d60bac0128c79015a01b45d48065018e02647ac8f71173e1bcc3d18079000601cc00480d318ee028c06f82fb18e20d1c630853103e1034e63681db009231ac175802518f202b40368ba900ca031c04c86f30ece1602063c04918de009463c80ad18da41c40ce4079809231ac10682eb00da2ea4637802518f202b4636800300ca037426484ed09ce13bc63e8c77190201e47a881c918c101e604c86f10e7201e2024c06d1752012413d80d28093009463c80ad18da000c03981db001231bc0638fdb0092132427684e709de319c63e8c771902082404d922905e63c7409f82a4818f31bc0128c79015a31b4001807303b631fc0368ba900ca0024635809905d61c747b88f1d0276031c06f84c909da1bc463e813f9ea2484463040c798d6028c42b80c718ed04ee6358099015a01b45d4806505fa0bec6408c71033a3742063c5dd0bc21894640860b10b101266a08c6c804b31b40048c7f000613840248c69004a01cc7ed8c6b041a11ec285801719024cc40ed8321064643b417d82ab18e2031c38f87231eba1e6420a828b18ee318c8908c81209e4fc47cc40c7864601b45d49431173e319c1a282c718de39941b8404985f217948fd402598fe000c2708017190200240398fdb18d60bbc99881db009212bc25b8c7718e6135c305840b092e1e343d0863e8007076c63f8b8b18ea000c01280171902031c09d8507040e04fc26d806d17520bdc6358049095e12dc63b8c730c16119424b8fdd088d081e206840918ee060c639413b890231cc204806d17521204639803f18f6117c26d84470f0a1b6c10e40d78a0e401c28540c7847e31fc012800318ea01b45d480d718ee060c639846518ea31fc001802501ae31dc0c18c730812005c64084db03b601b45d48065088e031c7ab873302760c846388c6505ee03a412a41838902220209dcc75004a005c64084db18fe000c0ed806d1752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35a2269c4d311391c3e35b93a8851f133414745eb8bd63c6a066c0cd27351c162d38c208dfb03849ae46f380724e02378c6b31b890c1e3578306832f07540cb46ef879e4c92230c4610e091bb61ce92fa8dd70e7c98d40638ce6018a374c14d18011b661cc8f008d8b15ec83146c3873248da360c05b0ed11aee07181e48d730abc3df463f83ae454230dc3030c36439a2aec55d0f3a1c32312c6b30b1112fe3168503086212fa182c30504e915a62b48abc8be70e9c31a86aa8bdb0c2c27a86568bd3008431892128a9319ac71b85491965177e35886a7201214cc1e2927a85d31ac417445db84264df2179c2f304c90b061d082c084d7328429b422384d6088a2b4c56b0ad116168b6867c8ad31abc2b48aa1275226322b4d11b1e7a15a47f345818c6243e2005c4e5001515de847800b200115a618b89fa8ac30f4c352455f8a0e16222acc2391b45155e316849d085e13122a1c35d028913ce250868f0c461884333869b0a9d13a62bd855303ae1aaa273c4e701be15ec9bb44e78af2191c72a44afa60e128c06f84ad8aee346224bc641219e18943158c8e892b02647bb42cd859a320c6424453a776429a226d02722550d86119902718990d7e1af8361060a4dca174c2e90d4d112e314921288930ee4196910e888f0efc1748e3684bf189c12f443d86561c9220dc5751ab910662ba85132211105611c87a91e1e10369d685b687ff00dc33391108717152c2614389899a357a1adc1bb03c90d660ab9354869f0ca472e431d8b4200dc316825f23ce015c2c243198bc64d22183c56f05ff192c35142e98d620ffc1fe93210d490b360528c831a760acc6a642cb860a41d2163c6b723ed0b061b391aa854b410c353426f82c23ebc9cb814484d3137c253426389aa124a12ec1b100aa06ba12dc05b00ae06ca12ac289247908fe307875f06f908763158eb4842b03fc0c9421180aa02e2103c0dd05fa0bdc5f041f38c460b74275921a83e318a460741e380660a841538303106d076e0ed81e317f209ec6c441e384fe09e45fb41db9b0a2fd413e8d8283970144048419d8e8616da0c1d0ff0b99058e315829907360b720a7cab113ea29046218ab2827f3e4489783b9020a467c1b2412d8cfa0c5c7ce412b8b3e17e43e140c5823a2abc09f811d018a19d45718c49144a19cc5b0812b0d5619e41bb814f06be14b410a812c829f0474062867515c63124590813f0256289418b86ab0afe1a94348832d066201e458189c3244e044470281e124f104fe08e80c50cea2b8c6248b210ce62d840958a25062e1aac2bf86a50d22196c32c813f0d021f5c3ef87a91e1e1dc40a78aaf189a0cf41f18b5f0222078410a8079035e270a0a7c11d018a19d4571867316c204ac355857f0afa231c01386670a5617d413680de827f19d408e8ae3027a0314512867316c214f459c84571d1a17b42fc8aaf025b35bc5af412b823a289408e8aaf023a031433a8ae318922c841e68b03074e0c5c1ee876b0eda3c3c3ec8ee70a4a1a0208ec0c5200103ae1d181ae818f1a449cf40c58c6a0314063812b167203ac09686b1164204743ee853d0d0103ae33a8ae307862c84075867515c60f0c59083a702774a0c32a412d818a1934063864b272e04b2095c0c5018e231c013864b0c9a04ac2bf80de825b231c01380de8257031406384570cea2b8c31a91ed164239844a0811d0fba1504340411d8d961954075c3171449031e325864d0cea031c84780eb1126224456683c701bd03ae847856b0d5e47b41ea88ad115603ac8fe89a681d722ac45692891635034e91d838e818f18d410084f50ca61f343b8908f20be3372062c0c50ce619d44668ae716c21abc2b5908f23da0e9c1848b250c9e13940638b3d0a7a163c0f09202818f423c1ea856b0d5e4802062c6730cea19043248647119a2b9c5b088cb211e0f5406f40ad8062007c08e4083814613a48bd4005800a329c64b82ad193d01ee28184c680f30cb497e407785d21d1a039c5a70b4217fa038d2050a260bf43278575221101be31785ce80db18d445240498c560a6431140378942421a015c6290c620082012c6312595005e31b859b0e75003e26781cb0f0d002e184917e801303fc811400787421002002c0051c2e0ac46e1400585660abc6da4003857e45e2000c00118f200940058c69000607cc0368ba918f611cc1c587ec8003005c0038c7509c201cc0368ba90006002c634827d03e60024000804922a231ac00285d31d4e31cc01f800f0f161b547b8807f00563f7a007c037000e31d427080050ba61174203800f18ee32040048073000201248a88c6b0c16009424b4005801e31dc640800718ea13840048073000201248a88c6b0c16002c6348025000601b45d4827d0e3a1c7c3c484948003003c63b809b000e31d4270802500e6000c0058c6905ca01b45d4827d03e6002400290cd000201ea002c003001631a417281f3001e31dc04d806d175200940038c7509c209f41ac8c7f0ba609bc63d4001804a000c0058c6905ca01b45d4827d03e601940008009054a098c0028345068e3cec0b18c60809331c40e381cb26fd00de003903718e9003e0038c75006e174c005800718ea000c0248c71004a31a417281f3001e318429886aa8093001c63a84e100e601b45d48003001631a413e800922a231ac63f847b2242) (ReplayFast.packedGroup 6 0x106c9294c518aea47b2613c027060e4dda5ffcb4316772e9c0314b1b971e0f4c1ea9289240a47f22b2c0270ace228475483c726ee4a24920856518ae42ca57fc063174e2bfa50dc1fb16350c06295936a85530aa49be83010d491eb62d393168a3b0e8499e40638a3a018c8928bff166a2bf459d8aa514c224e4194811304720cfc3a887ad0e8244ac59e8a1b1c5e31349308b3f0b260a1c610c6291229303e5538a1d251e2d1a600c74124c12ffe28e8063166a2fde3188eb48a3b018c59a8afd17ee2cec58a8aa514c20ca411c83150a3a4a8c56c451d967208e4997893902264a1c226851d167d2fe6314876697ef19bc3568e9b136108fe19592b3047d0356800863501a9018e0318afd16762d0459f80c5154a0ca4854852923452fce31880b505b9035636580d50ca9018e59d8afd1682018c28ecb3d0c822fca031c51d00c52fce8008b388a3b147c28e85b51d1e47d2031caa50652018a5f7c1071ef12fb62b58bdd804e1abc89e8307171e18d41848e5723f92f6e3af90008d3b0e6c34e41398532440c02440bf817e476402b825e821f0cd409c810e97af0c5c94c4bd58f8a48225dbc4a1006e4da42a94bb3804e1ff499d80348c2f159c333854f0c2e2e824dac981047226d25d5c66d1753009c80a4ba7804e159c8e5875f1743159c89e4b8b879e19243524b8797ce2e1693a920880db0a1c0364b1ba1f64bbc8f54ae78c821a8a569c5751d512af625086292212154c74c851b03212ace1e187fe956318ac34c4aa19a320a9250fc5750a690df635386a3074e18d41be865d0c1d0ac62d386410c3e1a3c351428ba60606d20e6c1cd033207f2021c0430562082c0538f93051527ee2ca91f50fae1ea421e851f0b6927b619381112345277635b83a11eb526360898bd4804f348c013497788820c7a4a8c6b10d31250667b8bc504f6339a497cd571a2523e65ee827917b523660ac8153198d235e31b9208919b0e7462e48cb875236cc74048c78ce618dc2c2478d864e1e3245bc327239922be1d180b5115718c416f48a9874618bc732489d8d5e1a9244bd0530df922461198595253216da440c5a70c8217d243dc1f10cce4422431c27f183d21660898ee68d3b18ac14c910d0726199433486990d3a38ca42bc66d071a4daa223c399077e48d4223484ba63e0ba22eac84b18b6175473748558c3a188c181936a90972e1c9e68c549093467c6274847821a2b4a3d2d2810f4a19521a6cff3069921060278eba8fd743648b04775813e364a1ebce5507ad10a620482190eea10a2099c7eb0265152e07f80d38a9601e603c80d31e2d20f6a228f6c90673b7439d460b8c163df240fc5371d1a19ac935930e90231abc995480d8cda1ff628d8519006901ee318807a8fdb27b418a8a188fd7136ca2247b99f660c823afc6af0ebd16be33987b8872f01242758e32851b0834175828c831f18ac2d782970c3d034e0698396821f063c28d810e8fd3028462c47e587320e3a3c9c7931d991f8e29e8a628fc3019c0348d4a8fb74f1400045658aca154a3e7c6a526421a9a3e5cedd2071134e2698fdd11a51f0e7c382848f7f02d43188eee8f7b13d457047bb8ace2e3a1efc17d07bd1e8e5f484310c090d862ca83608f430ea4786937a8f33103c96b419583b206523c6c67523451da620786bb08b91d9e32090ce8e8717e481945eb8c0a2fa22bbc0e70ecd0f7e3dd83de8ab710c412f400b80161d0c1d189c2882f13ac253400b80160e6c1cf869103a315ac3538cdd03a20a920a8cbc902a63322063c1511771002e1cd874307461e340638195027a051c3cc83450d221a5c20b856b0d4e40041008cdd07a6457c88385391d9a0e9c9c184ef001643847a686230032193c2f585d30bc2115c5db8cbd1d760b5411285770ab63da45f98d7b04fa210a2adcd7701f2156c0988bed191635446a586e5807609f4372455b8dfe1c0476d8f1d0f461b5c2ad8f61173e309a2adce130ab6382a2bbcde91afe356470b82eb0ed1105e2b5839b0e860e8c3c680c7032a04f4348839f0d2e16242c6915f220e14e476684e1082e145c09e8147068a1a9c80083d30aee454487080190c46049432785eb0002115c2f08ebb19ae2f5c66783211a0e218a3c6c3a3073e1a443c6856b0b1a1d8c0a181d126824f5a3c6c3a30d221a541cf856b0f191e3e419876a8f1b16242c68ca319721e3c9a085390ec607443c6479d8062007c092479987361d0c1d1899e8f274b8c746478f8b1a05940e787628f1b44a465190a708f6427c2f2909c8eff1dfc38847898ad6410a3c1c09709aa032a2adc4d50ab5105e34886971e9a105c7588ee91b8a0a4c30f8645213d1dfe7a490388ef33bcc9ee4769841a3af23b3c4cb01551d8e0fe858c8ebf1a9c100800b19b91d7683e88f886ff0ea41bf474387460e6c1cf86910aea2e44353853b0eb90d7e334835e8bcf0ca4942453b8a261a54348857527662e44353874307a6153c27590c30c2e179c29d47498a2615d43a445e78bce193a3aec1d705491d6617882ed1bb51d2687d90c30a691d1e17187188e87144c2ba8b910d4e19b40eb93d08d7715f48ae45e983721aea24bc5a7092d0cc622585e8827f0cc409f426f81fa09ba006c0f100191cee0a893e08e7306ec7dc4733893a4d5a393c39b27111c8e04c93948e3b074c84a471b8386)) (q (ReplayFast.packedGroup 6 0x165c8808a8b844a108c6c645f39b1a2a2a2d7c5af0be6231a58cc0dd163131d62cf8c7498ef0efc63b46b981c21ae20f3c0f103cd0e260748388936f34ec4db4d9b8bf238fa09cc39b02710f5635783d49a77168c69d41f383e6187a58cc0d116311bbe06c86ee8f3f07143cf44af8a2612ba0dbc27b036d366631593b483cf06fc0f34d938fc629fa5a4d3b716912d0e91a8b429b1b27847e493329b130ea452a4d758d5e251a6abc5691b32227a6a3c64b1095147e2cb90a90a3e197a4cac14b1ae923168d088c4928f1f7c3b887dd0d960c54724920888b300c422c8d5683a31abc0e8484787a20f3c4ca45a983f24c2407f936c8a3319b4818884688572ae46a38946884316a4228842b0a321082482c9051a8e27ca6c1c2c9017535fe2b5908f07d2162a650cca10cd935ee35b8f8c83f71adc0fd8f629aef4ca420043d789c613941eb4d69a11e43cc800483588ae4c142cf921710692bd633a867315e90a9668385750549359e2a089269abf15044a34d5d8062355e28a90189aa30e8c31788af05be02bc9854c6183b231826a7c6710c5a407a6a6cb3b211d231628988c49a970a247824d478cea0c9c0898541239d350676886a29a7f0e8c2204d3b885e172269bc8a520b6191c2534271a33e09c2699c05700b606d2697c035181e49aa691d0c523fe4eca57fc671248a169457f4d1d8d6e3a5a66bd0b91dee335a17cc103258109c613882f905ad345e9228b4c8ba330f468b81551b3505de0e593190ba1023e047817698eb168c3c943d587aa31d240dc81b119934660f683a1030e097612e80bb26d9341e28984ac82eb05d40bc811b1d750f2e88b89f487930f241e580de99c3002c16e4ccf860e0f4c667481ba0be206a66ed1ed09e23122559c3671565335e2b19020999f1abc9cf80de8ebf1abc3af498d931a2c12664c6af03de4e7c2c04cbd879a233265cc4f101bd32d61cd8e3a994f145446244a5894a18724c6c5411319327e35b81f9000d32762b1870e992f190c32280de9917465c1534c87877e0e648f68c491e1644ba642c2890ad1320e93f86a499031abc36285670ec51d7e3af86a298ff1a443524c7d8c821aaa63dc18515d131e62be80de8f9f0ca494343eb8d620fac3e74c7787864efc59d4c758ae21a9a639c57d05fd0a2e14581b298e34bb49cb8f1698df3c5c9b64c6d8ade15c41e280de98d720ec06f45ed8bda22c2634cf971e120894408c11118cd0f4e1e9881097f312845fc4c67a25a404c4574c65a1ae15a2631c3291b452fce1d180b5259927861d18bf293670c8416b456585662782031cc631366018c2b28c63166e0efc35883310cca1f949528e37004e1a92631c06325621592630cca103260cd48f247e98e1e07bc2b8858e804f009c3f44775804e1dd240fc027103d212e013884a901b009c40647fd804e1ff2223c027088d1d7e013875e8d83009c36047cf804e1f3a361c0270d8512be01384ae8c7f009c31f44e7804e139a174c02705d1060e01381828107009c0414c5d804e47f2462c027118931660138f4c92af009c4ab4c55804e4b7a607c02721fd2ffe0138e2a97b7009c9ac4b4b804e4dda5a4c02725e92d1601393829687009c9274ae9804e2ba259dc027263d2c6e0138f4a9633009c8694b17804e4c8257fc0271da91bb601386ec95c3009c64e4add804e4bda1ddc02707752a86013928894c7009c96a44fd804e13f24eec0271cb126de0139028936b009c8ef49af804e3f6a4d2c02722a12656013916e92df009c67048bf804e438245cc02721b922d6013906a8d13009c7ff458f804e3fc206fc02701bd16060138e88806b009c01a45658b022c5c2c0856500c6163c4d245818d1226cc34485650d5a19bc03189af0b0226c44b789810ace26d418a8ea91e520e9c45d89949063009c2b58bda8d131594344866f00c61ab41988b368d13018c2b2858f8d5a15ac7948d288acb163c4d9858f134a1a24031908f07a20f3c1d3856b0b1e26dc35780631e52009c418856513291a264d7858f80c605fc59c802700c605fc357856b211e3ca41d383cf07a22cd445a8b1516822b642b2d2890b1e07847c5455fa00215ac357820109ca157a225cbe71d0607843de41ef804e1abc0f7423f8b02112c546406380c61d240138c59047e277428e83a100c615945a188b9117e0ba434483c507861ab453148bf86d222fa531c5130aea481489293b31722193c2f093448acb472c2b249dd967626cc59d8b1700c608fc62c8b3b16861ab43378e9b14c610649d98b470c6a4ab450e48bf981e2b6a21ec02718ae255c4ee423f95fe018c5ff8c59087a08fc2ba88bf1691286e3188ee2917f009c45f8c27143613fc9bb423f847e2d22532c027016a44b445893331e9606ca11fc9b7004e1abc2b388bf16362c6456e83a915422994570823f16952b862b384a10c2e154c01b9135171d08fe2cb8289047d2a8635785671d3a2a824fdc3dd0be70a1c18591e0887b2ffc57f8063167617cc2ba86b1087a31545c886a702fa0e9c7a99258887b47b43588adb0cea27ec33d8b450fae2b9c5a385972202147c21e45f39676018c57f8ae10aea17ca570cd6518aa2e441958675075205f47bf45f396762c5c34087df0ee21f743658ae10caa17cc1ee4ae1862e287250dc56723da286c5704c5980c62e9c59b4c559276) (ReplayFast.packedGroup 6 0x1c62ba8513240a14d46e7812906960e9c35580710c9e0c0c8f048e78b2e42a454591b291c7209c3afc56b0ebe2e9c46048df904e20d645e807c904f2d348628ef7173920860448060870708941c1480f8b3e2032306d0e50c1a438c17791b690130ea47c248078cea19f43ea8755064e4d2c3ef87710fba1b2c3eb873d22322f9c90483151d0603c431d8639120a1b22401c6750cfa1f7c3b887dd0d96259c41389088fef25fc8c389588fdf461c50843b18c5a39ec9c342d9a30e284a03ec07d05b2252c410883083a327b42b4407d85b2074403e8d67101220c20e8c6750fde0b640e883b10cfa1f5c3ad88e1249a23c44738c8111dd074616c87ef0cea01f41d8867d0fae3c3c3fb85251e12074487e891e8fef19d433e87d70eb619e49f38021249a24b2100c50304011fbe3f782d910061fdc47147f38cea19f43eb8f0f0fe63c22401c2d90fde23c23fbc675064e468c3fa88308fdf0e8c1d882d90be61fba3f9c52721511fbe49086750cfa1f7c3b887d71e1e31a449e467b874617ce41c883087630b64407883112650c961938a9285b3150403ec07d05b224ac2b481131aae2bc216cc07d0cea19ec3eb8f0f05b224341d8832512310ec603e82d9126e23dc2b486750cf61f7c3b887d71e1e31a449f43af9f2e0ebc43a91871b110ebe4f588cb14190dd651c918715050c968c3856885b301f433a867b0fae3c3c7348568840b08cc7cb407d80fa0b6449288ff0d021f7c3b882051222496c7cd81bd0fba1b2c403880324e648240788bdc840b01f416c88ff11ca0e8c10289290ce218bc80f8926840b081448d42d9864a01f416c837512aa25a41d7897c864b0c941bac2d900fa0dd42f983b10d021f7c3b887dd0d9628f492d9209074e18d444e8a8e8be70ec434087df0ee21f7436587d71e1e37142f943af8d021f7c3b887dd0e5a0eba2f9c021149e4b6456443b18d021f7c3b887dd0d96276c18a920907ba18d41d3889d14090ebe1888f9b04560a140aa8e2c86eb27fc5448a4b0456044c71642d986ea0b6403e899b12aa27cc340437585b20c9603e899285b30c94317867105b20e8c03e901f140a1a043ef87710ce22b7c93988b30b5e13d40f08aef1b1e44b42cf9346864b01f41d783b1064a0dd454843b1951e081457643af8d021f7436587d70f52281c2cb8d3923de089421185ed14010dd66da8ae521fa2b2a192c6810fae1edc3d48597040a34e48f78225084617ca16cc07d05b22b4431786710746407c03e8ace85b327fc54482058b2e08cc69c407d840a01f447486750cf61f7c3b887d50eaa1f7436587d71e1e238c3f988df0fde22cc43a831724e603c41d883af141e1952102c07d0cf20dd419282050646326c33a867b0fee1f5a102c32500fa0b6410286750cf61f7436587d712021fda3fdc5f91ca1081633c8375040a19d433d87dd0f661f5c09087f72502273c41a80930ba11fde7878e6912a50c9603e86750cf61f5c7878e6912fd01f616c867906ea01f448183250646326c33a867b0fbe1dc43ee86cb0ff61fdc47d890997ce0c549048e8307ba03c431d8639120b0ec479543258ce219d433d87dd0f660e8c31789052502407c1928948920b18bc1d18671203e2422481c07d0cea19ec3eb8f0f1206241448991871239241616c8671074618bc80f8904929f171c458490580fa24ca43ac6751f2e1b2413c925c80fb19d433d87dd0d9601f443a8901130221d403e82d90cea19ec3eb875b1e1e39a44f786af2322241243ac07d0cea19ec3ee86cb0f66253c4c4928110ea2fb454f4989929e27c24c0c07d103a0b6203ec94f13020b6433c86750cf61f7436587b30e5a0dd44fb83172502195431a8989154e01f41418e13050926266cd8aba930319d433d87d71e1e36ca4a7c6750cf61f5c7878e68926b22bc6b889e0906b17e441a481d8ce20e8c317901e8857181472842d985b210ac33a867b0fae3c3c4798f09131110ae16c842b103a19d433d8d690fba1b2c4a983170caa18d435786750cf61f7c3b88c46903b19d433d87d70f52260416cc42b0cea19ec3ee86cb0f660b6449a881d12164a044a78a97128524d616c8935085619d433d87df0ee21f7436587d71e1e36346e2c3170caa18d43578c469b1b39a44fc4bdd8c76283e31c8f2a85b324d421582d90cea19ec4f9c7dd0d96240618b92b30ca90b6649a86750cf61f5c3ad8f0f13e6382416c890093e735a44f94935941e24d254bc56717b9283e33a867b0fae1ea48f78423236608942cb87b71e1e37146c68a0f04662a5a715c2dd1cfa0b7a215c42b139a257c6a5cd6f130d26062cb93b88857352c33a867b0fae1ea4715842b13021fac8d9442b8cea10ac33d87d70f6e35bc6d88aaa9c57352c33a867b0fae1d6c7878a231c1200844804e098cea19ec3ef87710fae1edc7878c691b6227e26a5c6750cf61f5c3d48f0f1b8a1edc49a8db11c1124064808e6913df276492689ee920324046a588fa9c2709ec0498c3c930300844c08b0a9c1722c457080249c13165c33a8a0f1ffa2a6a6e2cdc5142a296c8c38a9c9b8b46cc4efc9df279e08bc51f45ed8bda22ba6dac11310dd36ce54d8e6912652a4e1958a929ad33a143ea8675064e147a49ac6750cf61f5c78789351cd22a7263cc83101a235a24c0cd4b14f115fe2bf8c7891d723ac4c04db1a53a))) (q (q (ReplayFast.packedGroup 6 0x24ae33c85eb00e1099e8cf8267136524a618b88c68b9b18142e6492797d2097c24283231811249667d8bc904f633a23f6c8a5195a0a8406e92188dcb32fc62f8d2b1c3638443728e3888ab11543f6491f96a216545a744c789fa131a48ec04d28361302245c0a1013a033c8dc434b89160d2a48cc62d1232172a3dec64111490d2e031834b213e1ef403146a989ca138c354491b90a6306c13c8c2c88ab0c5c22a47058b4e19043828ed70be90a6e15a829b24b524666d0860492231a3c2e7490d853a037a484ced321590ac6158936318f9129631584a50d311a6e324864701bd12965d9869b0949241602b8d828597190416587671d6217d2481c6b1078a4caa2f7c4191205125e2d38641092e17ba366c67506561b32481c5130aea4ecc35383090c9e1aec2758d6a88ab0c4c52f42cb8c824d4482782ca88a3114422a4901894244442a986670d3607c23d1c7a304bd23fe7ea942691ef0c4c2c248f58a0609a244dc89b106123c6450864e833b16540ce48ef89d61a8a473cd370822416a471c5171dfd22f684588bc91bf3a5412786a48bff12242ff48bd9ef21a9a0efc03d03bd14d63ed8ce4894b14d40508ba9094a00d2165c5a70c82323c158861f059647e244fc28707fd2266339867515dd1c1e0dc80fb03021c1c14646178ace185c5db8b8e83af0e3c0eb8394912b4484822861c898b3bc4262488581760a2a0f1c5ad03c615ca2d7c629210e16bc30e4875839236022b9c49f210d128e251857288ab11542d38be090c7429c29b45d58c0e24ec72844f9887213e2225c5d5089520d6695899518bd0d2e1a59310904b095c47a48079c1e329c01a4803a242488c65647f3977e09e45e047bd8f7a1fcc238846d18b51fce62584731ccd1ef67358e7908de317a3a3cb3b1aed0c669a88319114911a62348c168e6737dc0a98d448c77306c2318c188bdb097c570905a8bab175460e84711c011756239846d183111a66f884691be916be18182a08a6b187c31080a3175113e62ea806289ef13dc6d28c1104fa370227bcde710c636b224ec05d087d052e0a5827d125d052e682814b1a91112e2258c1e88cb03840748c8c8897380c2378e0c87070e0c60f43af845e302a1c1ce0308ca381a1bac0d903fd0af615e8e4a83d303a40f4434b9a62374a16cc2fd0c9d0a96196873314c508160c5803480fb1504499407180e201f444f807100fa2bc20bfc17f054903362818e6c80fb01f403880cd117a2e9c4cc410f868225a2066c10f019a01c433c82051336494c5678e4515de16bc4638315149d081608780cd00e201f434087d71e1e266c16c8021040a01c4066810f00fa0b645478a4f0456281216ccae31336051c1d180b5235e155c16c824304824bfc01a42d993361a043ef87710fba1b2c45785ed061610c45e3865515b613dc27c863b159e226444a83e307ba06f47954205951e3e0c564410f80e22bb45478d6f1409033656f8071840a043c06680710cea01f42b4867d0fba1f7c365877111c60dd41a582d912f50d2e2d9834b0cea19f43ee86cb03ee0e0c52a8e830f7a2c1a1c1c6af23210dd60388569064e19d433e87d71e1e033452e91bb142d0b6622589c8840b081403880cd0ad219d433e87d71e1e1f7c3b887d50eaa1d6c1d782d8869719d433e87d71e1e3e5c3ef87710eb6232c24e42d994ba461c50b420580e2033401089d0821f043c06680710ad20b6410286750cfa1f5c787837506822a3453642d993aa0d044bd42058cea19f43eb8f0f0eb61f543aa87df0ee20eba087c071166201c40668a5d068215a2066c10f019a0aac0388569040a16cc16c834b093a0e0c4d1449d8cea19f43ef87710faa1d543eb875b1e1e20b419391a3008e0ea474083dd10ea1d1a1c1c39b1a9d0d2e03880cd13a10b6603880cd1359081603880cd13aa19d433e87d71e1e15a4102896483a3144c50f410f819a01c44e040cd80e219d4066867d0fae1f7c787877111be31a42b440cd80e219d403e810f03ee03340388b1e821f01c459640cd83a244b2038c07d00e2033408782d9028e19d433e87d70e7a0d2c403911910050d2e412883085b3043c066807d00e2051c4ba8807130d043e41a807d019a01c40a380210cea19f43eb875b0fe62e440be837f152a201c52940cd85b201f447180cd001601c46a786310016043c33a867d0fbe1dc43eb875b130e0e0c4d0410f8cea19f43eb87b71e1e261c4e191af1e12144c08890c5021e46f4248849d23c600d429a89ce85b301c447180cd00160b640bf8d4f0cea19f43ef87710fae3c3c634875b172205f41bf8a9485b3353c33a867d0fbe1dc43eb8f0f18d22aba066c2d911c60d2c318800b203e423c066883085b3238c03886750cfa1f7c3b887d71e1e31a416c8ab90fef221441847f394de49345814383870620b21a5c987139a0c963f98d6885b319f43eb87b70f52239a038c07105b219d433e87d71e1e1fdc4b642d980fa22f403886750cfa1f5c7878a9b05b22962038c8e3069601c419289a88a6b167c6cb407191c60d2c03883258016353a038c8e3069619d433e87d50eaa2c84683817f064a01c429a8b9091d3089449a4535816a18c4005920502fe062c2858dc91b1e0904705434b91c60d2c4d486310cea26ac8548423262620c21a5c07d117a238c33a867d0fae1edc59491f11b61) (ReplayFast.packedGroup 6 0x99e1338270817f0ddc05f424f87360f3442488448307060c0cdc9bb19ae26e20c1c92d137501e6429891b1819014e075805300f2066c1d081830b3e239c2fc812b0e864e648d88021057e093c0bb8319013e02748d68838863310b43388a630a3226d215fc68f085a167c1d08671058220e462a8a6305f21464462888484bb0a5437683f90b4601ba0c1c0eb0786014c07581830336327c075818598a22d3209ec435085a097205fc66706bd01e60758c49078601e433c80bf12760d9c09e875706c64c3495d853680f303ac0298079189247b417e819b0cf20afc3178e9307c20614375809d0afd061666e8ab31f2206145ed8446857f03ac03c9081189109765318afe847b07e41d0825c84470d9c22441838d620f0c62482fd24fd01e602980eb0ce201e42cf819b0742060c31782d705be01bc057821f87c210ec209840f1dfa35b49be85f4830701e40cd80eb0d620f0c62491ed19ba240c64f800703da009c45f80df192a21920bbc32f0445050e1278873054e3a54645821f1ce214bc1b240798cf2066c03c86051aa101e633c842b017e014c0cd8021074203ac33c8367127a181471c8dd902ee20e40c182a71c360ab403c85cd18ea0d5c708827913c501e63388ef3265a170498c883524be0d541a88143248a01e20c1c01d005e0f840c141778c0a0d143388e9303e6172c88a8177265a31d464583570dc907ce3028e9300b24c2a0cdc0bf137503ce0fc85a918dd02fe96280ea80a7177c12f8be901d6014c3228eb9169a19e405f893b03ea0d9c8a440538bbe014c5a640bf886a10b433893b70b422b72029c0530ce24edc2d0825f085a03ac21a8adc80a7097c2d093b717d2189c07586710cf21e64029839f1d72181405f80f3063207cc15f90a11de6452496081b481e7189c1cf825f276e0b7c88e8cad192e07b41e040bf97d2014c313825f1d721e643388779017e42840bd85d111d902fe12f86270c85014e2d08627262a03ac5f486790f32097c2ef8671017e08f419690a300a61f8c51140bf8ce2189c05f83a101d62fa42d087990cf218142a68d1904be3bcc1f093b707b203cc960925f07f6066c64b88a5191e3f5a1fdc3a104be06d41fd80591df217b2079c6710c4e2fa42d0854d266e1fb477c811b0bd902fe3cc825f07c2177c2d08be90c4e03ac33886790ef202fc2f5850d0e62153407992f312291cc677985a10ce208f41968f910cda3a2c0c940f38ce2189c5f485a10a9a097c30483d90fda4c6446083750542229464a85e327ca4b9c6898d2719e2342c079873091834edc1e083fb1df2325c45247ed97d2097c75c938c8a9b0cb41dc8f91189e19b42f1854d0c391e6607587ed073e097c313867107ea0b7c02c843b2146104c3cc47ed84be3bcc07583672582189c338864507421a641fb9199036919162ef89ba8bd719e42f54643873e436c16f45dfa76e03ac252cc4919ba0f5432480de89470f0c174423d8b42189c30283e10fda190c32292190542188a075c0eb047a2b7a1fcc435085a1bb21c3c62f118103ae11e80eb14450ac628985750bbe4eca11ec2b1125a46c403840eb81d60ac4493881d1699063e1d1892a81d7249c07586710c5e3b8c03840eb924e19d415883a3088219f449787df0ee24f1c48c86710cf22fa412f823d070e2f3408880eb03c222cc1fc8d6481d70e8c0758ca50316061c057869b031e12921fcc47717390e1e1d18441278e18bc18ccd07070d08f612f82b1124e32245f483190cea0e8c220867d0fae3c3c31789190cf208f475c83f9094643bc07544a3a78e061c1c3c3a3094508f62d0825f0ce208f41c344a3894612bc574829305ad0fe61fc83f7181124be40e82b0925719c480f492792562d34158892700e2246433a8f0309ea19f488f87d70faa0c2c7878755193e0e9c92e82791f2d24ae48c86751eca2e9c53449278cf20ac449389190cea19f43eb8f0f230e29a2493cbe90632097c31386711a3a0dc419189272796302248ccaab174e2aa2183c627060d0ac64cb89bb0cea19f43eb8f0f13060c9c158867112b646ec7708970860f0c1c320876717424862473c5f91c8523063388ee28fc7372c61e827f1c451c1631782de8597230441842b18cf201c415882cb04be2fa43138431001610bc2d08d97276e19c438281f3052618143b384b30e930c8416f4705894200dc14b80350ffa3c1c2aa42cb80e2097c15887050e9201c412f8be9059611dc15885a1276e19c44738297136a1c6628b92b8859701c412f82b10e0a1d24038825f05620b2c382cd9900b2058a11ec2ab17d2097c2d9845f090212141b8831904790e1e1f08ef3066e4912175c2eb0e3108f66e58df71c9a08f461e42cb97d219e430286270b420b2a158c0710fc62fa418c89190ce21ef428985750e0a31f41c382b0923301c43f186412002270a44cc22b10591f8e3f1866b00e2097c31385a1276e19c444c842f086e27741d28855203e12844e14899926624aa3f1c91900e2097c4978431085e10dc03885a1276e19c433c88310fc635949298899062a19b42c286c90a2e18d41d48035114a0a7c666492f925e26ea499c07117d219e41b88319124e256a497c071125b4edc418491980e2168433c891900e22fa412f85b30cf24764495845f090212141b883190646393461e8dcb195e37dc71182b30479)) (q (ReplayFast.packedGroup 6 0x164c2cb84a70ad2012424b423b8d021f5c78780af044a08ec3d4840c84772aac0f9c0c90b66043c0cdc1f30636066a114c0331bad07ce8e4870f18da327a06ac0d50dd9075e9778145066a213a0b1c2130551043e12380ae81930c240648071021e07cc11486750cfa0d0441687d70fba08943d486cb02c609b431484a103ae1d9c21185b512f108a60f980c9068201c4304810f06121064114899f0cea19f43ea87550fae1d6c3c683a903523a043668f8b0d920a340a480ef0e6e1c4c1ad42298192269a0f9c0c9061201c420c898483af12843148ef5262613d4329863510f613a431085791219058e314839b0532058c05981f3013a27745a181d7108e1a6c24d8620821f266418480c900e2185c4cd40d5853e2d0a064c31901aa0c94087835105560de42cb899b0cea0c9c33e8e9121521f5c3ea823b045210943db87250eaa4394288934b0d7e183439a878b0926032426b8f9f0c1d043e1928319021e0d464c38325a562035618c8351064a03544cd4351930e03561a8830906be0e7c318831906ce19d433e80d50fb90d9e4c88329250a08cc4aa435f86320d7c1b3810f821e0c9c943897486cf261c1afc82f06121adc1a8834112e6159c61385ee86a30c244178d4d240a261218cc35106320d7c6b7896486bf0d9c184835f13850d9e184861706c735bc4ae43198ad20c644c3435f8d620e7c31884a1206a434433086230526139a18cc31906110d461a885b310521d321a8c987065e0d449c2897286a30d0419783090ad21adc1cc90350cca32cc9068d351c6d0cbe41788308633185c4c2426d84da2612184c2d713050c1e171874485af0504160c2250e990afe00583a4856318f42ec42ad8c5643e2138c947148109b61a0897284bb19bc935424f874629920bbc5ab02ed08f62d38c2083e716b42b941e7838a1e0a0dfcc871f21066e8e487e881e707642a540af815e03cc0a08c4905fa0e848f686b107860b0441c857e81e7050405783c3193e0612057c053028207cc05783bf033645d433c80f3037e0f9c35083c7105e10f45a641bf87ce1a841e283c707420f6411e91d704da255c6a384c90c02394c6ce8e4f037e15740f3419b815e03cc0f98141074246d40cd864b1675066e0298141074207cc33c91b5015e03cc350860126922d2c2728c5704ba02bc07986a100a605041d081f30cf246d45a584e509de18040cd848d09f1066e842853881e705040f980af077e093c8ba86b101e60f1c351819b04ce09b61df83c707422cec04f809d272637220cdc62b20d236bc57440f380a605040f980af077e066c12783e7078e19e43008ba301e62d32133c57d1ca903ce07982cf1a3909769bc8a22849f066c0a080af074207cc8da8b3b169a15bc387423d8c56434427340af83e605043588679026e0c2c18d80af20f618d411e86a70b0a19d4449857e847b0e84358823d24fe1a9c325857b01be208c3ff8838847b1ac42a4818d220a1b140138c04815f07cc0a086b1015e41ec41793970d3507ce0a0823d049e09741e383bf169a07cc079425d8d6219e409b91a71f86255c7818b4c849f08f402981410d6219e412786331d2e198c330825d078a1a842a78ef709d612a43278033229617c4158860684bb1ac4875424f828208f43238c770cf21924358831f026d08f60cd90011699087e1828601063e4de20f9c0bb047a006c976419b8d624eca0a0c95b0282014c4de41398e4e1a9a057c81302c60274057813907760e5c3348ba90312443209cc2990272301465a84eb18f5060e32d87c51e1e46ea0a0cd6f130504de1d08007237e0ff2095cb551ade2aaa075cb95173209ec5c440d186121002029c0050b3e02fc03780530c5e1d0c075867101a204ac31787430b3e01bc32087671976447400587488257002c1f08e2b00b2087c21d82d7081e0c8437d826d0be90346002859f017e01bc317874301d6014c338832d0736428c02c82dd05be0a4419040bf800a060c3a186970d1e17e45f488e7017e03ac2cf80530ce219e419183771b9a389433f88df1c320ab4068933f259e31cc1e983d50ad61d8c9608c6a81a319e405f805306ee00143fd8182817f02fc07580050b3e04dc0c188e70bf204ac3a1868f0d2e050446f81770632027c04e80d1235220ec9c9850908ae05a42464183826e157c4134141865a00849e0920d199104f61ce8844826f097c00286270e8602fc2cf83e10c8224543b38411223a4c9c9a18691036644cc355857526cd02fe0cd825f000a0c1c4dd4005830607cc1d1862f000a014c07586710cf2093c09e825f00de122c13386690b4a04dc1bb80bf06ba05049758c0f015e0b7209bc06f0cd2199c2458271181e34fc09b83650d3e441a127c18303e60e8c002805301d619e45d783cd108a097421a827106ee093a0f9c053057e04f412f8351065d04f615f8b4d01d6060c00281f302790d465ac8b5714460c4c463413da34204f20f9c2bf000a10d421680eb0ce24edc2d08a631a2d0016002862f0cf23a4c0c180050c5e17ac02980eb0ce219e41f08351074618bc30281f31aa239f416e435187460cb442290a3015e35c416f4005800a0afc33c8e930b9a1a3c6918b4c800b014c19186790c0a17ac15f818300420f841538b4d065e001488e90c4865f2d645ab8a231252296215fc92d18f109c6057811b1041) (ReplayFast.packedGroup 6 0x98e4eb829f074e0a74562826316662d74159c2b302223b9c3a58f0f1ece1dac4fd9056856702d41d1912d036607841ef429d958a098c5998a87053a2df472f8f830ea23c3c3a086cb0ed60c5473f8be725f20aec95183dd050e07845bf80a515ee0e9c4eb80f30c6a4822079c6a50d561a3c3488ca50c4203cc0d8429d96ba098c5998a87062a0a741d3829f96f21eec5b6429d958a098c59983dd0ed61d6c82b828705122dfc2d0803716d909e6338836684c72de45b68c9d13ad088e29985390a2e405a0eac40b04c64a6c054413f856614d2075c01d26e100160108223073244bc14f939d01d619c42d086270d3219c41cc832d071e337c7c883b9027e116c1b2866d07ee075424f92451d0e34cc12f800481d7088c1cc939d274e1a1c3008247015e03ac5ca86b1206903ae11193a7048e02bc3148687273a180407582c70fd503ae1cc912f053e0cb49ce838f053a337c9d38f9107720d143468ba51732131c17883b30ec23dc492a827901d623fc5cd43b387722e941bc83d9068a0eca111d39d274e1a1c11186710c02091c5ca84c5898a27f2122cd330489088e1cc912f053e0cb49ce838f1f220ee41b282231c82135c31486130cda14b43878b4c89af0e644a84223865a4e7411193a70d0e4eac92285a10c02091c090875d105233ca262c4c51586455452444c79f863752262ca3b15862a1225ec3a1096b19c48ea449f8ce234ba12fc43704be499a1a6c393072218549e442db864e095c1a6918685b30efc1cc849f0c5e1a9471b84a905b20c0c20082db102e3aaa254c49f1905129e11280ae893f322409c44978626095c7a3918688930c442244493882a2f520c1c8f7030649b2246c3130891122e11992610e7e1d3c3d591bb0cba3132224c22b25f2404496c443d908a0f3463f443ba522018a1eac3d5142a0c4c52d42e58486090401a408781d2021a13cc2e504f2495221ac66d0b7e30da137c26f279e2a741158a5a88671d34632409d813a028c261442d96da2bac12b8a2c84b7015c02d801b1a66096c1459251163510ae3168da0847708ec55e44258a563b4a206c40d2556230a169c05723264e3c1698eac882731d48b8440d89961f9a202c313062e244a1fec15924d2054c66240c797d6330406386e902ae2f62063ccc1018e2ef214dc31105350fee41288e482a331140a88159029a2f8a16ad35118760b521fcc3052692324a124c0e104921c7a1f5cdf109b237e21ebc5f71d850f5618b831513d10f4e01880b50aae2fca1e5c8f122d50f16317825f1c550e3e8cf92e5071d0f069828035048626da1ddc62f0b4a09042e743978cde1ab474d43678c4e347214bc5130ce2168414b435f8c6a0d462d081f086972c8418a8a6e864b10bc21b8a62863318046e143098646181c6e143078b661faa174c3cb222e08bc52042c5898a1432159c0010fb60acc684428d851a23ec119890e85533dbc89542678af647b2058c4330162479a0f1c1e3074218a4250801d016216bc8f384c30cce099c75f91088533127c999429789422152146c23911f909be2d989de816702cc219807a825704ac5114019803200b421f931284cf10fc24e929681930124064889b00e1093605a83a3225a0d9c0d8421f852e278210bc24d0426085a0f9c9e1115e0a4c19040c9809201c420c821f009201c420c80c903e601245718aaf11d221c210fcae3155e14943c641f3809201c420c81f283eb18a41ce81f51f2a444a0fac18d120107ce5378341155d06be2bc9322832f3b1c78b4083810623ba024c0c9009219e42d981f3035e18c450d90d10cca06d40cb8299038b18c486883a10d62286c33281b51df63a7405a912d26da03fc0e282a90801071697681f10d4244220dac6b107420efc952920d1c6e32e435241978d6218c48688a1b016a058c1f5912d26da03fc0cb8b3b0551058e8f08163115d06be35880c9074219e42d981af03ea20e41b981b50d322e8c4258c730c0106d633c80c9035e07d41b985b3048e0e84024883903da1ac40f983d90d2618a4015828d07d60ba442588df078a15f49028c73038a0f5c13385b90c02087c9a483511c3238946be8e4f1ca61f8418481b5060d07160a28107064906d60da88751a5906d60e081c51ac506be35880c900920e840d786990cf20d7c202837306320efc9df83c7078a06d463b81978afa481435d8197058906d61d086b1080a22e493e857f0d760b120d7c67901920e84358835f080a0dcc18c83bf078e06bc0da936d04de04640e88f1685ff15e417f41af809218a4349867901920e84358835f080a0dcc18c83bf277e0f1c1e285b3097a12ec25a8c7706a20d2c0d7436781fe4b021afd0bd06310d2e33c857f18e61aec29985150a72057c2ff834a86a343146398c71228a238a192cc7311c50c6635880c90742100418f82fd20f50c261a08c65068208bc4fb42a98d4e1a940ec82fd0b1e0e2c78b4299874207d441c81ed06e6175414c831b15d213f424d8024853318c405a91e1115e0a5c149824b0866131a146c67927ce0d04136c541124108ee25081870aa507ce02480c903e615ac11d41f3a39207cc2b7857118ee1a6c83d423ba39207e435b83a118ae309c27f874683e7472462b84ff169501262d9810f015e089411486b103e608ec3a686790b662a3c92c90490cea2aec7488dcf18e6)))) (q (q (q (ReplayFast.packedGroup 6 0x5dc5bd8b65019a32f45888abf06524f6c942417788322d920b8c189028609b40bb8afb164200b406680b5153605c459682910a52148c43742919b3e47bc292925682e3479c5fc842302e22caa136c02d019a32f4127caaf1ade28920bbc189028600b40bb8a951ade282a0bbc189028600b406680b5074605dc557874d044a0a420bbc18902860334016851302ee093c112904915762fe4219841b04d9093e0d784ad13c226bc457417785321d341128525049d00b6066802d16522dd40bb82a516160a7455c42a5819a00b465e8b5e853b03340168b5f0532106c6af429986521a044378e3d053a1f7a0bbc0cd005a2dd45948b5f00e22bb40fa8b0b02ee2ae2148c9e1049e0a1c0888c67036639d43b5424f9dce1d2c7b3832907462784457828706160e04702817d03c242ba120cb11157e05de1d482b2828729a40c48a59048229e43168a7f14860334537824314a6050c21891dd14f619cc33e87d71e1e3e0c1128176828706245378a69019a090c53f8a59048229e45218a530652364c71e8225028605de4f38a7b14fe29a43d18317118e29f20a1c67117f2167c03891af0762050c21b832502ee2032120ca7f148635bc4f34189848229640c48a4313ce093c112830714f229a431693530517106490285750795093e18b80cd14d2090c5298f830ea23c3c365876b0d5a3e141d391730d49062e0c5851b2221090e0fa8020848303341cb80cd074619bc51186ad156211045ac8b550b2e2c7418b9299189a2aaa110d28f155508161dd93050bfa0f820f5cb83036106260668b4d072e29ba0b5c8af0bb64782066c98712be03344cd89bb13860c9c0b589cd10ba4a3c4e78bf913a105ae066899b12be270c4dd86710c5a062434c816b13520e7c1cc89751342125c24689cf13a219041a8416b8ce2270c4dd862d03121a641ec816a8313257c066899b1376270c35886ad1352274c18b867500e20d7c2c2416b8d220afc2ba8384819b07ac4e980cd137605ac4c3895f1ade12d44e6416b9352062411081eb13a6270c4dd895f040a273433891af0486093c0b581eb130e26ec8d7862d0ce2274c06689c3063a173c4e8824112ea060c246863513420cb48c68ca11cb5090633882411b2e0a94407424f93a626ec4e189cf0c0a231c218831d13a108864d481eb13a6270c4dd8221139a19c48d78d3b0312090c2e4843715b9090e2d0859f13a2231c4e7422192be08160f58d4b13a507ae06689bb0cde08144e6895f03d61a2c4d483170d5a1a643188307043f091c1918dc283d708144e6895f0cde03344dd81eb0d060da481a8987135227445eb8e2e83d707ac343895f12ea0c4c10289cd045e0c8c1238db683d719bc06689bb0c6207aa102c66f019a26ec31681eb8d5a1a620cbc62d0cde38c42cf816b864a4912066c987019a05aa0c4c31712bd04360cb8342819b03344e7810d0312257a0cbc3110ee21cbc0cb418f84560c440f5418984560c440c789cd031207ae3e287c70f9a1cf4787872b0ee20aec1a18197850a496c7cd8155037a1bda0c7c311188635bc94c89d2831326ec4e188d724120d7c4e8410d93520e6429d89c2819b04344d4839f073203344ba89a1273a2744246895e821b04340b5c00b12e904364af82ab07b20e9408689cd048e261c6b789d304560c4415583d9082a1ca43b592db07ba09441d38c4f06d604846b9832319cd043615583d9074a0cb434a89c30b3e4912066c3a1130d023e531835c805b00b489683a3215e03fc086809f058e02d415585b3011e27848f0824304820b946078e0b1f6e0f6c2038d3b085e155c1908fd912ae3c5c7a79333229e17d4863915b00e2051c06687b908be17f41b8829f05160d2423287170fa632a2066c2c7011e47844f083db074600b4857809f1f6e090c89680ff0482382c7ec8c0f05ca10bc99980b50aae255c8a785f51a7603344548604811f00b489683a3215e03fc086809f016a19c404782e5085e155c999920b071a391c8a2408f915e0bdc1638320804b0094344854e805b00b4047810d0ce21684818410d821a16846cb93b705ca087c01a410d885e0a62047c81d005a322404783d3049d023e1d180b5036600b49db86710b420d9c0868f06805b0b1c05a83a30c5e063c0f5802d1b1e22c4261809d085e023c0d9893504820b940c4818b032e39dc06e832123c1023e0c7862f005a22c4217809d02320d9a016c18f03ee46bc163802d052200b40c781f7235e4c141e0818f005a02d41d1862f023206cc0828189031638ac3df8431011e063c0fb91af058e02d41d1862f02d606cc49a82e5040a062c0c487bf0862142c3dc80dd04424782148c935040b02d41d185c705ca4bfc3df402d831e07ac0fb8147058e02d41d1862f055600b469d842f0b46155c999806f1dd2316426f8f4f058a0e3c22f8e45040a0a448f0813d1fb21bec1b88071053e0a2c1a487d31956175c64c428b98821f4c6584205883a3ba4018828b02ba14da0c7c62f031e0b1c8d792bd06ca093c25582051b1e0ecc98287fd095a080a1d9c8b1058e171c49a4205858e46bc38e92b50409093e1638031003e10bc10180d90246093a1c7c2c70bfa142c4a7893486cf0b1c102c2e51269065e0cb855704090d9601293330862142a163c67114350a7e4eb826396f2098c58990fd16d90a7611287711021) (ReplayFast.packedGroup 6 0xa1c06a8a6321ee19b405281ea82870094039812b005a0aac06682430286043407cc7dd0d961f5c3ad8f0f004e2bec77390e920ae070c07c81810e121c841da82f505ce19520a1c02714260a1c04c87df0ee21f7436587d71e1e00b40128315128e48247418be707ba13cc17a80f109a206f40b188d510b23caa095c02d155e04ac20c8568825719e4066802d004a0aac5578243152a01f41448315118e2aec08681770d01043618a87d70fba1f7c4a3873d0d961dc4347869121ee48247418be707ba029431a84f503c20e9c0d8838b0d5501ce33c802d004a0aac0668073155e090c54a807d062204343eb87dd0fbe1cf4365877107ba3e6c1d6812b07560894116802b028615a414482b7012a038c05486dd241218e443c878682872fe43d1412b8fae1cf403e80cd005a00941558aaf04862a5415a92f9050e15a42798946821b19e45578fe50d0205dc55d407d804e2a6a039c02d004e009415580cd045601cc590824315f63e0c3a987df0d02106c03e407384560c4401b867d1fca196c8dd87510e5a1d0496d8285056a0aec5cf8039049100de188822b0fae1f7c39e8f0f021a0aea016c025144601cc5ad8aab045600dc0168ade80e70094511807304562aaa039caab004a009c58e8a23169a033401b8adf00e62c0470a8f83074e1d4464986cb017f18d49364073873a0cb40c688cd072a0e9c143829a806f00940138b1d14460c445a680cd230e4a8c45d875116020e9c3a0839d031a4a7c1c9402d804e2c745a680250556033433c834103662d543eb87df017e3c3c3b8822506863e0c088881b1601009e013802d004a0aac01b804915be2d5409580be806f009c0c2402b804a0aac3f54027806e033401580250556090c01684bd0d62009c48182ff00e620bc0248b0b15da2dcc33a828911161ac417f89030eb61edc1be857b01bd01ce1d08267156620e406f4037819a00ac01282ab048600dc25e80270a2600b4015802500e601245858aed15ea2dcc195867d05121f5c3ad87b7070205f42aa84910c22166c5b84073805a31245058a310c6a01ca013c6b10c52128411d8efb1d32187431192bf004d01ce01286730cfa1f5c3db91c5004a2dcc82a8568806f00dc066802b004a0aac121802d0056050c6288aed23821f5c78780731571050e0128d6f045e412455d4073804a35bc96c8b0a806f12f4066402d806e2afc01b8aab019a0e84093862d0a3a01cc01b80250ad227dc0168ab880e700dc01580cd004a0aac5558243152900de01580cd0742009415580370ce201cc05886b5024e406c3138021160102c601282ab019a2d6c1218b1080e7033401b86710742009425e86b10d32189c5ac848d144500de01b8b75019a2d5428e8b73005600941558243161612345174037819a0e840158143024e00941558b5b04862c4401b87cf16f500de066802b004a0aac1d08143024e2d6c12184a100e6085c06683a1004a08e401b8b9512a101ce05881e2806f033401583a1024e2d6c0c580370142061c0f8807301622ea201bc18b006e0ffc33386690cc201cc04f80b11755061e066802b01420c0c257416ba5f220ac39f4143804a08e401582ab019a050c5ad82430c522c442f38b7a828700ac06683a1028605ac0c683bf069905ae066851d004a08e45808329082a0d3c6d18a230e521f145ab831324da169c32b8285050218d423782511b562cda0a1c0cd004a0aac010823902861a1c0b591b30f5e1d4c0c38f971409061e0128239251e0c4c9468ac882d7009411c816315e22ddc519918706261d441a7872d0d96108c21382850cae2d1c03a84f50bf6123a0b1c0cd004a0aac0108b0e8287033401282ab004208e489585950f4e1ebc3d88753028605ac343816282d70c9c8178521067d058e01282551591050e012900f06d23f3c578402b828600ac5124143819a0e840a1812716c9050e5a680cd049e12f45af402b969a009406686290c5a00ac5b18b5f160600b6189822f251900960c4802516ca00b40a1821d058e093c5af402582c608740a1802d019a4eac0d78a1b156631240fa866302d602d431883a106360fcc8579301030e009424c8dc8835f03340168143036a08720b1c143043a033401681af02c606d631881c5143643440f686610d3607c20d7c02d02860874163818916ca01245af416382860874318802d019a286c35890d10cc619940d784ad036a2ba40b1421d819a050c0c48a7f005a279c5218d6f097a29e20fac3a1156620e425141898312050c01686b50cde03341d0901b14f20cc4529851d14fa290c1948307250906260668397028700b4534818515be03341d081430d6a11045aa821d16b20884511414396b6050c0d987d71e1e06245808aab094e3e0a0c4cb4d019a4eac0a1c04915be2d54029812b844a20b4555402d819a00b45a68143197a00b45808189005a050c0d9812b0fad06ce5a68b5b0cfa1a043398b5702ef106c6e7893a82e306cc1438e7282573c3c5ad8aab1f060894029812a828700b45a68b1d03122d6c0a180cd00e22b7c30486750cfa1f5c3ea875b0eaa05c458083a90d9a3a041bf81a90e0e3e2a0b8c18d0d3900b60c48143005a05c406480cd165e2bcc1208af3165e2d9401680cd074607d40c68ccb157e2dec8578111238e078478482251e1e22bc3b58e6282e306240a1802d02e2)) (q (ReplayFast.packedGroup 6 0x160c6fc808f182e1ccc6fb815919f23c9407e81cf004632640708065028e37b42a192c725921d6403dc07b0aa23ac46bc81e71be5010e0138d8b011e305c3998df702b233e479280fd039e008c64c80e1001e37d40a381ff216206646f692c71af22c644d78ddb0086456c6d4408f801e37d410d8083890e37ea020cfe91b1500b61818dda8047009c6c58f3f0045003e0078147009a003c0138d8b004702c467c8055034a3b24016400f801e008c016c733182d003e0078def028e04ba011c0271b16073c0078def028e023c0a2903b003633e40118df702b2305c23c8090804732640138d8b039e051c047903b19f201040168145005202fc00d80e709ea37c403580231be6201422f809108d1008e0138d8b039e051c81d8cf900824bbc6bc814501ea00c400d802f010637b40e18d611bb60bdc01181d70d8607f2041c1cf028a00a417d896f21621abc041408f9bf6003c6f7808f19f2051c12c80b18162305a047c0271b1600b40078def1932051c6fd8259019a023c05080a31bb637cc60b803901ce13d48a991570dc237f47ab81351be211a446940cd982e00e427a8411081e37cc6f884691009023e02e907f011d00b60078def028e04bc60b8df702b233e440a8dfb004e362c0668147001e37bc0978c171bee056467c8733034e03f42398c990072033c23b8df1100a37cc17c80a31be22e5c360802c819f12746ee8c990b8e170c6d48c0905be1592066c00f1bde051c0978c171bee1ccc0ac8cf901fa4e2a007c147001e117c2378093182d003e64c842309ea009c6c580cd01aa003c067907f01e60c82007c0271b1602fc60b800f055642d479086e6801f051c0138d8b20fe37b405f8c1700ca039c04a8d1b0dba1dcc18f8fc305c20bdc17e8787001e376c6fe81c7038637e43058d451af237cc08280d325dd03ce6f6809f0142028c6118d791bb613041bd88a281ab033460b8ddd19320354370878b196e400c32882ab055e36a46fe8ddb0426186c18182a31be618247be40d5982e051c36a86f3181202c467c805b024633e407e8732819b32646fd8147012611fc6fb87f11be102fe26884cf1bfa2c5c6fc4027828e009c60b80bf1a8a05247f08cf8817f02fc67c81571bed02fe01380a78116305a011c0950542008c1558dfd014e0bd436340b182b237da03ec0fb1a8901ee6fb8733028e05649778cf9065a42da039c4cb1be500b66ee8da9005a3e8c801402d982e30240ef8da880571f4c80182ab055e36a430d8dda804f056c6fb402583f202d40fd824d00f5005e00b8025004e0334155802d004200ac1a2807116222c0c356817e8057009c016807d005601cc0588a1280fb01cc012802d002e0c541d486cf1c2a0a24519407380fa005c0168025062a3214367402d805a106400b8027004a2c8405f8b03075201cc55740bf802e0d1401680cd017e2d940648b5f01e6035445240f3804e009415580cd002e00b405f8b65069619d431a858481ab16849db839d0c5220dc30e849b01e6277442380d481e7097c12d8d8e817f19bc356833080e738545124017802e2a3c00b80cd005a00941558ae304862b2419480bf140a112411591bb15e21d44250874117f2498403982870ab2416c57640bf802e009c5674073802e2bba015c0271659005e0168073002e00ac55f80f3155d00ae00b8671005a009c01280cd00561ab419880bf15f62c0c505818f235e065c93681430c6a18dc1a88162817f19c4066802d0d5a0cc43168025055603e405f8297144902fe016802525b21d44365810d017e0d42086c027004a2c8470a927124d903e6013802501f22c845b18449144903e601680f3a35e065c14540b1891a0092015c02d004e00940668b2f16ca02c4015826317f22dec2248a3480570094015822b146900ae5b280b1004e2cbc01280cd1f061d4478787410f6a1b2c3b583151cfe09549048be707ba0aec14380f316f5005e01280f9021a005c5b28b75016208e463140178cde033401686ad066204ac585802b004a009c5948315019a3e0c00b87511e1e2dcc3a086cb0ed639fc15d920917ce0f7414380f3814a18d40f083a701e504ae33780cd005a1ab41988027004a08e489587af0ea63e0c4a68afa821b2afc07c802500fa2ae401589f7025644aa07cc0f915762afc55c802d004a0aac066866f0d5a08fc557807d060e2a545fc92a10ad103e60168025019a03e411c810d16c20a7c33786ad02860ca47c1834f0ea2108c3a08177250e2dda0bbd03523ce02940d1889f0571050e066802d004a0aac5b0824316190436012802d0556033408681430042090c1e6864119262d920a1c02d004e009457d8b1116062fe45058163274204ae1889298821b009411c8f830ea21d041949287069e10540168027021a2fe411e8b21144a0a1c94a410d8f8a1ca4013802505562dec51983130cae0a1410f846f0bf610ea07cc02d004e009415580cd16522d7c5b8824317f22c2c5b98449145d01ce03980f90cfa1a043398a250cf2106c0bb91da81f30094039812b004e0aac06681430c120084512810d15f60a2407c410d819a00941558609004200b408682891415050e3ef87710fba1b2c3eb873d004a04ac1a0802d004e0aac066814316422d7c5b18671235e0d2c4a392091d062f9c2d083dd0d2218d427a81e1074e453441b86ab1b1e) (ReplayFast.packedGroup 6 0x1040bc81208083013c9a74023813e04a403380091be200346f7802709da07641f280df1be60b8404d81210046362c0bc81bb009e3aec23e8df5099603c49494023801a37bc00b858302d237d42068c16802300fc4474009804e004464c8009019a3512004c1290046009c0088c9922c618c4221800d1bde005c0078b970a72158c2b6800b00123ab46bc807b1be900462218027002e003c0088df50082351429c85630ada160c10a8d8b00d635e2011c0231be600346f78df708c6134a011c027042232640088df50886005c00780411a8a008c1f585831b1601ac40c8d7880d71dfc2f440419bee00340538dee8047009c6fb800d1bde118c00790670f023b6c3bb90390a8a35e40a080ff171900466fb800d0fe237ba006c00d1bea01046f88df71d4a305c235800d1bea3a9460b8027274a326402e800f0dfa1b4411a812501fa03fc0118d44801b01046f88df7004e003c2668467001a1e543c886d500d637cc0398c990dfa305c0458fe102d235146c581bb002101ce2598210801b01046f88df708ce13340068073182d00360208df11bee119c26684f5002e003c0458fe102d235146bd8d8b001a06ec07882e100221c34692830f016101ce07684fa80d737dc23393c28083010401393dc8057003c6fb84730dfa1b6c3cb86d70e261b4c36f80e1004e13ec26784d1099637e46fe8df307ca028c0158d791bba17a405f8d8a8083003c07a80fd01fe35146bc81c100d632640398f6d0e021e5c02093cb182d010601393a51bea08446fb80ed08e60102039c4771bf501ae07e8d4501fe35e4207800f00d6117c23c8897182d01ae07e8d4501fe35e40e08103020203d46fb800f172e3db47a48edb0e221b5c2f48d8b011a305c37e8473008737d46fd84e11db100e60078f452745009e01c8027193206941f88016807300e46f78027193206946c5819f1af206e40078043182e00fc07481e50e221b5404084711bed010e0138c99033e35e40d58055002e010c270847d0122057c6a2850701f62e5c25884bb1be63ab46fc84d50f3d010e0138c990356015400b8b971be2010c28184bb01223ab40af8538808700e46f784091bee01ac0138c99034a362c0cf8d790372025c0d58055002e2e5c05d8043207e0b248c08ead1b52376c6fc804b041630e43be86bd011601f2021c00f1bba03bc0f287111eae30e46fc84e30106141a01cc027193206946c5819f1af206e400b8039097202a40218ea5182d010e6f8800f01d2079438887130daa010c6d4921508d637da021d02d09722e5c9f482c305a637746ed83eb0e4500e60138c99034a362c0cf8d790372025c0078df501e2079438887150daa1e5c01c8df100d613347958043182e11a4043921500820c346d489051bb9010e6fa80391be213340138c99034a362c00780f11bee119c06a403980724ffc60b4039804e32640d28d8b033e35e40dc8017001e37d407881e50e2a1e5c38886d5035601d401c8087242a36a48128e6500822414968847721250106259807309f500e60208df4804f009c60b80431b1600e46fa8041011d00e60698d790342010c6c58027182e033c6f780171bee027c070800f007202a46f8846b0dfa1b4c36b86df0e26079446881bd1bf237b4271863f116a376c35c8ddc815311d48bb4039807203845cb84b701523ab43718df90e262342069c0431b16009c60b803901c2003c83085e88087033c6f7805d002e07dc0cc8d790086351407e81228087003c0e090390df21c0c9b7404188e637da013c041004e37d400b80cf1bde034c6fb80a5001e07842c585910d2206c40218df108ce133406ac0d50116351206ac1bb06b60044386404388f214c40214027802e033c6f780d3001e120c013808d1a8a362c1ad87111e92010c01140d381ce038c6fa8d8b03ee3a82067c0cf01c2038c0208c16819f37dc0698d45014f029c022800f08e2033a069c04501a61b8c05440d3801e3b6c389903906b635e40cc8d8a819f1bf4070908c819b03f49ef4085982e003c04286fd25a230fc7af8c9881630c846ee40118ef608d422280111ed9023e078800f0072423437e407b8f960a3a03bc841182d010e02e80ff008605d4091404380ba047c9e58178804f057c7504023a07235e2007c147004e362c0478c171bee1ccc0ac81cf19f23c94021800f04061a1c49d400f804e362c0078df5011e305c3998df702b233e47928147039e03f409081a7172e01dc97085831bf2161c0118c990072038440a92c11bde07546f9909104d101de0e6819908b60642021c0271b16023c60b87331bee056467c8f2501fa073c0078df500ee140403d8043013e06641e481908087010c6ee80271b16023c60b8733039e003c6fa80770a0201ec4d28ddb05c6160c6fc8df702b233e40118c9901c201940a38d7925c2079c6f9881511e901ee0078df5004e362c03b85831bf2140c0218ddd011e305c3998df702b233e479280fd039e008c64c80e100ca051c6f68543258e4b24173807a80ef051c0138d8b001e37d40118c99011e305c39981cf1bee056467c80431bba03f40ff820303320f646bc80b11bda1c6c6ed8b451bfa456c6d48c0900ed02c60138d8b011e305c6fb815919f2051c39981cf04060f0c7924043804e362c0478c170e66073c0078df50086140c28089af20fe003c6fa80271b16))) (q (q (ReplayFast.packedGroup 6 0x1fac78787d90cfa196c0148c2902b20cf43fb402988be1214a0d847f0051004e00683d5004e091c191801306ee36dc2a08015922e248c115890a8027003c303845f0c02174c00683d5004e091c1918015005a00e41b8803d180e00fc44786d10ef63ccc0158d3d06ae05841aa8da719ce36e417882650026149c6dd848108ee36fc3e08dbc8057117c015888e807f00fc01d8dbb19ce120423b81611b7e36f41c48d3c807b00f411889e9046e27e201ec45f007207842e9803d02e60d5c1aa804101d2223c0db86d719ee377c38981bd0086379424085271bc1010e0a39354808307845e2804107e21faa020c4810a4e30aa01ec03d01e2038c0748c2f17621fac02a8503017500f622f803902c2174c01e804100862f7c61a8c2d0bc61cec60a86ff0e02082478e878517ca0992021c5d3111e06dc36882350086178c39d8d5a80871cec6a140418ba617842f28c35036e37aa01ec45f007205840a385d3007a2f7c0dd813308ae30b201ec161028e117c2e9888f036e1b4411a803d008601042f287391a85010e26d873b111a354a020c88f0da208d4020403d846a117c0b08477007a010639c8d54807b1dec2e994068073174c1238db7185200f4074888f036e1b44004877b0bc6179471394071c3d00b60f08247068a19d41b8867d1b6e05ec61487dd0fbe09bc0888065007a03a444786cb0ee21e3436a83dd13f2291444181bd11ee37447414015801e181c22f86010ba60f541238323090a121c23f802906e20d1400a40299b6e38747108e1f009610a200ac00f0c0e121400683d5064605b40b38015198e149c6a940158646003c303847f07aa05b424384850c02174c00680150a4a003200acd0d1a1e34444198218801f00341ea8027048e0c8c6e18e2504de0ddc1b88015001e00a40b685251a2900a61238e25005235640dd8dc304620d140a38c3301d214f45da918280530d5c0b38c12801f003c2e983451c4a091c6e189e913f2089c11b8029186605b40b38d151ab21f4437f8f1d04c237a41a9908f0fd500a61a281471c4a03a4014807f1ab200ae36882350e71005619183d51c4a0dc41a28377028e091c6e1826f07c636543b78fa702ca05bc3658d151ab230cc02380f702623b6c36b801513d201fc0768e82802b0c8c1ea8e2506ee36540b28d5906e2009c00682471b8609bc00785d3068a05bc619814707c63e9c68a80f702621bfc78e93af1bd20d4c71481c71e92019c3b786cb002a423c53c401584562e1c741888301da3742007c2471b86003c1f1876d0fb219f43398a8125162b02007c3451c4a003c619816d02ce34546ac87d103763d243888015146e19cc1ac911e802b091c6e18015150208ac56040159c4a30cc0b68d1502ce35643e886f90dea3b6c07b8067048e370c02381470ce63f943ee87d50e5a0a0c1298117148a21ac19c80150b3a143c32f400f83c2051c71282471b8601d4032803d01d200a40b98d59022206ec015825106a6467c7148e1701320bb40168039158219cc2c2911f0c7a11cc0074039841608ac54086731fca231c8d187dd092a19743d982b0805b28dc76f86730c7a1612015c075182637a451b8b810ce61b22014c34506ae0d546f48ad51c5100361ea8323001a0ddc711400d87aa009c014826f028e1a043ef877107c614140de87dd0d961cb43eb873d178e195426882f500564464006806910fe4b6c428402b81e2219c4358f2a80530f5412383231b81009e191824708aa13141848319002e009c22a83231b6e0ddc1b8802910da333a014c455064636dc1b8834506ee051c22f85d300522864551841500561ca43e28f33050a195c36880ed27464b747d640298052216c667402b882a122c3948b9f050100a60a3802b082a122c394828501320194014402b9b82370c5c98889131e14942918ab7155a339c6dd85bb0842017408c84770c6a39c401a4029882a124c24587290ed61f14177828517ce496c74180ed037a1344795402788aa091c26283231b6e0ddc00b837106322374667402380161c12008c58b002d003e03287c9111d00360788f2a801337dc004852519f10026013800f1a8a03f40048df511b6305c015802c801300246f884e10022008c6fd800d1bde37dc013800f1a8a005c0048df111b6305c238853108ba03f42ee8b8d024205742c6891100c5008e013879c802300246f8847b1bf5003e0048df1001a37bc013800f172e00440188101020603fc6bc80230052305c01f80391bea010482980848083138423d8ed8807300a460b801101fe35e40068def001e414c9d14029802200a47f081691b1637d407f8d790382003c81c8f490e224d52014c01100460404018801b005200bc0048df1172e11f475188070b3e018a011c103020200c40048df1001a37bc6fb8b9708be11b40214011801a37bc6fb801108be11c403b40118252009c0118d790072004460b804f024900466c5800d1bde37dc013800f00ea00440bc86d70e2617a47888c988073008c6bc800f20723b6c36b80391fd2305a01cc027001e1bf4016d3df1931008e033800d1bde009c0118df9039201040908169182e00b46fa84cf007100b601390b7024205a460b8379001237c42708775024a0b84007805500b632646d480950dfa038436880cb1eea137489f802d1bf901060118129001237c401380170b16) (ReplayFast.packedGroup 6 0x4448d2836d0d0e003c977801f00d201ac02d802d010a00cc470406b8036024427b93e511d62eb40198159005901a6088808d00b6006c04884f702b22eb44b5405ba02e024c06f81da807f19ac08393bb00d2406200fc399072a2fbc1c9400fa34a0db49f28c95059a23ac0a6802d006608ac046803f0cd64d0429b92e3003e02445d68313001d00fe8d286b50cde0e64907803f072a01ac3c9866d0a263a1a019c22b192a0ca4189805b192201d40078d20802302ec8d2836d0d0e004413b827317fa09d461d801d005e00cc07580d901ba051422e85370a26011403b80ab827e25ca022c0b70172002c80540118d6a1a1405d80ad008a004405580e300ae049c1cf80b68157004434391a506da0484049809b07e602ac070809b234a0fb435a868506da1a1c0a280d912ee180a055c6b50cde006c05c80b70c6242aa008c6b50d0a180c34391a506da048404980ab01ca0f9c1f983ed0cde03b4317831b05ba03bc06580db01ae0fec06381dd002103be0179339020e1c6497785a10e1503b634391a506da048404980ab07e61ad4342866f1f86032c38c80e78b7a0fd2072c687234a0fb41f380c107e60db40908d5d0d6a1a1433786030b7e1c641728fc30197051407040aba34a0db409080930d6a1a1404d80e30196039429c85330cd602aa072d1a50d0e0db409080e501ce437c84580e081cf1ad434285bf234a0db43438d5d0cde002c8da871905c9039635a91f2819746941b686870cde032c11140e38b8a180a070c0c707f5032e1f78eaa815719bc35a86850d0e46941b680ab0a2e22f2055c4352031011605d91a506da048404991a50d0e0114055800b0d0e469435a868501561ad405fc4410c0502ae1b686b50cde02ac0a2901701b611740658452815700c486f845d1faa026a04fc01b003e01a69698144808b02ec05f80ad00d21ad48d286870cde038406383e907e6054404d809f05ce09f45e98bb9068e071c022805705a202da022d121179e2f2c00080e5008a02ac78c909f09822f442368ad681570aac05585770992035c5e840e1817602b434391a506da0fea05fc6b50ed102b605d91a506da19bc05680e31d4e103c07080bf271503868d2836d26321ad4342868717823414681847301c1038e8d2836d26321ad4342868702422f046828cff08d60386042815b02a6336c66283f3202e026c2e38c24815b02ec8d2836d0d0e02b404980a7010a048435a8685234a0db4343866f178234140ad815319b633141f983ef0446405c04d8eab0b8a30da056c0932242038404280ad213e048467e8bc11a06103468040ad806202b45e08d0502b6054c66d901719890386225909f015a33f45e084711a09037e27b8157013503560a981591985034e80b80cf820e383a04bc09709ed033635a8f130097012c00b40cb9f8600fa061cd03000233fc2308cfc818348d441140bf81fa1e4c81840bb8d0e02c6694801681531a1c1fc40a7870618ec238846b1bfd028e34a869707463474006409f813e498c618409f91b2052a04bc09b07fa025c0a688f8813725043f9827f04fa338a04cccd3177609f466a409787fa498a04ad3390069023e6c38bf502b23362046c017101620c2045c74f0fb247a419d40898afe3aa2043c38700c5021649c8083974e005a03fc5a104ba200a03ec11312a501ee00b8ba7120d012e0258ca280ef2ff416a407384b22472036cc61032901ae28a8862809744a484790011afe4ac40254067943a213441840658cfa1f5c3ee873d0d96017673f806d241100ae32093350055016e189822b0f8646ea02acb6b046628b2004c3f90011012e1e3900f0cde15ac847804b009e3de40848031110e14ca027c539268217845fd404b8d663b048918788808f4bc42e5404392e625744c288991331010678c8fab17e100fe1de8868802b0a3400a403d8c4e47da015c6b10ce21904481802b15cd00e62ad80528013095c004402d900220c4490402b8c4e1ef418087ac80530e8c05a817113c1009e4ae92e112bd004e31b83170f49003e23884731b763a9c6df400d8646091c013800d002600a41a0802b1b6e0ddc1918247002600a4013800d068200ac1848319001e00b42dd400f868200ac00785990b6e1ea43e28655005b18d48008016801f051c6db8371068a370c5c980390cb216dc3d787a90e5e1f1432a86570c6a003c603828508fe02240b38843005900e60a38db706e20d146e18b931d22161488f85970c6a003c2b49221180e11fc0448167005b39c440f402b862a0c4c4f84029802600340138029005635bc521402b804e00340098029048e0c8c01583771b6e372c2a084048057009c00680130e9a091c013800d002600a48248323147e291c42f83171b6e333c1b840298e9a2762009c00d004e0c8c014802b045e217c009402b804e003419180291086004a014c247068208cc41f801390621faa007c5d309a203b444693a31b7a1b442f28f3305e6369a006c027048e0c8c1ea800d001e180430385d3002600a40a3802d06e20d140158d851f4e05940b78ce71a7a301c07b803b08be4ec476d86d7010203040619185107a11ec6de402b804e0034007860700260c8c1ea86010ba600a413787eb00563f9c27a83f0805b0f541918d91048e36dc3f5802b848e07dc10081408053091c1bb8db704de00541f1876b0eda)) (q (ReplayFast.packedGroup 6 0xc403186ad15b200cc6298b3c80672a9418b87a10026125c57e8b3f14c232244d8400980620f64019836f001100ce0188067154a24e40898033211e2ce2019caa5074e0f347c2878f15f900c60258b1480132b6403380630d5a0f5c0048b3c805f49bc9328a56805b053c94c8a98804f0a047c1820f05e20edc201826480472bac516849714ed007e2158052803b18d444e801680374b1400b40158b660032008cfb105bd003e30f84170c45001e02f80510911000e0f680068003000435a8685003602ec00185fd0095000e8d2836d00f61ad4090807d0006258400880671e26003c4b140118a7e109c68f400fa34a1a1c4aa832712c2256c1b6807b00fa0aa45fb88288007000c8d2836d0d6a1a14343800f08ee180a007c023004d000e8d2836d0d0e1ad47898c2500064064289895c80071a1c8d2836d0d6a1a140908f1308b210fc00e909b184a01ec03e82590cde17740078003018e14bc0a28f7901b2005418f8011002d000e84d83f307de000c414401b800202ec4a9401590d221f2008c6b50d0a17ec8d2836d0d0e19bc06980cf028a422c06d80d70b15003e5df8cf102b60354069808e800303340004003887210fc02c88aa8003004400786b5224e1a1405d91a506da048400d91a506da1a1c00092ef0066000c05d81210022003c35a91270cde378c00f824701360f9c7e18925028a00bc01880f50a2e041c979866d002a16c401a8609041a1d945dd827b19a1007e0008011017600cc001801f001d00566698cf5002a0dec046401f8d0e469441186b506da449c090800b003e0f9c18d8088802b00545e0401f8802007c7bc40159a0a056c66d400180661a1c8d280bb06da048400886b5001e449c22f867907b200b400a82ab007e01dc00080c70fa60fec5e0403fa34a0db409086b50cde0b440058687008a0b3c75a4035978609ec6724015818e117c1238015177e33c466c8cc3037615143cd81e8805b469405d836d0242004435a800f0d0a449c00dc687009a0964243847f000200b415580770186006c12b897d06c22672019d1a501760db400786b50d0a1a1c019847f0446074c2b581fe806702ec00780110d0e469435a912706da04841f9866f0066091c04d827704e63c5400e8513007d00ce05d80030d0e469400786b5224e00441b6812107e6007c923803500660fbc22f804517fa026402b800117ee016c6828cc51782054c44b405b84ae265a02bc687234a1ad41b6812107e60fbc022866f05a1011604d827704e601dc805801d017100d680b8fbf003d00ce8d283ef0d6a449c34286870cde00cc11185370a26006c01a9035137d00d68d2824707de0fcc1b681210d0e151c01a8073013609dc139801d007f02dc05540358c66049a019c66f0d0e46941b686b50d0a449c09083f307de0fa423f844f003e00cc123803504960cdc02b803f121219b4815861920f500fe8d283e90a563aa201ac66f084a3aa2019c66f013609dc13982751ed600741ba80450de201dc09f8a6a803f00bc61b82730135000e8d280bb06da04840088003001d006e5fb89be80071a1c8d2801f07321ad4893868506da19bc1df8e370036308c5698c93048e01b41c980031965008e9778022805b091c4148cf119de33ac3f88cec804709ac29c40038cd619a419a8333203211fc23b844f01362ffc0018060803f09dc60183050fc9004600780bb0021006e00586b5077e04e456986ef190500468d2836d0fea005c2b5908f1afe22841e38580801f02ec8d2836d0d6a1a1c3378685002202a400781cb003e262c475801b04ae112c05384e1213e114c78c82d90451007e2e3860280372394089897c801f1ad4342800f001602fa007d1a506da003c02680a902221a1c00f84f713164f9400d8097005a125c472401b8036076c4c5802327c9006e05b801b202d008e0948157005a239433b82da803f46941b6804d014a1a1c18583f3017a02dc3fc801b1316007c7e18144803f04449f280c7082600540ce88f2801f04448d2836d0d0e003c18583f30126007c01180c727ca00b40198287006a023496c87510e5a0fec96d4035a34a0f9c1f683930fca042c9a081d903a2064a011c01f234a003c1f383ed06da1a1c977802322f20e4a011d1a5001e0db4343801f0d6a1a1401f8603234a0db435a86850d0e19bc7e181450a2e039c336401fa34a003c1f383ed0d6a1a141b686870c0618bc670801f0046016c01a801b1179016e8d286b506da1a1c01788bc806b469435a86850c0618bc34383e707da030433786eb078a168444a92c30e3200d2011d2ef052a0e443358669020e4064037809f2485007e8d286b50d0a180c18d83e70952469435a86850c060c6c34383e707da030400f802317ee0812011d1a50d6a1a143018c7500de18bc34383e707da030433786eb112a4b0c04a401f8d6a1a14301862f0d0e007400d86eb066e01fc2bf8538801f1ad4342800f0046180a007c0a9022246941b68687001e0a1c00f80330126025a019d3e5005a08ac6008751230e239200fc00f01521ad48d2836d0d0e19bc00f8033202e3de443440338cde1a1c35a91a506da1a14054800f003e0e6497780a1005e006c018810722762ffc2d08602803f00fc45e802f003600c428b82a1054e02449f288eb01ba13dc22e866d00f21684235846311e630941d7400f8152) (q (ReplayFast.packedGroup 6 0xd044a38b22801b1abc5d3800c801f1abc5d38acd128e2932002cba7001214f400280190006047433e87d71e1e01142d987df0ee21f543aa875b0c121e3408a801b14a2295c404800e80371f5c7878ba70d5e251c3f740198ce2189c01b4015a2ca006400a8ba70006006c00e8861106100763eb8f0f0d5e2e9c4a392d91421006e3578ba714a2251c57c4019802a1abc5d38003001b09c454c400b8006002c33c875f003245941d28d4f00190066002889b0ebd002e5d382cb001618c46a788310032140c04e400f8352232c1758f04800f2d3c11c8a66800b01c4001c003070e006c0418003000a12f40214005800a006c1978016800b1ac400180532562007c0108b8b005616843138679077e007471b84470ce200140418f19026e0dcc020800f07e624147e18b490236011c0d6860510ae14ac003401f80061ac41df86a51c6e19c41cc808300da00f436c401d8d4e13c43524003802e00740cd801d021e000c00f900080071ac41e38fc30005007e35881f90742007c8e48aa11e05007600d801c803f0bf4068401d810601244e24015802e19f45d380c4802319bc651908f0ad640048948355009e1892004c0150012004400b802d023a1abc00e80231a7e007c112811d0cfa1f5c7878f83133d007e35786710072007c02986690b4612fc71a8d4080472bf4194867d23461f5c0888f0f0eb60cec1128053005226c200ec6af0c5e19c487c4011802a0024008802d00c6005c019802305820e6c08e8363003a17ca011c11d006619f43eb875b1e1e1d34112823300460094773811100522572012c74d04662822011c11d00660b5c33d801d874619f43ee86cb0d5e46a455a8cc909ea447c329830b0c6a158403882932079004600b8011005a021c1cf801d0c560e1c01191d10949008e08e8049131a250c0fd8b4e803b00741c3811d00462c142cb8ffd1411008e08e8329004619f46b787d71e1e0cec11280af004a2712011c329144e19f428f87d4803b0e1c5b48d6f1455004695880168013005400880091682005c5a98025139500460048b41002a008c013862b119e007461b8229002e272c5a980a3016602d41258ba90022081c1904027939607cc5a94023801200540168b6f003a2dac0118b27145a0c5c453928f1c5e18dc3d787710e5e1d4c4598f85037a009a011c009005a015400ec62f0ce2272c1d1901f16c9005601680090046007400a88cf168200bc0188b65113a0f441e7858103de272a018ca77164e18d4018803517aa3c3c9188f9715d604f44e540358c6a29dc18a8035074e2e141ee4035802e19c401a8627139600de1ce901e806b1abc181864f0d5215bc2c44031919e192c3268b65211e1abc1e886a10b0231744e5402f8012003200ac023002a00b400e8009005e00c4033822b0306022c41686350e7e2b6415a8287087900c6006802f0062014c78c80c500a6089433e85850fae18d439e82b5050e34dc21e8070806339140188225045600e402640319c8a20b4062867d0b0a00c43eb863514222b3439e843d050e42fa018c0650cfa00dc0264015804600741bc802d14c2295c00a8a71005e27945338e4514e619cc7f288c70d921f5c3ee87df14ea3c3c3968771007222cc11281bd105a04b41a1828505e2055401d80e9076e3dcc04040158046002400a401d801200b400e800d006a012c0298039005e3914026803114ea231c5394031845600c401f404d9456231c514404b806a29dc5848b27062a48c40b58b6f0b4210ac5a94035844a00d453b8b09164e3e0c18a875102d61d04365805d16dd00d611280350062294201ac035007f2be406280171aea19f201ac22500633e0c3a987df006100765308b1515fa00b40048b410652019c6e38183074e0072011c02d0012008c4d88063097a2cd2018c0c50cf9008e0188023006a00fc025804d097a25cc028822b14490146416899a809b02bc112882d15c5012e08e867d00861f5c25e8f0f015e0894022cf83105a2b1a01fc023006a0efc1cc803f1a9e02bc1128045105a265a022c39904f2327c0fc82bd2722091201fc3bf004641ec31a8a25030629ba01ac671000a312431a8023006a28240c18a50806b337400b811d0cfa1f5c7878f83044a014c01c801f083e12fa011c67114ee28b40118c490c6a001458492d90ea21b2c9364005a2ca00140df402380460a7c7228b52806300c453b8a2d16d60c4c2458287082a1ca496d8251006a2bac216928f16de19042288880806b122c143912f16120ca4246885d16de4e7414f403180620ba43a64031944e29c41158183105a18d46248ae4805b21dc009c831002d00260048013005a000454c402d93ea49dc18b83d9249617ec0168aa9072e2612009c0090062004c93b8b5f00672324418401380260c5c94c80171e5e4aa41008b508027004c0898a25255249dc5148a27089a00d417440138d5a403c93b8f1300660dac0098a27140628a4193855913ca00d6510839712b9004e3568f13201e49dc019836b0cde0c5c01a8b6715ca004c24b87a116d229c41568b04806b49dc18b86ad1e2600cc11992990b6e005c48f8f2f254e07dc4e3403380f6250c4a28317112100c6000800900621ab4508893124ee403c7898b2306d62c941198595116e2b32018c0172552000493b8b2514222c8c089836080131ab40048ec100ce) (ReplayFast.packedGroup 2 0x17174e000c00080b1002e002422f80110007001446780128003005c000908f20020e9c31a813b062e2572000c001115a004a000c0010006272a002c017001600141d18831235220e2002c00b174e000c00a811d0cfa1f5c787800f001a001400c8a711f2e0324003401980062e9c08e867d0d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31998 : (runProg 6 (evenMask 217) (s31998,get4 s31998 0) p31998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h56 h64 h72 h84 h90 h106 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3988 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u72 72),(R (R Z5091 u38 38) u84 84),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1656,(R Z6789 u108 108),Z1656,Z1656⟩,⟨(R (R Z2714 u84 84) u120 120),Z7607,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z163,(R Z4290 u90 90),Z163,Z163⟩,⟨(R (R Z992 u28 28) u52 52),Z5298,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1856,Z6900,Z1856,Z1856⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4754 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R (R Z5535 u38 38) u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z7101,Z2061,Z2061⟩,Z3430⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4940 u14 14) u90 90),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5958,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,(R Z7359 u28 28),Z2488,Z2488⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5140 u38 38) u45 45) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,(R Z6816 u52 52),Z1706,Z1706⟩,⟨(R Z2769 u125 125),(R Z7692 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4356,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5348 u90 90),Z1070,Z1070⟩,⟨Z1905,(R Z6982 u28 28),Z1905,Z1905⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4792 u48 48) u90 90),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5625 u45 45) u48 48),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z7153,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3501⟩,⟨⟨Z684,(R (R Z4972 u14 14) u48 48),Z684,Z684⟩,⟨(R u126 Z1542 126),(R Z6550 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2538 121),(R Z7470 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4126 u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R (R Z5200 u45 45) u90 90),Z897,Z897⟩,⟨(R Z1764 u106 106),(R Z6847 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u127 Z2862 127),(R (R Z7744 u28 28) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4524 u38 38) u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R Z5403 u90 90),Z1106,Z1106⟩,⟨(R Z1972 u110 110),Z7038,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3322⟩,⟨⟨(R u107 Z535 107),(R (R Z4876 u45 45) u48 48),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5685 u45 45),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u42 Z2258 42),(R Z7211 u108 108),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R (R Z5008 u14 14) u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,Z6735,Z1585,Z1585⟩,⟨Z2592,(R Z7518 u108 108),Z2592,Z2592⟩,Z3825⟩⟩,⟨⟨⟨Z87,(R Z4224 u45 45),Z87,Z87⟩,⟨Z941,(R Z5250 u45 45),Z941,Z941⟩,⟨Z1819,Z6884,Z1819,Z1819⟩,⟨(R u121 Z2951 121),(R Z7799 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4734 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5460 u38 38),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z7080 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375⟩,⟨⟨Z575,(R (R Z4915 u14 14) u84 84),Z575,Z575⟩,⟨(R Z1391 u123 123),(R (R Z5818 u45 45) u48 48),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R Z7253 u28 28) u108 108),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,Z3609⟩,⟨⟨Z758,(R Z5061 u84 84),Z758,Z758⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6754 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2645,Z7580,Z2645,Z2645⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z5107 u45 45) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z6796 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7616 u52 52),Z2719,Z2719⟩⟩,⟨⟨Z182,(R Z4308 u90 90),Z182,Z182⟩,⟨Z1032,(R Z5314 u90 90),Z1032,Z1032⟩,⟨(R Z1866 u108 108),Z6910,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u65 Z428 65),(R (R Z4761 u48 48) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5564 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2080 u72 72) u120 120),Z7107,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3447⟩,⟨⟨Z631,(R (R Z4946 u14 14) u90 90),Z631,Z631⟩,⟨Z1485,(R Z6022 u52 52),Z1485,Z1485⟩,⟨(R (R Z2501 u108 108) u110 110),Z7412,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4058 u14 14) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z873,(R (R Z5167 u45 45) u84 84),Z873,Z873⟩,⟨(R Z1735 u38 38),(R Z6829 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2806 126),(R Z7703 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4422,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1075,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1075,Z1075⟩,⟨Z1920,(R Z6993 u28 28),Z1920,Z1920⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z493,Z4807,Z493,Z493⟩,⟨(R u57 Z1242 57),(R Z5632 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7167 u108 108),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3509⟩,⟨⟨Z692,(R (R Z4984 u14 14) u48 48),Z692,Z692⟩,⟨Z1554,Z6713,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4138 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z5206 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1789 u43 43),(R Z6859 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u127 Z2866 127),(R (R Z7752 u28 28) u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4628 u45 45),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5424 u48 48),Z1114,Z1114⟩,⟨Z1977,Z7044,Z1977,Z1977⟩,Z3333⟩,⟨⟨Z547,(R Z4884 u48 48),Z547,Z547⟩,⟨(R Z1363 u28 28),(R Z5691 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R Z7223 u108 108),Z2334,Z2334⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R Z5032 u14 14) u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1590,Z6739,Z1590,Z1590⟩,⟨Z2607,(R Z7526 u28 28),Z2607,Z2607⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4230,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,(R (R Z5261 u38 38) u48 48),Z956,Z956⟩,⟨Z1825,Z6888,Z1825,Z1825⟩,⟨(R u121 Z2962 121),(R Z7812 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4738 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5484 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z7086,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨Z583,(R Z4922 u14 14),Z583,Z583⟩,⟨Z1427,(R Z5824 u45 45),Z1427,Z1427⟩,⟨(R u107 Z2432 107),Z7273,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3614⟩,⟨⟨(R Z783 u48 48),(R Z5067 u84 84),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1638,Z6759,Z1638,Z1638⟩,⟨Z2655,(R Z7586 u52 52),Z2655,Z2655⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z5119 u45 45) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6802 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7628 u52 52) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4338 u45 45),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1051,(R Z5321 u90 90),Z1051,Z1051⟩,⟨Z1871,Z6948,Z1871,Z1871⟩,(R u126 Z3203 126)⟩,⟨⟨Z440,Z4769,Z440,Z440⟩,⟨Z1193,(R Z5570 u48 48),Z1193,Z1193⟩,⟨(R u57 (R u42 Z2093 42) 57),Z7123,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3471⟩,⟨⟨Z646,(R Z4952 u14 14),Z646,Z646⟩,⟨(R Z1496 u125 125),Z6322,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7434 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4076 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z878,(R (R Z5173 u48 48) u84 84),Z878,Z878⟩,⟨Z1750,(R Z6835 u108 108),Z1750,Z1750⟩,⟨(R u126 Z2818 126),(R Z7714 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z291,Z4446,Z291,Z291⟩,⟨Z1082,(R (R Z5391 u45 45) u90 90),Z1082,Z1082⟩,⟨Z1954,(R Z7000 u28 28),Z1954,Z1954⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R Z517 u43 43),(R Z4830 u45 45),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u121 Z1277 121),Z5639,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),(R Z7192 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3517⟩,⟨⟨(R Z702 u110 110),(R (R Z4994 u14 14) u45 45),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1559,Z6720,Z1559,Z1559⟩,⟨Z2556,Z7505,Z2556,Z2556⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4165 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R Z5227 u45 45),Z917,Z917⟩,⟨Z1794,(R Z6865 u108 108),Z1794,Z1794⟩,⟨(R u56 Z2888 56),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4650 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1119,Z5437,Z1119,Z1119⟩,⟨(R u7 Z1987 7),Z7054,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351⟩,⟨⟨Z553,(R (R Z4904 u14 14) u84 84),Z553,Z553⟩,⟨Z1370,(R (R Z5727 u38 38) u45 45),Z1370,Z1370⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7236 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u71 Z739 71),(R (R Z5038 u14 14) u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1595 127),Z6743,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2612,Z7547,Z2612,Z2612⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5286 u45 45),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7827 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4744 u14 14) u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5490 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z7091 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨Z593,(R (R Z4926 u14 14) u38 38),Z593,Z593⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5838 u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2437 127),(R Z7283 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3619⟩,⟨⟨Z790,(R (R Z5075 u84 84) u90 90),Z790,Z790⟩,⟨Z1646,(R Z6775 u108 108),Z1646,Z1646⟩,⟨(R Z2663 u123 123),(R Z7590 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4024 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5125 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6810,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2758,(R (R Z7650 u28 28) u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4343 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,(R (R Z5344 u45 45) u90 90),Z1058,Z1058⟩,⟨Z1899,(R Z6961 u28 28),Z1899,Z1899⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨Z467,Z4780,Z467,Z467⟩,⟨Z1203,Z5596,Z1203,Z1203⟩,⟨(R u121 Z2126 121),(R Z7141 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3491⟩,⟨⟨Z679,(R (R Z4958 u14 14) u45 45),Z679,Z679⟩,⟨(R u126 Z1530 126),(R Z6442 u52 52),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2516 57),(R Z7448 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4096 u14 14) u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z5179 u84 84),Z882,Z882⟩,⟨(R Z1759 u106 106),(R Z6841 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2828 56),(R (R Z7728 u52 52) u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4488 u48 48),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5397 u48 48) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z7019,Z1963,Z1963⟩,Z3317⟩,⟨⟨(R u107 Z523 107),(R Z4841 u45 45),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1296,(R (R Z5680 u45 45) u48 48),Z1296,Z1296⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7200 u52 52),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5004 u14 14) u38 38) u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,Z6731,Z1580,Z1580⟩,⟨(R (R Z2585 u54 54) u58 58),Z7513,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4176 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,(R Z5240 u48 48),Z928,Z928⟩,⟨(R u107 Z1805 107),(R Z6874 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2939 57),(R Z7778 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4666 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1125,(R Z5446 u45 45),Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z7068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357⟩,⟨⟨Z561,(R (R Z4908 u14 14) u84 84),Z561,Z561⟩,⟨Z1381,(R (R Z5734 u38 38) u48 48),Z1381,Z1381⟩,⟨Z2401,(R Z7246 u52 52),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u71 Z746 71),(R (R Z5057 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z6749,Z1606,Z1606⟩,⟨(R Z2635 u52 52),(R (R Z7562 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩⟩,⟨⟨⟨Z158,(R (R Z4285 u48 48) u90 90),Z158,Z158⟩,⟨Z971,(R Z5292 u48 48),Z971,Z971⟩,⟨Z1848,Z6896,Z1848,Z1848⟩,⟨Z3071,(R (R Z7844 u52 52) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R Z4749 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5513 u45 45),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2049 56),(R Z7097 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3424⟩,⟨⟨(R Z597 u108 108),(R Z4932 u14 14),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,(R Z5845 u48 48),Z1447,Z1447⟩,⟨(R u127 Z2441 127),(R Z7322 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3635⟩,⟨⟨Z800,(R (R Z5082 u84 84) u90 90),Z800,Z800⟩,⟨Z1652,Z6782,Z1652,Z1652⟩,⟨Z2695,(R Z7594 u28 28),Z2695,Z2695⟩,(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u72 72),(R (R Z5094 u45 45) u84 84),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1657,Z6793,Z1657,Z1657⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7608 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z164,(R Z4291 u90 90),Z164,Z164⟩,⟨(R (R Z995 u28 28) u52 52),Z5299,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1857,Z6903,Z1857,Z1857⟩,Z3115⟩,⟨⟨(R u65 Z422 65),(R Z4755 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R (R Z5559 u45 45) u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z7102,Z2067,Z2067⟩,Z3443⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4941 u14 14) u38 38) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1475,Z5962,Z1475,Z1475⟩,⟨Z2489,Z7398,Z2489,Z2489⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4052 u14 14) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z5141 u38 38) u48 48) u84 84),Z859,Z859⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,⟨(R Z2770 u125 125),(R (R Z7693 u28 28) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4380 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5350 u90 90),Z1072,Z1072⟩,⟨Z1911,Z6985,Z1911,Z1911⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4793 u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5626 u45 45),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z7154 u108 108),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3503⟩,⟨⟨Z686,(R Z4975 u14 14),Z686,Z686⟩,⟨(R u126 Z1546 126),(R (R Z6562 u28 28) u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z7479 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4128 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R (R Z5201 u48 48) u90 90),Z909,Z909⟩,⟨Z1765,Z6849,Z1765,Z1765⟩,⟨Z2863,(R Z7747 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4526 u38 38) u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5406 u90 90),Z1108,Z1108⟩,⟨(R Z1974 u110 110),Z7039,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3323⟩,⟨⟨(R u107 Z538 107),(R Z4877 u45 45),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5687 u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2262,Z7216,Z2262,Z2262⟩,Z3534⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1586 127),Z6736,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2598,(R Z7520 u52 52),Z2598,Z2598⟩,Z3826⟩⟩,⟨⟨⟨Z88,(R Z4226 u48 48),Z88,Z88⟩,⟨Z942,(R Z5251 u48 48),Z942,Z942⟩,⟨Z1820,Z6885,Z1820,Z1820⟩,⟨(R u121 Z2952 121),(R Z7801 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4735 u14 14) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5481 u45 45) u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z7082,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3376⟩,⟨⟨Z577,(R (R Z4916 u14 14) u84 84),Z577,Z577⟩,⟨(R Z1392 u123 123),(R (R Z5819 u45 45) u48 48),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2428 107),(R Z7254 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3610⟩,⟨⟨(R Z779 u14 14),(R (R Z5062 u38 38) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6755,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7581,Z2646,Z2646⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3996,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z5108 u48 48) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z6798,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R Z7621 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4316,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1044,(R (R Z5316 u38 38) u90 90),Z1044,Z1044⟩,⟨(R Z1868 u108 108),(R Z6915 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z430 65),(R Z4762 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5566 u48 48),Z1182,Z1182⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z7114 u108 108),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3449⟩,⟨⟨Z632,(R (R Z4947 u14 14) u90 90),Z632,Z632⟩,⟨Z1487,Z6030,Z1487,Z1487⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7413 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4060 u14 14) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z875,(R (R Z5168 u45 45) u84 84),Z875,Z875⟩,⟨Z1739,Z6831,Z1739,Z1739⟩,⟨(R u126 Z2807 126),Z7705,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4438 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1076,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1076,Z1076⟩,⟨Z1923,(R Z6994 u28 28),Z1923,Z1923⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨Z499,Z4809,Z499,Z499⟩,⟨(R u57 Z1248 57),(R Z5633 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),(R (R Z7168 u52 52) u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3510⟩,⟨⟨Z695,(R Z4985 u14 14),Z695,Z695⟩,⟨Z1555,Z6714,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z7494,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5209,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),(R Z6861 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u127 Z2868 127),(R (R Z7755 u28 28) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4630 u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z5425,Z1115,Z1115⟩,⟨(R u7 Z1981 7),Z7046,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3335⟩,⟨⟨Z548,(R Z4885 u48 48),Z548,Z548⟩,⟨(R Z1364 u28 28),Z5703,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,(R Z7225 u52 52),Z2336,Z2336⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R Z5034 u14 14) u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1591,Z6740,Z1591,Z1591⟩,⟨Z2608,(R (R Z7527 u28 28) u108 108),Z2608,Z2608⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5263 u38 38),Z958,Z958⟩,⟨Z1827,Z6889,Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R (R Z7813 u52 52) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4739 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5486 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z7087,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨Z584,(R Z4923 u14 14),Z584,Z584⟩,⟨Z1430,(R Z5826 u45 45),Z1430,Z1430⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7274 u108 108),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3615⟩,⟨⟨Z785,(R Z5069 u84 84),Z785,Z785⟩,⟨Z1640,(R Z6760 u108 108),Z1640,Z1640⟩,⟨Z2658,Z7587,Z2658,Z2658⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4006 u38 38),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z5120 u48 48) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z6804 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2752,(R Z7630 u52 52),Z2752,Z2752⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4340 u45 45),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1053,(R Z5327 u90 90),Z1053,Z1053⟩,⟨(R (R Z1893 u38 38) u45 45),Z6952,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u42 Z456 42),Z4771,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u56 Z1195 56),Z5579,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7124 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3472⟩,⟨⟨Z647,(R Z4953 u14 14),Z647,Z647⟩,⟨(R Z1497 u125 125),Z6358,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,Z7437,Z2507,Z2507⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4080 u14 14) u38 38),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z879,(R (R Z5174 u48 48) u84 84),Z879,Z879⟩,⟨Z1751,(R Z6837 u52 52),Z1751,Z1751⟩,⟨(R Z2821 u120 120),(R Z7716 u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z292,Z4450,Z292,Z292⟩,⟨Z1088,(R (R Z5392 u45 45) u90 90),Z1088,Z1088⟩,⟨Z1957,Z7016,Z1957,Z1957⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z518 u43 43),(R Z4831 u48 48),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u121 Z1279 121),Z5645,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7195,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3519⟩,⟨⟨(R Z703 u110 110),(R (R Z4995 u14 14) u48 48),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1575 u63 63),(R Z6721 u28 28),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨Z2560,(R Z7508 u108 108),Z2560,Z2560⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z921,(R Z5228 u48 48),Z921,Z921⟩,⟨(R u107 Z1796 107),Z6866,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4654 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5438,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z7055,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352⟩,⟨⟨Z555,(R (R (R Z4905 u14 14) u84 84) u90 90),Z555,Z555⟩,⟨Z1372,(R (R Z5730 u38 38) u45 45),Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),Z7240,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z740 71),(R (R Z5040 u14 14) u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1597 127),(R Z6744 u108 108),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2613,(R Z7548 u108 108),Z2613,Z2613⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z5287 u45 45),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z6893,Z1836,Z1836⟩,⟨(R u57 Z3020 57),(R (R Z7828 u52 52) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4745 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5492 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2024,(R Z7093 u52 52),Z2024,Z2024⟩,Z3390⟩,⟨⟨(R Z594 u108 108),(R (R Z4929 u14 14) u45 45),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5839 u48 48),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),(R Z7287 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3620⟩,⟨⟨Z791,(R (R (R Z5077 u38 38) u84 84) u90 90),Z791,Z791⟩,⟨Z1649,(R Z6777 u52 52),Z1649,Z1649⟩,⟨(R Z2664 u123 123),(R Z7591 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5130 u45 45) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6811,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2761,(R (R Z7683 u52 52) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4344 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z5345 u48 48) u90 90),Z1060,Z1060⟩,⟨Z1900,Z6964,Z1900,Z1900⟩,(R u127 Z3245 127)⟩,⟨⟨Z477,(R Z4784 u90 90),Z477,Z477⟩,⟨Z1210,(R (R Z5600 u38 38) u45 45),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z7145,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3495⟩,⟨⟨Z680,(R (R Z4959 u14 14) u48 48),Z680,Z680⟩,⟨(R u126 Z1535 126),(R Z6526 u52 52),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5181 u84 84),Z884,Z884⟩,⟨(R Z1760 u106 106),(R Z6843 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 Z2829 56),(R Z7732 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z296 u72 72),Z4494,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5398 u48 48) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,(R Z7020 u52 52),Z1966,Z1966⟩,Z3318⟩,⟨⟨(R u107 Z526 107),(R Z4842 u48 48),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5681 u45 45),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7203,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3527⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5005 u14 14) u38 38) u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,Z6732,Z1581,Z1581⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7514,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4184 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z935,Z5241,Z935,Z935⟩,⟨(R u107 Z1808 107),(R Z6876 u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2941 57),(R Z7780 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4674,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z5447 u48 48),Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z7069,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359⟩,⟨⟨Z564,(R (R (R Z4910 u14 14) u38 38) u84 84),Z564,Z564⟩,⟨Z1384,(R (R Z5736 u38 38) u48 48),Z1384,Z1384⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),Z7247,(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R Z5058 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨Z2640,(R Z7568 u28 28),Z2640,Z2640⟩,Z3861⟩⟩,⟨⟨⟨Z160,(R (R Z4286 u48 48) u90 90),Z160,Z160⟩,⟨Z973,(R Z5293 u48 48),Z973,Z973⟩,⟨Z1850,(R Z6897 u108 108),Z1850,Z1850⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7845 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4751 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5514 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2052 u38 38) u48 48),Z7098,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3425⟩,⟨⟨(R Z598 u108 108),(R Z4933 u14 14),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1461,(R Z5848 u48 48),Z1461,Z1461⟩,⟨(R u127 Z2443 127),(R Z7330 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3642⟩,⟨⟨Z803,(R (R Z5084 u84 84) u90 90),Z803,Z803⟩,⟨Z1653,(R Z6783 u28 28),Z1653,Z1653⟩,⟨Z2700,(R (R Z7595 u28 28) u52 52),Z2700,Z2700⟩,(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u72 72),(R (R Z5095 u48 48) u84 84),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1658,Z6794,Z1658,Z1658⟩,⟨(R (R Z2717 u84 84) u120 120),Z7613,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z165,(R Z4292 u90 90),Z165,Z165⟩,⟨(R (R Z996 u28 28) u52 52),Z5301,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1860,Z6905,Z1860,Z1860⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨(R u65 Z424 65),(R (R Z4757 u38 38) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5560 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2078 u72 72),(R Z7103 u108 108),(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3445⟩,⟨⟨Z628,(R (R (R Z4944 u14 14) u45 45) u90 90),Z628,Z628⟩,⟨Z1476,Z6002,Z1476,Z1476⟩,⟨Z2490,Z7400,Z2490,Z2490⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4056 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R (R Z5165 u45 45) u48 48) u84 84),Z864,Z864⟩,⟨(R u42 Z1720 42),(R Z6825 u108 108),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2771 u125 125),(R (R Z7695 u28 28) u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z247,(R Z4394 u48 48),Z247,Z247⟩,⟨Z1073,(R (R Z5355 u45 45) u90 90),Z1073,Z1073⟩,⟨Z1914,(R Z6988 u108 108),Z1914,Z1914⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4800,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1235,(R Z5627 u45 45),Z1235,Z1235⟩,⟨(R u46 (R u42 Z2149 42) 46),Z7155,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3505⟩,⟨⟨Z689,(R Z4979 u14 14),Z689,Z689⟩,⟨(R Z1547 u90 90),(R Z6594 u52 52),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2542 121),(R (R Z7484 u52 52) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5202 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R Z6852 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2864,(R Z7749 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4622 u45 45) u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1110,(R Z5410 u90 90),Z1110,Z1110⟩,⟨(R Z1975 u110 110),Z7040,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3326⟩,⟨⟨Z540,(R Z4878 u45 45),Z540,Z540⟩,⟨Z1341,(R Z5688 u48 48),Z1341,Z1341⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z7217 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,Z3545⟩,⟨⟨(R u7 Z720 7),(R (R Z5030 u14 14) u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1588 127),Z6737,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2599,(R Z7523 u28 28),Z2599,Z2599⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4228 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z5256,Z943,Z943⟩,⟨Z1822,Z6886,Z1822,Z1822⟩,⟨(R u121 Z2953 121),(R Z7808 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4736 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5482 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z7083,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378⟩,⟨⟨Z578,(R (R Z4917 u14 14) u84 84),Z578,Z578⟩,⟨(R Z1393 u123 123),(R (R Z5821 u45 45) u48 48),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2429,(R Z7261 u108 108),Z2429,Z2429⟩,Z3611⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5065 u45 45) u84 84),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1633,Z6756,Z1633,Z1633⟩,⟨Z2649,Z7583,Z2649,Z2649⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3998,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5111 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z6799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7623 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z189 u72 72),Z4318,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1046,(R (R Z5319 u45 45) u90 90),Z1046,Z1046⟩,⟨(R Z1869 u108 108),(R Z6936 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z431 65),(R Z4764 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u56 Z1189 56),(R Z5567 u48 48),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R Z2082 u72 72) u120 120),Z7120,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3469⟩,⟨⟨Z635,(R (R Z4948 u14 14) u90 90),Z635,Z635⟩,⟨Z1490,Z6138,Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),Z7416,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4064 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z876,(R (R Z5170 u45 45) u84 84),Z876,Z876⟩,⟨Z1741,Z6832,Z1741,Z1741⟩,⟨(R u126 Z2815 126),(R Z7708 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4440 u45 45),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1077,(R (R Z5371 u38 38) u90 90),Z1077,Z1077⟩,⟨Z1951,(R Z6996 u28 28),Z1951,Z1951⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z514,(R Z4819 u48 48),Z514,Z514⟩,⟨(R u121 Z1274 121),(R Z5634 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2228 107),(R Z7178 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3512⟩,⟨⟨(R Z700 u110 110),(R Z4987 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1556,Z6717,Z1556,Z1556⟩,⟨(R u121 Z2550 121),(R Z7497 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),(R Z5214 u45 45),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1791 u43 43),Z6863,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u127 Z2869 127),(R (R Z7759 u28 28) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4632 u45 45),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,(R Z5435 u45 45),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z7049 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3339⟩,⟨⟨Z550,(R Z4887 u48 48),Z550,Z550⟩,⟨(R Z1365 u28 28),(R (R (R Z5725 u38 38) u45 45) u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z7227,Z2339,Z2339⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R (R Z5036 u14 14) u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1592 127),Z6741,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2610,(R (R Z7529 u28 28) u52 52),Z2610,Z2610⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4248,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5264 u38 38),Z961,Z961⟩,⟨Z1829,Z6890,Z1829,Z1829⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7823 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4740 u14 14) u38 38),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5488 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z7088,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨Z586,(R Z4924 u14 14),Z586,Z586⟩,⟨Z1439,(R Z5830 u45 45),Z1439,Z1439⟩,⟨(R u107 Z2434 107),Z7275,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3616⟩,⟨⟨Z787,(R Z5071 u84 84),Z787,Z787⟩,⟨Z1643,(R Z6762 u52 52),Z1643,Z1643⟩,⟨(R Z2660 u123 123),(R Z7588 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4018 u45 45),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z5121 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6807,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2755,(R Z7639 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4341 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z5333 u48 48) u90 90),Z1054,Z1054⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6955 u108 108),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u42 Z460 42),(R Z4777 u48 48),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u56 Z1197 56),(R Z5590 u45 45),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7126 u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3475⟩,⟨⟨Z649,(R Z4954 u14 14),Z649,Z649⟩,⟨(R Z1498 u125 125),(R Z6394 u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7442 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4092 u14 14) u45 45),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z880,(R (R Z5176 u48 48) u84 84),Z880,Z880⟩,⟨Z1754,Z6838,Z1754,Z1754⟩,⟨Z2825,(R Z7723 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4484 u45 45),Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5393 u45 45) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,Z7017,Z1960,Z1960⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z519 u43 43),Z4832,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1280 121),(R (R Z5655 u38 38) u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7197,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3521⟩,⟨⟨(R Z704 u110 110),(R Z4996 u14 14),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1578 u63 63),Z6724,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7510 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4170 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z924,Z5231,Z924,Z924⟩,⟨Z1797,(R Z6867 u52 52),Z1797,Z1797⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7769,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4657 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1123,Z5439,Z1123,Z1123⟩,⟨(R u7 Z1992 7),Z7057,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353⟩,⟨⟨Z557,(R (R Z4906 u14 14) u84 84),Z557,Z557⟩,⟨Z1373,(R (R Z5732 u38 38) u48 48),Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),Z7241,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u71 Z742 71),(R Z5043 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1598 127),Z6745,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2630,(R Z7557 u108 108),Z2630,Z2630⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4264 u90 90),Z141,Z141⟩,⟨(R Z968 u84 84),(R Z5288 u45 45),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1845,Z6894,Z1845,Z1845⟩,⟨(R u57 Z3022 57),(R Z7837 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,(R Z4746 u14 14),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5494,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z7095,Z2030,Z2030⟩,Z3413⟩,⟨⟨(R Z595 u108 108),(R (R Z4930 u14 14) u48 48),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1445 u84 84),(R Z5841 u48 48),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z7288 u52 52) u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3632⟩,⟨⟨Z796,(R (R (R Z5080 u45 45) u84 84) u90 90),Z796,Z796⟩,⟨Z1650,Z6779,Z1650,Z1650⟩,⟨(R Z2665 u123 123),(R Z7592 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z5131 u48 48) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6813,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2766 u125 125),(R Z7689 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4346,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1064,(R Z5346 u90 90),Z1064,Z1064⟩,⟨Z1902,(R Z6978 u108 108),Z1902,Z1902⟩,(R u127 Z3246 127)⟩,⟨⟨(R Z487 u90 90),(R Z4786 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5601 u38 38) u48 48),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z7147,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,Z3498⟩,⟨⟨Z681,(R Z4960 u14 14),Z681,Z681⟩,⟨(R u126 Z1536 126),(R Z6538 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2521 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z885,(R Z5193 u90 90),Z885,Z885⟩,⟨Z1761,(R (R Z6844 u28 28) u108 108),Z1761,Z1761⟩,⟨(R u56 Z2831 56),(R Z7741 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R Z297 u72 72),Z4506,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1103,(R (R Z5399 u48 48) u90 90),Z1103,Z1103⟩,⟨Z1969,(R Z7031 u108 108),Z1969,Z1969⟩,Z3319⟩,⟨⟨(R u107 Z529 107),(R (R Z4852 u38 38) u48 48),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5682 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2256 42),Z7204,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3528⟩,⟨⟨(R u7 Z713 7),(R (R Z5006 u14 14) u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,Z6733,Z1582,Z1582⟩,⟨Z2587,Z7515,Z2587,Z2587⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4190 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,Z5243,Z938,Z938⟩,⟨Z1814,(R Z6878 u108 108),Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R Z7787 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,Z5452,Z1127,Z1127⟩,⟨(R u7 Z1997 7),Z7075,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372⟩,⟨⟨Z573,(R (R (R Z4913 u14 14) u45 45) u84 84),Z573,Z573⟩,⟨(R Z1389 u123 123),(R Z5745 u38 38),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),(R Z7250 u28 28),(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3593⟩,⟨⟨(R u71 Z749 71),(R Z5059 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6751,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2642,(R Z7578 u28 28),Z2642,Z2642⟩,Z3862⟩⟩,⟨⟨⟨Z161,(R (R Z4288 u48 48) u90 90),Z161,Z161⟩,⟨Z976,(R Z5294 u48 48),Z976,Z976⟩,⟨Z1851,Z6898,Z1851,Z1851⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7849 u52 52) u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4752 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5524 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2057,Z7099,Z2057,Z2057⟩,Z3427⟩,⟨⟨Z599,(R (R Z4937 u14 14) u90 90),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),Z5855,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7341 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3644⟩,⟨⟨(R Z805 u72 72),(R (R Z5086 u84 84) u90 90),(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1654,Z6786,Z1654,Z1654⟩,⟨Z2706,(R Z7596 u28 28),Z2706,Z2706⟩,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3991,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z5096 u84 84),Z811,Z811⟩,⟨Z1659,Z6795,Z1659,Z1659⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7614 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z166,(R Z4294 u90 90),Z166,Z166⟩,⟨Z1023,Z5305,Z1023,Z1023⟩,⟨Z1863,Z6906,Z1863,Z1863⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u65 Z427 65),(R (R Z4760 u45 45) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5562 u45 45),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2079 u72 72) u120 120),(R Z7105 u52 52),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3446⟩,⟨⟨Z629,(R (R (R Z4945 u14 14) u48 48) u90 90),Z629,Z629⟩,⟨Z1484,(R Z6014 u108 108),Z1484,Z1484⟩,⟨Z2500,(R Z7407 u108 108),Z2500,Z2500⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4057 u14 14) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,(R (R Z5166 u45 45) u84 84),Z869,Z869⟩,⟨(R u42 Z1726 42),(R Z6827 u52 52),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u126 Z2803 126),(R Z7696 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4396 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1074,(R (R Z5356 u48 48) u90 90),Z1074,Z1074⟩,⟨Z1919,(R Z6990 u52 52),Z1919,Z1919⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4806 u48 48),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u57 Z1239 57),(R Z5630 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R Z7163 u108 108),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3506⟩,⟨⟨Z690,(R (R Z4983 u14 14) u45 45),Z690,Z690⟩,⟨Z1553,(R Z6614 u108 108),Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z7490,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4136 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5203 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,Z6856,Z1788,Z1788⟩,⟨(R u127 Z2865 127),(R (R Z7750 u28 28) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4624 u45 45) u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1113,(R Z5423 u45 45),Z1113,Z1113⟩,⟨(R Z1976 u110 110),Z7042,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3328⟩,⟨⟨Z546,(R Z4883 u48 48),Z546,Z546⟩,⟨Z1358,(R Z5689 u48 48),Z1358,Z1358⟩,⟨Z2332,Z7220,Z2332,Z2332⟩,Z3546⟩,⟨⟨(R u7 Z722 7),(R (R Z5031 u14 14) u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1589 127),(R Z6738 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2602,(R Z7524 u28 28),Z2602,Z2602⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4229,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R (R Z5260 u38 38) u45 45),Z954,Z954⟩,⟨Z1823,Z6887,Z1823,Z1823⟩,⟨(R u121 Z2961 121),(R Z7810 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4737 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5483 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z7084,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380⟩,⟨⟨Z580,(R (R Z4921 u14 14) u90 90),Z580,Z580⟩,⟨Z1426,(R Z5823 u45 45),Z1426,Z1426⟩,⟨(R u127 Z2430 127),(R Z7268 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3613⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5066 u48 48) u84 84),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1637,Z6757,Z1637,Z1637⟩,⟨Z2651,(R Z7584 u108 108),Z2651,Z2651⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z5116 u38 38) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1689 65),Z6801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7627 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4322,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1049,(R (R Z5320 u48 48) u90 90),Z1049,Z1049⟩,⟨(R Z1870 u108 108),Z6939,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z3201 126)⟩,⟨⟨Z436,(R Z4768 u90 90),Z436,Z436⟩,⟨(R u56 Z1191 56),(R Z5568 u48 48),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7121,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3470⟩,⟨⟨Z644,(R (R Z4950 u14 14) u90 90),Z644,Z644⟩,⟨(R Z1495 u125 125),Z6206,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2504 u110 110),(R Z7419 u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4068 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R Z5172 u48 48) u84 84),Z877,Z877⟩,⟨Z1744,Z6834,Z1744,Z1744⟩,⟨(R u126 Z2816 126),Z7713,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4442 u48 48),Z290,Z290⟩,⟨Z1079,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1079,Z1079⟩,⟨Z1953,(R (R Z6997 u28 28) u108 108),Z1953,Z1953⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z515 u43 43),Z4821,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1276 121),(R Z5636 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z7181,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3515⟩,⟨⟨(R Z701 u110 110),(R (R Z4991 u14 14) u38 38),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1558,Z6719,Z1558,Z1558⟩,⟨(R u121 Z2551 121),(R Z7499 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4162 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5215 u48 48),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z6864,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2874 u120 120),(R (R Z7761 u28 28) u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4644 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,(R Z5436 u48 48),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z7051 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3341⟩,⟨⟨Z551,Z4889,Z551,Z551⟩,⟨Z1369,(R (R Z5726 u38 38) u45 45),Z1369,Z1369⟩,⟨(R (R Z2342 u110 110) u125 125),Z7231,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z736 71),(R (R Z5037 u14 14) u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1594 127),Z6742,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2611,Z7532,Z2611,Z2611⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5285 u45 45) u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,(R Z6891 u28 28),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7825 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4743 u14 14) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5489 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z7090,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386⟩,⟨⟨Z589,(R Z4925 u14 14),Z589,Z589⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5833 u45 45),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u127 Z2435 127),(R Z7276 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3617⟩,⟨⟨Z788,(R (R Z5074 u84 84) u90 90),Z788,Z788⟩,⟨Z1644,Z6772,Z1644,Z1644⟩,⟨(R Z2661 u123 123),(R Z7589 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4022 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5123 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z6808 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2757,(R Z7641 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4342 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,(R (R Z5341 u38 38) u90 90),Z1056,Z1056⟩,⟨(R Z1897 u45 45),(R Z6957 u52 52),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z461 u14 14),Z4778,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u56 Z1200 56),(R Z5591 u48 48),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7133 u28 28) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3489⟩,⟨⟨Z651,(R (R Z4955 u14 14) u38 38),Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z6410 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2512 57),(R Z7446 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R (R Z4094 u14 14) u48 48),Z35,Z35⟩,⟨Z881,(R Z5178 u84 84),Z881,Z881⟩,⟨Z1757,(R Z6840 u28 28),Z1757,Z1757⟩,⟨(R u56 Z2826 56),(R Z7727 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4486 u48 48),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5395 u45 45) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1962,(R Z7018 u108 108),Z1962,Z1962⟩,(R u126 Z3306 126)⟩,⟨⟨Z522,Z4834,Z522,Z522⟩,⟨(R Z1282 u90 90),(R (R Z5656 u38 38) u48 48),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7198 u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3522⟩,⟨⟨Z705,(R Z5000 u14 14),Z705,Z705⟩,⟨(R Z1579 u63 63),(R Z6727 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7512 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z5239 u45 45),Z926,Z926⟩,⟨(R u107 Z1799 107),(R Z6870 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7777,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4658 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z5443 u38 38),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z7066 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355⟩,⟨⟨Z559,(R (R Z4907 u14 14) u84 84),Z559,Z559⟩,⟨Z1375,(R (R Z5733 u38 38) u48 48),Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z7244 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3579⟩,⟨⟨(R u71 Z745 71),(R Z5049 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R Z6746 u52 52),Z1600,Z1600⟩,⟨Z2632,(R Z7561 u108 108),Z2632,Z2632⟩,Z3859⟩⟩,⟨⟨⟨Z153,(R (R Z4284 u45 45) u90 90),Z153,Z153⟩,⟨Z969,(R Z5290 u45 45),Z969,Z969⟩,⟨Z1847,Z6895,Z1847,Z1847⟩,⟨(R u57 Z3033 57),(R Z7843 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4747 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5501,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2036 56),Z7096,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3422⟩,⟨⟨(R Z596 u108 108),(R Z4931 u14 14),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5843 u48 48),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2440 107),(R Z7290 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩,⟨⟨Z797,(R (R (R Z5081 u48 48) u84 84) u90 90),Z797,Z797⟩,⟨Z1651,Z6780,Z1651,Z1651⟩,⟨Z2694,(R (R Z7593 u28 28) u108 108),Z2694,Z2694⟩,(R Z3977 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5134 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R Z6814 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2767 u125 125),(R Z7690 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4354,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z5347 u90 90),Z1067,Z1067⟩,⟨Z1903,(R Z6980 u52 52),Z1903,Z1903⟩,(R u127 Z3247 127)⟩,⟨⟨(R Z488 u106 106),(R (R Z4791 u45 45) u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5604 u38 38),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z7148 u108 108),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3500⟩,⟨⟨Z683,(R (R Z4971 u14 14) u45 45),Z683,Z683⟩,⟨(R u126 Z1541 126),(R Z6542 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z7454,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4124 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,(R Z5195 u90 90),Z887,Z887⟩,⟨(R Z1762 u106 106),(R (R Z6846 u28 28) u52 52),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2851 u63 63),(R Z7743 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z298,Z4508,Z298,Z298⟩,⟨Z1105,(R (R Z5401 u48 48) u90 90),Z1105,Z1105⟩,⟨(R Z1971 u110 110),(R (R Z7032 u52 52) u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3321⟩,⟨⟨Z531,(R Z4855 u38 38),Z531,Z531⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5683 u45 45),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2257 42),Z7208,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3530⟩,⟨⟨(R u7 Z714 7),(R (R Z5007 u14 14) u38 38),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),Z6734,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2590,Z7517,Z2590,Z2590⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4192 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,Z5245,Z940,Z940⟩,⟨Z1818,(R (R Z6879 u52 52) u108 108),Z1818,Z1818⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7798,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4733 u14 14) u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1128,(R (R Z5457 u38 38) u48 48),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z7078 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373⟩,⟨⟨Z574,(R (R (R Z4914 u14 14) u48 48) u84 84),Z574,Z574⟩,⟨(R Z1390 u123 123),(R (R Z5817 u45 45) u48 48),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2426 u43 43) u48 48) u63 63),(R Z7252 u28 28),(R (R (R Z2426 u43 43) u48 48) u63 63),(R (R (R Z2426 u43 43) u48 48) u63 63)⟩,Z3594⟩,⟨⟨(R u71 Z751 71),(R Z5060 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6753,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z7579,Z2643,Z2643⟩,Z3864⟩⟩,⟨⟨⟨Z162,(R Z4289 u90 90),Z162,Z162⟩,⟨Z982,(R Z5296 u48 48),Z982,Z982⟩,⟨Z1854,(R Z6899 u52 52),Z1854,Z1854⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4753 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5525 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,Z7100,Z2058,Z2058⟩,Z3428⟩,⟨⟨(R Z620 u14 14),(R (R Z4939 u14 14) u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5864,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7351 u52 52),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3645⟩,⟨⟨(R Z806 u72 72),(R Z5089 u84 84),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1655,Z6788,Z1655,Z1655⟩,⟨(R Z2713 u120 120),Z7605,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3986 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31998 ok31998)
